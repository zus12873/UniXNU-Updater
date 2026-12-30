import Foundation

// ------------------------------------------------------------------ regex helper
func rx(_ pattern: String, _ s: String) -> [String]? {
    guard let re = try? NSRegularExpression(pattern: pattern) else { return nil }
    let ns = s as NSString
    guard let m = re.firstMatch(in: s, range: NSRange(location: 0, length: ns.length)) else { return nil }
    var out: [String] = []
    for i in 0..<m.numberOfRanges {
        let r = m.range(at: i)
        out.append(r.location == NSNotFound ? "" : ns.substring(with: r))
    }
    return out
}

// ------------------------------------------------------------------ signature
func allowedSignersLine(_ pub: String) throws -> String {
    let parts = pub.trimmingCharacters(in: .whitespacesAndNewlines).split(whereSeparator: { $0 == " " || $0 == "\t" }).map(String.init)
    if parts.count < 2 || parts[0] != "ssh-ed25519" { throw OtaError("配置的公钥不是 ssh-ed25519 格式") }
    return "\(IDENTITY_OTA) namespaces=\"\(NS_OTA)\" \(parts[0]) \(parts[1])\n"
}

func verifySignature(pubkeyText: String, data: Data, sig: Data) -> Bool {
    guard let td = try? makeTempDir("unixnu-ota-sig-") else { return false }
    defer { try? FM.removeItem(atPath: td) }
    do {
        try allowedSignersLine(pubkeyText).write(toFile: td + "/allowed_signers", atomically: true, encoding: .utf8)
    } catch { return false }
    FM.createFile(atPath: td + "/manifest.json.sig", contents: sig)
    let r = runProc(SSH_KEYGEN, ["-Y", "verify", "-f", td + "/allowed_signers", "-I", IDENTITY_OTA, "-n", NS_OTA,
                                 "-s", td + "/manifest.json.sig"], stdin: data)
    return r.code == 0
}

func validateManifestShape(_ m: [String: Any]) throws {
    for k in ["schema", "version", "tarball", "files", "required_vroot_sha256"] where m[k] == nil {
        throw OtaError("manifest 缺少字段: \(k)")
    }
    guard let schemaVal = strictNonNegInt64(m["schema"]), schemaVal == 1 else {
        throw OtaError("manifest.schema 不受支持（仅支持整数 1）")
    }
    guard let ver = m["version"] as? String, isValidVersion(ver) else {
        throw OtaError("manifest.version 非法（不能为 factory 或含非法字符/空白）")
    }
    _ = try strictVersionEpoch(m, context: "manifest")
    _ = try strictBaseOs(m, context: "manifest")
    guard m["product"] as? String == "unixnu-sheng-macos-ota" else { throw OtaError("manifest 不是本产品的更新清单") }
    guard m["device"] as? String == "sheng" else { throw OtaError("manifest.device 与本设备不匹配（需要 sheng）") }
    guard let vr = m["required_vroot_sha256"] as? String, vr.utf8.count == 64,
          rx(#"^[0-9a-f]{64}\z"#, vr) != nil else { throw OtaError("manifest.required_vroot_sha256 格式非法") }
    guard let t = m["tarball"] as? [String: Any] else { throw OtaError("manifest.tarball 格式错误") }
    for k in ["filename", "sha256", "size"] where t[k] == nil { throw OtaError("manifest.tarball 缺少字段: \(k)") }
    guard let tfname = t["filename"] as? String, !tfname.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty else {
        throw OtaError("manifest.tarball.filename 必须为非空字符串")
    }
    guard let tsha = t["sha256"] as? String, rx(#"^[0-9a-f]{64}\z"#, tsha) != nil else {
        throw OtaError("manifest.tarball.sha256 格式非法")
    }
    guard let tsz = strictNonNegInt64(t["size"]), tsz > 0, tsz <= 512 * 1024 * 1024 else {
        throw OtaError("manifest.tarball.size 必须是合法正整数且不超过 512 MiB")
    }
    if let durlsRaw = m["download_urls"], !(durlsRaw is NSNull) {
        guard let durls = durlsRaw as? [Any] else { throw OtaError("manifest.download_urls 必须为字符串数组") }
        for u in durls {
            guard let us = u as? String, !us.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty else {
                throw OtaError("manifest.download_urls 包含非字符串或空项")
            }
        }
    }
    guard let files = m["files"] as? [String: Any] else { throw OtaError("manifest.files 格式错误") }
    var remaining: Int64 = 512 << 20
    for (name, val) in files {
        if !WHITELIST.contains(name) && name != LICENSES { throw OtaError("manifest 包含白名单之外的文件: \(name)") }
        if PROTECTED_BASENAMES.contains((name as NSString).lastPathComponent) { throw OtaError("manifest 包含受保护文件: \(name)") }
        guard let info = val as? [String: Any],
              let sha = info["sha256"] as? String, rx(#"^[0-9a-f]{64}\z"#, sha) != nil,
              let size = strictNonNegInt64(info["size"]) else {
            throw OtaError("manifest files 项格式非法（缺少有效 sha256 或非负整数 size）: \(name)")
        }
        guard size <= remaining else { throw OtaError("OTA 归档展开后超过 512 MiB 上限") }
        remaining -= size
    }
    for name in REQUIRED where files[name] == nil { throw OtaError("manifest 缺少必需文件: \(name)") }
}

func fetchVerifiedManifest(_ cfg: OTAConfig) throws -> [String: Any] {
    let pk = cfg.publicKeyPath
    guard let pub = try? String(contentsOfFile: pk, encoding: .utf8) else { throw OtaError("找不到 OTA 公钥: \(pk)") }
    let cands = manifestURLCandidates(cfg)
    if cands.isEmpty { throw OtaError("config.json 未配置 manifest_urls / github_repo / base_url") }
    var errors: [String] = []
    for mu in cands {
        if mu.hasSuffix("manifest.json.sig") { continue }
        let su = mu + ".sig"
        let mbytes: Data, sig: Data
        do {
            mbytes = try httpGet(mu, cfg, maxBytes: 1 << 20)
            sig = try httpGet(su, cfg, maxBytes: 64 << 10)
        } catch {
            errors.append("\(mu) -> \(error)")
            continue
        }
        if !verifySignature(pubkeyText: pub, data: mbytes, sig: sig) {
            errors.append("\(mu) -> Ed25519 签名验证失败")
            log("[!] \(mu) 的 manifest 签名验证失败，拒绝信任")
            continue
        }
        guard let m = (try? JSONSerialization.jsonObject(with: mbytes)) as? [String: Any] else {
            errors.append("\(mu) -> manifest.json 不是有效 JSON")
            continue
        }
        try validateManifestShape(m)
        var mm = m
        mm["_source_url"] = mu
        mm["_manifest_sha256"] = sha256Data(mbytes)
        return mm
    }
    let sigfail = errors.contains { $0.contains("签名验证失败") }
    throw OtaError((sigfail ? "manifest 签名验证失败，已拒绝更新（可能被篡改或公钥不匹配）" : "无法获取更新清单 manifest.json")
                   + "：\n  " + (errors.isEmpty ? "(无)" : errors.joined(separator: "\n  ")))
}

// ------------------------------------------------------------------ strict TOML, XNU boot-args & GPU addon validation
let DEFAULT_LOG_RESERVE_MIB = 1024
let CONFIRM_ARGS_MAX_BYTES = 1016
let GPUADDON_MAGIC = Data("NGPUADD2".utf8)

struct TomlParseError: Error, CustomStringConvertible {
    let message: String
    init(_ m: String) { message = m }
    var description: String { message }
}

private func decodeBasicEscapes(_ raw: String) throws -> String {
    let chars = Array(raw)
    var out = ""
    var i = 0
    while i < chars.count {
        let ch = chars[i]
        if ch != "\\" {
            out.append(ch)
            i += 1
            continue
        }
        i += 1
        guard i < chars.count else { throw TomlParseError("字符串末尾存在未完成转义") }
        let esc = chars[i]; i += 1
        switch esc {
        case "t": out.append("\t")
        case "n": out.append("\n")
        case "r": out.append("\r")
        case "\"": out.append("\"")
        case "\\": out.append("\\")
        case "u":
            guard i + 4 <= chars.count else { throw TomlParseError("无效的 \\u 转义") }
            let hx = String(chars[i..<(i+4)])
            guard hx.allSatisfy({ $0.isASCII && $0.isHexDigit }),
                  let cp = UInt32(hx, radix: 16), let scalar = UnicodeScalar(cp) else {
                throw TomlParseError("非法的 \\u 码点: \(hx)")
            }
            if cp == 0 { throw TomlParseError("解码后的字符串或键名含有 NUL 字节") }
            if cp >= 0x80 { throw TomlParseError("EFI Toml.c 会将非 ASCII 转义 \\u\(hx) 替换为 '?'，为防止与 EFI 语义分歧已拒绝") }
            out.append(Character(scalar))
            i += 4
        case "U":
            guard i + 8 <= chars.count else { throw TomlParseError("无效的 \\U 转义") }
            let hx = String(chars[i..<(i+8)])
            guard hx.allSatisfy({ $0.isASCII && $0.isHexDigit }),
                  let cp = UInt32(hx, radix: 16), let scalar = UnicodeScalar(cp) else {
                throw TomlParseError("非法的 \\U 码点: \(hx)")
            }
            if cp == 0 { throw TomlParseError("解码后的字符串或键名含有 NUL 字节") }
            if cp >= 0x80 { throw TomlParseError("EFI Toml.c 会将非 ASCII 转义 \\U\(hx) 替换为 '?'，为防止与 EFI 语义分歧已拒绝") }
            out.append(Character(scalar))
            i += 8
        default:
            throw TomlParseError("不支持的字符串转义: \\\(esc)")
        }
    }
    if out.unicodeScalars.contains("\0") {
        throw TomlParseError("解码后的字符串或键名含有 NUL 字节")
    }
    return out
}

final class TomlTableArray {
    var items: [TomlTable] = []
}

final class TomlTable {
    var dict: [String: Any] = [:]
}

func parseTomlStrict(_ text: String) throws -> [String: Any] {
    if text.unicodeScalars.contains("\0") { throw TomlParseError("TOML 含有 NUL 字节") }
    let normalized = text.replacingOccurrences(of: "\r\n", with: "\n")
    let chars = Array(normalized)
    let n = chars.count
    var pos = 0

    func startsWith(_ s: String) -> Bool {
        let sc = Array(s)
        if pos + sc.count > n { return false }
        for j in 0..<sc.count where chars[pos + j] != sc[j] { return false }
        return true
    }
    func skipWsInline() {
        while pos < n && (chars[pos] == " " || chars[pos] == "\t") { pos += 1 }
    }
    func skipWsAndComments() {
        while pos < n {
            let c = chars[pos]
            if c == " " || c == "\t" || c == "\r" || c == "\n" { pos += 1 }
            else if c == "#" { while pos < n && chars[pos] != "\n" { pos += 1 } }
            else { break }
        }
    }
    func parseBasicStr(multiline: Bool) throws -> String {
        if multiline {
            pos += 3
            if pos < n && chars[pos] == "\r" { pos += 1 }
            if pos < n && chars[pos] == "\n" { pos += 1 }
            var buf = ""
            while pos < n {
                if startsWith("\"\"\"") { pos += 3; return try decodeBasicEscapes(buf) }
                let wsSet: Set<Character> = [" ", "\t", "\r", "\n", "\r\n"]
                if chars[pos] == "\\" && pos + 1 < n && wsSet.contains(chars[pos + 1]) {
                    pos += 1
                    while pos < n && wsSet.contains(chars[pos]) { pos += 1 }
                    continue
                }
                if chars[pos] == "\\" {
                    guard pos + 1 < n else { throw TomlParseError("多行字符串转义未闭合") }
                    buf.append(chars[pos]); buf.append(chars[pos + 1]); pos += 2
                    continue
                }
                buf.append(chars[pos]); pos += 1
            }
            throw TomlParseError("未闭合的多行基本字符串")
        }
        pos += 1
        var buf = ""
        while pos < n {
            let c = chars[pos]
            if c == "\"" { pos += 1; return try decodeBasicEscapes(buf) }
            if c == "\n" || c == "\r" { throw TomlParseError("单行字符串中出现未转义换行") }
            if c == "\\" {
                guard pos + 1 < n else { throw TomlParseError("字符串转义未闭合") }
                buf.append(chars[pos]); buf.append(chars[pos + 1]); pos += 2
                continue
            }
            buf.append(c); pos += 1
        }
        throw TomlParseError("未闭合的基本字符串")
    }
    func parseLiteralStr(multiline: Bool) throws -> String {
        if multiline {
            pos += 3
            if pos < n && chars[pos] == "\r" { pos += 1 }
            if pos < n && chars[pos] == "\n" { pos += 1 }
            var buf = ""
            while pos < n {
                if startsWith("'''") { pos += 3; return buf }
                buf.append(chars[pos]); pos += 1
            }
            throw TomlParseError("未闭合的多行字面量字符串")
        }
        pos += 1
        var buf = ""
        while pos < n {
            let c = chars[pos]
            if c == "'" { pos += 1; return buf }
            if c == "\n" || c == "\r" { throw TomlParseError("单行字面量字符串中出现换行") }
            buf.append(c); pos += 1
        }
        throw TomlParseError("未闭合的字面量字符串")
    }
    func parseKeyPart() throws -> String {
        skipWsInline()
        guard pos < n else { throw TomlParseError("期望键名") }
        if startsWith("\"\"\"") || startsWith("'''") { throw TomlParseError("EFI Toml.c 不支持三引号键名") }
        if chars[pos] == "\"" { return try parseBasicStr(multiline: false) }
        if chars[pos] == "'" { return try parseLiteralStr(multiline: false) }
        let start = pos
        while pos < n && chars[pos].isASCII && (chars[pos].isLetter || chars[pos].isNumber || chars[pos] == "_" || chars[pos] == "-") { pos += 1 }
        if pos == start { throw TomlParseError("非法键名字符: \(chars[pos])") }
        return String(chars[start..<pos])
    }
    func parseKeyPath() throws -> [String] {
        var parts = [try parseKeyPart()]
        while true {
            skipWsInline()
            if pos < n && chars[pos] == "." { pos += 1; parts.append(try parseKeyPart()) }
            else { break }
        }
        return parts
    }
    func parseValue() throws -> Any {
        skipWsInline()
        guard pos < n else { throw TomlParseError("缺少值") }
        if startsWith("\"\"\"") { throw TomlParseError("EFI Toml.c 不支持三引号多行基本字符串") }
        if chars[pos] == "\"" { return try parseBasicStr(multiline: false) }
        if startsWith("'''") { throw TomlParseError("EFI Toml.c 不支持三引号多行字面量字符串") }
        if chars[pos] == "'" { return try parseLiteralStr(multiline: false) }
        if chars[pos] == "[" {
            pos += 1
            var arr: [Any] = []
            while true {
                skipWsAndComments()
                guard pos < n else { throw TomlParseError("未闭合的数组") }
                if chars[pos] == "]" { pos += 1; return arr }
                arr.append(try parseValue())
                skipWsAndComments()
                if pos < n && chars[pos] == "," { pos += 1; continue }
                if pos < n && chars[pos] == "]" { pos += 1; return arr }
                throw TomlParseError("数组元素后缺少逗号或 ]")
            }
        }
        let start = pos
        let stopSet: Set<Character> = [" ", "\t", "\r", "\n", "\r\n", "#", ",", "]"]
        while pos < n && !stopSet.contains(chars[pos]) { pos += 1 }
        let tok = String(chars[start..<pos])
        if tok == "true" { return true }
        if tok == "false" { return false }
        // Strict EFI Toml.c:506-542 integer parsing: '_' only allowed after >=1 digit, no floats
        let tchars = Array(tok)
        var ti = 0
        var neg = false
        if ti < tchars.count && (tchars[ti] == "+" || tchars[ti] == "-") {
            neg = (tchars[ti] == "-")
            ti += 1
        }
        var base = 10
        if ti + 1 < tchars.count && tchars[ti] == "0" && (tchars[ti+1] == "x" || tchars[ti+1] == "o" || tchars[ti+1] == "b") {
            base = tchars[ti+1] == "x" ? 16 : (tchars[ti+1] == "o" ? 8 : 2)
            ti += 2
        }
        var val: UInt64 = 0
        var digits = 0
        var okInt = true
        while ti < tchars.count {
            let ch = tchars[ti]; ti += 1
            if ch == "_" && digits > 0 { continue }
            guard let ascii = ch.asciiValue else { okInt = false; break }
            let d: Int
            if ascii >= 48 && ascii <= 57 { d = Int(ascii - 48) }
            else if ascii >= 97 && ascii <= 102 { d = Int(ascii - 87) }
            else if ascii >= 65 && ascii <= 70 { d = Int(ascii - 55) }
            else { okInt = false; break }
            if d >= base { okInt = false; break }
            let (mul, ov1) = val.multipliedReportingOverflow(by: UInt64(base))
            let (add, ov2) = mul.addingReportingOverflow(UInt64(d))
            if ov1 || ov2 { okInt = false; break }
            val = add
            digits += 1
        }
        if okInt && digits > 0 {
            if neg {
                if val == UInt64(Int.max) + 1 { return Int.min }
                if val <= UInt64(Int.max) { return -Int(val) }
            } else if val <= UInt64(Int.max) {
                return Int(val)
            }
        }
        throw TomlParseError("不支持或非法的 TOML 值: \(tok)")
    }

    let root = TomlTable()
    var definedTables: [ObjectIdentifier: Set<String>] = [:]
    var cur = root

    while true {
        skipWsAndComments()
        if pos >= n { break }
        if chars[pos] == "[" {
            let isArr = startsWith("[[")
            pos += isArr ? 2 : 1
            let parts = try parseKeyPath()
            skipWsInline()
            if isArr {
                guard startsWith("]]") else { throw TomlParseError("表数组头缺少 ]]") }
                pos += 2
            } else {
                guard pos < n && chars[pos] == "]" else { throw TomlParseError("表头缺少 ]") }
                pos += 1
            }
            skipWsInline()
            if pos < n && chars[pos] == "#" { while pos < n && chars[pos] != "\n" { pos += 1 } }
            if pos < n && chars[pos] == "\r" {
                pos += 1
                if pos < n && chars[pos] != "\n" { throw TomlParseError("表头后存在孤立 \\r（必须为 \\r\\n 或文件结束）") }
            } else if pos < n && chars[pos] != "\n" { throw TomlParseError("表头后存在多余字符") }
            if !isArr {
                var target = root
                for p in parts.dropLast() {
                    if let existing = target.dict[p] as? TomlTable { target = existing }
                    else if let ta = target.dict[p] as? TomlTableArray, let last = ta.items.last { target = last }
                    else if target.dict[p] == nil { let nt = TomlTable(); target.dict[p] = nt; target = nt }
                    else { throw TomlParseError("表路径冲突: \(parts.joined(separator: "."))") }
                }
                let lastKey = parts.last!
                guard definedTables[ObjectIdentifier(target), default: []].insert(lastKey).inserted else {
                    throw TomlParseError("重复定义表 [\(parts.joined(separator: "."))]")
                }
                if let existing = target.dict[lastKey] as? TomlTable { cur = existing }
                else if target.dict[lastKey] == nil { let nt = TomlTable(); target.dict[lastKey] = nt; cur = nt }
                else { throw TomlParseError("表名与已有键冲突: \(parts.joined(separator: "."))") }
            } else {
                var target = root
                for p in parts.dropLast() {
                    if let existing = target.dict[p] as? TomlTable { target = existing }
                    else if let ta = target.dict[p] as? TomlTableArray, let last = ta.items.last { target = last }
                    else if target.dict[p] == nil { let nt = TomlTable(); target.dict[p] = nt; target = nt }
                    else { throw TomlParseError("表数组路径冲突: \(parts.joined(separator: "."))") }
                }
                let lastKey = parts.last!
                let nt = TomlTable()
                if let ta = target.dict[lastKey] as? TomlTableArray { ta.items.append(nt) }
                else if target.dict[lastKey] == nil { let ta = TomlTableArray(); ta.items.append(nt); target.dict[lastKey] = ta }
                else { throw TomlParseError("表数组名与已有非表数组键冲突: \(parts.joined(separator: "."))") }
                cur = nt
            }
        } else {
            let parts = try parseKeyPath()
            skipWsInline()
            guard pos < n && chars[pos] == "=" else { throw TomlParseError("键值对缺少 '='") }
            pos += 1
            let val = try parseValue()
            skipWsInline()
            if pos < n && chars[pos] == "#" { while pos < n && chars[pos] != "\n" { pos += 1 } }
            if pos < n && chars[pos] == "\r" {
                pos += 1
                if pos < n && chars[pos] != "\n" { throw TomlParseError("值后存在孤立 \\r（必须为 \\r\\n 或文件结束）") }
            } else if pos < n && chars[pos] != "\n" { throw TomlParseError("值后存在多余字符") }
            var target = cur
            for p in parts.dropLast() {
                if let existing = target.dict[p] as? TomlTable { target = existing }
                else if target.dict[p] == nil { let nt = TomlTable(); target.dict[p] = nt; target = nt }
                else { throw TomlParseError("点分键冲突: \(parts.joined(separator: "."))") }
            }
            let lastKey = parts.last!
            if target.dict[lastKey] != nil { throw TomlParseError("重复的 TOML 键: \(parts.joined(separator: "."))") }
            target.dict[lastKey] = val
        }
    }

    func materialize(_ obj: Any) -> Any {
        if let t = obj as? TomlTable {
            var out: [String: Any] = [:]
            for (k, v) in t.dict { out[k] = materialize(v) }
            return out
        }
        if let ta = obj as? TomlTableArray { return ta.items.map { materialize($0) } }
        if let arr = obj as? [Any] { return arr.map { materialize($0) } }
        return obj
    }
    return materialize(root) as! [String: Any]
}

func parseXnuInt(_ raw: String) -> Int? {
    if raw.isEmpty { return nil }
    var s = raw
    var neg = false
    if s.hasPrefix("-") { neg = true; s.removeFirst() }
    if s.isEmpty { return nil }
    let digits: String
    let radix: Int
    if s.hasPrefix("0x") || s.hasPrefix("0X") {
        digits = String(s.dropFirst(2)); radix = 16
        guard !digits.isEmpty && digits.allSatisfy({ $0.isASCII && $0.isHexDigit }) else { return nil }
    } else if s.hasPrefix("0b") || s.hasPrefix("0B") {
        digits = String(s.dropFirst(2)); radix = 2
        guard !digits.isEmpty && digits.allSatisfy({ $0 == "0" || $0 == "1" }) else { return nil }
    } else if s.count > 1 && s.hasPrefix("0") {
        digits = s; radix = 8
        guard digits.allSatisfy({ $0 >= "0" && $0 <= "7" }) else { return nil }
    } else {
        digits = s; radix = 10
        guard digits.allSatisfy({ $0 >= "0" && $0 <= "9" }) else { return nil }
    }
    guard let uval = UInt64(digits, radix: radix) else { return nil }
    if neg {
        if uval > UInt64(Int.max) + 1 { return nil }
        if uval == UInt64(Int.max) + 1 { return Int.min }
        return -Int(uval)
    }
    guard uval <= UInt64(Int.max) else { return nil }
    return Int(uval)
}

func splitBootArgs(_ args: String) -> [String] {
    args.split(whereSeparator: { $0 == " " || $0 == "\t" }).map(String.init).filter { !$0.isEmpty }
}

func extractBootArgOccurrences(_ args: String, key: String) -> [(String, Int?)] {
    var hits: [(String, Int?)] = []
    let prefix = key + "="
    for tok in splitBootArgs(args) {
        if tok == key { hits.append((tok, 1)) }
        else if tok.hasPrefix(prefix) { hits.append((tok, parseXnuInt(String(tok.dropFirst(prefix.count))))) }
    }
    return hits
}

func effectiveStoreParamsForArgs(_ args: String) -> (persist: Int, reserve: Int, ufsPart: String?) {
    var persist = 0
    for (_, v) in extractBootArgOccurrences(args, key: "data-persist") {
        if let val = v, val >= 0 && val <= 2 { persist = val } else { persist = 0 }
    }
    var reserve = DEFAULT_LOG_RESERVE_MIB
    for (_, v) in extractBootArgOccurrences(args, key: "log-reserve") {
        if let val = v, val >= 0 && val <= 16384 { reserve = val } else { reserve = DEFAULT_LOG_RESERVE_MIB }
    }
    var ufsPart: String? = nil
    for tok in splitBootArgs(args) {
        if tok == "ufs-part" {
            ufsPart = nil
        } else if tok.hasPrefix("ufs-part=") {
            let rawP = String(tok.dropFirst("ufs-part=".count))
            ufsPart = rawP.isEmpty ? nil : String(rawP.prefix(35))
        }
    }
    return (persist, reserve, ufsPart)
}

func hasDataResetToken(_ args: String) -> Bool {
    for tok in splitBootArgs(args) {
        if tok == "data-reset" || tok.hasPrefix("data-reset=") { return true }
    }
    return false
}

let GPUADDON_MAX_BYTES: Int64 = 64 * 1024 * 1024
let ADT_MAX_BYTES: Int64 = 16 * 1024 * 1024
let TRUSTCACHE_MAX_BYTES: Int64 = 16 * 1024 * 1024
let VROOT_MAX_BYTES: Int64 = 128 * 1024 * 1024
let VROOT_MAGIC = Data("VROOTB01".utf8)

func validateVrootFile(_ path: String) -> String? {
    if !isRegularFile(path) { return "kernel.macho.vroot 缺失或不是普通文件" }
    let sz = fileSize(path)
    if sz < 32 { return "kernel.macho.vroot 大小异常（\(sz) B < 32 B）" }
    if sz > VROOT_MAX_BYTES { return "kernel.macho.vroot 超过 EFI 128 MiB 读取上限（\(sz) B > \(VROOT_MAX_BYTES) B）" }
    guard let fh = FileHandle(forReadingAtPath: path) else { return "无法读取 kernel.macho.vroot" }
    defer { try? fh.close() }
    let hdr = fh.readData(ofLength: 32)
    if hdr.count < 32 || hdr.prefix(8) != VROOT_MAGIC { return "kernel.macho.vroot 文件头无效（需要 VROOTB01）" }
    func readU64LE(_ off: Int) -> UInt64 {
        var v: UInt64 = 0
        _ = withUnsafeMutableBytes(of: &v) { dst in hdr.subdata(in: off..<(off+8)).copyBytes(to: dst) }
        return UInt64(littleEndian: v)
    }
    let ver = readU64LE(8)
    let cnt = readU64LE(16)
    let dec = readU64LE(24)
    if ver != 1 || cnt == 0 || cnt > 16 || dec != UInt64(sz) {
        return "kernel.macho.vroot 头部字段无效（ver=\(ver), cnt=\(cnt), declared=\(dec), size=\(sz)）"
    }
    return nil
}
let VALID_ENTRY_TYPES: Set<String> = ["efi", "linux", "xnu", "action"]

func validateGpuAddonFile(_ path: String) -> String? {
    if !isRegularFile(path) { return "kernel.macho.gpuaddon 缺失或不是普通文件" }
    let sz = fileSize(path)
    if sz < 24 { return "kernel.macho.gpuaddon 大小异常（\(sz) B < 24 B）" }
    if sz > GPUADDON_MAX_BYTES { return "kernel.macho.gpuaddon 超过 EFI 64 MiB 读取上限（\(sz) B > \(GPUADDON_MAX_BYTES) B）" }
    guard let fh = FileHandle(forReadingAtPath: path) else { return "无法读取 kernel.macho.gpuaddon" }
    defer { try? fh.close() }
    let hdr = fh.readData(ofLength: 24)
    if hdr.count < 24 || hdr.prefix(8) != GPUADDON_MAGIC { return "kernel.macho.gpuaddon 文件头无效（需要 NGPUADD2）" }
    var declared: UInt64 = 0
    _ = withUnsafeMutableBytes(of: &declared) { dst in hdr.subdata(in: 16..<24).copyBytes(to: dst) }
    let dec = UInt64(littleEndian: declared)
    if dec != UInt64(sz) { return "kernel.macho.gpuaddon 声明长度（\(dec)）与实际文件大小（\(sz)）不符" }
    return nil
}

private struct MachoSegment {
    let address: UInt64
    let size: UInt64
    let fileOffset: UInt64
    let fileSize: UInt64
    let protection: UInt32
}

private struct ParsedMachoKernel {
    let segments: [MachoSegment]
    let base: UInt64
    let end: UInt64
    let entry: UInt64
    let filetype: UInt32
    let cpusubtype: UInt32
    let sizeofcmds: UInt32
}

private func parseKernelHeader(_ data: [UInt8], fileSize: UInt64, header: UInt64) -> (ParsedMachoKernel?, String?) {
    let WINDOW_SIZE: UInt64 = 256 * 1024 * 1024
    let SIZE_2MB: UInt64 = 2 * 1024 * 1024
    let MAX_SEGMENTS = 64
    func u32(_ o: Int) -> UInt32 {
        UInt32(data[o]) | (UInt32(data[o+1]) << 8) | (UInt32(data[o+2]) << 16) | (UInt32(data[o+3]) << 24)
    }
    func u64(_ o: Int) -> UInt64 {
        UInt64(u32(o)) | (UInt64(u32(o+4)) << 32)
    }
    if header > fileSize || (fileSize - header) < 32 || header > UInt64(data.count) || UInt64(data.count) - header < 32 {
        return (nil, "kernel.macho 头部越界")
    }
    let h = Int(header)
    let magic = u32(h)
    let cputype = u32(h + 4)
    let cpusubtype = u32(h + 8)
    let filetype = u32(h + 12)
    let ncmds = u32(h + 16)
    let sizeofcmds = u32(h + 20)
    if magic != 0xFEEDFACF || cputype != 0x0100000C || ((cpusubtype & 0x00FFFFFF) != 0 && (cpusubtype & 0x00FFFFFF) != 2) ||
        (filetype != 2 && !(header == 0 && filetype == 12)) {
        return (nil, "kernel.macho 不是有效的 ARM64 Mach-O 64 位内核")
    }
    if UInt64(sizeofcmds) > fileSize - header - 32 || UInt64(sizeofcmds) > UInt64(data.count) - header - 32 {
        return (nil, "kernel.macho sizeofcmds 超过文件大小")
    }
    let end = h + 32 + Int(sizeofcmds)
    var off = h + 32
    var hasEntry = false
    var entry: UInt64 = 0
    var segments: [MachoSegment] = []
    for _ in 0..<Int(ncmds) {
        if end - off < 8 { return (nil, "kernel.macho 加载命令截断") }
        let cmd = u32(off)
        let cmdLen = Int(u32(off + 4))
        if cmdLen < 8 || (cmdLen & 7) != 0 || cmdLen > end - off {
            return (nil, "kernel.macho 加载命令长度或对齐非法（\(cmdLen)）")
        }
        if cmd == 0x19 { // LC_SEGMENT_64
            if cmdLen < 72 { return (nil, "kernel.macho LC_SEGMENT_64 长度小于 72") }
            let nsects = Int(u32(off + 64))
            if nsects > (cmdLen - 72) / 80 || segments.count >= MAX_SEGMENTS {
                return (nil, "kernel.macho LC_SEGMENT_64 节数量非法或段数超过上限")
            }
            let vmaddr = u64(off + 24)
            let vmsize = u64(off + 32)
            let fileoff = u64(off + 40)
            let fsize = u64(off + 48)
            let initprot = u32(off + 60)
            if vmsize != 0 {
                if vmsize > WINDOW_SIZE || vmaddr > UInt64.max - vmsize || fsize > vmsize || fileoff > fileSize || fsize > fileSize - fileoff {
                    return (nil, "kernel.macho LC_SEGMENT_64 地址或文件范围非法")
                }
                segments.append(MachoSegment(address: vmaddr, size: vmsize, fileOffset: fileoff, fileSize: fsize, protection: initprot))
            }
        } else if cmd == 5 { // LC_UNIXTHREAD
            if hasEntry || cmdLen != 288 { return (nil, "kernel.macho LC_UNIXTHREAD 重复或长度不为 288") }
            let flavor = u32(off + 8)
            let count = u32(off + 12)
            if flavor != 6 || count != 68 { return (nil, "kernel.macho LC_UNIXTHREAD ARM64 线程状态非法") }
            entry = u64(off + 272)
            hasEntry = true
        }
        off += cmdLen
    }
    if off != end || !hasEntry || segments.isEmpty {
        return (nil, "kernel.macho 缺少有效段、有效入口点或加载命令未精确耗尽（EFI 将拒绝启动）")
    }
    var base = UInt64.max
    var endVA: UInt64 = 0
    var executable = false
    for idx in 0..<segments.count {
        let seg = segments[idx]
        if seg.address < base { base = seg.address }
        if seg.address + seg.size > endVA { endVA = seg.address + seg.size }
        if entry >= seg.address && (entry - seg.address) < seg.fileSize && (seg.protection & 4) != 0 {
            executable = true
        }
        for oidx in 0..<idx {
            let oseg = segments[oidx]
            if seg.address < oseg.address + oseg.size && oseg.address < seg.address + seg.size {
                return (nil, "kernel.macho 存在重叠的虚拟地址段")
            }
        }
    }
    if !executable || (entry & 3) != 0 || (base & 0xFFF) != 0 || base > UInt64.max - WINDOW_SIZE || (endVA - base) > (WINDOW_SIZE - SIZE_2MB) {
        return (nil, "kernel.macho 入口点不在可执行文件映射内或虚拟地址窗口越界")
    }
    return (ParsedMachoKernel(segments: segments, base: base, end: endVA, entry: entry, filetype: filetype, cpusubtype: cpusubtype, sizeofcmds: sizeofcmds), nil)
}

private func parseKernelLayout(_ path: String) -> (kernel: ParsedMachoKernel?, error: String?) {
    if let err = validateKernelMacho(path) { return (nil, err) }
    guard let fh = FileHandle(forReadingAtPath: path) else { return (nil, "无法读取 kernel.macho") }
    defer { try? fh.close() }
    let hdr = [UInt8](fh.readData(ofLength: 32))
    if hdr.count < 32 { return (nil, "kernel.macho 头部截断") }
    let sizeofcmds = Int(UInt32(hdr[20]) | (UInt32(hdr[21]) << 8) | (UInt32(hdr[22]) << 16) | (UInt32(hdr[23]) << 24))
    var st = stat()
    guard fstat(fh.fileDescriptor, &st) == 0, st.st_size >= 32 else { return (nil, "无法读取 kernel.macho 大小") }
    let sz = Int(st.st_size)
    try? fh.seek(toOffset: 0)
    let buf = [UInt8](fh.readData(ofLength: min(sz, 32 + sizeofcmds)))
    return parseKernelHeader(buf, fileSize: UInt64(sz), header: 0)
}

func validateKernelMacho(_ path: String) -> String? {
    if !isRegularFile(path) { return "kernel.macho 缺失或不是普通文件" }
    let sz = fileSize(path)
    if sz <= 0 { return "kernel.macho 为空（0 字节，EFI 将拒绝启动）" }
    if sz > KERNEL_MAX_BYTES { return "kernel.macho 超过 EFI 256 MiB 上限（\(sz) B > \(KERNEL_MAX_BYTES) B）" }
    if sz < 32 { return "kernel.macho 大小不足 32 字节 Mach-O 头（\(sz) B）" }
    guard let fh = FileHandle(forReadingAtPath: path) else { return "无法读取 kernel.macho" }
    defer { try? fh.close() }
    let hdr = [UInt8](fh.readData(ofLength: 32))
    if hdr.count != 32 { return "kernel.macho 头部读取截断" }
    func u32(_ b: [UInt8], _ o: Int) -> UInt32 {
        UInt32(b[o]) | (UInt32(b[o+1]) << 8) | (UInt32(b[o+2]) << 16) | (UInt32(b[o+3]) << 24)
    }
    func u64(_ b: [UInt8], _ o: Int) -> UInt64 {
        UInt64(u32(b, o)) | (UInt64(u32(b, o+4)) << 32)
    }
    let filetype = u32(hdr, 12)
    let sizeofcmds = UInt64(u32(hdr, 20))
    if sizeofcmds > UInt64(sz) - 32 { return "kernel.macho sizeofcmds 超过文件大小" }
    let data: [UInt8]
    if filetype == 2 {
        try? fh.seek(toOffset: 0)
        data = [UInt8](fh.readData(ofLength: 32 + Int(sizeofcmds)))
    } else {
        guard let full = try? Data(contentsOf: URL(fileURLWithPath: path)) else { return "无法读取 kernel.macho" }
        data = [UInt8](full)
    }
    let (kOpt, err) = parseKernelHeader(data, fileSize: UInt64(sz), header: 0)
    if let e = err { return e }
    guard let kernel = kOpt else { return "kernel.macho 解析失败" }
    if kernel.filetype != 12 { return nil }

    // MH_FILESET: exact port of DarwinBoot.c ParseKernel (lines 230-287)
    var off = 32
    let end = 32 + Int(kernel.sizeofcmds)
    var found = false
    let targetName = Array("com.apple.kernel".utf8)
    while off < end {
        let cmd = u32(data, off)
        let cmdLen = Int(u32(data, off + 4))
        if cmd == 0x80000035 { // LC_FILESET_ENTRY
            if cmdLen < 40 { return "kernel.macho LC_FILESET_ENTRY 长度小于 40" }
            let vmaddr = u64(data, off + 8)
            let fhdr = u64(data, off + 16)
            let nameOff = Int(u32(data, off + 24))
            if nameOff < 32 || nameOff >= cmdLen { return "kernel.macho LC_FILESET_ENTRY 名称偏移非法" }
            var nulIdx = nameOff
            while nulIdx < cmdLen && data[off + nulIdx] != 0 { nulIdx += 1 }
            if nulIdx == cmdLen { return "kernel.macho LC_FILESET_ENTRY 名称缺少 NUL 终止符" }
            let entryName = Array(data[(off + nameOff)..<(off + nulIdx)])
            if fhdr > UInt64(sz) || (UInt64(sz) - fhdr) < 32 || (fhdr & 7) != 0 {
                return "kernel.macho LC_FILESET_ENTRY 内嵌头偏移非法"
            }
            var covered = false
            for p in kernel.segments {
                if fhdr >= p.fileOffset && (fhdr - p.fileOffset) <= p.fileSize && 32 <= p.fileSize - (fhdr - p.fileOffset) && vmaddr == p.address + (fhdr - p.fileOffset) {
                    covered = true; break
                }
            }
            if !covered { return "kernel.macho LC_FILESET_ENTRY 未被父段完整映射" }
            if entryName == targetName {
                if found { return "kernel.macho fileset 包含重复的 com.apple.kernel" }
                let fhI = Int(fhdr)
                let mCsub = u32(data, fhI + 8)
                let mFtype = u32(data, fhI + 12)
                let mFlags = u32(data, fhI + 24)
                if mFtype != 2 || mCsub != kernel.cpusubtype || (mFlags & 0x80000000) == 0 {
                    return "kernel.macho fileset 中 com.apple.kernel 头部标志或子类型非法"
                }
                found = true
                let (mOpt, mErr) = parseKernelHeader(data, fileSize: UInt64(sz), header: fhdr)
                if let me = mErr { return "kernel.macho fileset 中 com.apple.kernel 校验失败: \(me)" }
                guard let member = mOpt, member.entry == kernel.entry else {
                    return "kernel.macho fileset 中 com.apple.kernel 入口地址与外层不一致"
                }
                for child in member.segments {
                    var ccov = false
                    for p in kernel.segments {
                        if child.address >= p.address && (child.address - p.address) <= p.size &&
                            child.size <= p.size - (child.address - p.address) &&
                            (child.protection & ~p.protection) == 0 &&
                            (child.fileSize == 0 || (
                                (child.address - p.address) <= p.fileSize &&
                                child.fileSize <= p.fileSize - (child.address - p.address) &&
                                child.fileOffset == p.fileOffset + (child.address - p.address))) {
                            ccov = true; break
                        }
                    }
                    if !ccov { return "kernel.macho fileset 中 com.apple.kernel 段未被父段覆盖" }
                }
            }
        }
        off += cmdLen
    }
    if !found { return "kernel.macho fileset 缺少有效的 com.apple.kernel 成员" }
    return nil
}

func validateTrustCache(_ path: String) -> String? {
    if !isRegularFile(path) { return "kernel.macho.trustcache 缺失或不是普通文件" }
    let sz = fileSize(path)
    if sz < 8 { return "kernel.macho.trustcache 大小不足 8 字节（\(sz) B，EFI ValidTrustCaches 将拒绝）" }
    if sz > TRUSTCACHE_MAX_BYTES { return "kernel.macho.trustcache 超过 EFI 16 MiB 上限（\(sz) B > \(TRUSTCACHE_MAX_BYTES) B）" }
    guard let data = try? Data(contentsOf: URL(fileURLWithPath: path)) else { return "无法读取 kernel.macho.trustcache" }
    let bytes = [UInt8](data)
    let size = bytes.count
    if Int64(size) != sz { return "kernel.macho.trustcache 读取长度不一致" }
    func u32(_ o: Int) -> Int {
        Int(UInt32(bytes[o]) | (UInt32(bytes[o+1]) << 8) | (UInt32(bytes[o+2]) << 16) | (UInt32(bytes[o+3]) << 24))
    }
    let count = u32(0)
    if count == 0 || count > 128 || count > (size - 4) / 4 {
        return "kernel.macho.trustcache 段数非法（count=\(count)，EFI ValidTrustCaches 将拒绝）"
    }
    for idx in 0..<count {
        let start = u32(4 + idx * 4)
        let end = (idx + 1 < count) ? u32(8 + idx * 4) : size
        if start < 4 + count * 4 || (start & 3) != 0 || end > size || end < start || (end - start) < 24 {
            return "kernel.macho.trustcache 第 \(idx) 段偏移非法"
        }
        if u32(start) != 2 {
            return "kernel.macho.trustcache 第 \(idx) 段版本不是 2"
        }
        let entries = u32(start + 20)
        if entries > (end - start - 24) / 24 || (end - start) != 24 + entries * 24 {
            return "kernel.macho.trustcache 第 \(idx) 段条目数与长度不匹配"
        }
        for e in 0..<entries {
            let hoff = start + 24 + e * 24
            let htype = bytes[hoff + 20]
            if htype < 1 || htype > 4 {
                return "kernel.macho.trustcache 第 \(idx) 段第 \(e) 条 hash_type 非法"
            }
            if e > 0 {
                let prevOff = hoff - 24
                var cmp = 0
                for k in 0..<20 {
                    if bytes[prevOff + k] != bytes[hoff + k] {
                        cmp = bytes[prevOff + k] < bytes[hoff + k] ? -1 : 1
                        break
                    }
                }
                if cmp >= 0 {
                    return "kernel.macho.trustcache 第 \(idx) 段哈希未严格升序（EFI ValidTrustCaches 将拒绝）"
                }
            }
        }
    }
    return nil
}

struct AdtSlots {
    var ramDisk = false
    var ramdiskMode: String? = nil
    var gpuAddon = false
    var trustCache = false
    var rootPolicies = false
    var windowSize: UInt64 = 256 * 1024 * 1024
    var hasExcluded = false
}

func parseAdtSlots(_ path: String) -> (slots: AdtSlots, error: String?) {
    if !isRegularFile(path) { return (AdtSlots(), "kernel.macho.adt 缺失或不是普通文件") }
    let fsz = fileSize(path)
    if fsz < 8 { return (AdtSlots(), "kernel.macho.adt 大小异常（\(fsz) B < 8 B）") }
    if fsz > ADT_MAX_BYTES { return (AdtSlots(), "kernel.macho.adt 超过 EFI 16 MiB 读取上限（\(fsz) B > \(ADT_MAX_BYTES) B）") }
    guard let data = try? Data(contentsOf: URL(fileURLWithPath: path)) else {
        return (AdtSlots(), "无法读取 kernel.macho.adt")
    }
    let bytes = [UInt8](data)
    let size = bytes.count
    if Int64(size) != fsz { return (AdtSlots(), "kernel.macho.adt 读取长度不一致") }
    var off = 0
    var ramdiskOff: Int? = nil
    var keepPacked = false
    var addonOff: Int? = nil
    var trustOff: Int? = nil
    var policyOff: Int? = nil
    var winSize: UInt64 = 0
    var winFloor: UInt64 = 0
    var exclOff: Int? = nil
    var inputsOff: Int? = nil
    func readU64(_ at: Int) -> UInt64 {
        var v: UInt64 = 0
        for k in 0..<8 { v |= UInt64(bytes[at + k]) << UInt64(k * 8) }
        return v
    }

    func readU32(_ at: Int) -> Int {
        Int(UInt32(bytes[at]) | (UInt32(bytes[at+1]) << 8) | (UInt32(bytes[at+2]) << 16) | (UInt32(bytes[at+3]) << 24))
    }
    func isAllZero(_ at: Int, _ len: Int) -> Bool {
        for k in 0..<len where bytes[at + k] != 0 { return false }
        return true
    }

    let chosenName = Array("chosen\0".utf8)
    let memMapName = Array("memory-map\0".utf8)
    let nameKey = Array("name".utf8)
    let gpuKey = Array("GpuAddon".utf8)
    let trustKey = Array("TrustCache".utf8)
    let policyKey = Array("RootPolicies".utf8)
    let ramdiskKey = Array("RAMDisk".utf8)
    let packedRamdiskKey = Array("PackedRAMDisk".utf8)
    let memSizeKey = Array("darwinboot-memory-size".utf8)
    let memFloorKey = Array("darwinboot-memory-floor".utf8)
    let memExclKey = Array("darwinboot-memory-excluded".utf8)
    let inputsKey = Array("darwinboot-loader-inputs".utf8)

    func walk(depth: Int, parentPath: Int) -> String? {
        if depth > 64 { return "ADT 嵌套深度超过 64" }
        if size - off < 8 { return "ADT 节点头截断" }
        let props = readU32(off)
        let children = readU32(off + 4)
        off += 8
        if props > (size - off) / 36 { return "ADT 属性数量越界" }
        var nodeName: [UInt8]? = nil
        var ramdiskCand: Int? = nil
        var ramdiskIsPacked = false
        var addonCand: Int? = nil
        var trustCand: Int? = nil
        var policyCand: Int? = nil
        var memCand: Int? = nil
        var floorCand: Int? = nil
        var exclCand: Int? = nil
        var inputsCand: Int? = nil
        for _ in 0..<props {
            if size - off < 36 { return "ADT 属性头截断" }
            let rawName = bytes[off..<(off + 32)]
            guard let nulIdx = rawName.firstIndex(of: 0) else { return "ADT 属性名缺少 NUL 终止符" }
            let pname = Array(bytes[off..<nulIdx])
            let plen = readU32(off + 32)
            off += 36
            if plen > size - off { return "ADT 属性数据越界" }
            if pname == nameKey {
                if nodeName != nil { return "ADT 节点存在重复 name 属性" }
                nodeName = Array(bytes[off..<(off + plen)])
            } else if pname == gpuKey {
                if addonCand != nil || plen != 16 { return "ADT GpuAddon 属性重复或长度不为 16 字节" }
                addonCand = off
            } else if pname == trustKey {
                if trustCand != nil || plen != 16 { return "ADT TrustCache 属性重复或长度不为 16 字节" }
                trustCand = off
            } else if pname == policyKey {
                if policyCand != nil || plen != 16 { return "ADT RootPolicies 属性重复或长度不为 16 字节" }
                policyCand = off
            } else if pname == ramdiskKey || pname == packedRamdiskKey {
                if ramdiskCand != nil || plen != 16 { return "ADT RAMDisk/PackedRAMDisk 属性重复或长度不为 16 字节" }
                ramdiskCand = off
                ramdiskIsPacked = (pname == packedRamdiskKey)
            } else if pname == memSizeKey {
                if memCand != nil || plen != 8 { return "ADT darwinboot-memory-size 属性重复或长度不为 8 字节" }
                memCand = off
            } else if pname == memFloorKey {
                if floorCand != nil || plen != 8 { return "ADT darwinboot-memory-floor 属性重复或长度不为 8 字节" }
                floorCand = off
            } else if pname == memExclKey {
                if exclCand != nil || plen < 16 || (plen & 15) != 0 || !isAllZero(off, plen) { return "ADT darwinboot-memory-excluded 属性非法或非零" }
                exclCand = off
            } else if pname == inputsKey {
                if inputsCand != nil || plen != 64 || !isAllZero(off, 64) { return "ADT darwinboot-loader-inputs 属性必须精确为 64 字节全零（LoaderInputs.h: 2*32）" }
                inputsCand = off
            }
            off += plen
            let aligned = (off + 3) & ~3
            if aligned > size { return "ADT 属性对齐越界" }
            off = aligned
        }
        var curPath = 3
        if depth == 0 { curPath = 0 }
        else if depth == 1 && parentPath == 0 && nodeName == chosenName { curPath = 1 }
        else if depth == 2 && parentPath == 1 && nodeName == memMapName { curPath = 2 }
        if ramdiskCand != nil && ramdiskIsPacked && curPath != 2 {
            return "ADT PackedRAMDisk 属性出现在非 /chosen/memory-map 节点（DarwinBoot 与 NativeRamBlock 模式语义冲突）"
        }
        if curPath == 2, let rc = ramdiskCand {
            if ramdiskOff != nil { return "ADT /chosen/memory-map 存在重复 RAMDisk 属性" }
            if !isAllZero(rc, 16) { return "ADT /chosen/memory-map/RAMDisk 原始槽位非零（EFI 将拒绝启动）" }
            ramdiskOff = rc
            keepPacked = ramdiskIsPacked
        }
        if let mc = memCand {
            if curPath != 1 || winSize != 0 { return "ADT darwinboot-memory-size 位置非法或重复" }
            let ws = readU64(mc)
            if ws < 0x10000000 || ws > 0x400000000 || (ws & 0x1FFFFF) != 0 { return "ADT darwinboot-memory-size 值非法（需 256 MiB..16 GiB 且 2 MiB 对齐）" }
            winSize = ws
        }
        if let fc = floorCand {
            if curPath != 1 || winFloor != 0 { return "ADT darwinboot-memory-floor 位置非法或重复" }
            let wf = readU64(fc)
            if wf == 0 || (wf & 0x1FFFFF) != 0 { return "ADT darwinboot-memory-floor 值非法" }
            winFloor = wf
        }
        if let ec = exclCand {
            if curPath != 1 || exclOff != nil { return "ADT darwinboot-memory-excluded 位置非法或重复" }
            exclOff = ec
        }
        if let ic = inputsCand {
            if curPath != 1 || inputsOff != nil { return "ADT darwinboot-loader-inputs 位置非法或重复" }
            inputsOff = ic
        }
        if curPath == 2, let ac = addonCand {
            if addonOff != nil { return "ADT /chosen/memory-map 存在重复 GpuAddon 属性" }
            if !isAllZero(ac, 16) { return "ADT /chosen/memory-map/GpuAddon 原始槽位非零（EFI 将拒绝启动）" }
            addonOff = ac
        }
        if curPath == 2, let tc = trustCand {
            if trustOff != nil { return "ADT /chosen/memory-map 存在重复 TrustCache 属性" }
            if !isAllZero(tc, 16) { return "ADT /chosen/memory-map/TrustCache 原始槽位非零（EFI 将拒绝启动）" }
            trustOff = tc
        }
        if let pc = policyCand {
            if curPath != 2 || policyOff != nil { return "ADT RootPolicies 位置非法或重复（EFI 将拒绝启动）" }
            if !isAllZero(pc, 16) { return "ADT /chosen/memory-map/RootPolicies 原始槽位非零（EFI 将拒绝启动）" }
            policyOff = pc
        }
        for _ in 0..<children {
            if let e = walk(depth: depth + 1, parentPath: curPath) { return e }
        }
        return nil
    }

    if let e = walk(depth: 0, parentPath: -1) {
        return (AdtSlots(), "kernel.macho.adt 解析失败: \(e)")
    }
    if off != size {
        return (AdtSlots(), "kernel.macho.adt 末尾存在 \(size - off) 字节未解析尾部数据（EFI DarwinBoot.c:1091 将拒绝启动）")
    }
    if winFloor != 0 && exclOff == nil {
        return (AdtSlots(), "kernel.macho.adt 声明了 darwinboot-memory-floor 但缺少 darwinboot-memory-excluded（EFI 将拒绝启动）")
    }
    if keepPacked && ramdiskOff == nil {
        return (AdtSlots(), "kernel.macho.adt 声明了 PackedRAMDisk 但不在 /chosen/memory-map 中（EFI 将拒绝启动）")
    }
    let rdMode: String? = keepPacked ? "PackedRAMDisk" : (ramdiskOff != nil ? "RAMDisk" : nil)
    return (AdtSlots(ramDisk: ramdiskOff != nil, ramdiskMode: rdMode, gpuAddon: addonOff != nil, trustCache: trustOff != nil, rootPolicies: policyOff != nil, windowSize: winSize != 0 ? winSize : (256 * 1024 * 1024), hasExcluded: exclOff != nil), nil)
}

func parseAdtGpuAddon(_ path: String) -> (hasSlot: Bool, error: String?) {
    let r = parseAdtSlots(path)
    return (r.slots.gpuAddon, r.error)
}

func normalizeEfiEspPath(_ rawPath: String) -> String? {
    if rawPath.isEmpty || rawPath != rawPath.trimmingCharacters(in: .whitespacesAndNewlines) { return nil }
    if rawPath.hasPrefix("fv:") { return nil }
    if rawPath.hasSuffix("/") || rawPath.hasSuffix("\\") { return nil }
    for sc in rawPath.unicodeScalars {
        if sc.value >= 0x7f || sc.value < 0x20 { return nil }
    }
    let isAbs = rawPath.hasPrefix("/") || rawPath.hasPrefix("\\")
    let parts = rawPath.replacingOccurrences(of: "\\", with: "/").split(separator: "/").map(String.init).filter { !$0.isEmpty }
    if parts.isEmpty || parts.contains(".") || parts.contains("..") { return nil }
    if isAbs { return parts.joined(separator: "/") }
    return "EFI/UniXNU/" + parts.joined(separator: "/")
}

func isOtaManagedVolatilePath(_ normPath: String) -> Bool {
    let low = normPath.lowercased()
    let managed = WHITELIST + [LICENSES_ESP_REL, STATE_FILE, VERSION_FILE]
    return low.contains(".ota-tmp") || low.hasPrefix("efi/unixnu/payloads.prev")
        || low.hasPrefix("efi/unixnu/unixnu.toml.prev")
        || managed.contains { low == $0.lowercased() || low.hasPrefix($0.lowercased() + "/") }
}

func inspectRamdiskFile(_ path: String, expectPacked: Bool) -> (inputSize: UInt64, expandedSize: UInt64, isPacked: Bool, error: String?) {
    if let err = validateRamdiskFile(path, expectPacked: expectPacked) {
        return (0, 0, false, err)
    }
    guard let fh = FileHandle(forReadingAtPath: path) else { return (0, 0, false, "无法读取 initrd") }
    defer { try? fh.close() }
    var st = stat()
    guard fstat(fh.fileDescriptor, &st) == 0, st.st_size > 0 else { return (0, 0, false, "无法读取 initrd 大小") }
    let sz = UInt64(st.st_size)
    let hdr = [UInt8](fh.readData(ofLength: 32))
    let magic = Array("DBRDISK1".utf8)
    if hdr.count >= 32 && Array(hdr[0..<8]) == magic {
        var logical: UInt64 = 0
        for k in 0..<8 { logical |= UInt64(hdr[16 + k]) << UInt64(k * 8) }
        return (sz, logical, true, nil)
    }
    return (sz, sz, false, nil)
}

private func align16k(_ v: UInt64) -> UInt64 { (v &+ 0x3FFF) & ~0x3FFF }

func validateDarwinBootLayout(kernelBase: UInt64, kernelEnd: UInt64, treeSize: UInt64,
                              ramdiskBytes: UInt64, tcSize: UInt64, addonSize: UInt64,
                              policySize: UInt64, windowSize: UInt64, hasExcluded: Bool) -> String? {
    let blockSize: UInt64 = 32 * 1024 * 1024
    guard kernelBase <= UInt64.max - windowSize else { return "DarwinBoot 内核基址与 ADT 实际窗口相加溢出" }
    let offset = kernelBase & (blockSize - 1)
    let headPrefix = hasExcluded ? offset : 0
    let addr = blockSize + offset
    let argsOff = align16k(addr &+ (kernelEnd &- kernelBase))
    let treeOff = argsOff &+ 16384
    let rdOff = align16k(treeOff &+ treeSize)
    let tcOff = align16k(rdOff &+ align16k(ramdiskBytes))
    let addonOff = align16k(tcOff &+ tcSize)
    let policyOff = align16k(addonOff &+ addonSize)
    let used = headPrefix &+ (align16k(policyOff &+ policySize) &- addr)
    let limit = windowSize &- blockSize
    if used > limit {
        return String(format: "DarwinBoot 最终内存布局超限：总占用 %.2f MiB 超过窗口可用上限 %.2f MiB（window=%llu MiB - 32 MiB 保留块，EFI DarwinBoot.c:1226 将返回 EFI_BAD_BUFFER_SIZE）",
                      Double(used) / 1048576.0, Double(limit) / 1048576.0, windowSize / 1048576)
    }
    return nil
}

func validateBootSetLayout(kernelPath: String, adtPath: String, tcPath: String, vrootPath: String,
                           gpuPath: String?, initrdRel: String?, espRoot: String?) -> String? {
    let kr = parseKernelLayout(kernelPath)
    if let e = kr.error { return e }
    guard let k = kr.kernel else { return "无法解析 kernel.macho" }
    let ar = parseAdtSlots(adtPath)
    if let e = ar.error { return e }
    var rdBytes: UInt64 = 0
    if let rel = initrdRel, !rel.isEmpty, let root = espRoot {
        let full = join(root, rel)
        let ri = inspectRamdiskFile(full, expectPacked: ar.slots.ramdiskMode == "PackedRAMDisk")
        if let e = ri.error { return e }
        rdBytes = (ar.slots.ramdiskMode == "PackedRAMDisk") ? ri.inputSize : ri.expandedSize
    }
    guard let treeSize = try? regularSize(adtPath), let tcSize = try? regularSize(tcPath),
          let policySize = try? regularSize(vrootPath) else { return "无法读取启动文件大小" }
    var addonSz: UInt64 = 0
    if let gpu = gpuPath {
        guard let size = try? regularSize(gpu) else { return "无法读取 GPU addon 大小" }
        addonSz = UInt64(size)
    }
    return validateDarwinBootLayout(
        kernelBase: k.base, kernelEnd: k.end,
        treeSize: UInt64(treeSize),
        ramdiskBytes: rdBytes,
        tcSize: UInt64(tcSize),
        addonSize: addonSz,
        policySize: UInt64(policySize),
        windowSize: ar.slots.windowSize,
        hasExcluded: ar.slots.hasExcluded
    )
}

func validateRamdiskFile(_ path: String, expectPacked: Bool) -> String? {
    if !isRegularFile(path) { return "initrd 镜像文件不存在或不是普通文件: \(path)" }
    let sz = fileSize(path)
    if sz <= 0 || sz > KERNEL_MAX_BYTES { return "initrd 镜像大小非法（\(sz) 字节）" }
    guard let fh = FileHandle(forReadingAtPath: path) else { return "无法读取 initrd" }
    defer { try? fh.close() }
    let hdr = [UInt8](fh.readData(ofLength: 32))
    let magic = Array("DBRDISK1".utf8)
    if hdr.count < 8 || Array(hdr[0..<8]) != magic {
        if expectPacked {
            return "ADT 声明了 PackedRAMDisk，但 initrd 不是有效的 DBRDISK1 packed 镜像（EFI 将拒绝启动）"
        }
        return nil
    }
    if sz < 32 || hdr.count < 32 { return "initrd DBRDISK1 头部截断" }
    func u32(_ b: [UInt8], _ o: Int) -> UInt32 {
        UInt32(b[o]) | (UInt32(b[o+1]) << 8) | (UInt32(b[o+2]) << 16) | (UInt32(b[o+3]) << 24)
    }
    func u64(_ b: [UInt8], _ o: Int) -> UInt64 {
        UInt64(u32(b, o)) | (UInt64(u32(b, o+4)) << 32)
    }
    let ver = u32(hdr, 8)
    let pagesz = u32(hdr, 12)
    let logical = u64(hdr, 16)
    let count = u64(hdr, 24)
    if ver != 1 || pagesz != 4096 { return "initrd DBRDISK1 版本或页大小非法" }
    if logical == 0 || logical > (1 << 40) || (logical & 0xFFF) != 0 || count > 65536 || count > (UInt64(sz) - 32) / 16 {
        return "initrd DBRDISK1 逻辑大小或区段数量非法"
    }
    let tbl = [UInt8](fh.readData(ofLength: Int(count) * 16))
    if tbl.count != Int(count) * 16 { return "initrd DBRDISK1 区段表截断" }
    var cursor: UInt64 = 32 + count * 16
    var end: UInt64 = 0
    for i in 0..<Int(count) {
        let offI = u64(tbl, i * 16)
        let lenI = u64(tbl, i * 16 + 8)
        if lenI == 0 || ((offI | lenI) & 0xFFF) != 0 || offI < end || offI > logical || lenI > logical - offI || lenI > UInt64(sz) - cursor {
            return "initrd DBRDISK1 区段偏移或长度非法"
        }
        end = offI + lenI
        cursor += lenI
    }
    if cursor != UInt64(sz) { return "initrd DBRDISK1 文件尾部存在多余或缺失字节" }
    return nil
}

func validateInitrdWithAdt(adtPath: String, hasInitrd: Bool, initrdRel: String? = nil, rootDir: String? = nil) -> String? {
    let r = parseAdtSlots(adtPath)
    if let e = r.error { return e }
    let effHas = hasInitrd || (initrdRel != nil && !initrdRel!.isEmpty)
    if effHas && !r.slots.ramDisk {
        return "默认启动项指定了 initrd，但 kernel.macho.adt 缺少 /chosen/memory-map/RAMDisk 槽位（EFI 将拒绝启动）"
    }
    if !effHas && r.slots.ramDisk {
        return "kernel.macho.adt 声明了 /chosen/memory-map/\(r.slots.ramdiskMode ?? "RAMDisk") 槽位，但默认启动项未指定 initrd（EFI 将返回 EFI_UNSUPPORTED）"
    }
    if effHas, let rel = initrdRel, let rd = rootDir {
        let full = join(rd, rel)
        if !isRegularFile(full) {
            return "默认启动项指定的 initrd 文件不存在: \(rel)（EFI Boot.c 将无法加载）"
        }
        if let rerr = validateRamdiskFile(full, expectPacked: r.slots.ramdiskMode == "PackedRAMDisk") {
            return rerr
        }
    }
    return nil
}

func normalInitrds(_ data: Data) throws -> Set<String> {
    let doc = try parseTomlStrict(String(decoding: data, as: UTF8.self))
    var paths = Set<String>()
    for entry in doc["entry"] as? [[String: Any]] ?? [] {
        if entry["enabled"] as? Bool == false || entry["type"] as? String != "xnu" || isDataResetInstallEntry(entry) { continue }
        paths.insert(normalizeEfiEspPath(entry["initrd"] as? String ?? "") ?? "")
    }
    guard !paths.isEmpty else { throw OtaError("缺少常规 XNU 启动项") }
    return paths
}

func defaultEntryInitrdPath(_ tomlData: Data) -> String? {
    guard let text = String(data: tomlData, encoding: .utf8),
          let doc = try? parseTomlStrict(text),
          let boot = doc["boot"] as? [String: Any],
          let defId = boot["default"] as? String,
          let entries = doc["entry"] as? [[String: Any]] else { return nil }
    let defBytes = Array(defId.utf8)
    for e in entries {
        if let eid = e["id"] as? String, Array(eid.utf8) == defBytes {
            if let initrd = e["initrd"] as? String, !initrd.isEmpty {
                return normalizeEfiEspPath(initrd)
            }
            return nil
        }
    }
    return nil
}

func defaultEntryHasInitrd(_ tomlData: Data) -> Bool {
    return defaultEntryInitrdPath(tomlData) != nil
}

func validateGpuAddonWithAdt(adtPath: String, gpuPath: String?) -> String? {
    let (hasSlot, adtErr) = parseAdtGpuAddon(adtPath)
    if let e = adtErr { return e }
    if let gp = gpuPath {
        if let ge = validateGpuAddonFile(gp) { return ge }
        if !hasSlot {
            return "kernel.macho.gpuaddon 存在，但 kernel.macho.adt 缺少 /chosen/memory-map/GpuAddon 槽位（EFI 将拒绝启动）"
        }
    } else {
        if hasSlot {
            return "kernel.macho.adt 声明了 /chosen/memory-map/GpuAddon 槽位，但缺少 kernel.macho.gpuaddon（EFI 将拒绝启动）"
        }
    }
    return nil
}

func hasCompleteConfirmMenu(_ e: [String: Any]) -> Bool {
    guard let c = e["confirm"] as? String, !c.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty,
          let ct = e["confirm_titles"] as? [Any], let ca = e["confirm_args"] as? [Any],
          !ct.isEmpty, ct.count == ca.count else { return false }
    let ctOk = ct.allSatisfy { ($0 as? String)?.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty == false }
    let caOk = ca.allSatisfy { ($0 as? String)?.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty == false }
    return ctOk && caOk
}

/// Only a complete confirm menu whose confirm_args actually carry a data-reset token is an install/reset item.
/// Entries that merely show a confirm prompt remain ordinary XNU entries and must keep participating in
/// data-persist/log-reserve/ufs-part layout and initrd seed checks.
func isDataResetInstallEntry(_ e: [String: Any]) -> Bool {
    guard hasCompleteConfirmMenu(e), let ca = e["confirm_args"] as? [Any] else { return false }
    for item in ca {
        if let s = item as? String, hasDataResetToken(s) { return true }
    }
    return false
}

func resolveEffectiveDefaultEntry(_ doc: [String: Any], label: String) throws -> [String: Any] {
    guard let boot = doc["boot"] as? [String: Any],
          let did = boot["default"] as? String, !did.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty else {
        throw OtaError("\(label) 缺少有效的 [boot].default")
    }
    guard let entries = doc["entry"] as? [[String: Any]], !entries.isEmpty else {
        throw OtaError("\(label) 缺少 [[entry]] 启动项")
    }
    let didBytes = Array(did.utf8)
    let enabledMatches = entries.filter { e in
        if let en = e["enabled"] as? Bool, !en { return false }
        return (e["id"] as? String).map { Array($0.utf8) == didBytes } ?? false
    }
    guard enabledMatches.count == 1 else {
        throw OtaError("\(label) 无法唯一确定已启用的默认启动项 '\(did)'（匹配 \(enabledMatches.count) 项）")
    }
    let de = enabledMatches[0]
    guard (de["type"] as? String) == "xnu" else {
        throw OtaError("\(label) 默认启动项 '\(did)' 的 type 不是 'xnu'")
    }
    if de["confirm"] != nil || de["confirm_titles"] != nil || de["confirm_args"] != nil {
        throw OtaError("\(label) 默认启动项 '\(did)' 带有确认菜单，无法确定持久化布局")
    }
    return de
}

func checkDataStoreCompat(current: Data, incoming: Data, curAdtPath: String? = nil, newAdtPath: String? = nil) throws {
    guard let curText = String(data: current, encoding: .utf8) else {
        throw OtaError("无法解码本机当前 unixnu.toml，为防止破坏持久化数据已拒绝更新")
    }
    let curDoc: [String: Any]
    do { curDoc = try parseTomlStrict(curText) }
    catch { throw OtaError("无法解析本机当前 unixnu.toml，为防止破坏持久化数据已拒绝更新: \(error)") }

    guard let newText = String(data: incoming, encoding: .utf8) else { throw OtaError("无法解码 OTA 包 unixnu.toml") }
    let newDoc: [String: Any]
    do { newDoc = try parseTomlStrict(newText) }
    catch { throw OtaError("无法解析 OTA 包 unixnu.toml: \(error)") }

    let curDef = try resolveEffectiveDefaultEntry(curDoc, label: "本机当前 unixnu.toml")
    _ = try resolveEffectiveDefaultEntry(newDoc, label: "OTA 包 unixnu.toml")

    let cur = effectiveStoreParamsForArgs((curDef["args"] as? String) ?? "")
    var oldSeeds = Set<String>()
    for ce in ((curDoc["entry"] as? [[String: Any]]) ?? []) {
        if let en = ce["enabled"] as? Bool, !en { continue }
        if isDataResetInstallEntry(ce) { continue }
        if (ce["type"] as? String) == "xnu" {
            let c = effectiveStoreParamsForArgs((ce["args"] as? String) ?? "")
            let cid = (ce["id"] as? String) ?? "?"
            if c.persist > 0 {
                oldSeeds.insert(normalizeEfiEspPath(ce["initrd"] as? String ?? "")?.lowercased() ?? "")
                if oldSeeds.count > 1 { throw OtaError("本机当前 unixnu.toml 指定了不同的 initrd seed，拒绝自动迁移") }
            }
            if cur.persist == 0 && c.persist > 0 {
                throw OtaError("本机当前 unixnu.toml 默认启动项未启用持久化，但存在其他已启用持久化（data-persist=\(c.persist)）的普通 XNU 启动项 '\(cid)'，布局不明确已拒绝更新。")
            }
            if cur.persist > 0 && c.persist > 0 && (c.persist != cur.persist || c.reserve != cur.reserve || c.ufsPart != cur.ufsPart) {
                throw OtaError("本机当前 unixnu.toml 存在多个不同的持久化布局（默认 \(cur.persist)/\(cur.reserve) MiB，启动项 '\(cid)' 为 \(c.persist)/\(c.reserve) MiB），布局不明确已拒绝更新。")
            }
        }
    }
    for e in ((newDoc["entry"] as? [[String: Any]]) ?? []) {
        if let en = e["enabled"] as? Bool, !en { continue }
        if isDataResetInstallEntry(e) { continue }
        let etype = (e["type"] as? String) ?? "efi"
        if etype != "xnu" { continue }
        let eid = (e["id"] as? String) ?? "?"
        let inc = effectiveStoreParamsForArgs((e["args"] as? String) ?? "")
        if cur.persist == 0 {
            if inc.persist > 0 {
                throw OtaError("本机当前默认启动项 data-persist=0，但 OTA 包启动项 '\(eid)' 的 data-persist 从 0 变为 \(inc.persist)，可能重新暴露旧的持久化数据区，已拒绝更新。")
            }
            continue
        }
        if inc.persist != cur.persist {
            throw OtaError("OTA 包启动项 '\(eid)' 的 data-persist 从 \(cur.persist) 变为 \(inc.persist)，会导致现有 macOS 用户数据无法持久保存或不可见，已拒绝更新。")
        }
        if inc.reserve != cur.reserve {
            throw OtaError("OTA 包启动项 '\(eid)' 的 log-reserve 从 \(cur.reserve) MiB 变为 \(inc.reserve) MiB，会移动持久化数据区位置并导致现有用户数据被视为空白，已拒绝更新。")
        }
        if inc.ufsPart != cur.ufsPart {
            throw OtaError("OTA 包启动项 '\(eid)' 的 ufs-part 根分区从 \(cur.ufsPart ?? "default") 变为 \(inc.ufsPart ?? "default")，会改变持久化数据区几何位置并导致旧数据不可见，已拒绝更新。")
        }
    }
    var newLayouts: Set<String> = []
    var newPersistInitrds: Set<String> = []
    for e in ((newDoc["entry"] as? [[String: Any]]) ?? []) {
        if let en = e["enabled"] as? Bool, !en { continue }
        if isDataResetInstallEntry(e) { continue }
        if ((e["type"] as? String) ?? "efi") != "xnu" { continue }
        let inc = effectiveStoreParamsForArgs((e["args"] as? String) ?? "")
        newLayouts.insert("\(inc.persist):\(inc.reserve):\(inc.ufsPart ?? "")")
        if inc.persist > 0 {
            let rdNorm = (e["initrd"] as? String).flatMap { normalizeEfiEspPath($0)?.lowercased() } ?? ""
            newPersistInitrds.insert(rdNorm)
        }
    }
    if newLayouts.count > 1 {
        throw OtaError("OTA 包 unixnu.toml 内部存在多个不一致的持久化布局（data-persist/log-reserve/ufs-part），已拒绝更新。")
    }
    if newPersistInitrds.count > 1 {
        throw OtaError("OTA 包 unixnu.toml 内部多个启用持久化的常规 XNU 启动项指定了不同的 initrd seed，已拒绝更新。")
    }
    if cur.persist > 0, let ca = curAdtPath, let na = newAdtPath {
        let cs = parseAdtSlots(ca)
        let ns = parseAdtSlots(na)
        if cs.error == nil && ns.error == nil && cs.slots.ramdiskMode == "PackedRAMDisk" {
            if ns.slots.ramdiskMode != "PackedRAMDisk" {
                throw OtaError("本机已启用持久化且使用 PackedRAMDisk，但新 ADT 更改了 RAMDisk 模式，会导致 NativeRamBlock 无法附加旧数据覆盖层，已拒绝更新。")
            }
            let cRd = defaultEntryInitrdPath(current)?.lowercased()
            if let c = cRd, !c.isEmpty, newPersistInitrds != [c] {
                throw OtaError("本机已启用持久化，新配置更改了常规 XNU 启动项的 initrd seed 路径，未经迁移已拒绝更新。")
            }
        }
    }
}

func validateUnixnuToml(_ data: Data, allowLegacyDupPersist: Bool = false) -> [String] {
    var errors: [String] = []
    guard let text = String(data: data, encoding: .utf8) else { return ["unixnu.toml 不是有效的 UTF-8 文本"] }
    let doc: [String: Any]
    do { doc = try parseTomlStrict(text) }
    catch { return ["unixnu.toml 严格 TOML 解析失败: \(error)"] }

    let entries = (doc["entry"] as? [[String: Any]]) ?? []
    if entries.isEmpty { errors.append("unixnu.toml 中没有有效的 [[entry]] 启动项") }

    var defaultId: String? = nil
    if let boot = doc["boot"] as? [String: Any], let rawDef = boot["default"] {
        if let s = rawDef as? String, !s.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty {
            defaultId = s
        } else {
            errors.append("[boot].default 必须是非空字符串（禁止使用数字索引或空值）")
        }
    } else {
        errors.append("unixnu.toml 缺少 [boot].default 默认启动项")
    }

    var seenIds: Set<[UInt8]> = []
    var entryById: [[UInt8]: [String: Any]] = [:]
    for (idx, kv) in entries.enumerated() {
        let eid: String
        if let s = kv["id"] as? String, !s.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty {
            eid = s
            let sBytes = Array(s.utf8)
            if seenIds.contains(sBytes) { errors.append("[[entry]] 存在重复 id '\(s)'") }
            seenIds.insert(sBytes)
            entryById[sBytes] = kv
        } else {
            errors.append("第 \(idx + 1) 个 [[entry]] 缺少有效的字符串 id")
            eid = "#\(idx + 1)"
        }
        let isEnabled = (kv["enabled"] as? Bool) ?? true
        if isEnabled {
            let etype = (kv["type"] as? String) ?? (kv["type"] == nil ? "efi" : "")
            if !VALID_ENTRY_TYPES.contains(etype) {
                errors.append("启动项 '\(eid)' 的 type '\(kv["type"] ?? "")' 不在 EFI 支持列表（efi/linux/xnu/action）")
            } else if etype != "action" {
                let ep = (kv["path"] as? String)?.trimmingCharacters(in: .whitespacesAndNewlines) ?? ""
                if ep.isEmpty {
                    errors.append("启动项 '\(eid)'（type=\(etype)）缺少非空 path 字段")
                }
            }
        }
        if kv["kext"] != nil {
            errors.append("启动项 '\(eid)' 包含 kext 配置（DarwinBoot 不支持且非表数组会触发 KextConfigError）")
        }
        if let rawArgs = kv["args"] {
            guard let args = rawArgs as? String else {
                errors.append("启动项 '\(eid)' 的 args 必须是字符串")
                continue
            }
            let n = args.utf8.count
            if n > ARGS_MAX_BYTES {
                errors.append("启动项 '\(eid)' 的 args 长度 \(n) 字节，超过上限 \(ARGS_MAX_BYTES) 字节")
            }
            if hasDataResetToken(args) {
                errors.append("启动项 '\(eid)' 的 args 含 data-reset（会清空 macOS 数据），禁止出现在普通启动参数中")
            }
            let dpHits = extractBootArgOccurrences(args, key: "data-persist")
            if !allowLegacyDupPersist && dpHits.count > 1 { errors.append("启动项 '\(eid)' 的 args 包含重复的 data-persist 参数") }
            for (tok, v) in dpHits where v == nil || v! < 0 || v! > 2 {
                errors.append("启动项 '\(eid)' 的 data-persist 参数非法: \(tok)")
            }
            let lrHits = extractBootArgOccurrences(args, key: "log-reserve")
            if lrHits.count > 1 { errors.append("启动项 '\(eid)' 的 args 包含重复的 log-reserve 参数") }
            for (tok, v) in lrHits where v == nil || v! < 0 || v! > 16384 {
                errors.append("启动项 '\(eid)' 的 log-reserve 参数非法: \(tok)")
            }
        }
        let hasConfirm = kv["confirm"] != nil
        let hasCt = kv["confirm_titles"] != nil
        let hasCa = kv["confirm_args"] != nil
        if hasCt || hasCa {
            let confirmStr = (kv["confirm"] as? String)?.trimmingCharacters(in: .whitespacesAndNewlines) ?? ""
            if confirmStr.isEmpty {
                errors.append("启动项 '\(eid)' 使用 confirm_titles/confirm_args 但缺少非空 confirm 确认提示")
            }
            let ctArr = kv["confirm_titles"] as? [Any]
            let caArr = kv["confirm_args"] as? [Any]
            let ctStrs = ctArr?.compactMap { $0 as? String }.filter { !$0.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty }
            let caStrs = caArr?.compactMap { $0 as? String }.filter { !$0.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty }
            if ctArr == nil || caArr == nil || ctArr!.isEmpty || ctArr!.count != caArr!.count ||
                ctStrs?.count != ctArr!.count || caStrs?.count != caArr!.count {
                errors.append("启动项 '\(eid)' 的 confirm_titles 与 confirm_args 必须为等长非空字符串数组")
            } else if let cas = caStrs {
                let baseA = (kv["args"] as? String) ?? ""
                for ca in cas {
                    let joined = baseA + " " + ca
                    let comb = joined.utf8.count
                    if comb > CONFIRM_ARGS_MAX_BYTES {
                        errors.append("启动项 '\(eid)' 的 confirm_args 拼接后长度 \(comb) 字节，超过上限 \(CONFIRM_ARGS_MAX_BYTES) 字节")
                    }
                }
            }
        } else if hasConfirm {
            let confirmStr = (kv["confirm"] as? String)?.trimmingCharacters(in: .whitespacesAndNewlines) ?? ""
            if confirmStr.isEmpty { errors.append("启动项 '\(eid)' 的 confirm 必须是非空字符串") }
        }
    }

    if let dv = defaultId, !entries.isEmpty {
        guard let dkv = entryById[Array(dv.utf8)] else {
            errors.append("[boot].default='\(dv)' 在 [[entry]] 中不存在")
            return errors
        }
        if (dkv["type"] as? String) != "xnu" {
            errors.append("默认启动项 '\(dv)' 的 type 必须严格为小写 'xnu'")
        }
        let rawDpath = (dkv["path"] as? String) ?? ""
        if rawDpath.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty {
            errors.append("默认启动项 '\(dv)' 缺少非空 path 字段（EFI 将报错）")
        } else {
            guard let normPath = normalizeEfiEspPath(rawDpath), normPath.lowercased() == "efi/unixnu/payloads/kernel.macho" else {
                errors.append("默认启动项 '\(dv)' 的 path='\(rawDpath)' 经 EFI UniXNUNormalizePath 解析后未指向 /EFI/UniXNU/Payloads/kernel.macho")
                return errors
            }
        }
        if dkv["dtb"] != nil {
            errors.append("默认启动项 '\(dv)' 包含 dtb 字段（EFI DarwinBoot.c:1025 拒绝任何非空 DeviceTree）")
        }
        if let rawInitrd = dkv["initrd"] {
            if let sInitrd = rawInitrd as? String, !sInitrd.isEmpty, let normRd = normalizeEfiEspPath(sInitrd), !isOtaManagedVolatilePath(normRd) {
                // valid
            } else {
                errors.append("默认启动项 '\(dv)' 的 initrd 非法（不允许空字符串、尾斜杠、非 ASCII、fv: 或 OTA 备份目录）")
            }
        }
        if let en = dkv["enabled"] as? Bool, !en {
            errors.append("[boot].default='\(dv)' 指向已禁用（enabled=false）的启动项")
        }
        if dv.lowercased() == "install" || dv.lowercased() == "reset" ||
            dkv["confirm"] != nil || dkv["confirm_titles"] != nil || dkv["confirm_args"] != nil {
            errors.append("[boot].default='\(dv)' 指向安装/重置项，禁止设为默认启动项")
        }
    }

    for (k, v) in doc where k != "entry" {
        if k == "args", let s = v as? String, hasDataResetToken(s) {
            errors.append("顶层 args 含 data-reset")
        } else if let tbl = v as? [String: Any], let s = tbl["args"] as? String, hasDataResetToken(s) {
            errors.append("[\(k)] 的 args 含 data-reset")
        }
    }
    var layouts = Set<String>()
    var normalPersistInitrds: Set<String> = []
    for kv in entries {
        if let en = kv["enabled"] as? Bool, !en { continue }
        if (kv["type"] as? String) != "xnu" { continue }
        let eid = (kv["id"] as? String) ?? "?"
        if normalizeEfiEspPath(kv["path"] as? String ?? "")?.lowercased() != "efi/unixnu/payloads/kernel.macho" {
            errors.append("启动项 '\(eid)' 的 path 必须指向受管理的 Payloads/kernel.macho")
        }
        if kv["dtb"] != nil && eid != (defaultId ?? "") {
            errors.append("启动项 '\(eid)' 包含 dtb 字段（EFI DarwinBoot.c:1025 拒绝任何非空 DeviceTree）")
        }
        var normEntryRd: String? = nil
        if let rawRd = kv["initrd"] {
            if let sRd = rawRd as? String, !sRd.isEmpty, let n = normalizeEfiEspPath(sRd), !isOtaManagedVolatilePath(n) {
                normEntryRd = n
            } else if eid != (defaultId ?? "") {
                errors.append("启动项 '\(eid)' 的 initrd 非法（不允许空字符串、尾斜杠、非 ASCII、fv: 或 OTA 备份目录）")
            }
        }
        if !isDataResetInstallEntry(kv) {
            let p = effectiveStoreParamsForArgs((kv["args"] as? String) ?? "")
            layouts.insert("\(p.persist):\(p.reserve):\(p.ufsPart ?? "")")
            if p.persist > 0 {
                normalPersistInitrds.insert(normEntryRd?.lowercased() ?? "")
            }
        }
    }
    if !allowLegacyDupPersist && layouts.count > 1 { errors.append("多个常规 XNU 启动项存在不一致的持久化布局") }
    if normalPersistInitrds.count > 1 {
        errors.append("多个启用持久化的常规 XNU 启动项指定了不同的 initrd seed，可能导致旧 Data 不可见")
    }
    return errors
}

// ------------------------------------------------------------------ version compare
enum VPart: Equatable { case num(String, String); case str(String) }

private func normDigits(_ d: String) -> String {
    let trimmed = String(d.drop(while: { $0 == "0" }))
    return trimmed.isEmpty ? "0" : trimmed
}

private func cmpDigits(_ a: String, _ b: String) -> Int {
    let na = normDigits(a), nb = normDigits(b)
    if na.count != nb.count { return na.count < nb.count ? -1 : 1 }
    if na == nb { return 0 }
    return na < nb ? -1 : 1
}

func vkey(_ v: String) -> [VPart] {
    var s = v.trimmingCharacters(in: .whitespaces)
    while let f = s.first, f == "v" || f == "V" { s.removeFirst() }
    let parts = s.split(whereSeparator: { "._+-".contains($0) }).map(String.init)
    return parts.map { p in
        if !p.isEmpty && p.allSatisfy({ $0 >= "0" && $0 <= "9" }) { return .num(normDigits(p), "") }
        if let f = p.first, f >= "0" && f <= "9" {
            let digits = String(p.prefix(while: { $0 >= "0" && $0 <= "9" }))
            return .num(normDigits(digits), String(p.dropFirst(digits.count)))
        }
        return .str(p)
    }
}

func compareVersions(_ a: String, _ b: String) -> Int {
    var ka = vkey(a), kb = vkey(b)
    let n = max(ka.count, kb.count)
    while ka.count < n { ka.append(.num("0", "")) }
    while kb.count < n { kb.append(.num("0", "")) }
    for (x, y) in zip(ka, kb) {
        switch (x, y) {
        case let (.num(xi, xs), .num(yi, ys)):
            let c = cmpDigits(xi, yi)
            if c != 0 { return c }
            if xs != ys { return xs < ys ? -1 : 1 }
        case let (.str(xs), .str(ys)):
            if xs != ys { return xs < ys ? -1 : 1 }
        case (.str, .num): return -1
        case (.num, .str): return 1
        }
    }
    return 0
}

func compareVersionWithEpoch(_ epochA: Int64, _ verA: String, _ epochB: Int64, _ verB: String) -> Int {
    if epochA != epochB { return epochA < epochB ? -1 : 1 }
    return compareVersions(verA, verB)
}

// ------------------------------------------------------------------ ESP discovery (internal ShengUfs/EFI + identity + root markers)
final class Esp {
    var root: String
    var dev: String?
    var mountedByUs = false
    init(_ root: String) { self.root = root }
    func close() {
        if mountedByUs, let d = dev {
            let ur = runProc("/usr/sbin/diskutil", ["unmount", d])
            if ur.code != 0 {
                log("[!] 警告：自动卸载 \(d) 失败（rc=\(ur.code)）")
            } else {
                mountedByUs = false
            }
        }
    }
}

func verifyEspUnixnuConfinement(_ root: String, requireUnixnuDir: Bool = true) throws {
    guard !root.isEmpty else { throw OtaError("ESP 挂载点为空") }
    let realRoot = URL(fileURLWithPath: root).resolvingSymlinksInPath().standardizedFileURL.path
    let dirs: [(String, Bool)] = [
        ("EFI", requireUnixnuDir),
        (UNIXNU, requireUnixnuDir),
        (PAYLOADS, false),
        (PREV_DIR, false),
        (PREV_STAGING_DIR, false),
        (PREV_OLD_DIR, false),
    ]
    for (drel, required) in dirs {
        let dp = join(root, drel)
        var st = stat()
        if lstat(dp, &st) != 0 {
            if errno == ENOENT {
                if required { throw OtaError("ESP 缺少必需目录: \(drel)") }
                continue
            }
            throw OtaError("无法检查 ESP 目录: \(drel)")
        }
        if (st.st_mode & S_IFMT) != S_IFDIR {
            throw OtaError("ESP 目录路径非法（禁止符号链接重定向）: \(drel)")
        }
        let rdp = URL(fileURLWithPath: dp).resolvingSymlinksInPath().standardizedFileURL.path
        let expected = URL(fileURLWithPath: join(realRoot, drel)).standardizedFileURL.path
        if rdp != expected {
            throw OtaError("ESP 目录解析超出限定范围: \(drel)")
        }
    }
    let files = WHITELIST + [VERSION_FILE, STATE_FILE, TOML_PREV, TOML_PREV_STAGING, LICENSES_ESP_REL, BACKUP_META]
    for frel in files + files.map({ $0 + ".ota-tmp" }) {
        let fp = join(root, frel)
        var st = stat()
        if lstat(fp, &st) != 0 {
            if errno == ENOENT { continue }
            throw OtaError("无法检查 ESP 目标文件: \(frel)")
        }
        if (st.st_mode & S_IFMT) != S_IFREG {
            throw OtaError("ESP 目标文件非法（禁止符号链接或非普通文件）: \(frel)")
        }
    }
}

private func isEsp(_ mp: String) throws -> Bool {
    guard !mp.isEmpty else { return false }
    try verifyEspUnixnuConfinement(mp, requireUnixnuDir: false)
    for rel in [TOML, WHITELIST[3], WHITELIST[0]] {
        guard let size = try regularSize(join(mp, rel)), size > 0 else { return false }
    }
    return true
}

func plistCmd(_ exe: String, _ args: [String]) -> [String: Any]? {
    let r = runProc(exe, args)
    if r.code != 0 || r.out.isEmpty { return nil }
    return (try? PropertyListSerialization.propertyList(from: r.out, options: [], format: nil)) as? [String: Any]
}

private let EXTERNAL_BUSES: Set<String> = ["usb", "disk image", "firewire", "thunderbolt", "sd"]
private let FAT_FS: Set<String> = ["msdos", "fat32", "fat16", "fat12"]
private let EFI_CONTENTS: Set<String> = ["efi", "c12a7328-f81f-11d2-ba4b-00a0c93ec93b"]

private func boolVal(_ d: [String: Any]?, _ key: String) -> Bool? {
    guard let value = d?[key] as? NSNumber, CFGetTypeID(value) == CFBooleanGetTypeID() else { return nil }
    return value.boolValue
}

private func isDiskImage(_ d: [String: Any]?) -> Bool {
    guard let d = d else { return false }
    for key in ["BusProtocol", "MediaName", "IORegistryEntryName", "MediaType", "DeviceTreePath"] {
        let val = ((d[key] as? String) ?? "").lowercased()
        if val.contains("disk image") || val.contains("diskimage") { return true }
    }
    return false
}

private func bsdOf(_ d: [String: Any]?) -> String {
    (d?["DeviceIdentifier"] as? String) ?? (d?["dev"] as? String) ?? ""
}

/// True only when this specific node is published by the NativeUfsEsp IOService.
private func nodeIsNativeUfsEsp(_ d: [String: Any], nativeDevs: Set<String>?) -> Bool {
    if let nd = nativeDevs {
        let bsd = bsdOf(d)
        return !bsd.isEmpty && nd.contains(bsd)
    }
    return (d["IOServiceClass"] as? String) == "NativeUfsEsp"
}

/// True when the only disk-image marker on the node is its virtual BusProtocol.
private func diskImageBusOnly(_ d: [String: Any]) -> Bool {
    let bus = ((d["BusProtocol"] as? String) ?? "").lowercased()
    if !bus.contains("disk image") && !bus.contains("diskimage") { return false }
    for key in ["MediaName", "IORegistryEntryName", "MediaType", "DeviceTreePath"] {
        let val = ((d[key] as? String) ?? "").lowercased()
        if val.contains("disk image") || val.contains("diskimage") { return false }
    }
    return true
}

private func isInternalChain(_ info: [String: Any], parents: [[String: Any]], nativeDevs: Set<String>? = nil, candidateNative: Bool = false) -> Bool {
    // Child AND every ancestor in parent chain must agree on Internal=true and non-external/non-disk-image.
    // NativeUfsEsp (NativeUfs.cpp:3714-3721) publishes macos_esp as Internal + Virtual Interface.
    for p in parents {
        if boolVal(p, "Internal") != true { return false }
    }
    let childInt = boolVal(info, "Internal")
    let parentInt = parents.first.flatMap { boolVal($0, "Internal") }
    if childInt != true && !(info["Internal"] == nil && parentInt == true) { return false }
    for d in [info] + parents {
        for field in ["RemovableMediaOrExternalDevice", "RemovableMedia", "Removable", "Ejectable"] where d[field] != nil {
            if boolVal(d, field) != false { return false }
        }
    }
    // NativeUfsEsp publishes the shared ESP with BusProtocol="Disk Image" (Virtual Interface).
    // Only a node that is itself NativeUfsEsp (or the candidate verified native through its
    // NativeUfsEsp parent) may carry that virtual bus; any other disk-image node is rejected.
    for (idx, d) in ([info] + parents).enumerated() {
        let nodeNative = nodeIsNativeUfsEsp(d, nativeDevs: nativeDevs) || (idx == 0 && candidateNative)
        let bus = ((d["BusProtocol"] as? String) ?? "").lowercased()
        if isDiskImage(d) {
            if !(nodeNative && diskImageBusOnly(d)) { return false }
        } else if EXTERNAL_BUSES.contains(bus) {
            return false
        }
    }
    return true
}

private func hasEspIdentity(_ info: [String: Any], parents: [[String: Any]] = [], allowUnmountedUnknownFs: Bool = false) -> Bool {
    let fs = ((info["FilesystemType"] as? String) ?? "").lowercased()
    if !FAT_FS.contains(fs) {
        // An unmounted NativeUfsEsp whole disk reports no FilesystemType; defer the FAT check
        // until after the read-only mount probe. A non-empty non-FAT type is still rejected.
        let unmounted = ((info["MountPoint"] as? String) ?? "").isEmpty
        if !(allowUnmountedUnknownFs && fs.isEmpty && unmounted) { return false }
    }
    // NativeUfsEsp (NativeUfs.cpp:3670) publishes Vendor="Native", Product="macos_esp".
    // On Windows + macOS dual boot, the shared ESP exposed by NativeUfsEsp may carry a
    // Windows volume label/media name (e.g. SYSTEM / ESP / EFI system partition) and EFI content.
    for d in [info] + parents {
        let media = ((d["MediaName"] as? String) ?? "").lowercased()
        let vol = ((d["VolumeName"] as? String) ?? "").lowercased()
        let ioName = ((d["IORegistryEntryName"] as? String) ?? "").lowercased()
        let content = ((d["Content"] as? String) ?? "").lowercased()
        if vol == "macos_esp" || media == "macos_esp" || media.contains("macos_esp") || ioName.contains("macos_esp") {
            return true
        }
        if EFI_CONTENTS.contains(content) || vol == "esp" || vol == "efi" || vol == "system" ||
           media == "esp" || media == "efi system partition" || media.contains("efi system partition") {
            return true
        }
    }
    return false
}

private func collectBsdNames(_ node: Any, into out: inout Set<String>) {
    if let dict = node as? [String: Any] {
        if let bn = dict["BSD Name"] as? String, !bn.isEmpty { out.insert(bn) }
        if let ch = dict["IORegistryEntryChildren"] as? [Any] {
            for item in ch { collectBsdNames(item, into: &out) }
        }
    } else if let arr = node as? [Any] {
        for item in arr { collectBsdNames(item, into: &out) }
    }
}

func parseNativeUfsEspIoregPlist(_ data: Data) -> Set<String> {
    guard !data.isEmpty,
          let plist = try? PropertyListSerialization.propertyList(from: data, options: [], format: nil) else {
        return []
    }
    var devs: Set<String> = []
    let nodes: [Any] = (plist as? [Any]) ?? [plist]
    for item in nodes {
        guard let node = item as? [String: Any] else { continue }
        let cls = (node["IOObjectClass"] as? String) ?? (node["IOClass"] as? String)
        guard cls == "NativeUfsEsp" else { continue }
        if let proto = node["Protocol Characteristics"] as? [String: Any],
           let loc = proto["Physical Interconnect Location"] as? String, !loc.isEmpty, loc != "Internal" {
            continue
        }
        collectBsdNames(node, into: &devs)
    }
    return devs
}

private func nativeUfsEspBsdNames() -> Set<String> {
    let r = runProc("/usr/sbin/ioreg", ["-p", "IOService", "-l", "-r", "-c", "NativeUfsEsp", "-a"], timeout: 15)
    guard r.code == 0, !r.out.isEmpty else { return [] }
    return parseNativeUfsEspIoregPlist(r.out)
}

private func hasNativeUfsEspProvenance(_ dev: String, _ info: [String: Any], parents: [[String: Any]], nativeDevs: Set<String>?) -> Bool {
    if let nd = nativeDevs {
        if nd.contains(dev) { return true }
        for p in parents {
            let pdi = (p["DeviceIdentifier"] as? String) ?? (p["dev"] as? String) ?? ""
            if !pdi.isEmpty && nd.contains(pdi) { return true }
        }
        return false
    }
    for d in [info] + parents {
        if (d["IOServiceClass"] as? String) == "NativeUfsEsp" { return true }
    }
    return false
}

private func resolveParentChainLive(_ dev: String, _ info: [String: Any], cache: inout [String: [String: Any]?]) -> [[String: Any]]? {
    var parents: [[String: Any]] = []
    var curDev = dev
    var seen: Set<String> = [dev]
    var cur = info
    for _ in 0..<8 {
        guard let pw = cur["ParentWholeDisk"] as? String, !pw.isEmpty, pw != curDev else { return parents }
        if seen.contains(pw) { return nil }
        seen.insert(pw)
        let fetched: [String: Any]?
        if let cached = cache[pw] {
            fetched = cached
        } else {
            let res = plistCmd("/usr/sbin/diskutil", ["info", "-plist", pw])
            cache[pw] = res
            fetched = res
        }
        guard let pinfo = fetched else { return nil }
        parents.append(pinfo)
        cur = pinfo
        curDev = pw
    }
    if let pw = cur["ParentWholeDisk"] as? String, !pw.isEmpty, pw != curDev { return nil }
    return parents
}

/// Post-mount FAT check: at least one mounted view reports a FAT type and none reports non-FAT.
private func mountedFilesystemIsFat(_ mpInfo: [String: Any]?, _ devInfo: [String: Any]?) -> Bool {
    var seen: [String] = []
    for d in [mpInfo, devInfo] {
        guard let d = d else { continue }
        let fs = ((d["FilesystemType"] as? String) ?? "").lowercased()
        if !fs.isEmpty { seen.append(fs) }
    }
    return !seen.isEmpty && seen.allSatisfy { FAT_FS.contains($0) }
}

private func hasChildPartitions(_ dev: String, _ allDisks: [String]) -> Bool {
    allDisks.contains { $0 != dev && $0.hasPrefix(dev + "s") }
}

private func isEspForRollback(_ mp: String) throws -> Bool {
    if try isEsp(mp) { return true }
    return try hasBackupForDiscovery(mp)
}

func findEsp(readOnly: Bool = false, forRollback: Bool = false) throws -> Esp {
    guard let lst = plistCmd("/usr/sbin/diskutil", ["list", "-plist"]) else {
        throw OtaError("无法枚举本机磁盘列表（diskutil list 失败），已中止。")
    }
    let all = (lst["AllDisks"] as? [String]) ?? []
    let nativeDevs = nativeUfsEspBsdNames()
    var parentCache: [String: [String: Any]?] = [:]
    var candidates: [Esp] = []
    var inspectFailures: [String] = []
    var cleanupFailures: [String] = []
    for dev in all {
        guard let info = plistCmd("/usr/sbin/diskutil", ["info", "-plist", dev]) else {
            inspectFailures.append(dev)
            continue
        }
        guard let parents = resolveParentChainLive(dev, info, cache: &parentCache) else {
            inspectFailures.append(dev)
            continue
        }
        if !hasNativeUfsEspProvenance(dev, info, parents: parents, nativeDevs: nativeDevs) { continue }
        let isNative = true // provenance already required above
        // A native whole media node with child partitions is a container; the shared-ESP
        // NativeUfsEsp whole disk (no children, e.g. /dev/disk0 WINESP) is itself the volume.
        if (boolVal(info, "WholeDisk") ?? boolVal(info, "Whole")) == true, hasChildPartitions(dev, all) { continue }
        if !isInternalChain(info, parents: parents, nativeDevs: nativeDevs, candidateNative: isNative) ||
           !hasEspIdentity(info, parents: parents, allowUnmountedUnknownFs: isNative) {
            inspectFailures.append(dev)
            continue
        }
        var mp = (info["MountPoint"] as? String) ?? ""
        let wasMounted = !mp.isEmpty
        var infoAfter: [String: Any]? = info
        // Track temporary read-only mounts so any early exit still releases them.
        var tempOwned = false
        var transferred = false
        // Returns true only when the temporary mount was actually released.
        func unmountTemp() -> Bool {
            let ur = runProc("/usr/sbin/diskutil", ["unmount", dev])
            if ur.code != 0 {
                log("[!] 警告：临时挂载 \(dev) 卸载失败（rc=\(ur.code)）")
                return false
            }
            return true
        }
        defer {
            if tempOwned && !transferred {
                if unmountTemp() { tempOwned = false }
                else if !cleanupFailures.contains(dev) { cleanupFailures.append(dev) }
            }
        }
        if mp.isEmpty {
            // Always mount read-only during discovery so non-target or ambiguous partitions are never mounted writable.
            let margs = ["mount", "readOnly", dev]
            let rr = runProc("/usr/sbin/diskutil", margs)
            if rr.code != 0 {
                inspectFailures.append("\(dev)(mount rc=\(rr.code))")
                continue
            }
            tempOwned = true
            infoAfter = plistCmd("/usr/sbin/diskutil", ["info", "-plist", dev])
            mp = (infoAfter?["MountPoint"] as? String) ?? ""
            if mp.isEmpty {
                if unmountTemp() { tempOwned = false } else { cleanupFailures.append(dev) }
                inspectFailures.append(dev)
                continue
            }
        }
        // Re-verify mountpoint <-> BSD device binding after mount
        guard let mpInfo = plistCmd("/usr/sbin/diskutil", ["info", "-plist", mp]),
              (mpInfo["DeviceIdentifier"] as? String) == dev,
              (mpInfo["MountPoint"] as? String) == mp else {
            if tempOwned {
                if unmountTemp() { tempOwned = false } else { cleanupFailures.append(dev) }
            }
            inspectFailures.append(dev)
            continue
        }
        // Post-mount: the mounted volume must be FAT, whether mounted by us or already mounted.
        if !mountedFilesystemIsFat(mpInfo, infoAfter) {
            if tempOwned {
                if unmountTemp() { tempOwned = false } else { cleanupFailures.append(dev) }
            }
            inspectFailures.append(dev)
            continue
        }
        let matched: Bool
        do { matched = try forRollback ? isEspForRollback(mp) : isEsp(mp) }
        catch {
            inspectFailures.append(dev)
            matched = false
        }
        if matched {
            let e = Esp(mp); e.dev = dev; e.mountedByUs = !wasMounted
            candidates.append(e)
            transferred = true
        } else if tempOwned {
            if unmountTemp() { tempOwned = false } else { cleanupFailures.append(dev) }
        }
    }
    if !cleanupFailures.isEmpty {
        for c in candidates { c.close() }
        throw OtaError("无法卸载临时只读挂载的分区（\(cleanupFailures.joined(separator: ", "))），为防止挂载泄漏已中止，未写入任何文件。")
    }
    if !inspectFailures.isEmpty && !candidates.isEmpty {
        for c in candidates { c.close() }
        throw OtaError("存在无法完成身份验证的磁盘或候选分区（\(inspectFailures.joined(separator: ", "))），无法确认目标唯一性。已中止，未写入任何文件。")
    }
    if candidates.isEmpty {
        let extra = inspectFailures.isEmpty ? "" : "（检查失败：\(inspectFailures.joined(separator: ", "))）"
        throw OtaError("未找到本机 NativeUfsEsp macos_esp 分区（需由 NativeUfsEsp 驱动发布、内部非外接 FAT 分区且包含 EFI/UniXNU/unixnu.toml 与 kernel.macho.vroot）\(extra)。请确认在小米平板 macOS 下运行，且 ShengUfs 已把 macos_esp 暴露为可写磁盘：diskutil list")
    }
    if candidates.count > 1 {
        let desc = candidates.map { "\($0.dev ?? "?")(\($0.root))" }.joined(separator: ", ")
        for c in candidates { c.close() }
        throw OtaError("检测到多个候选内部 ESP 分区（\(desc)），无法唯一确认目标 macos_esp。已中止，未写入任何文件。")
    }
    let chosen = candidates[0]
    do {
        try verifyEspUnixnuConfinement(chosen.root, requireUnixnuDir: true)
        if !readOnly, chosen.mountedByUs, let cdev = chosen.dev {
            let ur = runProc("/usr/sbin/diskutil", ["unmount", cdev])
            if ur.code != 0 {
                throw OtaError("无法将已确认的 ESP 分区 \(cdev) 从只读切换为可写（卸载失败 rc=\(ur.code)）")
            }
            chosen.mountedByUs = false
            let mr = runProc("/usr/sbin/diskutil", ["mount", cdev])
            if mr.code != 0 {
                throw OtaError("无法以可写方式重新挂载已确认的 ESP 分区 \(cdev)（rc=\(mr.code)）")
            }
            chosen.mountedByUs = true
            let infoRw = plistCmd("/usr/sbin/diskutil", ["info", "-plist", cdev])
            let mpRw = (infoRw?["MountPoint"] as? String) ?? ""
            let mpRwInfo = mpRw.isEmpty ? nil : plistCmd("/usr/sbin/diskutil", ["info", "-plist", mpRw])
            if mpRw.isEmpty || mpRwInfo == nil || (mpRwInfo?["DeviceIdentifier"] as? String) != cdev || (mpRwInfo?["MountPoint"] as? String) != mpRw {
                throw OtaError("以可写方式重新挂载 ESP 分区 \(cdev) 后绑定校验失败，已中止。")
            }
            if !mountedFilesystemIsFat(mpRwInfo, infoRw) {
                throw OtaError("以可写方式重新挂载 ESP 分区 \(cdev) 后文件系统不是 FAT，已中止。")
            }
            // Re-run provenance, parent-chain, internal-chain and ESP identity checks on fresh metadata.
            var identityOkRw = false
            if let infoRw = infoRw, (infoRw["DeviceIdentifier"] as? String) == cdev {
                let nativeRw = nativeUfsEspBsdNames()
                var cacheRw: [String: [String: Any]?] = [:]
                if let parentsRw = resolveParentChainLive(cdev, infoRw, cache: &cacheRw) {
                    let nativeOkRw = hasNativeUfsEspProvenance(cdev, infoRw, parents: parentsRw, nativeDevs: nativeRw)
                    identityOkRw = nativeOkRw &&
                        isInternalChain(infoRw, parents: parentsRw, nativeDevs: nativeRw, candidateNative: nativeOkRw) &&
                        hasEspIdentity(infoRw, parents: parentsRw) &&
                        ((try? forRollback ? isEspForRollback(mpRw) : isEsp(mpRw)) ?? false)
                }
            }
            if !identityOkRw {
                throw OtaError("以可写方式重新挂载 ESP 分区 \(cdev) 后设备身份复验失败，已中止。")
            }
            chosen.root = mpRw
            try verifyEspUnixnuConfinement(chosen.root, requireUnixnuDir: true)
        }
    } catch {
        chosen.close()
        throw error
    }
    return chosen
}

func installedVersionStrict(_ root: String) throws -> [String: Any]? {
    let p = (root as NSString).appendingPathComponent(VERSION_FILE)
    var st = stat()
    if lstat(p, &st) != 0 {
        if errno == ENOENT { return nil }
        throw OtaError("无法检查本机版本文件 \(VERSION_FILE)，为防止绕过降级保护已拒绝更新。")
    }
    guard isRegularFile(p) else {
        throw OtaError("本机版本文件 \(VERSION_FILE) 不是普通文件，为防止绕过降级保护已拒绝更新。")
    }
    guard let data = try? Data(contentsOf: URL(fileURLWithPath: p)),
          let obj = (try? JSONSerialization.jsonObject(with: data)) as? [String: Any],
          let ver = obj["version"] as? String, isValidVersion(ver) else {
        throw OtaError("本机版本文件 \(VERSION_FILE) 已损坏或 version 字段非法，为防止绕过降级保护已拒绝更新。")
    }
    _ = try strictVersionEpoch(obj, context: VERSION_FILE)
    _ = try strictBaseOs(obj, context: VERSION_FILE)
    return obj
}

func installedVersion(_ root: String) -> [String: Any]? { readJSONDict((root as NSString).appendingPathComponent(VERSION_FILE)) }
func backupMeta(_ root: String) -> [String: Any]? { readJSONDict((root as NSString).appendingPathComponent(BACKUP_META)) }
func hasBackup(_ root: String) -> Bool { backupMeta(root) != nil }

func join(_ a: String, _ b: String) -> String { (a as NSString).appendingPathComponent(b) }
