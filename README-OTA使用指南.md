# UniXNU macOS OTA 升级系统使用指南（小米平板 6S Pro / sheng）

适用于已部署 UniXNU macOS 的 sheng 设备。客户端依赖 ShengUfs 提供的可写 EFI 系统分区（ESP），可在平板上更新启动文件。更新前请备份数据并确认有可用的恢复途径。

## 1. 目录结构

```
UniXNU-Updater/
├── gui/                              # Swift 图形客户端及构建脚本
├── scripts/ota-esp-check.py          # ESP 摘要检查和启动配置恢复
├── publisher/ota-publish.py          # 发布端：keygen / pack / publish-cmd / verify
├── client/
│   ├── unixnu-ota.py                 # 客户端：check / update / rollback / diagnose / status
│   ├── config.json.example           # 客户端配置模板
│   ├── com.unixnu.ota.plist          # LaunchAgent 模板（登录时 + 每 6 小时检查）
│   ├── Install-OTA-Updater.command   # 客户侧一键安装
│   └── Uninstall-OTA-Updater.command # 卸载
├── keys/                             # 本地生成的签名密钥，不纳入 Git
├── releases/                         # 打包输出目录
├── tests/test_ota_e2e.py             # 端到端自动化测试
└── README-OTA使用指南.md
```

Python 发布端和客户端使用 Python 3 标准库和 macOS 自带工具（`ssh-keygen`、`diskutil`、`osascript`、`launchctl`），无第三方依赖。客户端兼容 macOS 自带的 `/usr/bin/python3`（3.9）。图形客户端的构建要求见 [README](README.md)。

## 2. 更新范围与安全规则

OTA 只更新 **Tier-1 白名单**文件：

| 文件 | 说明 |
|---|---|
| `EFI/UniXNU/Payloads/kernel.macho` | XNU 内核 |
| `EFI/UniXNU/Payloads/kernel.macho.adt` | 设备树 |
| `EFI/UniXNU/Payloads/kernel.macho.trustcache` | trustcache |
| `EFI/UniXNU/Payloads/kernel.macho.vroot` | 根镜像绑定信息 |
| `EFI/UniXNU/Payloads/kernel.macho.crypto-hmac.json` | 校验信息 |
| `EFI/UniXNU/Payloads/kernel.macho.gpuaddon` | GPU/驱动附加包（仅 private-full） |
| `EFI/UniXNU/unixnu.toml` | 启动参数 |

**永不触碰**：`EFI/UniXNU/Payloads/scratch-data.img`（客户数据种子）、`sharky-boot.cfg`（双系统菜单配置）、`EFI/SharkyWoA/`。

客户端每次更新都会：
1. 先用内置公钥验证 `manifest.json` 的 **Ed25519 签名**（ssh-keygen SSHSIG，命名空间 `unixnu-ota`），通过后才信任其中的地址和哈希；
2. 校验 OTA 包 SHA-256 和包内每个文件的 SHA-256；
3. 检查 `unixnu.toml`：任何启动项的普通 `args` 不得含 `data-reset`（裸 token 或任意 `data-reset=…`，包括 `=0`/`=1`/`=2`），`args` 长度必须 ≤ 995 字节；只有带非空 `confirm` 及等长 `confirm_titles`/`confirm_args` 的菜单项才允许在 `confirm_args` 中携带 `data-reset`（如 `confirm_args = ["data-reset=1"]` 的手动安装/重置项）。其他仅带确认提示但 `confirm_args` 无 `data-reset` 的启动项仍按普通 XNU 项检查 `data-persist`/`log-reserve`/`ufs-part` 布局和 initrd seed；
4. 拒绝包含 `scratch-data.img`、`sharky-boot.cfg` 或白名单外文件的包；
5. 根据备份、许可证、写入时的临时文件和恢复所需的峰值空间检查 `macos_esp` 剩余空间；
6. 比对 `required_vroot_sha256` 与本机 `kernel.macho.vroot`，不一致时默认中止，需先确认根镜像兼容性；
7. 先把当前文件备份到 `EFI/UniXNU/Payloads.prev/` 和 `EFI/UniXNU/unixnu.toml.prev`，再逐个写入并回读校验；写入中途失败会自动恢复备份；
8. 写入 `EFI/UniXNU/ota-version.json`，`sync`，绝不自动重启。

客户端只接受可追溯到 `NativeUfsEsp` 的本机内部 FAT 分区。它会核对设备与挂载点的对应关系、启动文件和分区身份。多个候选或无法验证唯一性时会停止操作。客户端临时挂载的分区会在操作结束时卸载。

## 3. 首次准备签名密钥（只做一次）

```bash
# 只在创建独立的新通道时执行，已有通道沿用原密钥。
python3 publisher/ota-publish.py keygen --out-dir keys
```

仓库只附带客户端验签公钥。**私钥 `keys/ota_ed25519` 请离线备份，不要提交 Git、不要上传。** 新建通道时，把生成的 `ota_ed25519.pub` 复制到 `client/` 和 `gui/Resources/`，修改更新源并重新构建。旧客户端无法验证新密钥签发的更新。

## 4. 发布一个新版本

在仓库根目录运行。先设置 `STAGE` 为待打包目录，`LICENSE_ROOT` 为上游源码工作区，`SOURCE_COMMIT` 为本次构建的源码提交号。发布器会读取以下三份文件。

- `$LICENSE_ROOT/UniXNU/LICENSE`
- `$LICENSE_ROOT/UniXNU-sheng/LICENSE`
- `$LICENSE_ROOT/UniXNU-sheng/drivers/ShengUfs/LICENSE`

示例沿用原通道的仓库名。发布独立通道时，请调整仓库名、版本号和签名密钥路径。若版本号启用新世代，可用 `--version-epoch` 标记，`--base-os` 可记录底层 macOS 版本。

### 4.1 公开 GitHub Releases（public-oss）

```bash
python3 publisher/ota-publish.py pack \
  --stage "$STAGE" --license-root "$LICENSE_ROOT" \
  --version 27.3.1 \
  --out releases/27.3.1-public \
  --privkey keys/ota_ed25519 \
  --mode public-oss \
  --repo zus12873/unixnu-huanmeng \
  --mirrors https://gh-proxy.com/,https://ghfast.top/ \
  --source-url https://github.com/zus12873/UniXNU-sheng \
  --source-commit "$SOURCE_COMMIT" \
  --notes "修复说明"
```

`--stage` 可以是 stage 目录、交付包根目录、`02-macos_esp-payload/` 或直接 `EFI/UniXNU/`。

生成 `ota-<版本>.tar.gz`、`manifest.json`、`manifest.json.sig`、`SHA256SUMS.txt`、`ota_ed25519.pub`。

`pack` 和 `verify` 都会调用同一套严格的 `unixnu.toml` 安全/语义校验（`verify` 只读解包归档内的 `EFI/UniXNU/unixnu.toml`，不写盘；签名或归档 SHA-256 校验失败、或 TOML 违反安全规则时返回非 0）。

打印发布命令（确认无误后由你自己执行）：

```bash
python3 publisher/ota-publish.py publish-cmd --dir releases/27.3.1-public --repo zus12873/unixnu-huanmeng
# 输出类似：gh release create 'ota-v27.3.1' .../manifest.json .../manifest.json.sig .../ota-27.3.1.tar.gz .../SHA256SUMS.txt --repo ...
```

客户端通过 `https://github.com/<仓库>/releases/latest/download/manifest.json` 获取最新清单，所以发布时请保持该 Release 为 latest。

### 4.2 私有通道（private-full，含 gpuaddon）

另设 `PRIVATE_BASE_URL` 为私有 HTTPS 下载目录，`PRIVATE_DEST` 为服务器上的 rsync 目标。

```bash
python3 publisher/ota-publish.py pack --stage "$STAGE" --license-root "$LICENSE_ROOT" --version 27.3.1 \
  --out releases/27.3.1-private --privkey keys/ota_ed25519 --mode private-full \
  --base-url "$PRIVATE_BASE_URL" --source-commit "$SOURCE_COMMIT" --notes "修复说明"
python3 publisher/ota-publish.py publish-cmd --dir releases/27.3.1-private --dest "$PRIVATE_DEST"
```

私有服务器如需鉴权，在客户端 `config.json` 里填 `auth_token`，客户端会发送 `Authorization: Bearer <token>`（只发给 `base_url` 的主机或 `auth_hosts` 列出的主机）。

### 4.3 gpuaddon 与两种模式

当前交付包的 `kernel.macho.gpuaddon` 内含 Apple 专有的 `lib/corefp/*.so`（CoreFP）。因此：
- `public-oss`：**默认不打包 gpuaddon**，manifest 的 `gpuaddon.included=false`，客户端保留客户机上已有的 gpuaddon。加 `--include-gpuaddon` 时若检测到 CoreFP 标记会直接拒绝。
- `private-full`：打包 gpuaddon，只走私有 HTTPS / 私有仓库。

## 5. 客户侧安装

把以下文件打成一个小 zip 发给客户（或预装进交付镜像的用户目录）：`client/unixnu-ota.py`、`client/config.json.example`（改名为 `config.json` 并填好仓库/地址）、`client/com.unixnu.ota.plist`、`client/Install-OTA-Updater.command`、`client/ota_ed25519.pub`。

客户双击 `Install-OTA-Updater.command` 后：
- 安装到 `~/Library/Application Support/UniXNU-OTA/`；
- 加载 `~/Library/LaunchAgents/com.unixnu.ota.plist`，登录时和每 6 小时后台执行 `check --notify`，只检查和提醒，不自动安装。旧版自动安装任务可在图形客户端关闭后改为仅检查。
- 桌面生成 `检查并安装系统更新.command`、`回退上一版本.command`、`导出诊断日志.command`。

日志：`~/Library/Logs/unixnu-ota.log`。

`config.json` 示例：

```json
{
  "channel": "stable",
  "github_repo": "zus12873/unixnu-huanmeng",
  "mirrors": ["https://gh-proxy.com/", "https://ghfast.top/"],
  "base_url": "",
  "manifest_urls": [],
  "auth_token": "",
  "public_key": "ota_ed25519.pub"
}
```

镜像前缀会拼在 GitHub 地址前面（如 `https://gh-proxy.com/https://github.com/...`），按顺序尝试，失败自动换下一个。

## 6. 回退与诊断

- **回退**：双击 `回退上一版本.command`，或 `unixnu-ota.py rollback`。客户端按事务记录在 `Payloads.prev`、`.old` 和 `.staging` 中选择可验证的备份。恢复前会核对版本、启动文件、保留的 initrd、许可证和空间。中断后可再次执行回退。
- **诊断**：双击 `导出诊断日志.command`，在桌面生成 `unixnu-ota-diagnose-<时间>.zip`，内含 `ota-version.json`、`unixnu.toml`、`macos_esp` 文件列表与哈希、启动日志、`uname -a`、`diskutil list`、客户端日志；配置中的 token 会被隐去。分享前请检查诊断包中的设备信息和日志。
- 命令行排查：`unixnu-ota.py status`、`unixnu-ota.py update --dry-run`。正式客户端只能操作经本机设备验证的 ESP。
- 已安装的版本记录必须包含全部受管理文件的摘要或明确的缺失标记，包括保留的 GPU 插件和许可证。旧版本记录不完整时，客户端会拒绝重新备份。请先导出诊断信息，并从可信备份恢复。旧备份如依赖未记录内容摘要的 initrd，需先人工确认和迁移。
- 发布器生成 USTAR 普通文件归档。压缩包和展开后完整归档各限 512 MiB。所有启用的 XNU 启动项都应指向 `Payloads/kernel.macho`。普通启动项使用的外部 initrd 需同时存在于发布目录和本机，内容摘要由签名清单绑定，更新器不会替换它们。

## 7. 许可合规

- UniXNU、UniXNU-sheng：**BSD-2-Clause-Patent**；ShengUfs：**BSD-2-Clause**。允许商用和二进制分发，但需保留版权声明和许可条款。每个 OTA 包自动附带 `THIRD_PARTY_LICENSES.txt`（三份许可证原文）。
- `kernel.macho` 源自 Apple XNU，受 **APSL 2.0** 约束：分发修改后的二进制时，对应的修改源码需可获取。请保持 `zus12873/UniXNU-sheng`、`zus12873/UniXNU` 公开，并在每次发布时用 `--source-url` / `--source-commit` 记录对应源码（写入 manifest 的 `source` 字段）。
- **不要把 Apple / 杜比等专有文件放到公开 GitHub Releases**：当前 `kernel.macho.gpuaddon` 含 CoreFP（`lib/corefp/*.so`），公开分发有 DMCA 下架甚至封号风险。公开 Releases 只用 `public-oss`（不含 gpuaddon），完整包走 `private-full` 私有通道。

## 8. 测试

```bash
./gui/build-app.sh
export OTA_TEST_USE_SYNTHETIC=1 PYTHONDONTWRITEBYTECODE=1
python3 tests/test_ota_e2e.py
python3 tests/test_ota_modified_config.py
python3 tests/test_ota_acceptance.py
```

上述命令使用合成载荷、临时签名密钥、测试许可证及设备替身。测试涵盖两种发布模式、签名与归档校验、启动布局、持久化、跨客户端中断恢复、鉴权、诊断、安装脚本和正式应用隔离。无法监听本地端口时，测试通过本地套接字对传递 HTTP 请求与响应。

在非 macOS 主机（如 Linux/WSL）上，可单独运行不依赖 Swift 构建的 Python 侧 OTA-01 回归用例：

```bash
python3 tests/test_ota_acceptance.py Ota01ResidualPythonTests
```
