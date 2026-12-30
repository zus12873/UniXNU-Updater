# UniXNU Updater

小米平板 6S Pro（`sheng`）上 UniXNU macOS 的 OTA 更新工具。可以检查更新、校验签名、更新 EFI 系统分区（ESP）里的启动文件，并从本机备份回退。它保留现有的 macOS 根镜像，不能用来安装新的 macOS 大版本。

| 目录 | 用途 |
| --- | --- |
| [gui](gui/) | Swift / AppKit 图形客户端，含命令行入口 |
| [client](client/) | Python 客户端、安装和卸载脚本、定时检查模板 |
| [publisher](publisher/) | 生成密钥、打包、签名、校验和打印发布命令 |
| [scripts](scripts/) | 检查已挂载 ESP 的文件摘要，按需恢复启动配置 |
| [tests](tests/) | 使用模拟 ESP 和临时密钥的主机测试 |

## 构建图形客户端

在装有 Xcode 命令行工具的 Apple Silicon Mac 上，从仓库根目录运行以下命令。

```sh
./gui/build-app.sh
```

生成的 `gui/build/UniXNU Updater.app` 面向 arm64 macOS 13 及以上版本，构建脚本会执行临时签名和验证。仓库已包含图标，重新生成图标时才需要 Pillow。

## 配置更新源

默认配置保留原来的 [zus12873/unixnu-huanmeng](https://github.com/zus12873/unixnu-huanmeng) 更新源。此仓库保存工具源码，不包含系统镜像或更新包。

- 图形客户端构建时默认使用 [配置模板](client/config.json.example)。如需定制，可在本地创建 `gui/Resources/config.json` 并重新构建。该文件会打进应用，请勿写入令牌。
- Python 客户端需要 Python 3.9 或以上版本。首次使用时复制模板，确认更新源和公钥后再检查更新。

```sh
cp -n client/config.json.example client/config.json
python3 client/unixnu-ota.py check
```

两套客户端均附带现有通道的验签公钥。自建通道时需同时替换两份公钥并调整更新源。签名私钥由发布者另行保管。

## 主机测试

先构建应用，再运行以下命令。测试默认使用合成载荷，无需连接平板或提供发布私钥。

```sh
export OTA_TEST_USE_SYNTHETIC=1
python3 tests/test_ota_e2e.py
python3 tests/test_ota_modified_config.py
python3 tests/test_ota_acceptance.py
```

在 Linux/WSL 等无法构建 Swift 客户端的主机上，可单独运行 `python3 tests/test_ota_acceptance.py Ota01ResidualPythonTests` 验证 Python 客户端与发布器的 OTA-01 安全规则。

## 发布与维护

打包真实更新需要另行准备构建产物、签名私钥和对应的第三方许可文件。用 `--license-root` 指定包含 `UniXNU/` 和 `UniXNU-sheng/` 的工作区。安装前请备份数据并准备可用的恢复介质。

[OTA 使用指南](README-OTA使用指南.md) 包含发布、安装、回退与诊断步骤。源码沿用原项目的 [LICENSE](LICENSE)，单独标注 SPDX 的文件保留原声明。
