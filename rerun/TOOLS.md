# Tools

Set one variable per tool to its unpacked directory, such as `LEAN=/opt/lean-4.36.0`. Each archive has the digest that the runs used.

| Variable | Version | Platform | Archive | SHA-256 |
| --- | --- | --- | --- | --- |
| `JRE` | 21.0.13.1+2 | linux-aarch64 | https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_aarch64_linux_hotspot_21.0.13.1_2.tar.gz | `52bc58323d9266538a6361a3cf8365fc1186dd9510d7f33f623681c4aabb7e72` |
| `JRE` | 21.0.13.1+2 | linux-x86_64 | https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_x64_linux_hotspot_21.0.13.1_2.tar.gz | `18f44fab9065217f3ba61d0eef8a7b5f3c3713aa7293001b0d4ac10ede3850f0` |
| `JRE` | 21.0.13.1+2 | macos-aarch64, directory `Contents/Home` | https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_aarch64_mac_hotspot_21.0.13.1_2.tar.gz | `848feb1906c7de79de4f8391636042193fbd46eff86e26299506c4656f62c260` |
| `JRE` | 21.0.13.1+2 | macos-x86_64, directory `Contents/Home` | https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_x64_mac_hotspot_21.0.13.1_2.tar.gz | `10cee6ba4cd83fd4613a3f0bb3ef9dddd68c68d5f3ccfcc7e456707c9e1eafe0` |
| `LEAN` | 4.36.0 | linux-aarch64 | https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux_aarch64.tar.zst | `35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726` |
| `LEAN` | 4.36.0 | linux-x86_64 | https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst | `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` |
| `LEAN` | 4.36.0 | macos-aarch64 | https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-darwin_aarch64.tar.zst | `49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd` |
| `LEAN` | 4.36.0 | macos-x86_64 | https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-darwin.tar.zst | `476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce` |
| `PYTHON` | 3.13.18 | linux-aarch64 | https://github.com/astral-sh/python-build-standalone/releases/download/20261124/cpython-3.13.18%2B20261124-aarch64-unknown-linux-gnu-install_only_stripped.tar.gz | `300d388cef58ff23f101e1a41512dc51db9adae136b138c61af9ae1b1d9703a7` |
| `PYTHON` | 3.13.18 | linux-x86_64 | https://github.com/astral-sh/python-build-standalone/releases/download/20261124/cpython-3.13.18%2B20261124-x86_64-unknown-linux-gnu-install_only_stripped.tar.gz | `b56ceb4fc1d8f0c49b7bd4dc91cd176bad7b86a88b9fc509bae6b10b3ee36692` |
| `PYTHON` | 3.13.18 | macos-aarch64 | https://github.com/astral-sh/python-build-standalone/releases/download/20261124/cpython-3.13.18%2B20261124-aarch64-apple-darwin-install_only_stripped.tar.gz | `296f0903cccda15a5c9d3d8393cd2204718aeffd9b095a00f812d75c7b1c0967` |
| `RUST` | 1.99.1 | linux-aarch64, directory `root` | https://static.rust-lang.org/dist/rust-1.99.1-aarch64-unknown-linux-gnu.tar.xz | `a48fb1e853be56ce9b8e2751f5464dbd5e16440cd81e237920f3a5e7e806333e` |
| `RUST` | 1.99.1 | linux-x86_64, directory `root` | https://static.rust-lang.org/dist/rust-1.99.1-x86_64-unknown-linux-gnu.tar.xz | `231fcae47ee950621374725b5fc3b5441d2fbda2955ac45dd7dc816d8876cfe7` |
| `RUST` | 1.99.1 | macos-aarch64, directory `root` | https://static.rust-lang.org/dist/rust-1.99.1-aarch64-apple-darwin.tar.xz | `30976378b6aaefd1861ba475905c6ba22a44c981418ce52285006af26337f98c` |
| `TLA2TOOLS` | 1.7.4 | any | https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar | `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88` |
| `Z3` | 5.3.3 | linux-aarch64 | https://github.com/Z3Prover/z3/releases/download/z3-5.3.3/z3-5.3.3-arm64-glibc-2.38.zip | `d4586e12af2609499e07d615ac578256125b19f396f0d6ca358fe7b22988bcec` |
| `Z3` | 5.3.3 | linux-x86_64 | https://github.com/Z3Prover/z3/releases/download/z3-5.3.3/z3-5.3.3-x64-glibc-2.39.zip | `d56f60b06f432f33de5810f7f1a384a339131f361e2d54d08ea83eea14326880` |
| `Z3` | 5.3.3 | macos-aarch64 | https://github.com/Z3Prover/z3/releases/download/z3-5.3.3/z3-5.3.3-arm64-osx-13.3.zip | `6957e6c75266d7ca8fa77030e86e83d78624567dcdf34cc11f4192fdc6f93c6b` |
