# QuantumTopology 工作约定

数学源以 `sources/paper_v2.tex` 为准，用 `sources/notation_alignment.md` 和 Turaev [T94] 核对符号方向、量词与基环条件。按已安装的 `lean-workflow`、`lean-project-architecture` 和 `lean-naming-style` 开发。定义应在声明的整个载体上有源稿规定的意义。

每个项目 Lean 文件依次使用 Yuwen Chen 的 2026 年 Apache-2.0 版权头、`module`、必要的公开导入、模块文档和 `@[expose] public section`。根模块汇集公开导入。生产模块须通过零警告编译，禁止自定义公理、未登记的 `sorry`、`admit` 和对草案证明的依赖。

候选定理先在忽略的 `.probes/` 中精化，独立审阅载体与量词，将精确命令交作者审批，然后清除探针。获得作者批准后按架构技能逐声明冻结并登记来源、导出名、文件哈希、提供者与状态。禁止在普通模块中使用草案。

## 离线构建

在仓库根目录运行。保留工具链、依赖版本和共享缓存，禁止 `lake clean`、`lake update` 和删除依赖编译产物。

```sh
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export LAKE_CONFIG=/Users/cyw6130/Unipat/tauceti-rt/tauceti-lake-cache.toml
export LAKE_CACHE_DIR="$PWD/.lake/cache"
lake build QuantumTopology
```

## 检查

以下命令使用本机 zsh，覆盖根模块及其全部子模块。首次建仓和未暂存文件采用显式文件列表。模块检查器会把 `--files` 中的相对路径拼到 `--root` 后面。

```zsh
py=/Users/cyw6130/opt/sage-env/bin/python3.12
skills=/Users/cyw6130/Unipat/LeanAutoformalizationSkills/skills
checkers=/Users/cyw6130/Unipat/lean-quantum-topology-campaign/checkers
files=(QuantumTopology.lean QuantumTopology/**/*.lean)
"$py" -B "$skills/lean-project-architecture/scripts/check_lean_modules.py" --root . --files "${files[@]}"
"$py" -B "$checkers/check_duplicate_names.py" --root . --library QuantumTopology
```

首次建仓用外部静态检查器的词法扫描检查全部源文件。取得含已审阅规则及冻结清单的基准提交后，可使用同一检查器的 `--base` 模式。

```zsh
"$py" -B - "$checkers" "${files[@]}" <<'PY'
import json
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from static_checks import scan, tokens_of
cfg = json.loads(Path("scripts/guards/guards.json").read_text())
errors = [e for f in sys.argv[2:] for e in
          scan(f, Path(f).read_text(), tokens_of(cfg), cfg, set())]
print("\n".join(errors) or f"STATIC_CHECKS: PASS ({len(sys.argv) - 2} files)")
sys.exit(bool(errors))
PY
```

对已核对 Lake 配置与依赖的本地树运行外部公理检查器。每次都传入模块列表，包含仅有定义的模块。

```zsh
qt_modules=()
for f in "${files[@]}"; do qt_modules+=("${${f%.lean}//\//.}"); done
"$py" -B "$checkers/axiom_check.py" --root . --production-root-is-trusted-base \
  --toolchain /Users/cyw6130/Unipat/lean-quantum-topology-campaign/toolchain "${qt_modules[@]}"
test ! -e .probes
git status --short --branch
```
