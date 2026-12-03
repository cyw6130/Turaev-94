# Turaev94 工作约定

数学源以 `sources/paper_v2.tex`、`sources/notation_alignment.md` 及 Turaev 1994 年第一版的三个本地章节 `sources/turaev94_ch1.md`、`sources/turaev94_ch2.md`、`sources/turaev94_ch11.md` 为准。定理编号、图号、方向、标量和量词均按第一版核对。按已安装的 `lean-workflow`、`lean-project-architecture` 和 `lean-naming-style` 开发。定义应在声明的整个载体上有源稿规定的意义。

第一期分为 `RibbonCategories`、`RibbonGraphs`、`ModularCategories`、`KirbyCalculus` 和 `RibbonHopf`。三维图使用具有竖直领圈的光滑带、环带和券片，等价关系使用固定边界平面的光滑环境同痕。当前工具链以 `ContDiff ℝ (⊤ : ℕ∞)` 表示光滑，以 `ContDiff ℝ (⊤ : WithTop ℕ∞)` 表示实解析。第二期包括讲义 §8 和 Turaev XI.6–7、XII 的量子群、Jones 与 WRT，讲义 §2.2–2.3 的四维手柄体和光滑 Kirby 逆定理，以及 Turaev III–X 的 TQFT 与 shadows。

每个项目 Lean 文件依次使用 Yuwen Chen 的 2026 年 Apache-2.0 版权头、`module`、必要的公开导入、模块文档和 `@[expose] public section`。根模块汇集公开导入。生产模块须通过零警告编译，禁止自定义公理、未登记的 `sorry`、`admit` 和对草案证明的依赖。

新候选先在忽略的 `.probes/` 中精化，独立审阅载体与量词，将精确命令交作者审批，然后清除探针。第一期十六条已批准声明见 `approvals/stage1-approval.json`，冻结登记以 `frozen-anchors.json` 为准。每个 `Frozen/*.lean` 文件只导出一条定理。`DRAFT_SORRY` 仅允许该文件证明标记之间的 `by sorry`。该状态表示 `FROZEN_UNPROVED`。生产模块（含根模块）和提供者禁止直接或间接导入草案或使用其声明。草案的提供者只允许由对应冻结模块导入。封板时仅替换登记证明体，按提供者精确装配并独立审计；改变命题须经作者重新批准并版本化。

## 离线构建

在仓库根目录运行。保留工具链、依赖版本和共享缓存，禁止 `lake clean`、`lake update` 和删除依赖编译产物。

```sh
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export LAKE_CONFIG=/Users/cyw6130/Unipat/tauceti-rt/tauceti-lake-cache.toml
export LAKE_CACHE_DIR="$PWD/.lake/cache"
lake build Turaev94
lake build Frozen
```

## 检查

以下命令使用本机 zsh，覆盖生产库、提供者及冻结库。首次建仓和未暂存文件采用显式文件列表。模块检查器会把 `--files` 中的相对路径拼到 `--root` 后面。

```zsh
py=/Users/cyw6130/opt/sage-env/bin/python3.12
skills=/Users/cyw6130/Unipat/LeanAutoformalizationSkills/skills
checkers=/Users/cyw6130/Unipat/lean-quantum-topology-campaign/checkers
production=(Turaev94.lean Turaev94/**/*.lean)
files=("${production[@]}" Frozen/*.lean)
"$py" -B "$checkers/check_frozen_anchors.py" --root . --manifest frozen-anchors.json
"$py" -B "$skills/lean-project-architecture/scripts/check_lean_modules.py" --root . --files "${files[@]}"
"$py" -B "$checkers/check_duplicate_names.py" --root .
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
drafts = {entry["path"] for entry in json.loads(Path(cfg["manifest"]).read_text())["anchors"]
          if entry["state"] == "DRAFT_SORRY"}
errors = [e for f in sys.argv[2:] for e in
          scan(f, Path(f).read_text(), tokens_of(cfg), cfg, drafts)]
print("\n".join(errors) or f"STATIC_CHECKS: PASS ({len(sys.argv) - 2} files)")
sys.exit(bool(errors))
PY
```

对已核对 Lake 配置与依赖的本地树运行外部公理检查器。每次都传入模块列表，包含仅有定义的模块。

```zsh
turaev_modules=()
for f in "${production[@]}"; do turaev_modules+=("${${f%.lean}//\//.}"); done
"$py" -B "$checkers/axiom_check.py" --root . --production-root-is-trusted-base \
  --toolchain /Users/cyw6130/Unipat/lean-quantum-topology-campaign/toolchain "${turaev_modules[@]}"
test ! -e .probes
git status --short --branch
```
