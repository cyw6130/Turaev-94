# Turaev94

Yuwen Chen 的独立 Lean 4 库，形式化丝带范畴、三维丝带图和手术不变量。用 `import Turaev94` 导入全库，也可按主题导入单个模块。数学来源为中文讲义及 Turaev《Quantum Invariants of Knots and 3-Manifolds》1994 年第一版。章节与图号均按第一版引用。[讲义](sources/paper_v2.tex) · [记号对照](sources/notation_alignment.md) · [第一章](sources/turaev94_ch1.md) · [第二章](sources/turaev94_ch2.md) · [第十一章](sources/turaev94_ch11.md)

## 第一期

| 主题 | 已编译的数学对象与结果 | 待证的主定理 |
| --- | --- | --- |
| [丝带范畴](Turaev94/RibbonCategories) | 范畴迹、维数、镜像辫结构与逆扭转，以及镜像的丝带恒等式 | 作为 I.2.5 算子函子的目标 |
| [丝带图](Turaev94/RibbonGraphs) | 三维定向带、环带、券片与着色，竖直领圈，全部初等生成元的三维模型，固定边界的光滑环境同痕商，叠合接缝与接合分支，任意两个着色图的几何并置，几何投影、切片字、I.3 的关系及其范畴求值 | 叠合在同痕商上给出范畴复合，生成与完备性，I.2.5 的唯一算子函子 |
| [模范畴](Turaev94/ModularCategories) | 交换环上的半单与模范畴，有限支配，颜色维数与扭转，秩选择，矩阵 S、T、J，重数模的有限投射性 | Gauss 和的可逆性，模群的射影表示，Verlinde 公式 |
| [Kirby 演算](Turaev94/KirbyCalculus) | 手术链与不交的闭着色丝带图，交链矩阵与实签名，分离增删、广义 Fenn–Rourke 移动及带和，按分支着色的有限手术和，空链与整数框平凡结表示 | 任意手术对的着色投影存在性、归一化求值及 Kirby 不变性 |
| [丝带 Hopf 代数](Turaev94/RibbonHopf) | 泛 R 矩阵、Drinfeld 元、普适扭转、枢轴元、有限投射表示和量子迹，已证明 ε(v) = 1，可忽略理想、准模范畴与准支配表示 | QYBE、Drinfeld 恒等式及对极的双射性，表示范畴的丝带结构与迹比较，XI.4.3.2 与 XI.5.3.2 的净化 |

三维曲面在上下边界的标准区间上带有竖直领圈。固定版本的 Mathlib 用 `ContDiff ℝ (⊤ : ℕ∞)` 表示任意有限阶可微。无类型标注的 `ContDiff ℝ ⊤` 表示实解析，这会排除在开领圈外弯曲的标准丝带。丝带图的对象、同痕类和叠合条件已有定义，在同痕类上构造满足范畴律的全域复合仍需证明。

手术约定取负一框平凡结的颜色和为 Δ。归一化系数为 Δ^σ D^(−σ−m−1)，其中 σ 是实交链矩阵的签名，m 是手术链的分支数。有限颜色和可在切片图上求值，也可在带有完整着色投影的几何手术对上求值。将该公式导出为所有几何手术对上的函数，需要证明归一化标量可逆、每个着色投影存在以及求值与投影选择无关。[手术和](Turaev94/KirbyCalculus/ColoredPresentation.lean) · [审批单](docs/stage1-keystone-proposals.md)

审批单记录每份候选的完整 Lean 文件、SHA-256 和原文出处。精化检查定理类型，证明状态由审批单逐项说明。[第一期作者审批单](docs/stage1-keystone-proposals.md)

## 第二期

- 形式化讲义 §8 及 Turaev XI.6–7、XII 的量子群 U_q(sl₂)、Jones 多项式与 Witten–Reshetikhin–Turaev 不变量。
- 形式化讲义 §2.2–2.3 的四维手柄体，以及由手术流形的定向微分同胚推出 Kirby 等价的逆向定理。
- 扩展至 Turaev III–X 的拓扑量子场论与 shadows。

Lean 版本和依赖由工具链文件与 Lake 清单固定。离线运行 `lake build Turaev94`，完整检查命令见工作约定。[工具链](lean-toolchain) · [依赖清单](lake-manifest.json) · [工作约定](AGENTS.md) · [Apache-2.0 许可](LICENSE)
