# Turaev94

Yuwen Chen 的独立 Lean 4 形式化库，严格按三维光滑嵌入曲面定义形式化丝带范畴、三维丝带图、模范畴、丝带 Hopf 代数与 Reshetikhin–Turaev 手术不变量。可用 `import Turaev94` 导入全部生产模块，也可按主题单独导入子模块。数学依据为中文讲义及 V. G. Turaev《Quantum Invariants of Knots and 3-Manifolds》（1994 年第一版），章节与图号均按第一版标注。[讲义](sources/paper_v2.tex) · [记号对照](sources/notation_alignment.md) · [第一章](sources/turaev94_ch1.md) · [第二章](sources/turaev94_ch2.md) · [第十一章](sources/turaev94_ch11.md)

## 当前规模与第一期进度（2026-12-04）

全库共 **850 个 Lean 4 文件、126,018 行代码、6,939 个声明**（`Turaev94` 生产库 833 个模块全部通过 `lake --wfail build Turaev94` 零警告编译，零 `sorry`、零自定义公理）。第一期 16 个作者审批冻结锚点（`Frozen/*.lean`）中 **12 / 16 已封板（`SEALED`）并通过内核命题等价校验（`stmt_check`）**，其余 4 个三维微分拓扑锚点的主体子模块已入库编译，剩最后收口缝合：

| 主题 | 已编译并入库的数学内容（`Turaev94` 零 `sorry`） | 冻结锚点状态（`Frozen/`） |
| --- | --- | --- |
| [丝带范畴](Turaev94/RibbonCategories) | 范畴迹、量子维数、镜像辫结构、逆扭转及镜像丝带恒等式 | 供第 I、II、XI 章共用 |
| [丝带图](Turaev94/RibbonGraphs) | 三维光滑定向带、环带、券片与竖直领圈，边界固定光滑环境同痕商与张量范畴结构，Morse 标准投影存在性，初等生成元与扭转卷曲（curl）几何实现，I.3 词求值良定性，算子函子构造，切片可靠性（含任意元数券片滑移与整圈腰带）及圆角折线扫掠基础 | `#1 RibbonCategoryStructure`、`#4 RibbonWordEvaluation` **已封板**；`#2 RibbonGraphCompleteness`、`#3 RibbonTangleCompleteness`、`#5 RibbonOperator` 待最终缝合封板 |
| [模范畴](Turaev94/ModularCategories) | 交换环上半单与模范畴，Gauss 和与全局维数可逆性，手术归一化关系，$SL_2(\mathbb{Z})$ 模群射影表示，半单重数与 Verlinde 公式 | `#6 ModularUnits`、`#7 SurgeryNormalization`、`#9 ModularGroup`、`#10 ModularSemisimpleVerlinde`、`#11 ModularVerlinde` **全部已封板（5/5）** |
| [Kirby 演算](Turaev94/KirbyCalculus) | 手术链与着色丝带图对，三维 Gauss 环绕积分与黑板拧数比较，手术着色投影存在性，无向手术表示定向反转不变性，图同痕与分离稳定化不变性，广义 Fenn–Rourke 移动与把手滑移（handle slide）的交链矩阵同余、实签名变化及平行缆线代数归约 | `#8 KirbyInvariance` 待局部子午线窗口与带标架闭包最后一步合龙封板 |
| [丝带 Hopf 代数](Turaev94/RibbonHopf) | 拟三角与丝带 Hopf 代数，量子 Yang–Baxter 方程，Drinfeld 可逆元与对极双射性，有限投射表示范畴的丝带结构与量子迹，可忽略理想净化、准模商范畴与模 Hopf 代数商构造（XI.1–5） | `#12 HopfYangBaxter`、`#13 HopfDrinfeld`、`#14 HopfRepRibbon`、`#15 HopfQuasimodular`、`#16 HopfModular` **全部已封板（5/5）** |

三维曲面在上下边界标准区间上带有竖直领圈，采用 `ContDiff ℝ (⊤ : ℕ∞)` 表示 $C^\infty$ 光滑映射（在 Mathlib 中无类型标注的 `ContDiff ℝ ⊤` 表示实解析，会排除紧支集截断与光滑弯曲丝带）。手术归一化取 $-1$ 框平凡结颜色和为 $\Delta$，权重为 $\Delta^\sigma D^{-\sigma-m-1}$，其中 $\sigma$ 为实交链矩阵签名，$m$ 为手术链分支数。[手术和](Turaev94/KirbyCalculus/ColoredPresentation.lean) · [第一期作者审批单](docs/stage1-keystone-proposals.md) · [冻结清单](frozen-anchors.json) · [证明依赖图](DEPGRAPH.md)

## 第二期规划

- 完成第一期剩余 4 个三维几何冻结锚点（`#2`、`#3`、`#5`、`#8`）的最终缝合封板与全量公理终检。
- 形式化讲义 §8 及 Turaev XI.6–7、XII 的量子群 $U_q(\mathfrak{sl}_2)$、Jones 多项式与 Witten–Reshetikhin–Turaev 三维流形不变量。
- 形式化讲义 §2.2–2.3 的四维手柄体，以及由手术流形的定向微分同胚推出 Kirby 等价的逆向定理，并逐步扩展至 Turaev III–X 的拓扑量子场论与 shadows。

Lean 工具链（`v4.36.0-rc2`）与依赖（`TauCeti` / `Mathlib`）由清单文件锁定。离线构建生产库运行 `lake --wfail build Turaev94`。[工具链](lean-toolchain) · [依赖清单](lake-manifest.json) · [工作约定](AGENTS.md) · [Apache-2.0 许可](LICENSE)
