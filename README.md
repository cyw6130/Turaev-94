# Turaev-94

Yuwen Chen 的独立 Lean 4 库 `QuantumTopology` 形式化张量范畴与量子拓扑。第一期研究从丝带 Hopf 代数、模范畴到带框链手术和的代数与组合步骤。权威源稿是 [paper_v2.tex](sources/paper_v2.tex)，记号对照见 [notation_alignment.md](sources/notation_alignment.md)。

| 模块 | 已编译的定义与基础结果 | 第一期定理目标 |
| --- | --- | --- |
| [ModularCategory](QuantumTopology/ModularCategory) | 交换环上的有限支配颜色族、标量迹、扭转单位、Hopf 链矩阵、Gauss 和、秩选择，以及域上由有限双积给出的融合范畴桥接 | 模矩阵关系及有限投射重数模上的 Verlinde 公式 |
| [ReshetikhinTuraev](QuantumTopology/ReshetikhinTuraev) | 有符号辫词的范畴态射、按轨道闭合的迹、自交 writhe、尖点辫求值、混合交叉的 linking matrix、Kirby 色偏迹、实惯性签名和手术归一化 | Framed Markov 不变性、尖点 Gauss 公式、Kirby 色滑移、分离 blow-up 与手柄滑移的归一化恒等式 |
| [RibbonHopf](QuantumTopology/RibbonHopf) | 泛 R 矩阵及三条恒等式、Drinfeld 元、中心扭转、有限投射量子迹、可忽略双边理想、模 Hopf 数据和准支配表示的全子范畴 | Yang–Baxter 方程、双 antipode、表示范畴迹和 purification |

采用 Turaev 的正交叉和正扭转约定。基环为交换环，普适扭转记为 \(v\)，量子迹使用 \(uv\)。手术和乘以 \(\Delta^{\sigma}D^{-\sigma-m-1}\)，其中 \(\Delta\) 是负一框平凡结的颜色和。二期将处理光滑三维流形的 Kirby 逆定理。

[第一期作者审批单](docs/phase1-keystone-proposals.md) 给出八份分别通过精化的候选文件、数学来源、载体和适用范围。当前库包含已编译的定义和基础证明。主定理的作者审批、冻结和证明是后续步骤。

工具链为 Lean `v4.36.0-rc2`，依赖版本由 `lake-manifest.json` 固定。工作区的离线构建和检查见 [AGENTS.md](AGENTS.md)。版权所有 © 2026 Yuwen Chen，使用 [Apache-2.0](LICENSE) 协议。
