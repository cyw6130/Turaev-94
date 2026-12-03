# RT2 与 T94 记号对齐表

## 对齐原则

正文默认采用 Turaev 1994 年教材（T94）的记号。Chapter II 的 modular category 记号作为 surgery formula 的主线：

$$
(\mathcal V,\{V_i\}_{i\in I}),\quad \dim(i),\quad S_{ij},\quad v_i,\quad D,\quad \Delta,\quad \tau_{\mathcal V,D}(M).
$$

T94 Chapter XI 的 Hopf 代数记号作为 Hopf algebra 输入的主线：

$$
(A,R,v),\quad \theta_V=\rho_V(v),\quad \operatorname{tr}_q(f)=\operatorname{Tr}_V(\rho_V(uv)f).
$$

RT2 原文的 modular Hopf algebra 记号只保留在说明段中，主要用于解释早期公式：

$$
(A,R,v,I,\{V_i\}),\quad d_i^{RT},\quad C,\quad F_{RT2}(M;L).
$$

关键避免：不要把本文的 quantum dimension 写成 `d_i`，因为 RT2 的 `d_i` 是 Kirby-move 证明中的辅助权重。

## 矩阵

| 概念 | T94 记号 | RT2 原文记号 | 本稿采用 |
| --- | --- | --- | --- |
| 基础输入 | modular category $(\mathcal V,\{V_i\}_{i\in I})$；Hopf 输入为 $(A,R,v)$ | modular Hopf algebra $(A,R,v,I,\{V_i\})$ | 默认 T94；RT2 只作对照 |
| ground ring/field | $K$ | 原文中的 ground ring/field | 全文用 $K$ |
| simple colors | $\{V_i\}_{i\in I}$ | $\{V_i\}_{i\in I}$ 或 $\{V_i\}_{i\in J}$ | $\{V_i\}_{i\in I}$ |
| quantum dimension | $\dim(i)=\dim(V_i)$ | $\dim_q(V_i)$ | $\dim(i)$；不用 $d_i$ |
| Hopf link matrix | $S_{ij}=\operatorname{tr}(c_{V_j,V_i}c_{V_i,V_j})$ | quantum trace of the $R_{21}R$ operator on $V_i\otimes V_j$ | $S_{ij}$，并说明两种定义等价 |
| twist scalar | $v_i$ | $v_i$ from universal twist $v$ acting on $V_i$ | $v_i$ |
| Kirby coloring weight | $\dim(i)$ | $d_i^{RT}$, defined by a linear system | 正文用 $\dim(i)$，RT2 对照段用 $d_i^{RT}$ |
| rank | $D^2=\sum_i\dim(i)^2$ | not the main notation in RT2 formula | $D$ |
| anomaly constant | $\Delta=\sum_i v_i^{-1}\dim(i)^2$ | $C=\sum_i d_i^{RT}v_i^{-1}\dim_q(V_i)$ | 正文用 $\Delta$，RT2 对照段用 $C$ |
| Hopf universal twist | $v$，且 $\theta_V=\rho_V(v)$ | $v$ | $v$ |
| quantum trace in $\operatorname{Rep}(A)$ | $\operatorname{tr}_q(f)=\operatorname{Tr}_V(\rho_V(uv)f)$ | 等价公式随原文上下文出现 | 正文用 T94 的 $uv$ |
| surgery sum | $\{L\}=\sum_\lambda\prod_n\dim(\lambda(L_n))F(\Gamma(L,\lambda))$ | $\{L\}_{RT}=\sum_\lambda\prod_n d_{\lambda(L_n)}^{RT}F(\Gamma(L,\lambda))$ | 正文用 T94 的 $\{L\}$ |
| signature | $\sigma(L)$, signature of $W_L$ | $\sigma_-(L)$, negative inertia index | 正文用 $\sigma(L)$；RT2 对照段注明 $\sigma_-(L)$ |
| 3-manifold invariant | $\tau_{\mathcal V,D}(M_L)=\Delta^{\sigma(L)}D^{-\sigma(L)-m-1}\{L\}$ | $F_{RT2}(M_L)=C^{-\sigma_-(L)}\{L\}_{RT}$ | 正文用 $\tau_{\mathcal V,D}$，说明 RT2 是等价但 normalization 不同的写法 |
| negligible morphisms | quasimodular category purification $\mathcal V\to\mathcal V_p$ | negligible modules/morphisms appear in modular Hopf algebra axioms | 采用 T94 层级：modular Hopf algebra -> quasimodular category -> purification -> modular category |

## 写作建议

1. 第 6 节主公式统一用 T94 的 $D,\Delta,\tau_{\mathcal V,D}$。
2. 第 7 节继续用 T94 Chapter XI 的层级解释 modular Hopf algebra 与 purification。
3. RT2 的公式只放在“记号对齐”段落中，避免正文同时用两套 normalization。
4. 若之后需要逐页核对 RT2，优先核对其 Sections 3.1, 3.3, 7.2；Turaev 对应 Chapters II.1--3 与 XI.4--5。
