# 第一期主定理审批单

以下十六份文件各含一个精确候选声明。它们以当前生产定义为载体，逐文件精化，并在同一个 Lean 模块中同时导入。每个候选保留一个 `by sorry`，表示作者审批前尚待证明的定理。单文件精化会如实报告一次草案警告。生产库独立构建并接受公理检查。审批后的冻结、提供者登记与证明仍待执行。

生产库有 39 个模块（含根模块）。离线构建、逐模块将警告视为错误的精化、模块格式、重名和静态扫描均已通过。公理检查覆盖 1992 个声明。下列 16 份候选已分别精化，随后在同一个独立模块中同时导入。已核对五份数学源和全部候选的哈希，临时探针目录已清除。

## 来源与约定

章节号与图号均指 1994 年第一版。下表对核对用的本地文件原始字节取 SHA-256。独立审阅已逐图核对第一版图版，涵盖交叉、扭转、标架方向、券片端口顺序和复合顺序。图版保存在同级工作区的 `lean-quantum-topology-campaign/ref_figures/`。

| 数学源 | SHA-256 |
| --- | --- |
| [paper_v2.tex](../sources/paper_v2.tex) | `6da24e626bdffd815cc066e11dc20e916ca97144e7c16f3b824440be4dfe4001` |
| [notation_alignment.md](../sources/notation_alignment.md) | `cfd44e41f2a8246154fc8fee71233941ed14aa628ee44602315c53a0b5c92e04` |
| [turaev94_ch1.md](../sources/turaev94_ch1.md) | `08397e807877dde7868333e5b2b06a927d6f7cf1c4177ab2bf2b16a8a26df5c4` |
| [turaev94_ch2.md](../sources/turaev94_ch2.md) | `09d00286ad1fb50823afef6216e805d6e7d8662baff74e4142e555fd22e59328` |
| [turaev94_ch11.md](../sources/turaev94_ch11.md) | `9bfd3910e59a6ac322dc728d0ca0d1a1f73161bb12fd18a808bfaf6bfa901da9` |

在固定的 Mathlib 中，`ContDiff ℝ (⊤ : ℕ∞)` 给出光滑阶数。它允许一条带在边界领圈内竖直、离开领圈后弯曲。投影视线取较小的 y 在前，取图面坐标 (x,z)。同向的正交叉与两个向下颜色的正辫相符，反转一个核心后改变有向交叉符号。在 Hopf 端取 g=uv，在手术端取 Δ 为负一框平凡结的颜色和。

## 候选索引

| 文件 | 第一版与讲义中的位置 |
| --- | --- |
| RibbonCategoryStructure.lean | I.1.3、I.2.2–2.3，讲义 §3.2，作者裁定 A1 |
| RibbonGraphCompleteness.lean | I.3.1.1、I.3.4、I.4.2–4.3 及 I.4 的完备性论证，讲义 §3.2–3.4、§5 |
| RibbonTangleCompleteness.lean | I.3.1.1、I.3.3、I.4，讲义 §3.2–3.4、§5 |
| RibbonWordEvaluation.lean | I.3.2–3.5，(3.2.a)–(3.2.h)，图 I.3.1 与 I.3.2，讲义 §3.4 |
| RibbonOperator.lean | I.2.2–2.5、I.3–4，讲义 §3.2–3.4、§5，作者裁定 A1、A2 |
| ModularUnits.lean | II.1.4–1.6、II.3.2，讲义 §6 |
| SurgeryNormalization.lean | II.2.2–2.3、II.3.2，讲义 §6 |
| KirbyInvariance.lean | II.2.2.1–2、II.2.3.1–2、II.3.1 与图 II.3.1，讲义 §2.3、§6 |
| ModularGroup.lean | II.3.8–3.9，讲义 §6 |
| ModularSemisimpleVerlinde.lean | II.4.1–4.2、定理 II.4.5.1，讲义 §6 |
| ModularVerlinde.lean | 定理 II.4.5.2、II.4.2，讲义 §6 |
| HopfYangBaxter.lean | XI.2.1，讲义 §4（第 477–481 行） |
| HopfDrinfeld.lean | XI.2.2，(2.2.a)–(2.2.c)，讲义 §4、§7 |
| HopfRepRibbon.lean | XI.1.3、XI.2.3、XI.3.1–3.3，讲义 §4、§7 |
| HopfQuasimodular.lean | XI.4.1、引理 XI.4.3.2，讲义 §7 |
| HopfModular.lean | XI.5.2、XI.5.3.1、定理 XI.5.3.2，讲义 §7 |

## 精确文件

每个代码块从版权头开始，以最后一个 `end` 之后的一个 LF 结束。SHA-256 覆盖整个独立文件，包括导入、注释和结尾换行。

### RibbonCategoryStructure.lean

对带指定右对偶的幺半范畴构造三维丝带图范畴及其无券片子范畴。这一命题使用 I.1.3 的求值、余求值和两条蛇形恒等式。叠合与并置的量词覆盖每一对输入，忠实包含作用在真正的带结同痕类上。

导出名为 `Turaev94.exists_ribbonGraph_category`。文件 SHA-256 为 `162394d41d87717c711b801a203d4f93d4925ca92c7c8ae66608789326725b03`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Juxtaposition
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The strict monoidal ribbon graph category and its ribbon tangle subcategory (I.2.3)
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

universe u v

theorem exists_ribbonGraph_category (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    let R := RibbonGraphCat C
    ∃ cat : Category.{max u v} R, letI := cat
    ∃ same : ∀ s t : R, cat.toQuiver.Hom s t = RibbonGraphHom C s t,
    let arrow (s t : R) (g : RibbonGraphHom C s t) : cat.toQuiver.Hom s t :=
      cast (same s t).symm g
    (∀ s : R, arrow s s (verticalTangle s).val.isotopyClass = 𝟙 s) ∧
    (∀ (r s t : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t),
      (∃ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L)) ∧
      ∀ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L) →
        arrow r t L.isotopyClass = arrow r s G.isotopyClass ≫ arrow s t H.isotopyClass) ∧
    ∃ tensor : MonoidalCategory R, letI := tensor
    (𝟙_ R = ([] : List (SignedColor C))) ∧
    (∀ s t : R, s ⊗ t = (List.append s t : List (SignedColor C))) ∧
    (∀ s : R, HEq (tensor.leftUnitor s).hom (@CategoryStruct.id R cat.toCategoryStruct s) ∧ HEq (tensor.rightUnitor s).hom (@CategoryStruct.id R cat.toCategoryStruct s)) ∧
    (∀ r s t : R, HEq (tensor.associator r s t).hom (@CategoryStruct.id R cat.toCategoryStruct (List.append (List.append r s) t))) ∧
    (∀ (r s t u : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C t u),
      (∃ L : ColoredRibbonSurface C (List.append r t) (List.append s u), IsJuxtaposition G H L) ∧
      ∀ L : ColoredRibbonSurface C (List.append r t) (List.append s u), IsJuxtaposition G H L →
        HEq (arrow (List.append r t) (List.append s u) L.isotopyClass)
          (arrow r s G.isotopyClass ⊗ₘ arrow t u H.isotopyClass)) ∧
    (let T := RibbonTangleCat C
     ∃ tcat : Category.{max u v} T, letI := tcat
     ∃ tsame : ∀ s t : T, tcat.toQuiver.Hom s t = RibbonTangleHom C s t,
     ∃ ttensor : MonoidalCategory T, letI := ttensor
     ∃ incl : T ⥤ R, (∀ s : T, incl.obj s = (s : R)) ∧ incl.Faithful ∧
       (𝟙_ T = ([] : List (SignedColor C))) ∧
       (∀ s t : T, s ⊗ t = List.append s t) ∧
       (∃ mon : incl.Monoidal, letI := mon
         HEq (Functor.Monoidal.εIso incl).hom (𝟙 (𝟙_ R)) ∧
         ∀ s t : T, HEq (Functor.Monoidal.μIso incl s t).hom (@CategoryStruct.id R cat.toCategoryStruct (List.append s t))) ∧
       ∀ (s t : T) (g : RibbonTangleHom C s t),
         HEq (incl.map (cast (tsame s t).symm g)) (arrow s t g.toRibbonGraphHom)) := by sorry

end Turaev94
```

### RibbonGraphCompleteness.lean

每个三维着色图都有同痕的标准投影。每个生成字恰好表示一个三维同痕类。任意两份完整切片给出同一个类，当且仅当所读的字由基本关系及两族券片关系联系。复合字表示的类恰好包含输入代表的一个几何叠合，张量字表示的类恰好包含它们的一个几何并置。

导出名为 `Turaev94.RibbonGraphs.ribbonGraph_word_presentation`。文件 SHA-256 为 `29f9d36c816fddc9b8d0afc8ddd126e7b7d7bcb2de2252698273055233b246cd`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Generation and completeness for colored ribbon graphs (Turaev I.3.1.1 and I.3.4)
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory StandardProjection

theorem ribbonGraph_word_presentation {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (s t : List (SignedColor C)) :
    (∀ G : ColoredRibbonSurface C s t, ∃ (H : ColoredRibbonSurface C s t)
      (D : StandardProjection H) (d : SlicedProjection D), d.realization = G.isotopyClass) ∧
    (∀ w : RibbonWord s t, ∃! g : RibbonGraphHom C s t,
      ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H) (d : SlicedProjection D),
        d.realization = g ∧ WordEquiv true d.readWord w) ∧
    (∀ (u : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord t u)
      (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C t u) (g : RibbonGraphHom C s u),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.comp h).Realizes g ↔
          ∃ K : ColoredRibbonSurface C s u, Nonempty (StackedRepresentative G H K) ∧ K.isotopyClass = g)) ∧
    (∀ (u v : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord u v)
      (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v) (g : RibbonGraphHom C (s ++ u) (t ++ v)),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.tensor h).Realizes g ↔
          ∃ K : ColoredRibbonSurface C (s ++ u) (t ++ v), IsJuxtaposition G H K ∧ K.isotopyClass = g)) ∧
    ∀ {G H : ColoredRibbonSurface C s t} {D : StandardProjection G} {E : StandardProjection H}
      (d : SlicedProjection D) (e : SlicedProjection E),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord := by sorry

end Turaev94.RibbonGraphs
```

### RibbonTangleCompleteness.lean

在无券片曲面及生成字上单独断言生成、唯一性和完备性。两端切片使用同一无券片关系，给出的等价链保留这一限制。复合与张量的两个充要条件都在无券片同痕商上陈述，几何叠合与并置的输出也须无券片。

导出名为 `Turaev94.RibbonGraphs.ribbonTangle_word_presentation`。文件 SHA-256 为 `8105fa07d150e01f62d19f9ec328d4f2f3ec6622d6dbde0b44cf2e56ef222bb9`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Projection
public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Generation and completeness for colored ribbon tangles (Turaev I.3.1.1 and I.3.3)
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory StandardProjection

theorem ribbonTangle_word_presentation {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (s t : List (SignedColor C)) :
    let realizes {a b : List (SignedColor C)} (w : RibbonWord a b) (g : RibbonTangleHom C a b) :=
      ∃ (K : ColoredRibbonTangle C a b) (D : StandardProjection K.val) (d : SlicedProjection D),
        d.realization = g.toRibbonGraphHom ∧ WordEquiv false d.readWord w
    (∀ G : ColoredRibbonTangle C s t, ∃ (H : ColoredRibbonTangle C s t)
      (D : StandardProjection H.val) (d : SlicedProjection D),
        d.realization = G.val.isotopyClass ∧ d.readWord.CouponFree) ∧
    (∀ w : RibbonWord s t, w.CouponFree → ∃! g : RibbonTangleHom C s t, realizes w g) ∧
    (∀ (u : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord t u)
      (G : ColoredRibbonTangle C s t) (H : ColoredRibbonTangle C t u) (g : RibbonTangleHom C s u),
      realizes f (Quotient.mk _ G) → realizes h (Quotient.mk _ H) →
        (realizes (f.comp h) g ↔
          ∃ K : ColoredRibbonTangle C s u, Nonempty (StackedRepresentative G.val H.val K.val) ∧ Quotient.mk _ K = g)) ∧
    (∀ (u v : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord u v)
      (G : ColoredRibbonTangle C s t) (H : ColoredRibbonTangle C u v) (g : RibbonTangleHom C (s ++ u) (t ++ v)),
      realizes f (Quotient.mk _ G) → realizes h (Quotient.mk _ H) →
        (realizes (f.tensor h) g ↔
          ∃ K : ColoredRibbonTangle C (s ++ u) (t ++ v), IsJuxtaposition G.val H.val K.val ∧ Quotient.mk _ K = g)) ∧
    ∀ {G H : ColoredRibbonTangle C s t} {D : StandardProjection G.val} {E : StandardProjection H.val}
      (d : SlicedProjection D) (e : SlicedProjection E),
      d.realization = e.realization ↔ WordEquiv false d.readWord e.readWord := by sorry

end Turaev94.RibbonGraphs
```

### RibbonWordEvaluation.lean

对任意两个具相同有序边界的字及任意丝带目标范畴，I.3 的关系保持范畴值。域与陪域显式带有结合子和幺元约束。

导出名为 `Turaev94.evalWord_eq_of_wordEquiv`。文件 SHA-256 为 `21ca7ad0edd239c6fd315ac058e99e601fc74842aa7afce7a3cb2183b804e873`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# Independence of word evaluation under the relations of I.3.5
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

theorem evalWord_eq_of_wordEquiv {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
    {s t : List (SignedColor C)} {f g : RibbonWord s t} (h : WordEquiv true f g) :
    evalWord f = evalWord g := by sorry

end Turaev94
```

### RibbonOperator.lean

上下叠合与左右并置都在全体三维代表上有输出，并分别计算同痕商上的复合与张量。第 1 项指定每个 Hom、竖直恒等箭头和几何复合。每个箭头都有曲面代表，任意两个可复合的代表都有叠合，所以这些要求唯一确定范畴结构。此处显式断言满足这三项要求的任一范畴结构均等于算子函子的源范畴结构。候选固定严格幺半结构、无券片忠实包含以及 I.2.5 三条规定。每个初等切片的字恰好表示其显式三维模型的类。第一版陈述使用严格目标。根据 A2 对任意目标的要求，此处固定右结合及标准比较同构，得到一般幺半范畴中的对应陈述。

导出名为 `Turaev94.exists_ribbonGraph_operator`。文件 SHA-256 为 `cf8057da311bedb098e546bdeac38229bfd5aedcc8e6f0a8e18f77410aa15d35`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Generators
public import Turaev94.RibbonGraphs.Juxtaposition
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The geometric ribbon graph category and its operator functor (I.2.3, I.2.5)
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

universe u v

theorem exists_ribbonGraph_operator (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] :
    let R := RibbonGraphCat C
    ∃ cat : Category.{max u v} R, letI := cat
    ∃ same : ∀ s t : R, cat.toQuiver.Hom s t = RibbonGraphHom C s t,
    let arrow (s t : R) (g : RibbonGraphHom C s t) : cat.toQuiver.Hom s t :=
      cast (same s t).symm g
    (∀ s : R, arrow s s (verticalTangle s).val.isotopyClass = 𝟙 s) ∧
    (∀ (r s t : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t),
      (∃ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L)) ∧
      ∀ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L) →
        arrow r t L.isotopyClass = arrow r s G.isotopyClass ≫ arrow s t H.isotopyClass) ∧
    (∀ (other : Category.{max u v} R)
      (sameHom : ∀ s t : R, other.toQuiver.Hom s t = RibbonGraphHom C s t),
      let lift (s t : R) (g : RibbonGraphHom C s t) := cast (sameHom s t).symm g
      (∀ s : R, lift s s (verticalTangle s).val.isotopyClass = other.id s) →
      (∀ (r s t : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)
        (L : ColoredRibbonSurface C r t), Nonempty (StackedRepresentative G H L) →
          lift r t L.isotopyClass = other.comp (lift r s G.isotopyClass) (lift s t H.isotopyClass)) →
      other = cat) ∧
    ∃ tensor : MonoidalCategory R, letI := tensor
    (𝟙_ R = ([] : List (SignedColor C))) ∧
    (∀ s t : R, s ⊗ t = (List.append s t : List (SignedColor C))) ∧
    (∀ s : R, HEq (tensor.leftUnitor s).hom (@CategoryStruct.id R cat.toCategoryStruct s) ∧ HEq (tensor.rightUnitor s).hom (@CategoryStruct.id R cat.toCategoryStruct s)) ∧
    (∀ r s t : R, HEq (tensor.associator r s t).hom (@CategoryStruct.id R cat.toCategoryStruct (List.append (List.append r s) t))) ∧
    (∀ (r s t u : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C t u),
      (∃ L : ColoredRibbonSurface C (List.append r t) (List.append s u), IsJuxtaposition G H L) ∧
      ∀ L : ColoredRibbonSurface C (List.append r t) (List.append s u), IsJuxtaposition G H L →
        HEq (arrow (List.append r t) (List.append s u) L.isotopyClass)
          (arrow r s G.isotopyClass ⊗ₘ arrow t u H.isotopyClass)) ∧
    (let T := RibbonTangleCat C
     ∃ tcat : Category.{max u v} T, letI := tcat
     ∃ tsame : ∀ s t : T, tcat.toQuiver.Hom s t = RibbonTangleHom C s t,
     ∃ ttensor : MonoidalCategory T, letI := ttensor
     ∃ incl : T ⥤ R, (∀ s : T, incl.obj s = (s : R)) ∧ incl.Faithful ∧
       (𝟙_ T = ([] : List (SignedColor C))) ∧
       (∀ s t : T, s ⊗ t = List.append s t) ∧
       (∃ mon : incl.Monoidal, letI := mon
         HEq (Functor.Monoidal.εIso incl).hom (𝟙 (𝟙_ R)) ∧
         ∀ s t : T, HEq (Functor.Monoidal.μIso incl s t).hom (@CategoryStruct.id R cat.toCategoryStruct (List.append s t))) ∧
       ∀ (s t : T) (g : RibbonTangleHom C s t),
         HEq (incl.map (cast (tsame s t).symm g)) (arrow s t g.toRibbonGraphHom)) ∧
    let normalized (F : R ⥤ C) : Prop :=
      (∀ s : R, F.obj s = boundaryObject s) ∧
      (∃ mon : F.Monoidal, letI := mon
        HEq (Functor.Monoidal.εIso F).hom (𝟙 (𝟙_ C)) ∧
        ∀ s t : R, HEq (Functor.Monoidal.μIso F s t).hom (boundaryAppendIso s t).inv) ∧
      ∀ (s t : R) (e : RibbonGenerator s t), e.IsDefining →
        HEq (F.map (arrow s t e.geometricRepresentative.isotopyClass)) (evalGenerator e)
    (∃! F : R ⥤ C, normalized F) ∧
    (∀ (s t : R) (e : SliceEvent s t) (g : RibbonGraphHom C s t),
      e.word.Realizes g ↔ g = e.geometricRepresentative.isotopyClass) ∧
    ∀ F : R ⥤ C, normalized F →
      ∀ (s t : R) (G : ColoredRibbonSurface C s t) (D : StandardProjection G) (d : SlicedProjection D),
        HEq (F.map (arrow s t G.isotopyClass)) d.evalDiagram := by sorry

end Turaev94
```

### ModularUnits.lean

在具可逆 S 矩阵的模范畴中，推出 Δ 和全局维数可逆。秩选择是可选的平方根。每个这样的平方根均为单位。

导出名为 `Turaev94.ModularCategory.isUnit_anomaly_and_globalDimension`。文件 SHA-256 为 `bdc5a23526bf18ab8b8da979cfb4b02440ae108f5aad430d3c38fd1dc4e4f4fe`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Basic

/-!
# Invertibility of the anomaly and ranks in Turaev II.1.6 and II.3.2
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

theorem ModularCategory.isUnit_anomaly_and_globalDimension [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) :
    IsUnit F.anomaly ∧ IsUnit F.globalDimension ∧ ∀ rank : F.RankChoice, IsUnit rank.D := by sorry

end Turaev94
```

### SurgeryNormalization.lean

在带完整切片的手术图上，同时推出归一化单位存在以及函数唯一。每个手术分支从图的连通性取得一个稳定的颜色。

导出名为 `Turaev94.ModularCategory.exists_unique_surgery_evaluation`。文件 SHA-256 为 `dfeed11f660973c82b86db4f58f4ecb06c16fe2a68e7cc8c01973c98c73f0a1b`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.SurgeryEvaluation

/-!
# Well-definedness of the normalized evaluation on sliced surgery diagrams
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory KirbyCalculus TauCeti

theorem ModularCategory.exists_unique_surgery_evaluation {K C I : Type*} [CommRing K]
    [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
    [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (rank : F.RankChoice) :
    ∃! tau : (m : ℕ) → SlicedSurgeryDiagram C m → K, ∃ D Δ : Kˣ,
      D.val = rank.D ∧ Δ.val = F.anomaly ∧
      ∀ m (d : SlicedSurgeryDiagram C m), tau m d =
        ((Δ ^ d.signature * D ^ (-d.signature - (m : ℤ) - 1) : Kˣ) : K) *
          d.kirbySum F.toTuraevFamily.toTuraevColors := by sorry

end Turaev94
```

### KirbyInvariance.lean

量化所有手术对及其每一种颜色赋值，先断言存在保持核心与标架的几何着色投影。手术和与归一化函数均满足取向无关性。归一化函数在环境同痕、广义 Kirby 1 移动、分离的 −1 移动和手柄滑移生成的等价关系上恒定。流形分类的逆向属于第二期。

导出名为 `Turaev94.ModularCategory.exists_unique_kirby_invariant`。文件 SHA-256 为 `5405effd73fdca08385b1f5205f6af3f2060ad0e045a241cfc691935442ec021`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation

/-!
# Invariance of the normalized surgery evaluation on geometric pairs
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory KirbyCalculus TauCeti

theorem ModularCategory.exists_unique_kirby_invariant {K C I : Type*} [CommRing K]
    [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
    [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (rank : F.RankChoice) :
    ∃ D Δ : Kˣ, D.val = rank.D ∧ Δ.val = F.anomaly ∧
      (∀ (m : ℕ) (P : SurgeryPair C m) (c : Fin m → I),
        Nonempty (ColoredSurgeryProjection P (F.obj ∘ c))) ∧
      (∀ (m : ℕ) (P Q : SurgeryPair C m), SameUnorientedPresentation P Q →
        ∀ (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
          (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)),
          ColoredSurgeryProjection.kirbySum F.toTuraevFamily.toTuraevColors p =
            ColoredSurgeryProjection.kirbySum F.toTuraevFamily.toTuraevColors q) ∧
      ∃! tau : (Σ m, SurgeryPair C m) → K,
        (∀ (m : ℕ) (P : SurgeryPair C m)
          (d : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c)),
          tau ⟨m, P⟩ =
            ((Δ ^ P.link.signature * D ^ (-P.link.signature - (m : ℤ) - 1) : Kˣ) : K) *
              ColoredSurgeryProjection.kirbySum F.toTuraevFamily.toTuraevColors d) ∧
        (∀ m (P Q : SurgeryPair C m), SameUnorientedPresentation P Q → tau ⟨m,P⟩ = tau ⟨m,Q⟩) ∧
        ∀ P Q, KirbyEquivalent P Q → tau P = tau Q := by sorry

end Turaev94
```

### ModularGroup.lean

归一化矩阵由 D⁻¹S 和对角逆扭转确定，保留 J、Δ、归一化的三次关系以及真正定义在 SL(2,ℤ) 上的唯一射影表示。

导出名为 `Turaev94.ModularCategory.exists_projective_representation`。文件 SHA-256 为 `e1f3e18f3b0f63e375a374f85df759b25c8e4e1be80290e5f3b6950c11d4b0e9`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# The projective modular-group action of Turaev II.3.8–3.9
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti
open scoped MatrixGroups

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

theorem ModularCategory.exists_projective_representation [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (rank : F.RankChoice) :
    ∃ (D Δ : Kˣ) (s t : Matrix.GeneralLinearGroup I K),
      D.val = rank.D ∧ Δ.val = F.anomaly ∧
      F.hopfLinkMatrix ^ 2 = (D.val ^ 2) • F.dualityMatrix ∧
      (Δ.val * D.inv ^ 2) • (F.hopfLinkMatrix * F.twistMatrix 1 * F.hopfLinkMatrix) =
        F.twistMatrix (-1) * F.hopfLinkMatrix * F.dualityMatrix * F.twistMatrix (-1) ∧
      s.val = D.inv • F.hopfLinkMatrix ∧ t.val = F.twistMatrix (-1) ∧
      s ^ 4 = 1 ∧ (t.val * s.val) ^ 3 = (Δ.val * D.inv) • s.val ^ 2 ∧
      ∃! ρ : SL(2, ℤ) →* Matrix.ProjGenLinGroup I K,
        ρ ModularGroup.S = Matrix.ProjGenLinGroup.mk s ∧
        ρ ModularGroup.T = Matrix.ProjGenLinGroup.mk t := by sorry

end Turaev94
```

### ModularSemisimpleVerlinde.lean

半单颜色指标可为无限集。每一个张量积的维数向量有有限支集。对每个 r 推出维数单位，再给出与 S 的乘法恒等式。

导出名为 `Turaev94.SemisimpleCategory.verlinde_moore_seiberg`。文件 SHA-256 为 `bd8c9a9e1d7b4c9cbb9acdd325085385255441155cf07fb3a8e61d8b1563b380`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Multiplicity

/-!
# The Verlinde–Moore–Seiberg formula of Turaev II.4.5.1
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

theorem SemisimpleCategory.verlinde_moore_seiberg (F : SemisimpleCategory K C I) :
    ∃ d : I → Kˣ, (∀ r, (d r).val = F.colorDim r) ∧
      ∀ i j r, (F.dimensionVector (F.obj i ⊗ F.obj j)).sum (fun k a ↦ a * F.hopfLinkMatrix k r) =
        (d r).inv * F.hopfLinkMatrix i r * F.hopfLinkMatrix j r := by sorry

end Turaev94
```

### ModularVerlinde.lean

计算 Hom(Vₖ,Vᵢ⊗Vⱼ) 作为有限投射模的迹维数。系数使用全局维数的逆元，允许基环中没有其平方根。

导出名为 `Turaev94.ModularCategory.verlinde`。文件 SHA-256 为 `a3c058772951ca623c8943d170acd26894a49edc070f9f2c8f7d72561c325343`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Multiplicity

/-!
# The modular multiplicity formula of Turaev II.4.5.2
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

theorem ModularCategory.verlinde [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) :
    ∃ (G : Kˣ) (d : I → Kˣ), G.val = F.globalDimension ∧ (∀ r, (d r).val = F.colorDim r) ∧
      ∀ i j k, let M := F.MultiplicityModule i j k
        ∃ (_ : Module.Finite K M) (_ : Module.Projective K M),
          moduleDim K M = G.inv * ∑ r,
            (d r).inv * F.hopfLinkMatrix i r * F.hopfLinkMatrix j r *
              F.hopfLinkMatrix (F.dual k) r := by sorry

end Turaev94
```

### HopfYangBaxter.lean

仅从泛 R 矩阵的三个公理推出三腿张量中的量子 Yang–Baxter 方程。

导出名为 `Turaev94.QuasitriangularHopfAlgebra.yang_baxter`。文件 SHA-256 为 `1a469fd4dfd766dd6cb0acedcb3b903be30f11a36bcb88f7ba9349b3799da96a`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Basic

/-!
# The universal quantum Yang–Baxter equation
-/

@[expose] public section

namespace Turaev94

theorem QuasitriangularHopfAlgebra.yang_baxter {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (Q : QuasitriangularHopfAlgebra K A) :
    let r := Q.rMatrix.val
    TensorLeg.leg12 K A r * TensorLeg.leg13 K A r * TensorLeg.leg23 K A r =
      TensorLeg.leg23 K A r * TensorLeg.leg13 K A r * TensorLeg.leg12 K A r := by sorry

end Turaev94
```

### HopfDrinfeld.lean

同一个可逆元等于 Drinfeld 元 u，满足余乘法及 S² 的共轭公式，并推出对极 S 的双射性。

导出名为 `Turaev94.QuasitriangularHopfAlgebra.exists_drinfeldUnit`。文件 SHA-256 为 `29a4bac4c35257c573be3f4250dfb0a620c34b93ca3bce328244b924bc50bc94`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Basic

/-!
# The Drinfeld unit and the antipode
-/

@[expose] public section

namespace Turaev94

open scoped TensorProduct

theorem QuasitriangularHopfAlgebra.exists_drinfeldUnit {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (Q : QuasitriangularHopfAlgebra K A) :
    ∃ u : Aˣ, u.val = Q.drinfeldElement ∧
      Coalgebra.comul u.val * (TensorLeg.flip K A Q.rMatrix.val * Q.rMatrix.val) =
        u.val ⊗ₜ[K] u.val ∧
      (∀ a : A, HopfAlgebra.antipode K (HopfAlgebra.antipode K a) = u.val * a * u.inv) ∧
      Function.Bijective (HopfAlgebra.antipode K : A →ₗ[K] A) := by sorry

end Turaev94
```

### HopfRepRibbon.lean

在任意交换环上的有限投射表示范畴中同时固定编织、扭转和对偶求值。对任意 A-线性自态射比较范畴迹与 uv 加权的投射模迹。

导出名为 `Turaev94.RibbonHopfAlgebra.exists_ribbon_rep`。文件 SHA-256 为 `5bc04658bca95338af81c75290cd2da44bbcff7e65a847505d3717dbecda87ab`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonCategories.Basic
public import Turaev94.RibbonHopf.Basic
public import Turaev94.RibbonHopf.Representation

/-!
# The ribbon category of finite projective representations
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

theorem RibbonHopfAlgebra.exists_ribbon_rep {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (H : RibbonHopfAlgebra K A) :
    let C := FiniteProjectiveRep K A
    ∃ (_ : BraidedCategory C) (_ : RigidCategory C) (_ : BalancedCategory C)
      (_ : RibbonCategory C),
      (∀ (X Y : C) (x : X) (y : Y),
        tensorEquiv K A Y X ((β_ X Y).hom.hom.hom (tmul K A x y)) =
          TensorProduct.comm K X Y
            (tensorPairAction K A X Y H.rMatrix.val (x ⊗ₜ[K] y))) ∧
      (∀ (X : C) (x : X), (BalancedCategory.twist.hom.app X).hom.hom x = H.universalTwist.val • x) ∧
      (∀ X : C, ∃ d : (Xᘁ : C) ≃ₗ[A] Dual K A X,
        ∀ (φ : (Xᘁ : C)) (x : X), trivialEquiv K A ((ε_ X Xᘁ).hom.hom (tmul K A φ x)) =
          dualEquiv K A X (d φ) x) ∧
      ∀ (X : C) (f : X ⟶ X), ribbonTrace f =
        H.quantumTrace f.hom.hom • 𝟙 (𝟙_ C) := by sorry

end Turaev94
```

### HopfQuasimodular.lean

取完整可忽略理想的幺半商。商函子保持辫、扭转、求值和余求值，模颜色就是原颜色的像。在非平凡基环上推出同构颜色的指标相等。

导出名为 `Turaev94.QuasimodularCategory.exists_modular_quotient`。文件 SHA-256 为 `b4fac6b6b63ec921a99b89517c3986f6ce032b17da82698ffbdf00d1d71878a5`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Quasimodular
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient

/-!
# Purification of a quasimodular category
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti

theorem QuasimodularCategory.exists_modular_quotient {K C I : Type*} [CommRing K] [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
    [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
    [Fintype I] [DecidableEq I] (Q : QuasimodularCategory K C I) :
    ∃ J : MonoidalIdeal C, J.toMorphismIdeal = negligibleIdeal C ∧
      ∃ (_ : BraidedCategory (MonoidalQuotient J)) (_ : RigidCategory (MonoidalQuotient J))
        (_ : BalancedCategory (MonoidalQuotient J)) (_ : RibbonCategory (MonoidalQuotient J)),
      let π := toMonoidalQuotient J
      (∀ X Y : C, π.map (β_ X Y).hom = (β_ (π.obj X) (π.obj Y)).hom) ∧
      (∀ X : C, π.map (BalancedCategory.twist.hom.app X) = BalancedCategory.twist.hom.app (π.obj X)) ∧
      (∀ X : C, ∃ e : (π.obj X)ᘁ ≅ π.obj Xᘁ,
        e.hom ▷ π.obj X ≫ π.map (ε_ X Xᘁ) = ε_ (π.obj X) (π.obj X)ᘁ ∧
        π.map (η_ X Xᘁ) ≫ π.obj X ◁ e.inv = η_ (π.obj X) (π.obj X)ᘁ) ∧
      ∃ F : ModularCategory K (MonoidalQuotient J) I,
        (∀ i, F.obj i = π.obj (Q.obj i)) ∧ F.unitColor = Q.unitColor ∧ F.dual = Q.dual ∧
        (Nontrivial K → ∀ i j, Nonempty (F.obj i ≅ F.obj j) → i = j) := by sorry

end Turaev94
```

### HopfModular.lean

在固定的准支配有限投射表示全子范畴上建立准模结构，颜色就是指定表示。此结论可作为 XI.4.3.2 的输入，给出模 Hopf 代数的净化。

导出名为 `Turaev94.ModularHopfAlgebra.exists_quasimodular_rep`。文件 SHA-256 为 `ea6d8683fbe88922414ab274bbb3df56a79c61f8a0ec1b1db71dc81413ec9039`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Purification

/-!
# The quasidominated representations of a modular Hopf algebra
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

theorem ModularHopfAlgebra.exists_quasimodular_rep {K A I : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] [Fintype I] [DecidableEq I] {H : RibbonHopfAlgebra K A}
    (D : ModularHopfAlgebra H I) :
    ∃ (_ : D.quasidominatedObjects.IsMonoidal),
      let C := D.QuasidominatedRep
      ∃ (_ : BraidedCategory C) (_ : RigidCategory C) (_ : BalancedCategory C) (_ : RibbonCategory C),
      (∀ (X Y : C) (x : X.obj) (y : Y.obj),
        tensorEquiv K A Y.obj X.obj ((β_ X Y).hom.hom.hom.hom (tmul K A x y)) =
          TensorProduct.comm K X.obj Y.obj
            (tensorPairAction K A X.obj Y.obj H.rMatrix.val (x ⊗ₜ[K] y))) ∧
      (∀ (X : C) (x : X.obj), (BalancedCategory.twist.hom.app X).hom.hom.hom x =
        H.universalTwist.val • x) ∧
      (∀ X : C, ∃ e : (Xᘁ : C).obj ≃ₗ[A] Dual K A X.obj,
        ∀ (φ : (Xᘁ : C).obj) (x : X.obj),
          trivialEquiv K A ((ε_ X Xᘁ).hom.hom.hom (tmul K A φ x)) = dualEquiv K A X.obj (e φ) x) ∧
      ∃ Q : QuasimodularCategory K C I,
        (∀ i, Q.obj i = D.color i) ∧ Q.unitColor = D.unitColor := by sorry

end Turaev94
```
