# Phase 1 主定理作者审批单

**状态为待审批。** 八个候选分别在 Lean `v4.36.0-rc2` 中通过精化，也在合并探针中通过。每个代码块是可单独编译的一份完整文件。末行换行计入 SHA-256。八个临时证明在合并探针产生八条预期警告，单文件各一条。定义库另行零占位编译。作者批准、登记与证明分别进行。

数学基线为 [paper_v2.tex](../sources/paper_v2.tex)，SHA-256 为 `6da24e626bdffd815cc066e11dc20e916ca97144e7c16f3b824440be4dfe4001`。记号表的 SHA-256 为 `cfd44e41f2a8246154fc8fee71233941ed14aa628ee44602315c53a0b5c92e04`。下文行号均指该版源稿。模矩阵立方、环上 Verlinde 和尖点 Gauss 的精确公式另据作者指定范围和本地 RT 路线图 §1.4、§3.2–3.3。

## 作者需确认的数学约定

- **第 4 项的基环。** XI.5.1 的模简单性要求每个 A-线性自同态都是标量。取零环、两个颜色标签及同一个零模时，这一要求与四项模 Hopf 公理都成立，矩阵行列式也是单位。要求商范畴中两个标签对应不同构的对象会产生矛盾。审批稿仅在此定理加 `[Nontrivial K]`。Turaev II.1.4 从可逆矩阵不能有重复行推出代表互不同构，其论证正好用到此约定。一般交换环仍是 Hopf 数据、范畴颜色和量子迹的定义域。[Turaev II.1.4](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/turaev5.pdf#page=88) · [XI.4–5](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/turaev5.pdf#page=519)
- **第 6 项的滑移载体。** 剪开后沿环携带 X 的局部公式在同一边界 Hom 中成立才可重新闭合。整矩阵合同和剪开求值在这个代数模型中显式给出，故第 6 项作为**代数 Kirby 色滑移与矩阵归一化引理**审批。生产入口 `framedBraidSurgeryValue` 已从同一带框辫词计算链矩阵和范畴闭包和，并证明所得矩阵为实 Hermitian 矩阵；辫/链图表示层的组合 handle-slide（Fenn–Rourke）等价及光滑流形 Kirby 逆定理留归二期 `KirbyCalculus` 模块。
- **归一化的可逆性。** 生产定义 `surgeryValue` 接受负 Gauss 和与所选秩的单位证明。第 6 项从 `IsModular` 与秩选择产生两项见证。取得该数学结果后方可提供只接受模性与秩选择的公共入口。
- **表示的载体。** 第 3 项逐字对应稿中有限维表示。第 4 项使用一般交换环上有限生成投射模及其张量积。对于非自由投射模，量子迹由对偶收缩给出。其自由特例使用普通矩阵迹。[Turaev XI.1.3](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/turaev5.pdf#page=507)
- **第 5、8 项的一期扩展公式。** 除 [paper_v2.tex](../sources/paper_v2.tex) 正文外，第 5 项的两条模群立方恒等式与交换环投射模 Verlinde 公式、第 8 项归一化阿贝尔 3-上链带框辫词求值与尖点 Gauss 和恒等式，作为作者指定的一期范围一并纳入审批。
- **可忽略对象的严格量化。** [paper_v2.tex](../sources/paper_v2.tex) 第 634 行的简述以“恒等态射属于可忽略理想（即对全体自同态量子迹皆为零）”为准；Lean 定义 `IsNegligibleObj` 与 `isNegligibleModule` 已严格按 [T94, XI.4.1 / XI.5.1] 对全体逆向态射/自同态量化。

## 1. Yang–Baxter 方程

源稿第 466–489 行。三条张量腿共同落在右括号张量积。正编织作用为 flip 在 R 之后，拟余交换性按第 473 行取 RΔ(a)=Δᵒᵖ(a)R。

候选文件 SHA-256 为 `a9689080e0696ae9605bae832d12099da349d6d5fdfa4ad5bfef8b5bc53253c0`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.RibbonHopf.Basic

/-!
# Universal Yang–Baxter equation
-/

@[expose] public section

namespace QuantumTopology

theorem QuasitriangularHopfAlgebra.yang_baxter {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (Q : QuasitriangularHopfAlgebra K A) :
    let r := Q.rMatrix.val
    TensorLeg.leg12 K A r * TensorLeg.leg13 K A r * TensorLeg.leg23 K A r =
      TensorLeg.leg23 K A r * TensorLeg.leg13 K A r * TensorLeg.leg12 K A r := by sorry

end QuantumTopology
```

## 2. 双 antipode 的内共轭

源稿第 433–462，491–498 行。同一个单位 g 在量化 a 之前给出，其值必须等于 u v。逆元属于同一单位。

候选文件 SHA-256 为 `ade8f4f0ca6024b477d6e947e011bd74dfe9f97f2a9453526dee97bf5a0509f3`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.RibbonHopf.Basic

/-!
# The pivotal element and the square of the antipode
-/

@[expose] public section

namespace QuantumTopology

theorem RibbonHopfAlgebra.antipode_sq_eq_conjugation {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (H : RibbonHopfAlgebra K A) :
    ∃ g : Aˣ, g.val = H.pivotalElement ∧ ∀ a : A,
      HopfAlgebra.antipode K (HopfAlgebra.antipode K a) = g.val * a * g.inv := by sorry

end QuantumTopology
```

## 3. 有限维表示的丝带结构与迹

源稿第 384–405，466–526 行。采用域上的原生 FiniteHopfModuleCat 和它的 coproduct 张量积。antipode 双射在结论中产生。正编织、扭转的作用和单位对象上的迹均给出逐点等式。有限投射模上的量子迹及自由情形与 LinearMap.trace 的一致性已在基础层证明。

候选文件 SHA-256 为 `5471f3413b574b69ad2b43abfdccbc0859d534011d70e8a6e436445f2721a574`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.RibbonHopf.Basic
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon

/-!
# Ribbon trace on finite-dimensional representations
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct

theorem RibbonHopfAlgebra.exists_rep_ribbon_trace {k A : Type*} [Field k] [Ring A]
    [HopfAlgebra k A] (H : RibbonHopfAlgebra k A) :
    ∃ hS : Function.Bijective (HopfAlgebra.antipode k : A →ₗ[k] A),
    letI := FiniteHopfModuleCat.rigidCategory hS
    ∃ (_ : BraidedCategory (FiniteHopfModuleCat k A))
      (_ : BalancedCategory (FiniteHopfModuleCat k A))
      (_ : RibbonCategory (FiniteHopfModuleCat k A)),
    letI := pivotalOfBalanced (FiniteHopfModuleCat k A)
    letI := sphericalCategory_pivotalOfBalanced (C := FiniteHopfModuleCat k A)
    (∀ (X Y : FiniteHopfModuleCat k A) (x : X) (y : Y),
      BialgebraModule.tensorEquiv k A Y X
        ((β_ X Y).hom.hom.hom (BialgebraModule.tmul k A x y)) =
      TensorProduct.comm k X Y (BialgebraModule.tensorPairAction k A X Y H.rMatrix.val
        (x ⊗ₜ[k] y))) ∧
    (∀ (X : FiniteHopfModuleCat k A) (x : X),
      (BalancedCategory.twist.hom.app X).hom.hom x = H.universalTwist.val • x) ∧
    ∀ (X : FiniteHopfModuleCat k A) (f : X ⟶ X),
      TauCeti.trace f =
        H.quantumTrace (Algebra.lsmul k k X) (f.hom.hom.restrictScalars k) •
          𝟙 (𝟙_ (FiniteHopfModuleCat k A)) := by sorry

end QuantumTopology
```

## 4. 准支配表示的 purification

源稿第 625–655 行。输入包含 XI.5.1 的标量简单性，以及原文四项公理。颜色准支配定义使用恒等态射减去有限颜色分解后的迹根。结论固定余单位作用、余乘法作用、R 编织与 v 扭转，并指定张量理想的底层双边理想。商上的颜色逐项等于原颜色的商像。请专项裁定 [Nontrivial K]，其理由见下。

候选文件 SHA-256 为 `e46128b842ac3c9e490887c58ad55cd3feb0f8c8b821a931b844ec15bab55652`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ModularCategory.Basic
public import QuantumTopology.RibbonHopf.Quasidominated
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient

/-!
# Purification of quasidominated representations
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct ModuleCat.Algebra

theorem ModularHopfDatum.exists_purification {K A I : Type*} [CommRing K] [Nontrivial K]
    [Ring A] [HopfAlgebra K A] [Fintype I] [DecidableEq I]
    {H : RibbonHopfAlgebra K A} (D : ModularHopfDatum H I) :
    let T := D.QuasidominatedRep
    let U := D.forgetToBase
    ∃ (_ : MonoidalCategory T) (_ : MonoidalPreadditive T) (_ : MonoidalLinear K T)
      (_ : U.Monoidal) (_ : BraidedCategory T) (_ : RigidCategory T) (_ : BalancedCategory T)
      (_ : RibbonCategory T),
    (∀ (a : A) (r : K), Algebra.lsmul K K (𝟙_ T : T).val.carrier a ((Functor.LaxMonoidal.ε U).hom r) =
      (Functor.LaxMonoidal.ε U).hom (Coalgebra.counit (R := K) a * r)) ∧
    (∀ (X Y : T) (a : A) (t : X.val.carrier ⊗[K] Y.val.carrier),
      Algebra.lsmul K K (X ⊗ Y : T).val.carrier a ((Functor.LaxMonoidal.μ U X Y).hom t) = (Functor.LaxMonoidal.μ U X Y).hom
        (BialgebraModule.tensorAction K A X.val.carrier Y.val.carrier a t)) ∧
    (∀ (X Y : T) (t : X.val.carrier ⊗[K] Y.val.carrier),
      (U.map (β_ X Y).hom).hom ((Functor.LaxMonoidal.μ U X Y).hom t) =
        (Functor.LaxMonoidal.μ U Y X).hom (TensorProduct.comm K X.val.carrier Y.val.carrier
          (BialgebraModule.tensorPairAction K A X.val.carrier Y.val.carrier H.rMatrix.val t))) ∧
    (∀ (X : T) (x : X.val.carrier), (BalancedCategory.twist.hom.app X).hom.hom x =
      H.universalTwist.val • x) ∧
    ∃ J : MonoidalIdeal T, J.toMorphismIdeal = negligibleIdeal T ∧
      ∃ (_ : BraidedCategory (MonoidalQuotient J)) (_ : RigidCategory (MonoidalQuotient J))
        (_ : BalancedCategory (MonoidalQuotient J)) (_ : RibbonCategory (MonoidalQuotient J)),
      let π := toMonoidalQuotient J
      (∀ X Y : T, π.map (β_ X Y).hom = (β_ (π.obj X) (π.obj Y)).hom) ∧
      (∀ X : T, π.map (BalancedCategory.twist.hom.app X) =
        BalancedCategory.twist.hom.app (π.obj X)) ∧
      ∃ F : TuraevFamily K (MonoidalQuotient J) I,
        (∀ i, F.obj i = π.obj (D.color i)) ∧ F.IsModular := by sorry

end QuantumTopology
```

## 5. 模矩阵、Gauss 和与 Verlinde 公式

源稿第 553–581，583–599 行。矩阵、秩和负 Gauss 和按源稿定义。两条立方关系与投射 Verlinde 是作者指定的一期扩展，具体式见前序 RT 路线图 §1.4。G 和所有颜色维数的单位提升在结论中给出。重数空间在交换环上为有限投射模，右侧对应其恒等映射的投射迹。

候选文件 SHA-256 为 `e903b3e6cd446fd7af393ffc329982d2888cfff6ad3c3ced08953147f3f76e7a`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ModularCategory.Basic
public import TauCeti.LinearAlgebra.Trace.Projective

/-!
# Modular matrices, Gauss sums and the Verlinde transform
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory TauCeti

theorem TuraevFamily.modular_identities {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
    [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
    [Fintype I] [DecidableEq I]
    (F : TuraevFamily K C I) (h : F.IsModular) :
    F.hopfLinkMatrix ^ 2 = F.globalDimension • F.dualityMatrix ∧
    F.framedUnknotSum 1 * F.framedUnknotSum (-1) = F.globalDimension ∧
    (F.hopfLinkMatrix * F.twistMatrix 1) ^ 3 =
      (F.framedUnknotSum 1 * F.globalDimension) • (1 : Matrix I I K) ∧
    (F.hopfLinkMatrix * F.twistMatrix (-1)) ^ 3 =
      F.framedUnknotSum (-1) • F.hopfLinkMatrix ^ 2 ∧
    ∃ (G : Kˣ) (d : I → Kˣ), G.val = F.globalDimension ∧
      (∀ r, (d r).val = F.colorDim r) ∧ ∀ i j k,
      let M := F.obj k ⟶ F.obj i ⊗ F.obj j
      ∃ (_ : Module.Finite K M) (_ : Module.Projective K M),
        LinearMap.projectiveTrace K M LinearMap.id = G.inv * ∑ r,
          F.hopfLinkMatrix i r * F.hopfLinkMatrix j r *
          F.hopfLinkMatrix (F.dual k) r * (d r).inv := by sorry

end QuantumTopology
```

## 6. Kirby 色滑移与 Kirby I、II 归一化

源稿第 100–117，583–618 行。第一项在同一边界 Hom 比较剪开 Kirby 色环的偏迹与携带平行 X 股的偏迹。第二项使用同一对归一化单位。Kirby I 从每个颜色的扭转和维数重新求和。Kirby II 用整系数初等合同变换，对局部偏迹恒等式施加任意线性闭合，两端均重新计算实签名。

候选文件 SHA-256 为 `b921492ac759ec2955f4544dabaefd98dfe33eb00c264d0633c21ababe5f289c`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ReshetikhinTuraev.KirbyColor
public import QuantumTopology.ReshetikhinTuraev.KirbyMatrix

/-!
# Kirby color sliding and normalized surgery moves
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory TauCeti

theorem TuraevFamily.surgeryInvariant_kirby_moves {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
    [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
    [Fintype I] [DecidableEq I]
    (F : TuraevFamily K C I) (h : F.IsModular) :
    (∀ {Y Z : C} (t : tensorLeft Y ⟶ tensorLeft Z) (X : C),
      F.cabledKirbyClosure t X = F.kirbyClosure t ▷ X) ∧
    ∀ R : F.RankChoice, ∃ (Δ D : Kˣ), Δ.val = F.framedUnknotSum (-1) ∧ D.val = R.D ∧
      (∀ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (hB : (B.map ((↑) : ℤ → ℝ)).IsHermitian)
        (ε : ℤˣ) (eval : (Fin m → I) → K),
      ∃ hB' : ((blowUpMatrix B ε).map ((↑) : ℤ → ℝ)).IsHermitian,
        surgeryInvariant Δ D (blowUpMatrix B ε) hB'
          (weightedSum F.colorDim fun color ↦
            ((F.twistUnit (color 0) ^ ε.val : Kˣ) : K) * F.colorDim (color 0) *
              eval (fun r ↦ color r.succ)) =
        surgeryInvariant Δ D B hB (weightedSum F.colorDim eval)) ∧
      ∀ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (hB : (B.map ((↑) : ℤ → ℝ)).IsHermitian)
        (moving stationary : Fin m) (hne : moving ≠ stationary) (ε : ℤˣ),
      let B' := slideMatrix B moving stationary hne ε
      ∃ hB' : (B'.map ((↑) : ℤ → ℝ)).IsHermitian,
        ∀ {Y Z : C} (X : C) (t : tensorLeft Y ⟶ tensorLeft Z)
          (close : (Y ⊗ X ⟶ Z ⊗ X) →ₗ[K] K),
        surgeryInvariant Δ D B' hB' (close (F.cabledKirbyClosure t X)) =
          surgeryInvariant Δ D B hB (close (F.kirbyClosure t ▷ X)) := by sorry

end QuantumTopology
```

## 7. 带框辫闭包与 Markov 关系

源稿第 60–66，332–365，528–545，583–596 行。范畴求值实际遍历辫词。正字母使用正编织，负字母使用交换对象后的逆编织。每个闭包轨道只计算自己的自交数，按绝对框与自交数之差插入扭转。原生 FramedMarkovEquiv 运输分量与框。它的载体从一股起，定义层还包括零股空链。

候选文件 SHA-256 为 `6961db08a6ea79c31f7a5237e3c1e4792ca3650a437dd2e11e2d0635df91e9e6`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ReshetikhinTuraev.ColoredBraid
public import TauCeti.KnotTheory.Markov.Framed

/-!
# Framed Markov invariance of the categorical closure sum
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory TauCeti

theorem TuraevFamily.framedBraidSum_eq_of_markov {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
    [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
    [Fintype I]
    (F : TuraevFamily K C I) {n m : ℕ}
    (w : BraidWord (n + 1)) (v : BraidWord (m + 1))
    (f : ClosureComponent (n := n + 1) w → ℤ) (g : ClosureComponent (n := m + 1) v → ℤ)
    (h : FramedMarkovEquiv ⟨⟨n, BraidWord.toBraid (n := n + 1) w⟩, f⟩
      ⟨⟨m, BraidWord.toBraid (n := m + 1) v⟩, g⟩) :
    F.framedBraidSum (n := n + 1) w f = F.framedBraidSum (n := m + 1) v g := by sorry

end QuantumTopology
```

## 8. 尖点辫闭包的 Gauss 和

源稿第 60–66，528–540，583–605 行。尖点公式是一期开出的计算目标，源稿上述行定义框、颜色加权和与 linking matrix，完整求和式见前序路线图 §3.2–3.3。正负字母作用来自归一化 abelian 3-cocycle，两个不同分量的混合交叉符号和除以二给出 linking number。分量枚举显式绑定，同一辫词产生公式两端。

候选文件 SHA-256 为 `9c742cadf8830640e6a03bfa576ec4f512bbe872a842ca23a95ab13603b44457`。

```lean
/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ReshetikhinTuraev.PointedBraid

/-!
# The pointed framed braid Gauss sum
-/

@[expose] public section

namespace QuantumTopology

open TauCeti

theorem braidClosureSum_eq_pointedGaussSum {K A : Type*} [CommRing K] [AddCommGroup A]
    [Fintype A] (c : AbelianCocycle A K) {n m : ℕ} (w : BraidWord n)
    (e : Fin m ≃ ClosureComponent (n := n) w) (f : ClosureComponent (n := n) w → ℤ) :
    braidClosureSum (n := n) w f (fun _ ↦ 1) (fun a ↦ c.crossing a a)
      (pointedBraidTrace (n := n) c w) =
    pointedGaussSum (fun a ↦ c.crossing a a) (braidLinkingMatrix (n := n) w e f) := by sorry

end QuantumTopology
```
