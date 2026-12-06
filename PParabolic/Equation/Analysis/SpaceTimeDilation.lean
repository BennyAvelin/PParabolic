/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Scaling.Equation
public import PParabolic.Supersolutions.Comparison.IntrinsicTransport
public import PParabolic.Perron.Perron
public import PParabolic.Perron.API.IsRegularBoundaryPoint
public import PParabolic.Boundary.API.IsTraditionalBarrier
import Mathlib.Tactic

/-! BB26 time dilation at fixed spatial scale, reduced to the native affine
weak-equation transport.

The potential, Perron, regularity, and traditional-barrier interfaces below
adapt donor commit `e0a0e55b3934b70929110985784dc407477af8d3`,
`formal/SodaCan/Scaling/SpaceTimePotential/Assembly.lean`:
`superparabolic_spaceTimeDilation_bb26_iff`,
`upperPerron_spaceTimeDilation_bb26`,
`isRegular_spaceTimeDilation_bb26_iff`, and
`traditionalBarrier_spaceTimeDilation_bb26`. The adaptations use the native
`PParabolic.IsSuperparabolic`, `PParabolic.upperPerronClass`,
`PParabolic.IsRegularBoundaryPoint`, and
`PParabolic.IsTraditionalBarrier` carriers. -/

@[expose] public section

noncomputable section

namespace PParabolic.Equation.Analysis

/-- The time coordinate in the BB26 dilation with spatial factor one. -/
def bb26TimeDilation {n : ℕ} (b : ℝ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Space n × ℝ := (z.1, b * z.2)

/-- The nonquadratic amplitude for the BB26 dilation with spatial factor one. -/
def bb26TimeAmplitude (p : PParabolic.Exponent) (_hp : p.val ≠ 2)
    (b : ℝ) : ℝ := b ^ (1 / (p.val - 2))

theorem bb26TimeAmplitude_pos (p : PParabolic.Exponent) (hp : p.val ≠ 2)
    {b : ℝ} (hb : 0 < b) : 0 < bb26TimeAmplitude p hp b :=
  Real.rpow_pos_of_pos hb _

theorem bb26TimeAmplitude_balance (p : PParabolic.Exponent) (hp : p.val ≠ 2)
    {b : ℝ} (hb : 0 < b) :
    bb26TimeAmplitude p hp b ^ (p.val - 2) = b := by
  rw [bb26TimeAmplitude, ← Real.rpow_mul hb.le]
  field_simp [sub_ne_zero.mpr hp]
  simp

/-- A local weak solution transports under the exact BB26 time dilation and
amplitude. The target cylinder has the time endpoints divided by `b`. -/
theorem localWeakSolution_bb26TimeDilation {n : ℕ} (p : PParabolic.Exponent)
    (hp : p.val ≠ 2) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {s t b : ℝ} (_hst : s < t) (hb : 0 < b)
    {u : PParabolic.Space n × ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D s t u g) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D (s / b) (t / b)
      (fun z => bb26TimeAmplitude p hp b * u (bb26TimeDilation b z))
      (fun z => bb26TimeAmplitude p hp b • g (bb26TimeDilation b z)) := by
  let A := bb26TimeAmplitude p hp b
  have hA : 0 < A := bb26TimeAmplitude_pos p hp hb
  have hscale : b * (A⁻¹) ^ (p.val - 2) / (1 : ℝ) ^ p.val = 1 := by
    have hpow : (A⁻¹) ^ (p.val - 2) = (A ^ (p.val - 2))⁻¹ := by
      rw [← Real.rpow_neg_one A, ← Real.rpow_mul hA.le]
      rw [show (-1 : ℝ) * (p.val - 2) = -(p.val - 2) by ring]
      exact Real.rpow_neg hA.le _
    calc
      b * (A⁻¹) ^ (p.val - 2) / (1 : ℝ) ^ p.val =
          b * (A ^ (p.val - 2))⁻¹ := by simp [hpow]
      _ = 1 := by rw [bb26TimeAmplitude_balance p hp hb]; exact mul_inv_cancel₀ hb.ne'
  have hscaled := PParabolic.Equation.Internal.LocalEnergy.Scaling.isLocalWeakSolution_scaled
    hD h (0 : PParabolic.Space n) 0 (by norm_num : (0 : ℝ) < 1) hb
    (inv_pos.mpr hA) hscale
  have hvalue :
      PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue
        (0 : PParabolic.Space n) 0 1 b A⁻¹ u =
      fun z => A * u (bb26TimeDilation b z) := by
    funext z
    simp [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
      bb26TimeDilation, A]
  have hgradient :
      PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
        (0 : PParabolic.Space n) 0 1 b A⁻¹ g =
      fun z => A • g (bb26TimeDilation b z) := by
    funext z
    simp [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient,
      bb26TimeDilation, A, div_eq_mul_inv]
  simpa only [one_smul, zero_add, sub_zero, Set.preimage_id', hvalue, hgradient, A]
    using hscaled

#print axioms bb26TimeAmplitude_balance
#print axioms localWeakSolution_bb26TimeDilation

end PParabolic.Equation.Analysis
namespace Wiener.Comparison
open Set

private def withTopOrderIso {α β : Type} [Preorder α] [Preorder β]
    (e : α ≃o β) : WithTop α ≃o WithTop β where
  toFun := WithTop.map e
  invFun := WithTop.map e.symm
  left_inv := by
    intro x
    cases x <;> simp
  right_inv := by
    intro x
    cases x <;> simp
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp

private def withBotOrderIso {α β : Type} [Preorder α] [Preorder β]
    (e : α ≃o β) : WithBot α ≃o WithBot β where
  toFun := WithBot.map e
  invFun := WithBot.map e.symm
  left_inv := by
    intro x
    cases x <;> simp
  right_inv := by
    intro x
    cases x <;> simp
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp

private def erealScaleOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal :=
  withBotOrderIso (withTopOrderIso (OrderIso.mulLeft₀ c hc))

private theorem erealScaleOrderIso_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    erealScaleOrderIso c hc x = (c : EReal) * x := by
  have hcE : 0 < (c : EReal) := by exact_mod_cast hc
  cases x with
  | bot =>
    change (⊥ : EReal) = (c : EReal) * ⊥
    symm
    apply (EReal.mul_eq_bot (c : EReal) (⊥ : EReal)).2
    exact Or.inr (Or.inl ⟨hcE, rfl⟩)
  | coe x =>
    change ((c * x : ℝ) : EReal) = (c : EReal) * (x : EReal)
    exact (EReal.coe_mul c x).symm
  | top =>
    change (⊤ : EReal) = (c : EReal) * ⊤
    symm
    apply (EReal.mul_eq_top (c : EReal) (⊤ : EReal)).2
    exact Or.inr (Or.inr (Or.inr ⟨hcE, rfl⟩))

private theorem lowerSemicontinuousOn_orderIso_comp {α β : Type}
    [TopologicalSpace α] [Preorder β] {f : α → β} {s : Set α}
    (e : β ≃o β) (hf : LowerSemicontinuousOn f s) :
    LowerSemicontinuousOn (fun x => e (f x)) s := by
  intro x hx a ha
  have hstart : f x > e.symm a := by
    apply e.lt_iff_lt.1
    calc
      e (e.symm a) = a := e.apply_symm_apply a
      _ < e (f x) := ha
  filter_upwards [hf x hx (e.symm a) hstart] with y hy
  have hmap : e (e.symm a) < e (f y) := e.lt_iff_lt.2 hy
  simpa [e.apply_symm_apply a] using hmap

private theorem erealScaleOrderIso_apply_inv (c : ℝ) (hc : 0 < c) (x : EReal) :
    erealScaleOrderIso c hc ((c⁻¹ : ℝ) * x) = x := by
  have hcE : 0 < (c : EReal) := by exact_mod_cast hc
  have hci : 0 < (c⁻¹ : ℝ) := inv_pos.mpr hc
  have hciPosE : 0 < ((c⁻¹ : ℝ) : EReal) := by exact_mod_cast hci
  cases x with
  | bot =>
    rw [erealScaleOrderIso_apply c hc]
    have hinner : ((c⁻¹ : ℝ) : EReal) * ⊥ = ⊥ := by
      apply (EReal.mul_eq_bot _ _).2
      exact Or.inr (Or.inl ⟨hciPosE, rfl⟩)
    have houter : (c : EReal) * ⊥ = ⊥ := by
      apply (EReal.mul_eq_bot _ _).2
      exact Or.inr (Or.inl ⟨hcE, rfl⟩)
    rw [hinner, houter]
  | coe x =>
    rw [erealScaleOrderIso_apply c hc]
    rw [← EReal.coe_mul (c⁻¹) x, ← EReal.coe_mul c (c⁻¹ * x)]
    congr 1
    field_simp [hc.ne']
  | top =>
    rw [erealScaleOrderIso_apply c hc]
    have hinner : ((c⁻¹ : ℝ) : EReal) * ⊤ = ⊤ := by
      apply (EReal.mul_eq_top _ _).2
      exact Or.inr (Or.inr (Or.inr ⟨hciPosE, rfl⟩))
    have houter : (c : EReal) * ⊤ = ⊤ := by
      apply (EReal.mul_eq_top _ _).2
      exact Or.inr (Or.inr (Or.inr ⟨hcE, rfl⟩))
    rw [hinner, houter]

private theorem comparisonBox_isOpen {n : ℕ} (lo hi : PParabolic.Space n) (a c : ℝ) :
    IsOpen (PParabolic.Analysis.Comparison.comparisonBox lo hi a c) := by
  change IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a c)
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo

private theorem intrinsic_superparabolic_transport_forward {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r)
    (u : PParabolic.Space n × ℝ → EReal)
    (hu : PParabolic.IsSuperparabolic p U u) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    PParabolic.IsSuperparabolic p (T ⁻¹' U)
      (fun z => ((q⁻¹ : ℝ) : EReal) * u (T z)) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  let eT := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
  let g : PParabolic.Space n × ℝ → EReal := fun z => ((q⁻¹ : ℝ) : EReal) * u (T z)
  change LowerSemicontinuousOn u U ∧
    (∀ z ∈ U, u z ≠ ⊥) ∧
    U ⊆ closure {z | z ∈ U ∧ u z ≠ ⊤} ∧
    (∀ (lo hi : PParabolic.Space n) (a c : ℝ), (∀ i, lo i < hi i) → a < c →
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a c) ⊆ U →
      ∀ h : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a c)) →
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi a c) h →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a c, (h z : EReal) ≤ u z) →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi a c, (h z : EReal) ≤ u z) at hu
  rcases hu with ⟨hls, hbot, hfinite, hcompare⟩
  have hTmaps : Set.MapsTo T V U := by
    intro z hz
    exact hz
  have hpullLSC : LowerSemicontinuousOn (fun z => u (T z)) V :=
    hls.comp eT.continuous.continuousOn hTmaps
  have hcoef : 0 < q⁻¹ := inv_pos.mpr hq
  let eScale := erealScaleOrderIso (q⁻¹) hcoef
  have hscaleFun : (fun z => eScale (u (T z))) = g := by
    funext z
    exact erealScaleOrderIso_apply (q⁻¹) hcoef (u (T z))
  have hls' : LowerSemicontinuousOn g V := by
    simpa only [← hscaleFun] using lowerSemicontinuousOn_orderIso_comp eScale hpullLSC
  have hnotBot (z : PParabolic.Space n × ℝ) : g z ≠ ⊥ ↔ u (T z) ≠ ⊥ := by
    rw [← congrFun hscaleFun z]
    constructor
    · intro hg htop
      apply hg
      rw [htop, eScale.map_bot]
    · intro hu' hg
      apply hu'
      apply eScale.injective
      rw [eScale.map_bot]
      exact hg
  have hnotTop (z : PParabolic.Space n × ℝ) : g z ≠ ⊤ ↔ u (T z) ≠ ⊤ := by
    rw [← congrFun hscaleFun z]
    constructor
    · intro hg htop
      apply hg
      rw [htop, eScale.map_top]
    · intro hu' hg
      apply hu'
      apply eScale.injective
      rw [eScale.map_top]
      exact hg
  let S : Set (PParabolic.Space n × ℝ) := {y | y ∈ U ∧ u y ≠ ⊤}
  let S' : Set (PParabolic.Space n × ℝ) := {z | z ∈ V ∧ g z ≠ ⊤}
  have hS : S' = eT ⁻¹' S := by
    ext z
    change (T z ∈ U ∧ g z ≠ ⊤) ↔ (T z ∈ U ∧ u (T z) ≠ ⊤)
    constructor
    · rintro ⟨hz, hg⟩
      exact ⟨hz, (hnotTop z).1 hg⟩
    · rintro ⟨hz, hu'⟩
      exact ⟨hz, (hnotTop z).2 hu'⟩
  have hpreimageImage : eT '' (eT ⁻¹' S) = S := by
    ext y
    simp
  have himageClosure : eT '' closure S' = closure S := by
    calc
      eT '' closure S' = eT '' closure (eT ⁻¹' S) := by rw [hS]
      _ = closure (eT '' (eT ⁻¹' S)) := eT.image_closure _
      _ = closure S := by rw [hpreimageImage]
  refine ⟨hls', ?_, ?_, ?_⟩
  · intro z hz hg
    apply hbot (T z) hz
    apply eScale.injective
    calc
      eScale (u (T z)) = g z := congrFun hscaleFun z
      _ = ⊥ := hg
      _ = eScale ⊥ := eScale.map_bot.symm
  · intro z hz
    have hzU : T z ∈ U := hz
    have hzS : T z ∈ closure S := hfinite hzU
    have hzImage : T z ∈ eT '' closure S' := by
      rw [himageClosure]
      exact hzS
    rcases hzImage with ⟨y, hyS, hyEq⟩
    have hTz : T z = eT z := by simp [T, eT]
    have hyEq' : eT y = eT z := hyEq.trans hTz
    have hyz : y = z := eT.injective hyEq'
    change z ∈ closure S'
    simpa [hyz] using hyS
  · intro a d a₀ c₀ hab hac hQincl h hcont hpar hbd
    let Q' := PParabolic.Analysis.Comparison.comparisonBox a d a₀ c₀
    let A := r • a
    let D := r • d
    let α := b + s * a₀
    let γ := b + s * c₀
    let Q := PParabolic.Analysis.Comparison.comparisonBox A D α γ
    have hspace : ∀ i, A i < D i := by
      intro i
      have hm := mul_lt_mul_of_pos_left (hab i) hr
      simpa [A, D, smul_eq_mul] using hm
    have htime : α < γ := by
      dsimp [α, γ]
      simpa [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hac hs) b
    have hQopen : IsOpen Q := comparisonBox_isOpen A D α γ
    have hgeom := PParabolic.Supersolutions.Internal.Comparison.intrinsic_box_boundary_transport_source p q r b hq hr a d hab a₀ c₀ hac
    have hbox : eT '' Q' = Q := by
      simpa [Q', Q, A, D, α, γ, T, eT] using hgeom.1
    have hboundary : eT '' PParabolic.Analysis.Comparison.comparisonBoundary a d a₀ c₀ =
        PParabolic.Analysis.Comparison.comparisonBoundary A D α γ := by
      simpa [A, D, α, γ, T, eT] using hgeom.2
    have hclosure : eT '' closure Q' = closure Q := by
      calc
        eT '' closure Q' = closure (eT '' Q') := eT.image_closure Q'
        _ = closure Q := by rw [hbox]
    have hQincl : closure Q ⊆ U := by
      intro x hx
      have hxImage : x ∈ eT '' closure Q' := by rw [hclosure]; exact hx
      rcases hxImage with ⟨y, hy, hxy⟩
      have hyV : y ∈ V := hQincl hy
      change T y ∈ U at hyV
      have hxyT : T y = x := by simpa [T, eT] using hxy
      rw [hxyT] at hyV
      exact hyV
    have hprebox : eT ⁻¹' Q = Q' := by
      ext y
      constructor
      · intro hy
        change T y ∈ Q at hy
        rw [← hbox] at hy
        rcases hy with ⟨y', hy', hyEq⟩
        have hyEq' : eT y' = eT y := by simpa [T, eT] using hyEq
        have hyy' : y' = y := eT.injective hyEq'
        simpa [hyy'] using hy'
      · intro hy
        change eT y ∈ Q
        rw [← hbox]
        exact ⟨y, hy, rfl⟩
    let hbar : PParabolic.Space n × ℝ → ℝ := fun x => q * h (eT.symm x)
    have hsymmMaps : Set.MapsTo eT.symm (closure Q) (closure Q') := by
      intro x hx
      have hxImage : x ∈ eT '' closure Q' := by rw [hclosure]; exact hx
      rcases hxImage with ⟨y, hy, hxy⟩
      have hEq : eT (eT.symm x) = eT y := by
        calc
          eT (eT.symm x) = x := eT.apply_symm_apply x
          _ = eT y := hxy.symm
      have hyEq : eT.symm x = y := eT.injective hEq
      simpa [hyEq] using hy
    have hbarCont' : ContinuousOn (fun x => h (eT.symm x)) (closure Q) :=
      hcont.comp eT.symm.continuous.continuousOn hsymmMaps
    have hbarCont : ContinuousOn hbar (closure Q) := continuousOn_const.mul hbarCont'
    have hbarScaled : (fun y => q⁻¹ * hbar (T y)) = h := by
      funext y
      dsimp [hbar]
      rw [show T y = eT y by simp [T, eT], eT.symm_apply_apply]
      field_simp [hq.ne']
    have hpreboxT : T ⁻¹' Q = Q' := by simpa [T, eT] using hprebox
    have hbarPar : PParabolic.IsPParabolic p Q hbar := by
      apply (PParabolic.Supersolutions.Internal.Comparison.intrinsic_scaling_open_p_parabolic_iff p Q hQopen q r b hq hr hbar).2
      change PParabolic.IsPParabolic p (T ⁻¹' Q)
        (fun y => q⁻¹ * hbar (T y))
      rw [hpreboxT, hbarScaled]
      exact hpar
    let eQ := erealScaleOrderIso q hq
    have hbarEval (y : PParabolic.Space n × ℝ) : eQ (h y : EReal) = (hbar (eT y) : EReal) := by
      calc
        eQ (h y : EReal) = (q : EReal) * (h y : EReal) := erealScaleOrderIso_apply q hq _
        _ = ((q * h y : ℝ) : EReal) := (EReal.coe_mul q (h y)).symm
        _ = (hbar (eT y) : EReal) := by simp [hbar]
    have hscaledValue (y : PParabolic.Space n × ℝ) : eQ (g y) = u (T y) := by
      change erealScaleOrderIso q hq (((q⁻¹ : ℝ) : EReal) * u (T y)) = _
      exact erealScaleOrderIso_apply_inv q hq (u (T y))
    have hbdSource : ∀ x ∈ PParabolic.Analysis.Comparison.comparisonBoundary A D α γ, (hbar x : EReal) ≤ u x := by
      intro x hx
      have hxImage : x ∈ eT '' PParabolic.Analysis.Comparison.comparisonBoundary a d a₀ c₀ := by
        rw [hboundary]
        exact hx
      rcases hxImage with ⟨y, hy, hxy⟩
      have hmap : eQ (h y : EReal) ≤ eQ (g y) := eQ.le_iff_le.mpr (hbd y hy)
      calc
        (hbar x : EReal) = eQ (h y : EReal) := by
          rw [← hxy]
          exact (hbarEval y).symm
        _ ≤ eQ (g y) := hmap
        _ = u x := by
          have hxyT : T y = x := by simpa [T, eT] using hxy
          rw [hscaledValue y, hxyT]
    have hresult := hcompare A D α γ hspace htime hQincl hbar hbarCont hbarPar hbdSource
    intro y hy
    have hTy : eT y ∈ Q := by
      rw [← hbox]
      exact ⟨y, hy, rfl⟩
    have hinner : (hbar (eT y) : EReal) ≤ u (eT y) := hresult (eT y) hTy
    have hmap : eQ (h y : EReal) ≤ eQ (g y) := by
      rw [hbarEval y]
      have hvalue : eQ (g y) = u (eT y) := by simpa [T, eT] using hscaledValue y
      rw [hvalue]
      exact hinner
    exact eQ.le_iff_le.mp hmap

private theorem intrinsic_superparabolic_transport_iff_all_range {n : ℕ}
    (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ))
    (q r b : ℝ) (_hq : 0 < q) (_hr : 0 < r)
    (u : PParabolic.Space n × ℝ → EReal) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    PParabolic.IsSuperparabolic p U u ↔
      PParabolic.IsSuperparabolic p (T ⁻¹' U) (fun z => ((q⁻¹ : ℝ) : EReal) * u (T z)) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos _hq _) (Real.rpow_pos_of_pos _hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  constructor
  · exact intrinsic_superparabolic_transport_forward p U q r b _hq _hr u
  · intro hv
    let qi : ℝ := q⁻¹
    let ri : ℝ := r⁻¹
    let bi : ℝ := -b / s
    let si : ℝ := qi ^ (2 - p.val) * ri ^ p.val
    have hqi : 0 < qi := inv_pos.mpr _hq
    have hri : 0 < ri := inv_pos.mpr _hr
    have hsi : si = s⁻¹ := by
      dsimp [si, qi, ri, s]
      rw [Real.inv_rpow _hq.le, Real.inv_rpow _hr.le]
      have hqpow : q ^ (2 - p.val) ≠ 0 :=
        (Real.rpow_pos_of_pos _hq _).ne'
      have hrpow : r ^ p.val ≠ 0 := (Real.rpow_pos_of_pos _hr _).ne'
      field_simp [hqpow, hrpow]
    have hsi_pos : 0 < si := by rw [hsi]; exact inv_pos.mpr hs
    let Ti := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) bi ri si
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b _hr hs
    have hTi : Ti = e.symm := by
      funext z
      rcases z with ⟨x, t⟩
      dsimp only [Ti, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
      simp only [zero_add]
      change (ri • x, bi + si * t) =
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b _hr hs).symm (x, t)
      rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
      simp only [sub_zero, ri]
      rw [hsi]
      dsimp [bi]
      congr 1
      ring
    have hleft (z : PParabolic.Space n × ℝ) : T (Ti z) = z := by
      rw [hTi]
      exact e.apply_symm_apply z
    have hpre : Ti ⁻¹' V = U := by
      ext z
      simp only [mem_preimage, V]
      rw [hleft]
    have hval : (fun z =>
        ((qi⁻¹ : ℝ) : EReal) * (((q⁻¹ : ℝ) : EReal) * u (T (Ti z)))) = u := by
      funext z
      rw [hleft]
      have hscale (x : EReal) :
          ((q : ℝ) : EReal) * (((q⁻¹ : ℝ) : EReal) * x) = x := by
        simpa only [erealScaleOrderIso_apply q _hq] using
          erealScaleOrderIso_apply_inv q _hq x
      simpa [qi] using hscale (u z)
    have hback := intrinsic_superparabolic_transport_forward p V qi ri bi
      hqi hri (fun z => ((q⁻¹ : ℝ) : EReal) * u (T z)) hv
    have hback' : PParabolic.IsSuperparabolic p (Ti ⁻¹' V) (fun z =>
        ((qi⁻¹ : ℝ) : EReal) * (((q⁻¹ : ℝ) : EReal) * u (T (Ti z)))) := by
      simpa only [Ti, si, qi, ri, bi] using hback
    simpa only [hpre, hval] using hback'
end Wiener.Comparison

namespace PParabolic.Equation.Analysis
open Filter Set
open scoped Topology

private theorem bb26TimeAmplitude_inv_rpow (p : PParabolic.Exponent)
    (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b) :
    (bb26TimeAmplitude p hp b)⁻¹ ^ (2 - p.val) = b := by
  let A := bb26TimeAmplitude p hp b
  have hA : 0 < A := bb26TimeAmplitude_pos p hp hb
  rw [← Real.rpow_neg_one A, ← Real.rpow_mul hA.le]
  have hpow : (-1 : ℝ) * (2 - p.val) = p.val - 2 := by ring
  rw [hpow]
  exact bb26TimeAmplitude_balance p hp hb

/-- The native parabolic test functions transport under the exact BB26
space-time dilation and amplitude. This is the test-function interface used
by the potential and Perron transports below. -/
theorem pParabolic_spaceTimeDilation_bb26_iff {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (h : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.IsPParabolic p U h ↔
      PParabolic.IsPParabolic p (bb26TimeDilation b ⁻¹' U)
        (fun z => bb26TimeAmplitude p hp b * h (bb26TimeDilation b z)) := by
  let A := bb26TimeAmplitude p hp b
  have hA : 0 < A := bb26TimeAmplitude_pos p hp hb
  have hs : (A⁻¹) ^ (2 - p.val) = b := by
    simpa [A] using bb26TimeAmplitude_inv_rpow p hp hb
  have hT :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
        (0 : PParabolic.Space n) 0 1 ((A⁻¹) ^ (2 - p.val) * (1 : ℝ) ^ p.val) =
      bb26TimeDilation b := by
    funext z
    rcases z with ⟨x, t⟩
    simp only [bb26TimeDilation,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add, one_smul,
      Real.one_rpow, mul_one]
    rw [hs]
  have htransport :=
    PParabolic.Supersolutions.Internal.Comparison.intrinsic_scaling_open_p_parabolic_iff
      p U hU A⁻¹ 1 0 (inv_pos.mpr hA) (by norm_num) h
  simpa only [hT, A, inv_inv] using htransport

/-- Positive time dilation and the BB26 amplitude preserve comparison-defined
superparabolic functions in both directions. The parabolic-test transport is
proved from native affine weak-equation scaling, including at the source
endpoint `p = 2n/(n+1)`. -/
theorem superparabolic_spaceTimeDilation_bb26_iff {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → EReal) :
    PParabolic.IsSuperparabolic p (bb26TimeDilation b ⁻¹' D)
      (fun z => (bb26TimeAmplitude p hp b : ℝ) * u (bb26TimeDilation b z)) ↔
    PParabolic.IsSuperparabolic p D u := by
  let A := bb26TimeAmplitude p hp b
  have hA : 0 < A := bb26TimeAmplitude_pos p hp hb
  have hs : A⁻¹ ^ (2 - p.val) = b := bb26TimeAmplitude_inv_rpow p hp hb
  have hscale : A⁻¹ ^ (2 - p.val) * (1 : ℝ) ^ p.val = b := by simpa using hs
  have hT : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
      (0 : PParabolic.Space n) 0 1 (A⁻¹ ^ (2 - p.val) * (1 : ℝ) ^ p.val) =
        bb26TimeDilation b := by
    funext z
    rcases z with ⟨x, t⟩
    simp only [bb26TimeDilation, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add, one_smul,
      Real.one_rpow, mul_one]
    rw [hs]
  have htransport := Wiener.Comparison.intrinsic_superparabolic_transport_iff_all_range
    p D A⁻¹ 1 0 (inv_pos.mpr hA) (by norm_num) u
  simpa only [hT, A, inv_inv] using htransport.symm

def frontierHomeomorph {α : Type} [TopologicalSpace α]
    (e : α ≃ₜ α) (D : Set α) : frontier (e ⁻¹' D) ≃ₜ frontier D where
  toFun ξ := ⟨e ξ.val, by
    have hfront : e '' frontier (e ⁻¹' D) = frontier D := by
      rw [e.image_frontier, e.image_preimage]
    have hξ : e ξ.val ∈ e '' frontier (e ⁻¹' D) := ⟨ξ.val, ξ.property, rfl⟩
    rw [hfront] at hξ
    exact hξ⟩
  invFun ξ := ⟨e.symm ξ.val, by
    have hξ : e.symm ξ.val ∈ e ⁻¹' frontier D := by
      change e (e.symm ξ.val) ∈ frontier D
      rw [e.apply_symm_apply]
      exact ξ.property
    rw [e.preimage_frontier] at hξ
    exact hξ⟩
  left_inv ξ := by apply Subtype.ext; exact e.symm_apply_apply ξ.val
  right_inv ξ := by apply Subtype.ext; exact e.apply_symm_apply ξ.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact e.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp continuous_subtype_val

private def withTopOrderIso {α β : Type} [Preorder α] [Preorder β]
    (e : α ≃o β) : WithTop α ≃o WithTop β where
  toFun := WithTop.map e
  invFun := WithTop.map e.symm
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp
  map_rel_iff' := by intro x y; cases x <;> cases y <;> simp

private def withBotOrderIso {α β : Type} [Preorder α] [Preorder β]
    (e : α ≃o β) : WithBot α ≃o WithBot β where
  toFun := WithBot.map e
  invFun := WithBot.map e.symm
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp
  map_rel_iff' := by intro x y; cases x <;> cases y <;> simp

private def bb26ERealScaleOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal :=
  withBotOrderIso (withTopOrderIso (OrderIso.mulLeft₀ c hc))

private theorem bb26ERealScaleOrderIso_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    bb26ERealScaleOrderIso c hc x = (c : EReal) * x := by
  have hcE : 0 < (c : EReal) := by exact_mod_cast hc
  cases x with
  | bot =>
    change (⊥ : EReal) = (c : EReal) * ⊥
    symm
    apply (EReal.mul_eq_bot (c : EReal) (⊥ : EReal)).2
    exact Or.inr (Or.inl ⟨hcE, rfl⟩)
  | coe x =>
    change ((c * x : ℝ) : EReal) = (c : EReal) * (x : EReal)
    exact (EReal.coe_mul c x).symm
  | top =>
    change (⊤ : EReal) = (c : EReal) * ⊤
    symm
    apply (EReal.mul_eq_top (c : EReal) (⊤ : EReal)).2
    exact Or.inr (Or.inr (Or.inr ⟨hcE, rfl⟩))

def bb26TimeDilationHomeomorph {n : ℕ} (b : ℝ) (hb : 0 < b) :
    (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ) where
  toFun := bb26TimeDilation b
  invFun z := (z.1, z.2 / b)
  left_inv := by
    intro z
    rcases z with ⟨x, t⟩
    simp only [bb26TimeDilation]
    congr 1
    field_simp [hb.ne']
  right_inv := by
    intro z
    rcases z with ⟨x, t⟩
    simp only [bb26TimeDilation]
    congr 1
    field_simp [hb.ne']
  continuous_toFun := by
    change Continuous (fun z : PParabolic.Space n × ℝ => (z.1, b * z.2))
    exact continuous_fst.prodMk (continuous_const.mul continuous_snd)
  continuous_invFun := by
    exact continuous_fst.prodMk (continuous_snd.div_const b)

def bb26TimeDilationFrontierHomeomorph {n : ℕ} (b : ℝ) (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ)) :
    frontier (bb26TimeDilation b ⁻¹' D) ≃ₜ frontier D :=
  frontierHomeomorph (bb26TimeDilationHomeomorph b hb) D

def bb26TimeDilationFunctionTransport {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) (b : ℝ) (_hb : 0 < b)
    (u : PParabolic.Space n × ℝ → EReal) : PParabolic.Space n × ℝ → EReal :=
  fun z => (bb26TimeAmplitude p hp b : EReal) * u (bb26TimeDilation b z)

def bb26TimeDilationBoundaryDatum {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) (b : ℝ) (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ))
    (f : C(frontier D, ℝ)) : C(frontier (bb26TimeDilation b ⁻¹' D), ℝ) :=
  ⟨fun ξ => bb26TimeAmplitude p hp b *
      f (bb26TimeDilationFrontierHomeomorph b hb D ξ),
    continuous_const.mul (f.continuous.comp
      (bb26TimeDilationFrontierHomeomorph b hb D).continuous)⟩

private theorem map_nhdsWithin_homeomorph {α β : Type} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) (x : α) (s : Set α) :
    Filter.map e (𝓝[s] x) = 𝓝[e '' s] (e x) :=
  e.isEmbedding.map_nhdsWithin_eq s x

private theorem liminf_map_homeomorph {α β : Type} (e : α ≃ β)
    (f : β → EReal) (F : Filter α) :
    Filter.liminf f (Filter.map e F) = Filter.liminf (fun x => f (e x)) F := by
  rw [Filter.liminf_eq_iSup_iInf, Filter.liminf_eq_iSup_iInf]
  apply le_antisymm
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    have ht : e ⁻¹' s ∈ F := by
      rw [← Filter.mem_map]
      simpa using hs
    have hinner : (⨅ y ∈ s, f y) = ⨅ x ∈ e ⁻¹' s, f (e x) := by
      apply le_antisymm
      · apply le_iInf
        intro x
        apply le_iInf
        intro hx
        exact iInf_le_of_le (e x) (iInf_le_of_le hx le_rfl)
      · apply le_iInf
        intro y
        apply le_iInf
        intro hy
        exact iInf_le_of_le (e.symm y) (iInf_le_of_le (by simpa using hy) (by simp))
    calc
      (⨅ y ∈ s, f y) = ⨅ x ∈ e ⁻¹' s, f (e x) := hinner
      _ ≤ ⨆ t ∈ F, ⨅ x ∈ t, f (e x) :=
        le_iSup_of_le (e ⁻¹' s) (le_iSup_of_le ht le_rfl)
  · apply iSup_le
    intro t
    apply iSup_le
    intro ht
    have hs : e '' t ∈ Filter.map e F := by
      rw [Filter.mem_map]
      simpa using ht
    have hinner : (⨅ y ∈ e '' t, f y) = ⨅ x ∈ t, f (e x) := by
      apply le_antisymm
      · apply le_iInf
        intro x
        apply le_iInf
        intro hx
        exact iInf_le_of_le (e x) (iInf_le_of_le ⟨x, hx, rfl⟩ le_rfl)
      · apply le_iInf
        intro y
        apply le_iInf
        intro hy
        rcases hy with ⟨x, hx, hxy⟩
        calc
          (⨅ x ∈ t, f (e x)) ≤ f (e x) := iInf_le_of_le x (iInf_le_of_le hx le_rfl)
          _ = f y := by rw [hxy]
    calc
      (⨅ x ∈ t, f (e x)) = ⨅ y ∈ e '' t, f y := hinner.symm
      _ ≤ ⨆ s ∈ Filter.map e F, ⨅ y ∈ s, f y :=
        le_iSup_of_le (e '' t) (le_iSup_of_le hs le_rfl)

private theorem liminf_orderIso {α : Type} (e : EReal ≃o EReal)
    (F : Filter α) (u : α → EReal) :
    e (Filter.liminf u F) = Filter.liminf (fun x => e (u x)) F := by
  rw [Filter.liminf_eq_iSup_iInf, Filter.liminf_eq_iSup_iInf]
  simp only [e.map_iSup, e.map_iInf]

private theorem upperPerronClass_bb26_transport_iff {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ)) (f : C(frontier D, ℝ))
    (v : PParabolic.Space n × ℝ → EReal) :
    v ∈ PParabolic.upperPerronClass p D f ↔
      bb26TimeDilationFunctionTransport p hp b hb v ∈
        PParabolic.upperPerronClass p (bb26TimeDilation b ⁻¹' D)
          (bb26TimeDilationBoundaryDatum p hp b hb D f) := by
  let A := bb26TimeAmplitude p hp b
  have hA : 0 < A := bb26TimeAmplitude_pos p hp hb
  let e : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ) :=
    bb26TimeDilationHomeomorph (n := n) b hb
  let eFront := bb26TimeDilationFrontierHomeomorph b hb D
  let eScale := bb26ERealScaleOrderIso A hA
  let U := bb26TimeDilation b ⁻¹' D
  let fU := bb26TimeDilationBoundaryDatum p hp b hb D f
  let vU := bb26TimeDilationFunctionTransport p hp b hb v
  have hpre : e ⁻¹' D = U := rfl
  have hfrontImage : e '' U = D := by
    rw [← hpre, e.image_preimage]
  have hval (z : PParabolic.Space n × ℝ) : eScale (v (e z)) = vU z := by
    rw [bb26ERealScaleOrderIso_apply]
    rfl
  have hscaleReal (c : ℝ) : eScale (c : EReal) = ((A * c : ℝ) : EReal) := by
    rw [bb26ERealScaleOrderIso_apply]
    exact_mod_cast (show A * c = A * c by rfl)
  have hscaleInvReal (c : ℝ) : eScale ((A⁻¹ * c : ℝ) : EReal) = (c : EReal) := by
    rw [hscaleReal]
    congr 1
    field_simp [hA.ne']
  have hsuper : PParabolic.IsSuperparabolic p U vU ↔
      PParabolic.IsSuperparabolic p D v := by
    change PParabolic.IsSuperparabolic p (bb26TimeDilation b ⁻¹' D)
      (fun z => (bb26TimeAmplitude p hp b : EReal) * v (bb26TimeDilation b z)) ↔ _
    exact superparabolic_spaceTimeDilation_bb26_iff p hp hb D v
  have hliminf (ζ : frontier U) :
      Filter.liminf vU (𝓝[U] (ζ : PParabolic.Space n × ℝ)) =
        eScale (Filter.liminf v (𝓝[D] (e ζ.val))) := by
    have hfilter : Filter.map e (𝓝[U] (ζ : PParabolic.Space n × ℝ)) =
        𝓝[D] (e ζ.val) := by
      rw [map_nhdsWithin_homeomorph, hfrontImage]
    calc
      Filter.liminf vU (𝓝[U] (ζ : PParabolic.Space n × ℝ)) =
          Filter.liminf (fun z => eScale (v (e z))) (𝓝[U] (ζ : PParabolic.Space n × ℝ)) := by
            congr 1
            funext z
            exact (hval z).symm
      _ = eScale (Filter.liminf (fun z => v (e z))
          (𝓝[U] (ζ : PParabolic.Space n × ℝ))) := by
            symm
            exact liminf_orderIso eScale _ _
      _ = eScale (Filter.liminf v (𝓝[D] (e ζ.val))) := by
            congr 1
            rw [← hfilter]
            exact (liminf_map_homeomorph e.toEquiv v _).symm
  constructor
  · intro hv
    rcases hv with ⟨hs, ⟨c, hc⟩, hbd⟩
    refine ⟨(hsuper).mpr hs, ⟨A * c, ?_⟩, ?_⟩
    · intro z hz
      have hzD : e z ∈ D := by
        change z ∈ e ⁻¹' D at hz
        exact hz
      have h := hc (e z) hzD
      calc
        ((A * c : ℝ) : EReal) = eScale (c : EReal) := (hscaleReal c).symm
        _ ≤ eScale (v (e z)) := eScale.monotone h
        _ = vU z := hval z
    · intro ζ
      have hz : (eFront ζ).val = e ζ.val := rfl
      have h := hbd (eFront ζ)
      have h' : Filter.liminf v (𝓝[D] (e ζ.val)) ≥
          ((f (eFront ζ) : ℝ) : EReal) := by simpa [hz] using h
      have hdatum : (fU ζ : EReal) = eScale ((f (eFront ζ) : ℝ) : EReal) := by
        change ((bb26TimeAmplitude p hp b * f (eFront ζ) : ℝ) : EReal) = _
        exact (hscaleReal (f (eFront ζ))).symm
      rw [hliminf ζ, hdatum]
      exact eScale.monotone h'
  · intro hv
    rcases hv with ⟨hs, ⟨c, hc⟩, hbd⟩
    refine ⟨(hsuper).mp hs, ⟨A⁻¹ * c, ?_⟩, ?_⟩
    · intro z hz
      have h := hc (e.symm z) (by
        change e (e.symm z) ∈ D
        simpa using hz)
      have h'' : eScale ((A⁻¹ * c : ℝ) : EReal) ≤ eScale (v z) := by
        calc
          eScale ((A⁻¹ * c : ℝ) : EReal) = (c : EReal) := hscaleInvReal c
          _ ≤ vU (e.symm z) := h
          _ = eScale (v z) := by simpa using (hval (e.symm z)).symm
      exact eScale.map_rel_iff.mp h''
    · intro ζD
      let ζU : frontier U := eFront.symm ζD
      have heFront : eFront ζU = ζD := eFront.apply_symm_apply ζD
      have hz : e ζU.val = ζD.val := congrArg Subtype.val heFront
      have h := hbd ζU
      rw [hliminf ζU, hz] at h
      have hdatum : (fU ζU : EReal) = eScale ((f ζD : ℝ) : EReal) := by
        change ((bb26TimeAmplitude p hp b * f (eFront ζU) : ℝ) : EReal) = _
        rw [heFront]
        exact (hscaleReal (f ζD)).symm
      rw [hdatum] at h
      have h' : eScale (Filter.liminf v (𝓝[D] ζD.val)) ≥
          eScale ((f ζD : ℝ) : EReal) := by
        exact h
      exact eScale.map_rel_iff.mp h'

theorem upperPerron_spaceTimeDilation_bb26 {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ)) (f : C(frontier D, ℝ))
    (z : PParabolic.Space n × ℝ) :
    PParabolic.upperPerronEnvelope p
        (bb26TimeDilation b ⁻¹' D)
        (bb26TimeDilationBoundaryDatum p hp b hb D f) z =
      (bb26TimeAmplitude p hp b : EReal) *
        PParabolic.upperPerronEnvelope p D f (bb26TimeDilation b z) := by
  let A := bb26TimeAmplitude p hp b
  let e : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ) :=
    bb26TimeDilationHomeomorph (n := n) b hb
  let eScale := bb26ERealScaleOrderIso A (bb26TimeAmplitude_pos p hp hb)
  let F : (PParabolic.upperPerronClass p D f) ≃
      (PParabolic.upperPerronClass p (bb26TimeDilation b ⁻¹' D)
        (bb26TimeDilationBoundaryDatum p hp b hb D f)) := by
    refine {
      toFun := fun v => ⟨bb26TimeDilationFunctionTransport p hp b hb v.1,
        (upperPerronClass_bb26_transport_iff p hp hb D f v.1).mp v.2⟩
      invFun := fun v => ⟨fun x => eScale.symm (v.1 (e.symm x)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
    · have hmember : bb26TimeDilationFunctionTransport p hp b hb
          (fun x => eScale.symm (v.1 (e.symm x))) = v.1 := by
        funext z
        change (A : EReal) * eScale.symm (v.1 (e.symm (e z))) = v.1 z
        rw [e.symm_apply_apply]
        rw [(bb26ERealScaleOrderIso_apply A (bb26TimeAmplitude_pos p hp hb) _).symm]
        exact eScale.apply_symm_apply (v.1 z)
      exact (upperPerronClass_bb26_transport_iff p hp hb D f
        (fun x => eScale.symm (v.1 (e.symm x)))).mpr (hmember.symm ▸ v.2)
    · intro v
      apply Subtype.ext
      funext x
      change eScale.symm (bb26TimeDilationFunctionTransport p hp b hb v.1
        (e.symm x)) = v.1 x
      rw [show bb26TimeDilationFunctionTransport p hp b hb v.1 (e.symm x) =
          eScale (v.1 x) by
        change (A : EReal) * v.1 (e (e.symm x)) = _
        rw [e.apply_symm_apply]
        exact (bb26ERealScaleOrderIso_apply A (bb26TimeAmplitude_pos p hp hb) _).symm]
      exact eScale.symm_apply_apply (v.1 x)
    · intro v
      apply Subtype.ext
      funext x
      change bb26TimeDilationFunctionTransport p hp b hb
        (fun y => eScale.symm (v.1 (e.symm y))) x = v.1 x
      change (A : EReal) * eScale.symm (v.1 (e.symm (e x))) = v.1 x
      rw [e.symm_apply_apply]
      rw [(bb26ERealScaleOrderIso_apply A (bb26TimeAmplitude_pos p hp hb) _).symm]
      exact eScale.apply_symm_apply (v.1 x)
  change (⨅ v : PParabolic.upperPerronClass p
        (bb26TimeDilation b ⁻¹' D)
        (bb26TimeDilationBoundaryDatum p hp b hb D f), v.1 z) = _
  have hindex :
      (⨅ v : PParabolic.upperPerronClass p
        (bb26TimeDilation b ⁻¹' D)
        (bb26TimeDilationBoundaryDatum p hp b hb D f), v.1 z) =
      ⨅ v : PParabolic.upperPerronClass p D f,
        bb26TimeDilationFunctionTransport p hp b hb v.1 z := by
    apply le_antisymm
    · apply le_iInf
      intro v
      have hval : (F v).1 z = bb26TimeDilationFunctionTransport p hp b hb v.1 z := by
        change (bb26TimeAmplitude p hp b : EReal) * v.1 (bb26TimeDilation b z) =
          (bb26TimeAmplitude p hp b : EReal) * v.1 (bb26TimeDilation b z)
        rfl
      exact le_trans (iInf_le _ (F v)) (by rw [hval])
    · apply le_iInf
      intro v
      have hval : bb26TimeDilationFunctionTransport p hp b hb (F.symm v).1 z = v.1 z :=
        congrArg (fun u : PParabolic.Space n × ℝ → EReal => u z)
          (congrArg Subtype.val (F.apply_symm_apply v))
      exact le_trans (iInf_le _ (F.symm v)) (by rw [hval])
  rw [hindex, show (⨅ v : PParabolic.upperPerronClass p D f,
      bb26TimeDilationFunctionTransport p hp b hb v.1 z) =
        eScale (⨅ v : PParabolic.upperPerronClass p D f,
          v.1 (bb26TimeDilation b z)) by
    rw [eScale.map_iInf]
    apply iInf_congr
    intro v
    change (A : EReal) * v.1 (bb26TimeDilation b z) =
      eScale (v.1 (bb26TimeDilation b z))
    rw [bb26ERealScaleOrderIso_apply A (bb26TimeAmplitude_pos p hp hb)] ]
  rw [PParabolic.upperPerronEnvelope]
  rw [bb26ERealScaleOrderIso_apply A (bb26TimeAmplitude_pos p hp hb)]

private theorem upperPerron_spaceTimeDilation_bb26_orderIso {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ)) (f : C(frontier D, ℝ))
    (z : PParabolic.Space n × ℝ) :
    PParabolic.upperPerronEnvelope p
        (bb26TimeDilation b ⁻¹' D)
        (bb26TimeDilationBoundaryDatum p hp b hb D f) z =
      bb26ERealScaleOrderIso (bb26TimeAmplitude p hp b)
        (bb26TimeAmplitude_pos p hp hb)
        (PParabolic.upperPerronEnvelope p D f (bb26TimeDilation b z)) := by
  rw [upperPerron_spaceTimeDilation_bb26]
  rw [bb26ERealScaleOrderIso_apply]

private def bb26TimeDilationBoundaryDatumInv {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) (b : ℝ) (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ))
    (g : C(frontier (bb26TimeDilation b ⁻¹' D), ℝ)) : C(frontier D, ℝ) :=
  ⟨fun ζ => (bb26TimeAmplitude p hp b)⁻¹ *
      g ((bb26TimeDilationFrontierHomeomorph b hb D).symm ζ),
    continuous_const.mul (g.continuous.comp
      (bb26TimeDilationFrontierHomeomorph b hb D).symm.continuous)⟩

/-- Boundary regularity is invariant under the BB26 time dilation, with the
boundary data transported by its frontier homeomorphism and amplitude. -/
theorem isRegular_spaceTimeDilation_bb26_iff {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ))
    (ξ : frontier (bb26TimeDilation b ⁻¹' D)) :
    PParabolic.IsRegularBoundaryPoint p (bb26TimeDilation b ⁻¹' D) ξ ↔
      PParabolic.IsRegularBoundaryPoint p D
        (bb26TimeDilationFrontierHomeomorph b hb D ξ) := by
  let e : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ) :=
    bb26TimeDilationHomeomorph (n := n) b hb
  let eFront := bb26TimeDilationFrontierHomeomorph b hb D
  let U := bb26TimeDilation b ⁻¹' D
  let A := bb26TimeAmplitude p hp b
  let hA : 0 < A := bb26TimeAmplitude_pos p hp hb
  let eScale := bb26ERealScaleOrderIso A hA
  have hpre : e ⁻¹' D = U := rfl
  have himage : e '' U = D := by rw [← hpre, e.image_preimage]
  have hpoint : e ξ.val = (eFront ξ).val := rfl
  have hfilter : Filter.map e (𝓝[U] (ξ : PParabolic.Space n × ℝ)) =
      𝓝[D] ((eFront ξ : frontier D) : PParabolic.Space n × ℝ) := by
    rw [map_nhdsWithin_homeomorph, himage, hpoint]
  have hdatumCov (f : C(frontier D, ℝ)) (z : PParabolic.Space n × ℝ) :
      PParabolic.upperPerronEnvelope p U
          (bb26TimeDilationBoundaryDatum p hp b hb D f) z =
        eScale (PParabolic.upperPerronEnvelope p D f (e z)) := by
    simpa [U, e, eScale, A, bb26TimeDilationHomeomorph] using
      upperPerron_spaceTimeDilation_bb26_orderIso p hp hb D f z
  constructor
  · intro hregular fD
    let fU := bb26TimeDilationBoundaryDatum p hp b hb D fD
    let ξD : frontier D := eFront ξ
    have hlimit : (fU ξ : EReal) = eScale ((fD ξD : ℝ) : EReal) := by
      calc
        (fU ξ : EReal) = ((A * fD ξD : ℝ) : EReal) := rfl
        _ = (A : EReal) * (fD ξD : EReal) := EReal.coe_mul A (fD ξD)
        _ = eScale ((fD ξD : ℝ) : EReal) :=
          (bb26ERealScaleOrderIso_apply A hA _).symm
    have hbase := hregular fU
    have hfun : PParabolic.upperPerronEnvelope p U fU =
        fun z => eScale (PParabolic.upperPerronEnvelope p D fD (e z)) := by
      funext z
      exact hdatumCov fD z
    rw [hfun, hlimit] at hbase
    have hcomp : Filter.Tendsto
        (fun z => PParabolic.upperPerronEnvelope p D fD (e z))
        (𝓝[U] (ξ : PParabolic.Space n × ℝ))
        (𝓝 (fD ξD : EReal)) := by
      have h := (eScale.symm.continuous.tendsto
          (eScale ((fD ξD : ℝ) : EReal))).comp hbase
      simpa [Function.comp_def] using h
    have hD : Filter.Tendsto (PParabolic.upperPerronEnvelope p D fD)
        (𝓝[D] (ξD : PParabolic.Space n × ℝ)) (𝓝 (fD ξD : EReal)) := by
      rw [← hfilter]
      exact Filter.tendsto_map'_iff.2 hcomp
    exact hD
  · intro hregular fU
    let fD := bb26TimeDilationBoundaryDatumInv p hp b hb D fU
    have hdata : bb26TimeDilationBoundaryDatum p hp b hb D fD = fU := by
      ext η
      change A * (A⁻¹ * fU (eFront.symm (eFront η))) = fU η
      rw [eFront.symm_apply_apply]
      field_simp [hA.ne']
    let ξD : frontier D := eFront ξ
    have hdataξ := congrArg (fun g : C(frontier U, ℝ) => g ξ) hdata
    have hlimit : eScale ((fD ξD : ℝ) : EReal) = (fU ξ : EReal) := by
      calc
        eScale ((fD ξD : ℝ) : EReal) = bb26ERealScaleOrderIso A hA
            ((fD ξD : ℝ) : EReal) := rfl
        _ = ((A * fD ξD : ℝ) : EReal) := bb26ERealScaleOrderIso_apply A hA _
        _ = (bb26TimeDilationBoundaryDatum p hp b hb D fD ξ : EReal) := by rfl
        _ = (fU ξ : EReal) := by exact congrArg (fun x : ℝ => (x : EReal)) hdataξ
    have hbase := hregular fD
    have he : Filter.Tendsto e (𝓝[U] (ξ : PParabolic.Space n × ℝ))
        (𝓝[D] (ξD : PParabolic.Space n × ℝ)) := by
      rw [← hfilter]
      exact Filter.tendsto_map
    have hcomp : Filter.Tendsto
        (fun z => PParabolic.upperPerronEnvelope p D fD (e z))
        (𝓝[U] (ξ : PParabolic.Space n × ℝ))
        (𝓝 (fD ξD : EReal)) := by
      simpa [Function.comp_def, ξD] using hbase.comp he
    have hscaled := (eScale.continuous.tendsto (fD ξD : EReal)).comp hcomp
    have hfun : PParabolic.upperPerronEnvelope p U
        (bb26TimeDilationBoundaryDatum p hp b hb D fD) =
          fun z => eScale (PParabolic.upperPerronEnvelope p D fD (e z)) := by
      funext z
      exact hdatumCov fD z
    have hfinal :
        (bb26TimeDilationBoundaryDatum p hp b hb D fD ξ : EReal) =
          eScale ((fD ξD : ℝ) : EReal) := by
      calc
        (bb26TimeDilationBoundaryDatum p hp b hb D fD ξ : EReal) =
            (fU ξ : EReal) := congrArg (fun x : ℝ => (x : EReal)) hdataξ
        _ = eScale ((fD ξD : ℝ) : EReal) := hlimit.symm
    rw [← hdata, hfun, hfinal]
    exact hscaled

/-- Traditional superparabolic barriers transport under the BB26 time
dilation. -/
theorem traditionalBarrier_spaceTimeDilation_bb26 {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ))
    (ξ : frontier (bb26TimeDilation b ⁻¹' D))
    {w : PParabolic.Space n × ℝ → EReal}
    (hw : PParabolic.IsTraditionalBarrier p D
      (bb26TimeDilationFrontierHomeomorph b hb D ξ) w) :
    PParabolic.IsTraditionalBarrier p (bb26TimeDilation b ⁻¹' D) ξ
      (bb26TimeDilationFunctionTransport p hp b hb w) := by
  let e : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ) :=
    bb26TimeDilationHomeomorph (n := n) b hb
  let eFront := bb26TimeDilationFrontierHomeomorph b hb D
  let U := bb26TimeDilation b ⁻¹' D
  let A := bb26TimeAmplitude p hp b
  let hA : 0 < A := bb26TimeAmplitude_pos p hp hb
  let eScale := bb26ERealScaleOrderIso A hA
  have hpre : e ⁻¹' D = U := rfl
  have himage : e '' U = D := by rw [← hpre, e.image_preimage]
  have hfilter (η : frontier U) :
      Filter.map e (𝓝[U] (η : PParabolic.Space n × ℝ)) =
        𝓝[D] ((eFront η : frontier D) : PParabolic.Space n × ℝ) := by
    rw [map_nhdsWithin_homeomorph, himage]
    rfl
  have hvalue (z : PParabolic.Space n × ℝ) :
      bb26TimeDilationFunctionTransport p hp b hb w z = eScale (w (e z)) := by
    rw [bb26ERealScaleOrderIso_apply]
    rfl
  have hliminf (η : frontier U) :
      Filter.liminf (bb26TimeDilationFunctionTransport p hp b hb w)
        (𝓝[U] (η : PParabolic.Space n × ℝ)) =
      eScale (Filter.liminf w
        (𝓝[D] ((eFront η : frontier D) : PParabolic.Space n × ℝ))) := by
    have hmap := hfilter η
    have hpoint : e η.val = (eFront η).val := rfl
    calc
      Filter.liminf (bb26TimeDilationFunctionTransport p hp b hb w)
          (𝓝[U] (η : PParabolic.Space n × ℝ)) =
        Filter.liminf (fun z => eScale (w (e z)))
          (𝓝[U] (η : PParabolic.Space n × ℝ)) := by
            congr 1
            funext z
            exact hvalue z
      _ = eScale (Filter.liminf (fun z => w (e z))
          (𝓝[U] (η : PParabolic.Space n × ℝ))) := by
            symm
            exact liminf_orderIso eScale _ _
      _ = eScale (Filter.liminf w
          (𝓝[D] ((eFront η : frontier D) : PParabolic.Space n × ℝ))) := by
            congr 1
            rw [← hmap]
            exact (liminf_map_homeomorph e.toEquiv w _).symm
  rcases hw with ⟨hsuper, hpositive, hzero, hother⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htransport := superparabolic_spaceTimeDilation_bb26_iff p hp hb D w
    exact htransport.mpr hsuper
  · intro z hz
    have hzD : e z ∈ D := by
      change z ∈ e ⁻¹' D at hz
      exact hz
    have h := hpositive (e z) hzD
    have h' := eScale.strictMono h
    rw [← hvalue z] at h'
    simpa [eScale, bb26ERealScaleOrderIso_apply] using h'
  · have he : Filter.Tendsto e (𝓝[U] (ξ : PParabolic.Space n × ℝ))
        (𝓝[D] ((eFront ξ : frontier D) : PParabolic.Space n × ℝ)) := by
      rw [← hfilter ξ]
      exact Filter.tendsto_map
    have hcomp := hzero.comp he
    have hscaled := (eScale.continuous.tendsto (0 : EReal)).comp hcomp
    have hfun : bb26TimeDilationFunctionTransport p hp b hb w = fun z =>
        eScale (w (e z)) := funext hvalue
    rw [hfun]
    have hzero : eScale (0 : EReal) = 0 := by
      rw [bb26ERealScaleOrderIso_apply]
      simp
    simpa [U, hzero, Function.comp_def] using hscaled
  · intro z hz hηξ
    let η : frontier U := ⟨z, hz⟩
    have hηξ' : η ≠ ξ := by
      intro heq
      exact hηξ (congrArg Subtype.val heq)
    have hne : (eFront η).val ≠ (eFront ξ).val := by
      intro heq
      apply hηξ'
      apply eFront.injective
      exact Subtype.ext heq
    have hsource : 0 < Filter.liminf w
        (𝓝[D] ((eFront η : frontier D) : PParabolic.Space n × ℝ)) :=
      hother (eFront η).val (eFront η).property hne
    have hscaled := eScale.strictMono hsource
    rw [hliminf η]
    simpa [eScale, bb26ERealScaleOrderIso_apply] using hscaled

end PParabolic.Equation.Analysis
