/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Wiener
namespace Wiener.Comparison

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
    apply (e.lt_iff_lt).1
    calc
      e (e.symm a) = a := e.apply_symm_apply a
      _ < e (f x) := ha
  filter_upwards [hf x hx (e.symm a) hstart] with y hy
  have hmap : e (e.symm a) < e (f y) := (e.lt_iff_lt).2 hy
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

private theorem intrinsic_scaling_open_weak_supersolution_forward {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    PParabolic.IsWeakSupersolution p (T ⁻¹' U)
      (fun z => q⁻¹ * u (T z)) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  change PParabolic.IsWeakSupersolution p V (fun z => q⁻¹ * u (T z))
  obtain ⟨μ, hμ, _huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU u hu
  rcases hμ with ⟨hμloc, _hμreg, G, hG, hμ⟩
  have hμ' (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂μ := (hμ φ).2
  simpa only [T, V] using
    (@PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure n p U hU u hu G hG μ hμloc hμ'
      q r b hq hr).1

private theorem intrinsic_scaling_open_weak_supersolution_iff {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r)
    (u : PParabolic.Space n × ℝ → ℝ) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    PParabolic.IsWeakSupersolution p U u ↔
      PParabolic.IsWeakSupersolution p (T ⁻¹' U)
        (fun z => q⁻¹ * u (T z)) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  constructor
  · exact intrinsic_scaling_open_weak_supersolution_forward p U hU q r b hq hr u
  · intro hv
    let qi : ℝ := q⁻¹
    let ri : ℝ := r⁻¹
    let bi : ℝ := -b / s
    let si : ℝ := qi ^ (2 - p.val) * ri ^ p.val
    have hqi : 0 < qi := inv_pos.mpr hq
    have hri : 0 < ri := inv_pos.mpr hr
    have hsi : si = s⁻¹ := by
      dsimp [si, qi, ri, s]
      rw [Real.inv_rpow hq.le, Real.inv_rpow hr.le]
      have hqpow : q ^ (2 - p.val) ≠ 0 :=
        (Real.rpow_pos_of_pos hq _).ne'
      have hrpow : r ^ p.val ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp [hqpow, hrpow]
    have hsi_pos : 0 < si := by
      rw [hsi]
      exact inv_pos.mpr hs
    let Ti := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) bi ri si
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
    have hTi : Ti = e.symm := by
      funext z
      rcases z with ⟨x, t⟩
      dsimp only [Ti, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
      simp only [zero_add]
      change (ri • x, bi + si * t) =
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs).symm (x, t)
      rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
      simp only [sub_zero, ri]
      rw [hsi]
      dsimp [bi]
      congr 1
      ring
    have hleft (z : PParabolic.Space n × ℝ) : T (Ti z) = z := by
      rw [hTi]
      exact e.apply_symm_apply z
    have hV : IsOpen V := hU.preimage e.continuous
    have hpre : Ti ⁻¹' V = U := by
      ext z
      simp only [mem_preimage, V]
      rw [hleft]
    have hcoeff : qi⁻¹ * q⁻¹ = 1 := by
      dsimp [qi]
      field_simp
    have hval : (fun z => qi⁻¹ * (q⁻¹ * u (T (Ti z)))) = u := by
      funext z
      rw [hleft]
      calc
        qi⁻¹ * (q⁻¹ * u z) = (qi⁻¹ * q⁻¹) * u z := by ring
        _ = u z := by rw [hcoeff, one_mul]
    have hback := intrinsic_scaling_open_weak_supersolution_forward p V hV qi ri bi
      hqi hri (fun z => q⁻¹ * u (T z)) hv
    have hback' :
        PParabolic.IsWeakSupersolution p (Ti ⁻¹' V)
          (fun z => qi⁻¹ * (q⁻¹ * u (T (Ti z)))) := by
      simpa only [Ti, si, qi, ri, bi] using hback
    simpa only [hpre, hval] using hback'

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.intrinsic_scaling_open_p_parabolic_forward {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsPParabolic p U u) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    PParabolic.IsPParabolic p (T ⁻¹' U)
      (fun z => q⁻¹ * u (T z)) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  change PParabolic.IsPParabolic p V (fun z => q⁻¹ * u (T z))
  change ContinuousOn u U ∧ PParabolic.IsWeakSolution p U u at hu
  rcases hu with ⟨hcont, hsol⟩
  change PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u ∧
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 at hsol
  rcases hsol with ⟨hsob, Gsol, hGsol, hzero⟩
  have hsup : PParabolic.IsWeakSupersolution p U u := by
    refine ⟨hsob, Gsol, hGsol, ?_⟩
    intro φ hφ
    rw [hzero φ]
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
  have hTcont : ContinuousOn T V := e.continuous.continuousOn
  have hTmaps : Set.MapsTo T V U := fun z hz => hz
  have hcomp : ContinuousOn (fun z => u (T z)) V := hcont.comp hTcont hTmaps
  have hvcont : ContinuousOn (fun z => q⁻¹ * u (T z)) V :=
    continuousOn_const.mul hcomp
  obtain ⟨μ, hμ, _huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU u hsup
  rcases hμ with ⟨hμloc, _hμreg, G, hG, hμ⟩
  have hμ' (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂μ := (hμ φ).2
  let hscl := @PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure n p U hU u hsup G hG μ hμloc hμ'
    q r b hq hr
  refine ⟨hvcont, ?_⟩
  exact hscl.2.1 ⟨hsob, Gsol, hGsol, hzero⟩

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.intrinsic_scaling_open_p_parabolic_iff {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r)
    (u : PParabolic.Space n × ℝ → ℝ) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    PParabolic.IsPParabolic p U u ↔
      PParabolic.IsPParabolic p (T ⁻¹' U)
        (fun z => q⁻¹ * u (T z)) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  constructor
  · exact PParabolic.Supersolutions.Internal.Comparison.intrinsic_scaling_open_p_parabolic_forward p U hU q r b hq hr u
  · intro hv
    let qi : ℝ := q⁻¹
    let ri : ℝ := r⁻¹
    let bi : ℝ := -b / s
    let si : ℝ := qi ^ (2 - p.val) * ri ^ p.val
    have hqi : 0 < qi := inv_pos.mpr hq
    have hri : 0 < ri := inv_pos.mpr hr
    have hsi : si = s⁻¹ := by
      dsimp [si, qi, ri, s]
      rw [Real.inv_rpow hq.le, Real.inv_rpow hr.le]
      have hqpow : q ^ (2 - p.val) ≠ 0 :=
        (Real.rpow_pos_of_pos hq _).ne'
      have hrpow : r ^ p.val ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp [hqpow, hrpow]
    have hsi_pos : 0 < si := by
      rw [hsi]
      exact inv_pos.mpr hs
    let Ti := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) bi ri si
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
    have hTi : Ti = e.symm := by
      funext z
      rcases z with ⟨x, t⟩
      dsimp only [Ti, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
      simp only [zero_add]
      change (ri • x, bi + si * t) =
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs).symm (x, t)
      rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
      simp only [sub_zero, ri]
      rw [hsi]
      dsimp [bi]
      congr 1
      ring
    have hleft (z : PParabolic.Space n × ℝ) : T (Ti z) = z := by
      rw [hTi]
      exact e.apply_symm_apply z
    have hV : IsOpen V := hU.preimage e.continuous
    have hpre : Ti ⁻¹' V = U := by
      ext z
      simp only [mem_preimage, V]
      rw [hleft]
    have hcoeff : qi⁻¹ * q⁻¹ = 1 := by
      dsimp [qi]
      field_simp
    have hval : (fun z => qi⁻¹ * (q⁻¹ * u (T (Ti z)))) = u := by
      funext z
      rw [hleft]
      calc
        qi⁻¹ * (q⁻¹ * u z) = (qi⁻¹ * q⁻¹) * u z := by ring
        _ = u z := by rw [hcoeff, one_mul]
    have hback := PParabolic.Supersolutions.Internal.Comparison.intrinsic_scaling_open_p_parabolic_forward p V hV qi ri bi
      hqi hri (fun z => q⁻¹ * u (T z)) hv
    have hback' :
        PParabolic.IsPParabolic p (Ti ⁻¹' V)
          (fun z => qi⁻¹ * (q⁻¹ * u (T (Ti z)))) := by
      simpa only [Ti, si, qi, ri, bi] using hback
    simpa only [hpre, hval] using hback'

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.intrinsic_box_boundary_transport_source {n : ℕ} (p : PParabolic.Exponent)
    (q r b : ℝ) (_hq : 0 < q) (_hr : 0 < r)
    (lo hi : PParabolic.Space n) (_hbox : ∀ i, lo i < hi i)
    (a c : ℝ) (_hac : a < c) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    T '' PParabolic.Analysis.Comparison.comparisonBox lo hi a c =
      PParabolic.Analysis.Comparison.comparisonBox (r • lo) (r • hi) (b + s * a) (b + s * c) ∧
    T '' PParabolic.Analysis.Comparison.comparisonBoundary lo hi a c =
      PParabolic.Analysis.Comparison.comparisonBoundary (r • lo) (r • hi) (b + s * a) (b + s * c) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s :=
    mul_pos (Real.rpow_pos_of_pos _hq _) (Real.rpow_pos_of_pos _hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let f := PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) r
  let g := PParabolic.Equation.LocalEnergy.Scaling.affineTime b s
  let ef := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph (0 : PParabolic.Space n) _hr
  let et : ℝ ≃o ℝ := (OrderIso.mulLeft₀ s hs).trans (OrderIso.addLeft b)
  have hspace : f '' PParabolic.Analysis.Comparison.spatialBox lo hi = PParabolic.Analysis.Comparison.spatialBox (r • lo) (r • hi) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ∀ i, lo i < y i ∧ y i < hi i at hy
      change ∀ i, (r • lo) i < f y i ∧ f y i < (r • hi) i
      intro i
      rcases hy i with ⟨hlo, hhi⟩
      constructor
      · have hm : r * lo i < r * y i := mul_lt_mul_of_pos_left hlo _hr
        simpa [f, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hm
      · have hm : r * y i < r * hi i := mul_lt_mul_of_pos_left hhi _hr
        simpa [f, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hm
    · intro hx
      refine ⟨r⁻¹ • x, ?_, ?_⟩
      · change ∀ i, lo i < r⁻¹ * x i ∧ r⁻¹ * x i < hi i
        intro i
        rcases (show (r • lo) i < x i ∧ x i < (r • hi) i from by simpa using hx i) with
          ⟨hlo, hhi⟩
        constructor
        · have hm := mul_lt_mul_of_pos_left hlo (inv_pos.mpr _hr)
          have hcancel : r⁻¹ * (r • lo) i = lo i := by
            change r⁻¹ * (r * lo i) = lo i
            field_simp [_hr.ne']
          rw [hcancel] at hm
          exact hm
        · have hm := mul_lt_mul_of_pos_left hhi (inv_pos.mpr _hr)
          have hcancel : r⁻¹ * (r • hi) i = hi i := by
            change r⁻¹ * (r * hi i) = hi i
            field_simp [_hr.ne']
          rw [hcancel] at hm
          exact hm
      · funext i
        have hcoord : r * (r⁻¹ * x i) = x i := by
          field_simp [_hr.ne']
        simpa [f, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, smul_eq_mul] using hcoord
  have htime : g '' Icc a c = Icc (b + s * a) (b + s * c) := by
    ext t
    constructor
    · rintro ⟨τ, hτ, hgt⟩
      subst t
      change a ≤ τ ∧ τ ≤ c at hτ
      constructor
      · have hm := mul_le_mul_of_nonneg_left hτ.1 hs.le
        simpa [g, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using add_le_add_left hm b
      · have hm := mul_le_mul_of_nonneg_left hτ.2 hs.le
        simpa [g, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using add_le_add_left hm b
    · intro ht
      rcases ht with ⟨htlo, hthi⟩
      refine ⟨(t - b) / s, ?_, ?_⟩
      · constructor
        · apply (le_div_iff₀ hs).2
          nlinarith [htlo]
        · apply (div_le_iff₀ hs).2
          nlinarith [hthi]
      · dsimp [g, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
        field_simp [hs.ne']
        ring
  have htimeOpen : g '' Ioo a c = Ioo (b + s * a) (b + s * c) := by
    ext t
    constructor
    · rintro ⟨τ, hτ, hgt⟩
      subst t
      change a < τ ∧ τ < c at hτ
      constructor
      · have hm := mul_lt_mul_of_pos_left hτ.1 hs
        simpa [g, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using add_lt_add_left hm b
      · have hm := mul_lt_mul_of_pos_left hτ.2 hs
        simpa [g, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using add_lt_add_left hm b
    · intro ht
      rcases ht with ⟨htlo, hthi⟩
      refine ⟨(t - b) / s, ?_, ?_⟩
      · constructor
        · apply (lt_div_iff₀ hs).2
          nlinarith [htlo]
        · apply (div_lt_iff₀ hs).2
          nlinarith [hthi]
      · dsimp [g, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
        field_simp [hs.ne']
        ring
  have hprod (A : Set (PParabolic.Space n)) (B : Set ℝ) :
      T '' (A ×ˢ B) = (f '' A) ×ˢ (g '' B) := by
    ext z
    rcases z with ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, τ⟩, h, heq⟩
      change y ∈ A ∧ τ ∈ B at h
      have heq' : (f y, g τ) = (x, t) := by
        simpa [T, f, g, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using heq
      rcases Prod.mk.inj heq' with ⟨hfx, hgt⟩
      subst x
      subst t
      exact ⟨⟨y, h.1, rfl⟩, ⟨τ, h.2, rfl⟩⟩
    · rintro ⟨⟨y, hy, hfx⟩, ⟨τ, hτ, hgt⟩⟩
      have hfx' : f y = x := by simpa using hfx
      have hgt' : g τ = t := by simpa using hgt
      subst x
      subst t
      exact ⟨(y, τ), ⟨hy, hτ⟩, by
        simp [T, f, g, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]⟩
  have hcl : f '' closure (PParabolic.Analysis.Comparison.spatialBox lo hi) = closure (PParabolic.Analysis.Comparison.spatialBox (r • lo) (r • hi)) := by
    simpa [hspace, f, ef] using ef.image_closure (PParabolic.Analysis.Comparison.spatialBox lo hi)
  have hfr : f '' frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) = frontier (PParabolic.Analysis.Comparison.spatialBox (r • lo) (r • hi)) := by
    simpa [hspace, f, ef] using ef.image_frontier (PParabolic.Analysis.Comparison.spatialBox lo hi)
  have hbottom : g '' {a} = {b + s * a} := by
    ext t
    simp [g, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  constructor
  · change T '' (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a c) = _
    rw [hprod, hspace, htimeOpen]
    rfl
  · change T '' PParabolic.Analysis.Comparison.comparisonBoundary lo hi a c = _
    unfold PParabolic.Analysis.Comparison.comparisonBoundary
    rw [image_union, hprod, hprod, hcl, hfr, hbottom, htime]

private theorem comparisonBox_isOpen {n : ℕ} (lo hi : PParabolic.Space n) (a c : ℝ) :
    IsOpen (PParabolic.Analysis.Comparison.comparisonBox lo hi a c) := by
  change IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a c)
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo

private theorem intrinsic_superparabolic_transport_forward {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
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

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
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
  · exact Wiener.Comparison.intrinsic_superparabolic_transport_forward p U _hU q r b _hq _hr u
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
    have hV : IsOpen V := _hU.preimage e.continuous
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
        simpa only [Wiener.Comparison.erealScaleOrderIso_apply q _hq] using
          Wiener.Comparison.erealScaleOrderIso_apply_inv q _hq x
      simpa [qi] using hscale (u z)
    have hback := Wiener.Comparison.intrinsic_superparabolic_transport_forward p V hV qi ri bi
      hqi hri (fun z => ((q⁻¹ : ℝ) : EReal) * u (T z)) hv
    have hback' :
        PParabolic.IsSuperparabolic p (Ti ⁻¹' V) (fun z =>
          ((qi⁻¹ : ℝ) : EReal) * (((q⁻¹ : ℝ) : EReal) * u (T (Ti z)))) := by
      simpa only [Ti, si, qi, ri, bi] using hback
    simpa only [hpre, hval] using hback'

private theorem intrinsic_continuation_cylinder_preimage {n : ℕ}
    (p : PParabolic.Exponent) (R B q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    T ⁻¹' PParabolic.Analysis.Comparison.continuationCylinder R B =
      PParabolic.Analysis.Comparison.continuationCylinder (R / r) ((B - b) / s) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  have hlength (x : PParabolic.Space n) : PParabolic.spatialLength (r • x) = r * PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
    have hlin : PParabolic.HilbertVec.ofVec (r • x) = r • PParabolic.HilbertVec.ofVec x := by
      rw [← PParabolic.HilbertVec.ofVecL_apply, map_smul, PParabolic.HilbertVec.ofVecL_apply]
    rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hball (x : PParabolic.Space n) :
      PParabolic.spatialLength (r • x) < R ↔ PParabolic.spatialLength x < R / r := by
    rw [hlength]
    constructor <;> intro hx
    · apply (lt_div_iff₀ hr).2
      nlinarith [hx]
    · have hx' := (lt_div_iff₀ hr).1 hx
      nlinarith [hx']
  have htime (t : ℝ) : B < b + s * t ↔ (B - b) / s < t := by
    constructor
    · intro ht
      apply (div_lt_iff₀ hs).2
      have hsub : B - b < s * t := by linarith
      nlinarith [hsub]
    · intro ht
      have hmul := (div_lt_iff₀ hs).1 ht
      linarith [show B - b < s * t by nlinarith [hmul]]
  ext z
  rcases z with ⟨x, t⟩
  simp only [mem_preimage, PParabolic.Analysis.Comparison.continuationCylinder, mem_prod, PParabolic.euclideanBall,
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
    PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add]
  change (PParabolic.spatialLength (r • x) < R ∧ B < b + s * t) ↔
    (PParabolic.spatialLength x < R / r ∧ (B - b) / s < t)
  rw [hball, htime]

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.intrinsic_majorants_reduction_transport_source {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R B : ℝ) (_hR : 0 < R)
    (ψ : PParabolic.Space n × ℝ → ℝ) (_hψ : PParabolic.Analysis.Comparison.IsBalayageObstacle R B ψ)
    (q r b : ℝ) (_hq : 0 < q) (_hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    let V := PParabolic.Analysis.Comparison.continuationCylinder (n := n) (R / r) ((B - b) / s)
    let ψ' := fun z => q⁻¹ * ψ (T z)
    PParabolic.Analysis.Comparison.IsBalayageObstacle (R / r) ((B - b) / s) ψ' ∧
    T ⁻¹' PParabolic.Analysis.Comparison.continuationCylinder R B = V ∧
    Set.BijOn (fun u : PParabolic.Space n × ℝ → EReal =>
      fun z => ((q⁻¹ : ℝ) : EReal) * u (T z))
      (PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R B) ψ)
      (PParabolic.Supersolutions.Comparison.pointwiseMajorants p V ψ') ∧
    ∀ z ∈ V, PParabolic.Supersolutions.Comparison.pointwiseReduction p V ψ' z =
      ((q⁻¹ : ℝ) : EReal) * PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R B) ψ (T z) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos _hq _) (Real.rpow_pos_of_pos _hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let C := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R B
  let V := PParabolic.Analysis.Comparison.continuationCylinder (n := n) (R / r) ((B - b) / s)
  let ψ' : PParabolic.Space n × ℝ → ℝ := fun z => q⁻¹ * ψ (T z)
  let eT := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b _hr hs
  have hcont : T ⁻¹' C = V := by
    simpa only [C, V, T, s] using
      Wiener.Comparison.intrinsic_continuation_cylinder_preimage p R B q r b _hq _hr
  have hCopen : IsOpen C := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hVopen : IsOpen V :=
    (PParabolic.Analysis.isOpen_euclideanBall (R / r)).prod isOpen_Ioi
  have hdom (z : PParabolic.Space n × ℝ) : z ∈ V ↔ T z ∈ C := by
    rw [← hcont]
    rfl
  have hextent (z : PParabolic.Space n × ℝ) : T z = eT z := by simp [T, eT]
  have hqi : 0 < q⁻¹ := inv_pos.mpr _hq
  let eInv := Wiener.Comparison.erealScaleOrderIso (q⁻¹) hqi
  let eQ := Wiener.Comparison.erealScaleOrderIso q _hq
  have hleft (x : EReal) : eQ (eInv x) = x := by
    rw [Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi x]
    exact Wiener.Comparison.erealScaleOrderIso_apply_inv q _hq x
  have hright (x : EReal) : eInv (eQ x) = x := by
    apply eQ.injective
    rw [hleft]
  have hpsiScaled (z : PParabolic.Space n × ℝ) :
      (ψ' z : EReal) = eInv (ψ (T z) : EReal) := by
    calc
      (ψ' z : EReal) = ((q⁻¹ * ψ (T z) : ℝ) : EReal) := rfl
      _ = ((q⁻¹ : ℝ) : EReal) * (ψ (T z) : EReal) :=
        (EReal.coe_mul q⁻¹ (ψ (T z))).symm
      _ = eInv (ψ (T z) : EReal) := (Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi _).symm
  have hcomp : HasCompactSupport (ψ ∘ eT) := _hψ.2.2.1.comp_homeomorph eT
  have hcompact : HasCompactSupport ψ' := by
    change HasCompactSupport (fun z => q⁻¹ • (ψ ∘ eT) z)
    exact HasCompactSupport.smul_left (f := fun _ : PParabolic.Space n × ℝ => q⁻¹) hcomp
  have hsupp : tsupport ψ' ⊆ V := by
    intro z hz
    have hz' : z ∈ tsupport (ψ ∘ eT) :=
      (tsupport_smul_subset_right (fun _ => q⁻¹) (ψ ∘ eT)) hz
    rw [tsupport_comp_eq_preimage] at hz'
    have hsource := _hψ.2.2.2 hz'
    have hset : eT z ∈ C := by
      change eT z ∈ PParabolic.Analysis.Comparison.continuationCylinder R B at hsource
      exact hsource
    have hTz : T z ∈ C := by simpa [hextent z] using hset
    exact (hdom z).2 hTz
  have hobs : PParabolic.Analysis.Comparison.IsBalayageObstacle (R / r) ((B - b) / s) ψ' := by
    refine ⟨?_, ?_, hcompact, hsupp⟩
    · intro z
      exact mul_nonneg (inv_nonneg.mpr _hq.le) (_hψ.1 (T z))
    · rcases _hψ.2.1 with ⟨M, hM⟩
      refine ⟨q⁻¹ * M, ?_⟩
      rintro y ⟨z, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM ⟨T z, rfl⟩)
        (inv_nonneg.mpr _hq.le)
  let F : (PParabolic.Space n × ℝ → EReal) → (PParabolic.Space n × ℝ → EReal) :=
    fun u z => eInv (u (T z))
  let G : (PParabolic.Space n × ℝ → EReal) → (PParabolic.Space n × ℝ → EReal) :=
    fun v x => eQ (v (eT.symm x))
  have hFG (v : PParabolic.Space n × ℝ → EReal) : F (G v) = v := by
    funext z
    change eInv (eQ (v (eT.symm (T z)))) = v z
    rw [show eT.symm (T z) = z by simp [hextent z]]
    exact hright (v z)
  have hGF (u : PParabolic.Space n × ℝ → EReal) : G (F u) = u := by
    funext x
    change eQ (eInv (u (T (eT.symm x)))) = u x
    rw [show T (eT.symm x) = x by simp [hextent]]
    exact hleft (u x)
  have hsuper (u : PParabolic.Space n × ℝ → EReal) :
      PParabolic.IsSuperparabolic p C u ↔ PParabolic.IsSuperparabolic p V (F u) := by
    have h := PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source _hn p _hp C hCopen q r b _hq _hr u
    have h' : PParabolic.IsSuperparabolic p C u ↔ PParabolic.IsSuperparabolic p (T ⁻¹' C)
        (fun z => ((q⁻¹ : ℝ) : EReal) * u (T z)) := by
      simpa only [T, s] using h
    have hFval : (fun z => ((q⁻¹ : ℝ) : EReal) * u (T z)) = F u := by
      funext z
      exact (Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi (u (T z))).symm
    rw [← hcont, ← hFval]
    exact h'
  let M := PParabolic.Supersolutions.Comparison.pointwiseMajorants p C ψ
  let N := PParabolic.Supersolutions.Comparison.pointwiseMajorants p V ψ'
  have hFmaps : Set.MapsTo F M N := by
    intro u hu
    rcases hu with ⟨hus, hbounds⟩
    refine ⟨(hsuper u).1 hus, ?_⟩
    intro z hz
    have hzC : T z ∈ C := (hdom z).1 hz
    rcases hbounds (T z) hzC with ⟨hzero, hmajor⟩
    refine ⟨?_, ?_⟩
    · have heInvZero : eInv (0 : EReal) = 0 := by
        rw [Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi]
        simp
      calc
        (0 : EReal) = eInv 0 := heInvZero.symm
        _ ≤ eInv (u (T z)) := eInv.monotone hzero
    · rw [hpsiScaled z]
      exact eInv.monotone hmajor
  have hGmaps : Set.MapsTo G N M := by
    intro v hv
    rcases hv with ⟨hvs, hbounds⟩
    have hscaledSuper := (hsuper (G v)).2 (by simpa only [hFG] using hvs)
    have hGsuper : PParabolic.IsSuperparabolic p C (G v) := hscaledSuper
    refine ⟨hGsuper, ?_⟩
    intro x hx
    let z := eT.symm x
    have hzV : z ∈ V := (hdom z).2 (by simpa [z, hextent] using hx)
    rcases hbounds z hzV with ⟨hzero, hmajor⟩
    have hqzero : eQ (0 : EReal) = 0 := by
      rw [Wiener.Comparison.erealScaleOrderIso_apply q _hq]
      simp
    have hpos : (0 : EReal) ≤ eQ (v z) := by
      calc
        (0 : EReal) = eQ 0 := hqzero.symm
        _ ≤ eQ (v z) := eQ.monotone hzero
    have hpsiMajor : eInv (ψ x : EReal) ≤ eInv (G v x) := by
      have hmajor' : eInv (ψ (T z) : EReal) ≤ v z := by
        rw [← hpsiScaled z]
        exact hmajor
      have hTz : T z = x := by simp [z, hextent]
      have hGval : eInv (G v x) = v z := by
        change eInv (eQ (v (eT.symm x))) = v z
        rw [show eT.symm x = z by simp [z]]
        exact hright (v z)
      calc
        eInv (ψ x : EReal) = eInv (ψ (T z) : EReal) := by rw [hTz]
        _ ≤ v z := hmajor'
        _ = eInv (G v x) := hGval.symm
    have hmap : (ψ x : EReal) ≤ G v x := eInv.le_iff_le.mp hpsiMajor
    refine ⟨?_, hmap⟩
    calc
      (0 : EReal) ≤ eQ (v z) := hpos
      _ = G v x := by simp [G, show eT.symm x = z by simp [z]]
  have hBij : Set.BijOn F M N := by
    refine ⟨hFmaps, ?_, ?_⟩
    · intro u hu v hv huv
      have h := congrArg G huv
      simpa only [hGF] using h
    · intro v hv
      exact ⟨G v, hGmaps hv, hFG v⟩
  refine ⟨hobs, hcont, ?_, ?_⟩
  · simpa only [F, M, N, eInv, C, V, ψ', T, s,
      Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi] using hBij
  intro z hz
  change (⨅ v : N, v.val z) = ((q⁻¹ : ℝ) : EReal) * (⨅ u : M, u.val (T z))
  have hred : (⨅ v : N, v.val z) = eInv (⨅ u : M, u.val (T z)) := by
    apply le_antisymm
    · have haux : eQ (⨅ v : N, v.val z) ≤ (⨅ u : M, u.val (T z)) := by
        apply le_iInf
        intro u
        have hle : (⨅ v : N, v.val z) ≤ F u z :=
          iInf_le_of_le ⟨F u, hFmaps u.2⟩ le_rfl
        have hmap := eQ.monotone hle
        have hcancel : eQ (F u z) = u.val (T z) := by
          change eQ (eInv (u.val (T z))) = u.val (T z)
          exact hleft _
        simpa only [hcancel] using hmap
      have hmap := eInv.monotone haux
      simpa only [hright] using hmap
    · apply le_iInf
      intro v
      obtain ⟨u, hu, hFu⟩ := hBij.2.2 v.2
      have hle : (⨅ w : M, w.val (T z)) ≤ u (T z) :=
        iInf_le_of_le ⟨u, hu⟩ le_rfl
      have hmap := eInv.monotone hle
      have hFU : F u z = v.val z := by exact congrFun hFu z
      simpa only [F, hFU] using hmap
  rw [hred, Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi]

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.intrinsic_lower_regularization_transport_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (q r b : ℝ) (_hq : 0 < q) (_hr : 0 < r)
    (u : PParabolic.Space n × ℝ → EReal) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    ∀ z ∈ T ⁻¹' U,
      PParabolic.Analysis.Comparison.lowerRegularization (T ⁻¹' U) (fun y => ((q⁻¹ : ℝ) : EReal) * u (T y)) z =
        ((q⁻¹ : ℝ) : EReal) * PParabolic.Analysis.Comparison.lowerRegularization U u (T z) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos _hq _) (Real.rpow_pos_of_pos _hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  let eT := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b _hr hs
  have hextent (z : PParabolic.Space n × ℝ) : T z = eT z := by simp [T, eT]
  have hleft (z : PParabolic.Space n × ℝ) : T (eT.symm z) = z := by
    rw [hextent]
    exact eT.apply_symm_apply z
  have hright (z : PParabolic.Space n × ℝ) : eT.symm (T z) = z := by
    rw [hextent]
    exact eT.symm_apply_apply z
  have hVopen : IsOpen V := _hU.preimage eT.continuous
  have hTmaps : Set.MapsTo T V U := fun z hz => hz
  have hsymmMaps : Set.MapsTo eT.symm U V := by
    intro x hx
    change T (eT.symm x) ∈ U
    rw [hleft x]
    exact hx
  have hqi : 0 < q⁻¹ := inv_pos.mpr _hq
  let eInv := Wiener.Comparison.erealScaleOrderIso (q⁻¹) hqi
  let eQ := Wiener.Comparison.erealScaleOrderIso q _hq
  have hleftScale (x : EReal) : eQ (eInv x) = x := by
    rw [Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi x]
    exact Wiener.Comparison.erealScaleOrderIso_apply_inv q _hq x
  have hrightScale (x : EReal) : eInv (eQ x) = x := by
    apply eQ.injective
    rw [hleftScale]
  let g : PParabolic.Space n × ℝ → EReal := fun z => eInv (u (T z))
  let L : PParabolic.Space n × ℝ → EReal := PParabolic.Analysis.Comparison.lowerRegularization U u
  let L' : PParabolic.Space n × ℝ → EReal := PParabolic.Analysis.Comparison.lowerRegularization V g
  have hEnvU := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U _hU u
  have hEnvV := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope V hVopen g
  have hLcomp : LowerSemicontinuousOn (fun z => L (T z)) V :=
    hEnvU.1.comp eT.continuous.continuousOn hTmaps
  have hFls : LowerSemicontinuousOn (fun z => eInv (L (T z))) V :=
    Wiener.Comparison.lowerSemicontinuousOn_orderIso_comp eInv hLcomp
  have hFminor : ∀ z ∈ V, eInv (L (T z)) ≤ g z := by
    intro z hz
    exact eInv.monotone (hEnvU.2.1 (T z) hz)
  have hFle : ∀ z ∈ V, eInv (L (T z)) ≤ L' z :=
    hEnvV.2.2 (fun z => eInv (L (T z))) hFls hFminor
  let back : PParabolic.Space n × ℝ → EReal := fun x => eQ (L' (eT.symm x))
  have hBackLSC : LowerSemicontinuousOn back U :=
    Wiener.Comparison.lowerSemicontinuousOn_orderIso_comp eQ
      (hEnvV.1.comp eT.symm.continuous.continuousOn hsymmMaps)
  have hBackMinor : ∀ x ∈ U, back x ≤ u x := by
    intro x hx
    let z := eT.symm x
    have hzV : z ∈ V := hsymmMaps hx
    have hminor' : L' z ≤ g z := hEnvV.2.1 z hzV
    calc
      back x = eQ (L' z) := rfl
      _ ≤ eQ (g z) := eQ.monotone hminor'
      _ = u x := by
        change eQ (eInv (u (T z))) = u x
        have hTz : T z = x := by dsimp [z]; exact hleft x
        rw [hTz]
        exact hleftScale (u x)
  have hBackLE : ∀ x ∈ U, back x ≤ L x :=
    hEnvU.2.2 back hBackLSC hBackMinor
  have hGfun : (fun y => ((q⁻¹ : ℝ) : EReal) * u (T y)) = g := by
    funext y
    exact (Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi (u (T y))).symm
  intro z hz
  rw [hGfun]
  change L' z = ((q⁻¹ : ℝ) : EReal) * L (T z)
  have heq : L' z = eInv (L (T z)) := by
    apply le_antisymm
    · have hx : T z ∈ U := hz
      have hback := hBackLE (T z) hx
      have hmap := eInv.monotone hback
      have hbackValue : eInv (back (T z)) = L' z := by
        dsimp [back]
        rw [hright z, hrightScale]
      rw [hbackValue] at hmap
      exact hmap
    · exact hFle z hz
  calc
    L' z = eInv (L (T z)) := heq
    _ = ((q⁻¹ : ℝ) : EReal) * L (T z) :=
      Wiener.Comparison.erealScaleOrderIso_apply (q⁻¹) hqi _

end Wiener.Comparison
