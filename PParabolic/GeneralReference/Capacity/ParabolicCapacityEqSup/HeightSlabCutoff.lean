/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Height mass slab cutoff

A proof-specific smooth cutoff for the parabolic capacity height-mass argument.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup

/-- A smooth slab cutoff equals one on the compact set, has vanishing spatial gradient away from the boundary collar, and has nonpositive time derivative after the prescribed delay. -/
theorem height_mass_slab_cutoff {n : ℕ}
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b δ : ℝ) (hδ : 0 < δ)
    (C : Set (Space n)) (hC : IsOpen C) (hfront : frontier D ⊆ C)
    (L : Set (Space n × ℝ)) (hL : IsCompact L) (hLU : L ⊆ D ×ˢ Ioi b) :
    ∃ ζ : Analysis.smoothTestSubmodule (D ×ˢ Ioi b),
      (∀ z, ζ.val z ∈ Icc 0 1) ∧ EqOn ζ.val (fun _ => 1) L ∧
      (∀ z ∈ D ×ˢ Ioi b, z.1 ∉ C →
        Equation.LocalEnergy.Weak.testSpatialGradient ζ.val z = 0) ∧
      ∀ z ∈ D ×ˢ Ioi b, b + δ ≤ z.2 →
        Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z ≤ 0 := by
  let Kbdry : Set (Space n) := closure (D \ C)
  let Kproj : Set (Space n) := Prod.fst '' L
  let Kx : Set (Space n) := Kbdry ∪ Kproj
  have hKbdrycompact : IsCompact Kbdry := by
    apply hDb.isCompact_closure.of_isClosed_subset isClosed_closure
    exact closure_mono sdiff_subset
  have hKprojcompact : IsCompact Kproj := hL.image continuous_fst
  have hKxcompact : IsCompact Kx := hKbdrycompact.union hKprojcompact
  have hKbdryC : Kbdry ⊆ Cᶜ := by
    apply closure_minimal
    · intro x hx
      exact hx.2
    · exact isClosed_compl_iff.mpr hC
  have hKbdryD : Kbdry ⊆ D := by
    intro x hx
    have hxclD : x ∈ closure D := (closure_mono sdiff_subset) hx
    by_contra hxD
    have hxfront : x ∈ frontier D := by
      rw [hD.frontier_eq]
      exact ⟨hxclD, hxD⟩
    exact hKbdryC hx (hfront hxfront)
  have hKprojD : Kproj ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hLU hz).1
  have hKxD : Kx ⊆ D := by
    intro x hx
    rcases hx with hx | hx
    · exact hKbdryD hx
    · exact hKprojD hx
  obtain ⟨χ, hχsmooth, hχcompact, hχsupport, hχ01, hχnear⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hKxcompact hD hKxD
  have hχnearAt (x : Space n) (hx : x ∈ Kx) : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    (eventually_nhdsSet_iff_forall.mp hχnear) x hx

  let Ktime : Set ℝ := Prod.snd '' L ∪ {b + δ}
  have hKtimecompact : IsCompact Ktime :=
    (hL.image continuous_snd).union isCompact_singleton
  have hKtimene : Ktime.Nonempty := ⟨b + δ, Or.inr (by simp)⟩
  obtain ⟨tlo, htlo, htlo_min⟩ :=
    hKtimecompact.exists_isMinOn hKtimene continuousOn_id
  obtain ⟨thi, hthi, hthi_max⟩ :=
    hKtimecompact.exists_isMaxOn hKtimene continuousOn_id
  have htlo_le : ∀ t ∈ Ktime, tlo ≤ t := by
    intro t ht
    have h := htlo_min ht
    simpa using h
  have ht_le_thi : ∀ t ∈ Ktime, t ≤ thi := by
    intro t ht
    have h := hthi_max ht
    simpa using h
  have hb_lt_tlo : b < tlo := by
    rcases htlo with hproj | hδmem
    · rcases hproj with ⟨z, hz, hzt⟩
      have hzb : b < z.2 := (hLU hz).2
      rw [hzt] at hzb
      exact hzb
    · have hδeq : tlo = b + δ := by simpa [Ktime] using hδmem
      rw [hδeq]
      linarith
  have htlo_le_dummy : tlo ≤ b + δ := htlo_le _ (by simp [Ktime])
  have hdummy_le_thi : b + δ ≤ thi := ht_le_thi _ (by simp [Ktime])
  let a : ℝ := b + (tlo - b) / 3
  let c : ℝ := b + 2 * (tlo - b) / 3
  have hb_lt_a : b < a := by dsimp [a]; linarith
  have ha_lt_c : a < c := by dsimp [a, c]; linarith
  have hc_lt_tlo : c < tlo := by dsimp [c]; linarith

  let up : ℝ → ℝ := fun t =>
    Real.smoothTransition ((c - a)⁻¹ * (t - a))
  let down : ℝ → ℝ := fun t => 1 - Real.smoothTransition (t - thi)
  let θ : ℝ → ℝ := fun t => up t * down t
  have hup_smooth : ContDiff ℝ ∞ up := by
    dsimp [up]
    fun_prop
  have hdown_smooth : ContDiff ℝ ∞ down := by
    dsimp [down]
    fun_prop
  have hθsmooth : ContDiff ℝ ∞ θ := by
    dsimp [θ]
    fun_prop
  have hup_one (t : ℝ) (ht : tlo ≤ t) : up t = 1 := by
    have hnum : c - a ≤ t - a := by linarith [hc_lt_tlo]
    have hdiv : 1 ≤ (t - a) / (c - a) :=
      (one_le_div (sub_pos.mpr ha_lt_c)).2 hnum
    have harg : 1 ≤ (c - a)⁻¹ * (t - a) := by
      simpa [div_eq_mul_inv, mul_comm] using hdiv
    dsimp [up]
    exact Real.smoothTransition.one_of_one_le harg
  have hup_zero (t : ℝ) (ht : t ≤ a) : up t = 0 := by
    have harg : (c - a)⁻¹ * (t - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (sub_pos.mpr ha_lt_c)))
        (sub_nonpos.mpr ht)
    dsimp [up]
    exact Real.smoothTransition.zero_of_nonpos harg
  have hdown_one (t : ℝ) (ht : t ≤ thi) : down t = 1 := by
    have harg : t - thi ≤ 0 := by linarith
    dsimp [down]
    rw [Real.smoothTransition.zero_of_nonpos harg]
    norm_num
  have hdown_zero (t : ℝ) (ht : thi + 1 ≤ t) : down t = 0 := by
    have harg : 1 ≤ t - thi := by linarith
    dsimp [down]
    rw [Real.smoothTransition.one_of_one_le harg]
    norm_num
  have hθ01 (t : ℝ) : θ t ∈ Icc 0 1 := by
    have hup01 : up t ∈ Icc 0 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hdown01 : down t ∈ Icc 0 1 := by
      dsimp [down]
      constructor <;> linarith [Real.smoothTransition.nonneg (t - thi),
        Real.smoothTransition.le_one (t - thi)]
    constructor
    · exact mul_nonneg hup01.1 hdown01.1
    · calc
        up t * down t ≤ 1 * down t := mul_le_mul_of_nonneg_right hup01.2 hdown01.1
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hdown01.2 (by norm_num)
        _ = 1 := by norm_num
  have hθsupport : tsupport θ ⊆ Icc a (thi + 1) := by
    apply (isClosed_Icc.closure_subset_iff).2
    intro t ht
    change θ t ≠ 0 at ht
    constructor
    · by_contra hat
      have hta : t ≤ a := le_of_lt (lt_of_not_ge hat)
      exact ht (by simp [θ, hup_zero t hta])
    · by_contra hthi
      have htt : thi + 1 ≤ t := le_of_lt (lt_of_not_ge hthi)
      exact ht (by simp [θ, hdown_zero t htt])

  let ζfun : Space n × ℝ → ℝ := fun z => χ z.1 * θ z.2
  have hζsmooth : ContDiff ℝ ∞ ζfun := by
    dsimp [ζfun]
    fun_prop
  have hsuppζ : Function.support ζfun ⊆ tsupport χ ×ˢ Icc a (thi + 1) := by
    intro z hz
    change χ z.1 * θ z.2 ≠ 0 at hz
    have hx : χ z.1 ≠ 0 := by
      intro h
      exact hz (by simp [h])
    have ht : θ z.2 ≠ 0 := by
      intro h
      exact hz (by simp [h])
    exact ⟨subset_tsupport χ hx, hθsupport (subset_tsupport θ ht)⟩
  have hζsupport : tsupport ζfun ⊆ D ×ˢ Ioi b := by
    have hKcompact : IsCompact (tsupport χ ×ˢ Icc a (thi + 1)) :=
      hχcompact.prod isCompact_Icc
    have hts : tsupport ζfun ⊆ tsupport χ ×ˢ Icc a (thi + 1) := by
      exact hKcompact.isClosed.closure_subset_iff.mpr hsuppζ
    intro z hz
    have hzK := hts hz
    exact ⟨hχsupport hzK.1, lt_of_lt_of_le hb_lt_a hzK.2.1⟩
  have hζcompact : HasCompactSupport ζfun := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hχcompact.prod isCompact_Icc)
    exact hsuppζ

  let ζ : Analysis.smoothTestSubmodule (D ×ˢ Ioi b) :=
    ⟨ζfun, hζsmooth, hζcompact, hζsupport⟩
  refine ⟨ζ, ?_, ?_, ?_, ?_⟩
  · intro z
    have hx := hχ01 z.1
    have ht := hθ01 z.2
    constructor
    · exact mul_nonneg hx.1 ht.1
    · calc
        χ z.1 * θ z.2 ≤ 1 * θ z.2 := mul_le_mul_of_nonneg_right hx.2 ht.1
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ht.2 (by norm_num)
        _ = 1 := by norm_num
  · intro z hz
    have hxK : z.1 ∈ Kx := Or.inr ⟨z, hz, rfl⟩
    have htK : z.2 ∈ Ktime := Or.inl ⟨z, hz, rfl⟩
    have hχz : χ z.1 = 1 := hχnear.self_of_nhdsSet z.1 hxK
    have hupz : up z.2 = 1 := hup_one z.2 (htlo_le _ htK)
    have hdownz : down z.2 = 1 := hdown_one z.2 (ht_le_thi _ htK)
    simp [ζ, ζfun, θ, hχz, hupz, hdownz]
  · intro z hz hxnotC
    have hxK : z.1 ∈ Kx := by
      apply Or.inl
      exact subset_closure ⟨hz.1, hxnotC⟩
    have hχloc := hχnearAt z.1 hxK
    have hζloc : ζfun =ᶠ[𝓝 z] fun w => θ w.2 := by
      filter_upwards [hχloc.comp_tendsto continuous_fst.continuousAt] with w hw
      change χ w.1 * θ w.2 = θ w.2
      change χ w.1 = 1 at hw
      rw [hw]
      simp
    change HilbertVec.ofVec
      (fun i => fderiv ℝ ζfun z (FunctionSpaces.Internal.basisVec i, 0)) = 0
    apply PiLp.ext
    intro i
    change fderiv ℝ ζfun z (FunctionSpaces.Internal.basisVec i, 0) = 0
    rw [hζloc.fderiv_eq]
    have hsnd : HasFDerivAt (fun w : Space n × ℝ => w.2)
        (ContinuousLinearMap.snd ℝ (Space n) ℝ) z := hasFDerivAt_snd
    have hθbase :=
      ((hθsmooth.differentiable (by simp)).differentiableAt (x := z.2)).hasDerivAt
    have hθcomp := hθbase.comp_hasFDerivAt z hsnd
    change fderiv ℝ (θ ∘ Prod.snd) z (FunctionSpaces.Internal.basisVec i, 0) = 0
    rw [hθcomp.fderiv]
    simp
  · intro z hz hlate
    have htlo_late : tlo ≤ b + δ := htlo_le _ (by simp [Ktime])
    have hc_late : c < z.2 := by
      have : c < b + δ := lt_of_lt_of_le hc_lt_tlo htlo_le_dummy
      linarith
    have hθloc : θ =ᶠ[𝓝 z.2] fun t => down t := by
      have hIoi : Ioi c ∈ 𝓝 z.2 := Ioi_mem_nhds hc_late
      filter_upwards [hIoi] with t ht
      have hnum : c - a ≤ t - a := sub_le_sub_right ht.le a
      have hdiv : 1 ≤ (t - a) / (c - a) :=
        (one_le_div (sub_pos.mpr ha_lt_c)).2 hnum
      have harg : 1 ≤ (c - a)⁻¹ * (t - a) := by
        simpa [div_eq_mul_inv, mul_comm] using hdiv
      have hup : up t = 1 := by
        dsimp [up]
        exact Real.smoothTransition.one_of_one_le harg
      simp [θ, hup]
    have hζloc : ζfun =ᶠ[𝓝 z] fun w => χ w.1 * down w.2 := by
      filter_upwards [hθloc.comp_tendsto continuous_snd.continuousAt] with w hw
      change χ w.1 * θ w.2 = χ w.1 * down w.2
      change θ w.2 = down w.2 at hw
      rw [hw]
    have hχd : DifferentiableAt ℝ (fun w : Space n × ℝ => χ w.1) z :=
      ((hχsmooth.differentiable (by simp)).differentiableAt (x := z.1)).comp z differentiableAt_fst
    have hdownD : DifferentiableAt ℝ (fun w : Space n × ℝ => down w.2) z :=
      ((hdown_smooth.differentiable (by simp)).differentiableAt (x := z.2)).comp z differentiableAt_snd
    have hfst : HasFDerivAt (fun w : Space n × ℝ => w.1)
        (ContinuousLinearMap.fst ℝ (Space n) ℝ) z := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun w : Space n × ℝ => w.2)
        (ContinuousLinearMap.snd ℝ (Space n) ℝ) z := hasFDerivAt_snd
    have hχbase :=
      ((hχsmooth.differentiable (by simp)).differentiableAt (x := z.1)).hasFDerivAt
    have hχF := hχbase.comp z hfst
    have hdownBase :=
      ((hdown_smooth.differentiable (by simp)).differentiableAt (x := z.2)).hasDerivAt
    have hdownF := hdownBase.comp_hasFDerivAt z hsnd
    have hχEq : fderiv ℝ (fun w : Space n × ℝ => χ w.1) z =
        (fderiv ℝ χ z.1).comp (ContinuousLinearMap.fst ℝ (Space n) ℝ) := by
      change fderiv ℝ (χ ∘ Prod.fst) z = _
      exact hχF.fderiv
    have hdownEq : fderiv ℝ (fun w : Space n × ℝ => down w.2) z =
        deriv down z.2 • ContinuousLinearMap.snd ℝ (Space n) ℝ := by
      change fderiv ℝ (down ∘ Prod.snd) z = _
      exact hdownF.fderiv
    have hprod := hχd.hasFDerivAt.mul hdownD.hasFDerivAt
    have hcalc :
        fderiv ℝ (fun w : Space n × ℝ => χ w.1 * down w.2) z (0, 1) =
          χ z.1 * deriv down z.2 := by
      change fderiv ℝ ((fun w : Space n × ℝ => χ w.1) *
        (fun w => down w.2)) z (0, 1) = _
      rw [hprod.fderiv]
      rw [hχEq, hdownEq]
      simp
    change fderiv ℝ ζfun z (0, 1) ≤ 0
    rw [hζloc.fderiv_eq, hcalc]
    have hdownAnti : Antitone down := by
      intro s t hst
      dsimp [down]
      exact sub_le_sub_left
        (Real.smoothTransition.monotone (sub_le_sub_right hst thi)) 1
    have hdownDeriv : deriv down z.2 ≤ 0 := hdownAnti.deriv_nonpos (x := z.2)
    exact mul_nonpos_of_nonneg_of_nonpos (hχ01 z.1).1 hdownDeriv

end PParabolic.Internal.TierC.ParabolicCapacityEqSup
