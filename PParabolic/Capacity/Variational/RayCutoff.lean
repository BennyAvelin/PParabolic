/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Variational.TruncatedCost
public import PParabolic.FunctionSpaces.TimeDependent.RayCutoff

import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SmoothSliceEmbedding
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Regularity.Power.JointCutoff

/-! Gradient energies, cutoff pairings, and finite-cost ray cutoffs. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.Capacity.Internal.Variational

/--
The gradient energy on a set of spacetime points, with the literal smooth
spatial gradient used by the variational definitions.
-/
def _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in U, ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val

end PParabolic.Capacity.Internal.Variational

namespace PParabolic.GeneralReference

set_option linter.style.haveILetI false in
private theorem cutoff_pairing_smooth_slice_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : ∀ t, tsupport (fun x => v (x, t)) ⊆ D.carrier) :
    ∃ Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1,
      Continuous Z ∧
      ∀ t, Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        (fun x => v (x, t))
        (hv.comp (contDiff_id.prodMk contDiff_const))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
          hcv t)
        (hsv t) := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  letI c10gCutoffPairingPathSpatialFinite : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
  let g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => v (y, t)) x
  have hGcont : Continuous G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hv.of_le (by norm_num))
  have hGcompact : HasCompactSupport G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcv
  obtain ⟨C, hC⟩ := hGcont.bounded_above_of_compact_support hGcompact
  have hslice (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => v (x, t)) :=
    hv.comp (contDiff_id.prodMk contDiff_const)
  have hsliceC (t : ℝ) : HasCompactSupport (fun x => v (x, t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcv t
  have hsliceS (t : ℝ) : tsupport (fun x => v (x, t)) ⊆ D.carrier := hsv t
  have hg (t : ℝ) : MemLp (g t) p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hslice t) (hsliceC t)
  have hbound (t : ℝ) (x : PParabolic.Space n) : ‖g t x‖ ≤ max C 0 := by
    rw [show g t x = G (x, t) from by
      dsimp [g, G]
      exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
        ((hv.differentiable (by simp)) (x, t))]
    exact (hC (x, t)).trans (le_max_left _ _)
  have hcont : ∀ᵐ x ∂μ, Continuous (fun t => g t x) := by
    filter_upwards with x
    convert hGcont.comp (continuous_const.prodMk continuous_id) using 1
    funext t
    dsimp [g, G]
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      ((hv.differentiable (by simp)) (x, t))
  let η : ℝ → PParabolic.FunctionSpaces.GradientLp p D.carrier := fun t => (hg t).toLp (g t)
  have hηcont : Continuous η :=
    PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded
      μ p g hg (max C 0) (le_max_right _ _)
      (fun t => Filter.Eventually.of_forall (hbound t)) hcont
  let rangeIso := PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
  have hηmem (t : ℝ) : η t ∈
      PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) := by
    rw [PParabolic.FunctionSpaces.DirichletSpace.mem_gradientRangeSubmodule]
    refine ⟨PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      (fun x => v (x, t)) (hslice t) (hsliceC t) (hsliceS t), ?_⟩
    exact _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
      (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
      (hb := D.geometry.2.2.1) (fun x => v (x, t)) (hslice t) (hsliceC t) (hsliceS t)
  let ηrange : ℝ → PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) := fun t =>
    ⟨η t, hηmem t⟩
  let Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => rangeIso.symm (ηrange t)
  have hηrangeCont : Continuous ηrange := continuous_induced_rng.mpr hηcont
  have hZcont : Continuous Z := rangeIso.symm.continuous.comp hηrangeCont
  refine ⟨Z, hZcont, ?_⟩
  intro t
  apply (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv_symm_eq_iff
    (ηrange t) _).2
  exact (_root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
    (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
    (hb := D.geometry.2.2.1) (fun x => v (x, t)) (hslice t) (hsliceC t) (hsliceS t)).symm

set_option linter.style.haveILetI false in
private theorem cutoff_pairing_slice_norm_and_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : ∀ t, tsupport (fun x => v (x, t)) ⊆ D.carrier)
    (Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hZ : ∀ t, Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      (fun x => v (x, t))
      (hv.comp (contDiff_id.prodMk contDiff_const))
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
        hcv t)
      (hsv t)) (t : ℝ) :
    ‖Z t‖ = (eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
      (x, t)) p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier)).toReal ∧
    ‖Z t‖ ^ p.val = ∫ x,
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v (x, t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let φ : PParabolic.Space n → ℝ := fun x => v (x, t)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hv.comp (contDiff_id.prodMk contDiff_const)
  have hcφ : HasCompactSupport φ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
      hcv t
  have hsφ : tsupport φ ⊆ D.carrier := hsv t
  have hgradLp := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
    (D := D.carrier) p hφ hcφ
  letI c10gCutoffPairingSliceSpatialFinite : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  have hgradientEq (x : PParabolic.Space n) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v (x, t) =
        PParabolic.FunctionSpaces.smoothSpatialGradient φ x :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      ((hv.differentiable (by simp)) (x, t))).symm
  have hLpPower := PParabolic.Analysis.Internal.lp_norm_rpow_integral p
    (hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ))
  have hLpIntegral :
      ‖hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ)‖ ^ p.val =
        ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val ∂μ := by
    calc
      _ = ∫ x, ‖(hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) :
          PParabolic.Space n → PParabolic.HilbertVec n) x‖ ^ p.val ∂μ := hLpPower
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hgradLp.coeFn_toLp] with x hx
        rw [hx]
  constructor
  · calc
      ‖Z t‖ = ‖(Z t).gradientLp‖ :=
        PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient _
      _ = ‖hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ)‖ := by
        rw [hZ t]
        rw [_root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
          (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
          (hb := D.geometry.2.2.1) φ hφ hcφ hsφ]
      _ = (eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q μ).toReal :=
        Lp.norm_toLp _ hgradLp
      _ = (eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
          (x, t)) p.q μ).toReal := by
        congr 1
        apply eLpNorm_congr_ae
        exact Eventually.of_forall fun x => (hgradientEq x).symm
  · calc
      ‖Z t‖ ^ p.val =
          ‖hgradLp.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ)‖ ^ p.val := by
            rw [show ‖Z t‖ = ‖(Z t).gradientLp‖ from
              PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient _]
            rw [hZ t]
            rw [_root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
              (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
              (hb := D.geometry.2.2.1) φ hφ hcφ hsφ]
      _ = ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val ∂μ := hLpIntegral
      _ = ∫ x,
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v (x, t)‖ ^ p.val ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [φ]
        rw [(hgradientEq x).symm]

set_option linter.style.haveILetI false in
private theorem cutoff_pairing_memLp_on_strip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (_hR : 0 < R) (q : ℝ≥0∞) (v : ℝ → E) (hv : Continuous v) :
    MemLp v q (volume.restrict (Ioo R (2 * R))) := by
  let I : Set ℝ := Ioo R (2 * R)
  let μ : Measure ℝ := volume.restrict I
  letI c10gCutoffPairingStripTimeFinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := R) (b := 2 * R)).image hv |>.isBounded.exists_norm_le
  apply MemLp.of_bound hv.aestronglyMeasurable (max C 0)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htcc : t ∈ Icc R (2 * R) := ⟨ht.1.le, ht.2.le⟩
  exact (hC (v t) ⟨t, htcc, rfl⟩).trans (le_max_left _ _)

set_option linter.style.haveILetI false in
private theorem cutoff_pairing_energy_eq
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (R : ℝ) (_hR : 0 < R)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : ∀ t, tsupport (fun x => v (x, t)) ⊆ D.carrier)
    (Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (_hZcont : Continuous Z)
    (hZ : ∀ t, Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      (fun x => v (x, t))
      (hv.comp (contDiff_id.prodMk contDiff_const))
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
        hcv t)
      (hsv t)) :
    _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p (D.carrier ×ˢ Ioo R (2 * R)) v =
      ENNReal.ofReal (∫ t in Ioo R (2 * R), ‖Z t‖ ^ p.val) := by
  classical
  let I : Set ℝ := Ioo R (2 * R)
  let S : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ I
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν : Measure ℝ := volume.restrict I
  let raw : PParabolic.Space n × ℝ → ℝ := fun z =>
    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z‖ ^ p.val
  let F : ℝ → ℝ := fun t => ‖Z t‖
  letI c10gCutoffPairingEnergySpatialFinite : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI c10gCutoffPairingEnergyTimeFinite : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hmeasure : volume.restrict S = μ.prod ν := by
    dsimp [S, μ, ν, I, PParabolic.FunctionSpaces.spatialMeasure]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hgradCont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hv.of_le (by norm_num))
  have hgradCompact : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcv
  obtain ⟨C, hC⟩ := hgradCont.bounded_above_of_compact_support hgradCompact
  have hrawCont : Continuous raw := by
    exact (Real.continuous_rpow_const p.pos.le).comp hgradCont.norm
  have hrawNonneg (z : PParabolic.Space n × ℝ) : 0 ≤ raw z :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hrawBound (z : PParabolic.Space n × ℝ) : ‖raw z‖ ≤ (max C 0) ^ p.val := by
    rw [Real.norm_of_nonneg (hrawNonneg z)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((hC z).trans (le_max_left _ _)) p.pos.le
  have hrawMem : MemLp raw 1 (μ.prod ν) :=
    MemLp.of_bound hrawCont.aestronglyMeasurable ((max C 0) ^ p.val)
      (Eventually.of_forall hrawBound)
  have hrawInt : Integrable raw (μ.prod ν) := hrawMem.integrable le_rfl
  have hrawEnergyEq :
      _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p (D.carrier ×ˢ Ioo R (2 * R)) v =
        ENNReal.ofReal (∫ z, raw z ∂(μ.prod ν)) := by
    unfold _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy
    change ∫⁻ z, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z‖ ^ p.val
        ∂(volume.restrict S) = _
    rw [hmeasure]
    calc
      _ = ∫⁻ z, ENNReal.ofReal (raw z) ∂(μ.prod ν) := by
        apply lintegral_congr
        intro z
        dsimp [raw]
        exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le
      _ = ENNReal.ofReal (∫ z, raw z ∂(μ.prod ν)) := by
        symm
        apply ofReal_integral_eq_lintegral_ofReal hrawInt
        exact Eventually.of_forall hrawNonneg
  have hproduct :
      ∫ z, raw z ∂(μ.prod ν) = ∫ t, ∫ x, raw (x, t) ∂μ ∂ν :=
    MeasureTheory.integral_prod_symm raw hrawInt
  have hslice (t : ℝ) :
      ‖Z t‖ ^ p.val = ∫ x, raw (x, t) ∂μ := by
    exact (cutoff_pairing_slice_norm_and_energy hn p D v hv hcv hsv Z hZ t).2
  calc
    _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p (D.carrier ×ˢ Ioo R (2 * R)) v =
        ENNReal.ofReal (∫ z, raw z ∂(μ.prod ν)) := hrawEnergyEq
    _ = ENNReal.ofReal (∫ t, ‖Z t‖ ^ p.val ∂ν) := by
      rw [hproduct]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      exact (hslice t).symm
    _ = ENNReal.ofReal (∫ t in Ioo R (2 * R), ‖Z t‖ ^ p.val) := rfl

private theorem cutoff_pairing_eLpNorm_eq_energy_root
    {α : Type*} [MeasurableSpace α] (p : PParabolic.Exponent) (μ : Measure α)
    (F : α → ℝ) (hFnonneg : ∀ t, 0 ≤ F t)
    (hFmem : MemLp F p.q μ) (E : ℝ≥0∞)
    (hE : E = ENNReal.ofReal (∫ t, F t ^ p.val ∂μ)) :
    eLpNorm F p.q μ = E ^ (1 / p.val) := by
  have hnorm := hFmem.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne
  have hnorm' : eLpNorm F p.q μ = ENNReal.ofReal
      ((∫ t, ‖F t‖ ^ p.val ∂μ) ^ (1 / p.val)) := by
    simpa only [PParabolic.Exponent.q_toReal, one_div] using hnorm
  have hnormeq : ∫ t, ‖F t‖ ^ p.val ∂μ = ∫ t, F t ^ p.val ∂μ := by
    apply integral_congr_ae
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg t)]
  have hI0 : 0 ≤ ∫ t, F t ^ p.val ∂μ :=
    integral_nonneg fun t => Real.rpow_nonneg (hFnonneg t) _
  calc
    eLpNorm F p.q μ = ENNReal.ofReal
        ((∫ t, ‖F t‖ ^ p.val ∂μ) ^ (1 / p.val)) := hnorm'
    _ = (ENNReal.ofReal (∫ t, F t ^ p.val ∂μ)) ^ (1 / p.val) := by
      rw [hnormeq, ← ENNReal.ofReal_rpow_of_nonneg hI0
        (one_div_nonneg.mpr p.pos.le)]
    _ = E ^ (1 / p.val) := by rw [hE]

set_option linter.style.haveILetI false in
/--
The derivative pairing on the transition strip is controlled by the two raw
spacetime gradient energies, with a constant fixed before the strip radius.
-/
theorem infinite_horizon_cutoff_pairing {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (R : ℝ), 0 < R → ∀ (f g : PParabolic.Space n × ℝ → ℝ),
      ContDiff ℝ (∞ : ℕ∞ω) f → HasCompactSupport f →
      tsupport f ⊆ D.carrier ×ˢ (univ : Set ℝ) →
      ContDiff ℝ (∞ : ℕ∞ω) g → HasCompactSupport g →
      tsupport g ⊆ D.carrier ×ˢ (univ : Set ℝ) →
      let S := D.carrier ×ˢ Ioo R (2 * R)
      ENNReal.ofReal
          |∫ z in S, deriv (_root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff 0 R) z.2 * f z * g z| ≤
        ENNReal.ofReal (A * R ^ (-(2 / p.val))) *
          (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f) ^ (1 / p.val) *
          (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S g) ^ (1 / p.val) := by
  classical
  obtain ⟨C_D, hC_D, hEmbed⟩ :=
    _root_.PParabolic.FunctionSpaces.Internal.exists_smooth_slice_L2_le_gradient hn p hp D
  obtain ⟨C₀, hC₀, hDeriv⟩ :=
    _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_uniform_deriv_rayCutoff_bound 0
  refine ⟨C₀ * C_D ^ 2, mul_nonneg hC₀ (sq_nonneg C_D), ?_⟩
  intro R hR f g hf hcf hsf hg hcg hsg
  dsimp
  let I : Set ℝ := Ioo R (2 * R)
  let S : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ I
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν : Measure ℝ := volume.restrict I
  let η' : ℝ → ℝ := fun t => deriv (_root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff 0 R) t
  letI c10gCutoffPairingMainSpatialFinite : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI c10gCutoffPairingMainTimeFinite : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    dsimp [ν, I]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hmeasure : volume.restrict S = μ.prod ν := by
    dsimp [S, μ, ν, I, PParabolic.FunctionSpaces.spatialMeasure]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  obtain ⟨_, _, hcutSmooth, _, _, _, _⟩ :=
    _root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff_spec 0 hR
  have hη'cont : Continuous η' := by
    dsimp [η']
    exact hcutSmooth.continuous_deriv (by simp)
  have hη'bound (t : ℝ) : ‖η' t‖ ≤ C₀ / R := by
    dsimp [η']
    exact hDeriv R hR t
  have hsliceSupportF (t : ℝ) :
      tsupport (fun x => f (x, t)) ⊆ D.carrier := by
    intro x hx
    have hpre := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
      f t hx
    exact (hsf (by simpa using hpre)).1
  have hsliceSupportG (t : ℝ) :
      tsupport (fun x => g (x, t)) ⊆ D.carrier := by
    intro x hx
    have hpre := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
      g t hx
    exact (hsg (by simpa using hpre)).1
  obtain ⟨Zf, hZfcont, hZfeq⟩ :=
    cutoff_pairing_smooth_slice_path hn p D f hf hcf hsliceSupportF
  obtain ⟨Zg, hZgcont, hZgeq⟩ :=
    cutoff_pairing_smooth_slice_path hn p D g hg hcg hsliceSupportG
  let Ff : ℝ → ℝ := fun t => ‖Zf t‖
  let Fg : ℝ → ℝ := fun t => ‖Zg t‖
  have hFfcont : Continuous Ff := hZfcont.norm
  have hFgcont : Continuous Fg := hZgcont.norm
  have hFfnonneg (t : ℝ) : 0 ≤ Ff t := norm_nonneg _
  have hFgnonneg (t : ℝ) : 0 ≤ Fg t := norm_nonneg _
  have hFfmem : MemLp Ff p.q ν :=
    cutoff_pairing_memLp_on_strip R hR p.q Ff hFfcont
  have hFgmem : MemLp Fg p.q ν :=
    cutoff_pairing_memLp_on_strip R hR p.q Fg hFgcont
  have hFfEnergy : eLpNorm Ff p.q ν =
      (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f) ^ (1 / p.val) := by
    have hE := cutoff_pairing_energy_eq hn p D R hR f hf hcf
      hsliceSupportF Zf hZfcont hZfeq
    have hE' : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f =
        ENNReal.ofReal (∫ t, Ff t ^ p.val ∂ν) := by
      simpa [S, I, Ff, ν] using hE
    exact cutoff_pairing_eLpNorm_eq_energy_root p ν Ff hFfnonneg
      hFfmem (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f) hE'
  have hFgEnergy : eLpNorm Fg p.q ν =
      (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S g) ^ (1 / p.val) := by
    have hE := cutoff_pairing_energy_eq hn p D R hR g hg hcg
      hsliceSupportG Zg hZgcont hZgeq
    have hE' : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S g =
        ENNReal.ofReal (∫ t, Fg t ^ p.val ∂ν) := by
      simpa [S, I, Fg, ν] using hE
    exact cutoff_pairing_eLpNorm_eq_energy_root p ν Fg hFgnonneg
      hFgmem (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S g) hE'
  let HF : ℝ → ℝ := fun t => η' t * Ff t
  have hHFcont : Continuous HF := hη'cont.mul hFfcont
  have hHFmem : MemLp HF p.dual.q ν :=
    cutoff_pairing_memLp_on_strip R hR p.dual.q HF hHFcont
  have hstrip := _root_.PParabolic.FunctionSpaces.Internal.Evolution.eLpNorm_deriv_rayCutoff_smul_le_on_strip
    p hp (ContinuousLinearMap.id ℝ ℝ) Ff 0 R C₀ hR hC₀ hη'bound
      (by simpa [ν, I] using hFfmem)
  have hstrip' : eLpNorm HF p.dual.q ν ≤
      ENNReal.ofReal (C₀ * R ^ (-(2 / p.val))) * eLpNorm Ff p.q ν := by
    simpa [HF, η', ν, I, ContinuousLinearMap.norm_id] using hstrip
  have hpconj : p.dual.val.HolderConjugate p.val := by
    simpa only [PParabolic.Exponent.dual_val] using p.real_holder_conjugate.symm
  have hHolder := integral_mul_norm_le_Lp_mul_Lq hpconj hHFmem hFgmem
  have hHFnorm : (eLpNorm HF p.dual.q ν).toReal =
      (∫ t, ‖HF t‖ ^ p.dual.val ∂ν) ^ (1 / p.dual.val) := by
    have h := hHFmem.eLpNorm_eq_integral_rpow_norm
      p.dual.q_ne_zero p.dual.q_lt_top.ne
    rw [h]
    simp only [PParabolic.Exponent.q_toReal, one_div]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun t => by positivity) _)
  have hFgnorm : (eLpNorm Fg p.q ν).toReal =
      (∫ t, ‖Fg t‖ ^ p.val ∂ν) ^ (1 / p.val) := by
    have h := hFgmem.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne
    rw [h]
    simp only [PParabolic.Exponent.q_toReal, one_div]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun t => by positivity) _)
  have hHolder' : ∫ t, ‖HF t‖ * ‖Fg t‖ ∂ν ≤
      (eLpNorm HF p.dual.q ν).toReal * (eLpNorm Fg p.q ν).toReal := by
    calc
      _ ≤ (∫ t, ‖HF t‖ ^ p.dual.val ∂ν) ^ (1 / p.dual.val) *
          (∫ t, ‖Fg t‖ ^ p.val ∂ν) ^ (1 / p.val) := hHolder
      _ = _ := by rw [← hHFnorm, ← hFgnorm]
  letI c10gCutoffPairingTimeHolder : ENNReal.HolderTriple p.dual.q p.q 1 := by
    have hconjENN : ENNReal.HolderConjugate p.dual.q p.q := by
      simpa only [PParabolic.Exponent.dual_q, PParabolic.Exponent.dual_val,
        PParabolic.Exponent.q] using p.real_holder_conjugate.symm.ennrealOfReal
    exact hconjENN
  have hproductTimeInt : Integrable (fun t => HF t * Fg t) ν :=
    hHFmem.integrable_mul hFgmem
  let J : ℝ → ℝ := fun t => ∫ x, f (x, t) * g (x, t) ∂μ
  have hslicePairingBound (t : ℝ) : |J t| ≤ C_D ^ 2 * Ff t * Fg t := by
    let φ : PParabolic.Space n → ℝ := fun x => f (x, t)
    let ψ : PParabolic.Space n → ℝ := fun x => g (x, t)
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hf.comp (contDiff_id.prodMk contDiff_const)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hg.comp (contDiff_id.prodMk contDiff_const)
    have hcφ : HasCompactSupport φ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
        hcf t
    have hcψ : HasCompactSupport ψ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
        hcg t
    have hsφ : tsupport φ ⊆ D.carrier := hsliceSupportF t
    have hsψ : tsupport ψ ⊆ D.carrier := hsliceSupportG t
    have hφmem : MemLp φ 2 μ :=
      (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D.carrier
    have hψmem : MemLp ψ 2 μ :=
      (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D.carrier
    have hφgrad : eLpNorm
        (fun x => PParabolic.HilbertVec.ofVec fun i =>
          (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q μ =
        eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          f (x, t)) p.q μ := by
      apply eLpNorm_congr_ae
      exact Eventually.of_forall fun x => by
        change PParabolic.FunctionSpaces.smoothSpatialGradient φ x = _
        exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
          ((hf.differentiable (by simp)) (x, t))
    have hψgrad : eLpNorm
        (fun x => PParabolic.HilbertVec.ofVec fun i =>
          (fderiv ℝ ψ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q μ =
        eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          g (x, t)) p.q μ := by
      apply eLpNorm_congr_ae
      exact Eventually.of_forall fun x => by
        change PParabolic.FunctionSpaces.smoothSpatialGradient ψ x = _
        exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
          ((hg.differentiable (by simp)) (x, t))
    have hEmbedF := hEmbed φ hφ hcφ hsφ
    have hEmbedG := hEmbed ψ hψ hcψ hsψ
    rw [hφgrad] at hEmbedF
    rw [hψgrad] at hEmbedG
    have hFnorm : (eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        f (x, t)) p.q μ).toReal = Ff t :=
      (cutoff_pairing_slice_norm_and_energy hn p D f hf hcf hsliceSupportF
        Zf hZfeq t).1.symm
    have hGnorm : (eLpNorm (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        g (x, t)) p.q μ).toReal = Fg t :=
      (cutoff_pairing_slice_norm_and_energy hn p D g hg hcg hsliceSupportG
        Zg hZgeq t).1.symm
    have htwo : (2 : ℝ).HolderConjugate 2 := by
      exact ⟨by norm_num, by norm_num, by norm_num⟩
    have hHolder₂ := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) htwo
      (by norm_num at hφmem ⊢; exact hφmem) (by norm_num at hψmem ⊢; exact hψmem)
    have hφnorm : (eLpNorm φ 2 μ).toReal =
        (∫ x, ‖φ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      have h := hφmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      rw [h]
      have hroot : 0 ≤ (∫ x, ‖φ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        Real.rpow_nonneg (integral_nonneg fun x => by positivity) _
      convert ENNReal.toReal_ofReal hroot using 1; norm_num
    have hψnorm : (eLpNorm ψ 2 μ).toReal =
        (∫ x, ‖ψ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      have h := hψmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      rw [h]
      have hroot : 0 ≤ (∫ x, ‖ψ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        Real.rpow_nonneg (integral_nonneg fun x => by positivity) _
      convert ENNReal.toReal_ofReal hroot using 1; norm_num
    have hJbound : |J t| ≤ (eLpNorm φ 2 μ).toReal * (eLpNorm ψ 2 μ).toReal := by
      calc
        |J t| ≤ ∫ x, ‖φ x‖ * ‖ψ x‖ ∂μ := by
          calc
            _ = |∫ x, φ x * ψ x ∂μ| := by rfl
            _ ≤ ∫ x, |φ x * ψ x| ∂μ := abs_integral_le_integral_abs
            _ = _ := by
              apply integral_congr_ae
              filter_upwards with x
              rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (∫ x, ‖φ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫ x, ‖ψ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hHolder₂
        _ = _ := by rw [← hφnorm, ← hψnorm]
    have hEmbedF' : (eLpNorm φ 2 μ).toReal ≤ C_D * Ff t := by
      simpa [μ, hFnorm] using hEmbedF
    have hEmbedG' : (eLpNorm ψ 2 μ).toReal ≤ C_D * Fg t := by
      simpa [μ, hGnorm] using hEmbedG
    calc
      |J t| ≤ (eLpNorm φ 2 μ).toReal * (eLpNorm ψ 2 μ).toReal := hJbound
      _ ≤ (C_D * Ff t) * (C_D * Fg t) :=
        mul_le_mul hEmbedF' hEmbedG' (by positivity) (by positivity)
      _ = C_D ^ 2 * Ff t * Fg t := by ring
  have hpairCont : Continuous (fun z : PParabolic.Space n × ℝ =>
      η' z.2 * f z * g z) := by
    exact (hη'cont.comp continuous_snd).mul hf.continuous |>.mul hg.continuous
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hcf
  obtain ⟨Cg, hCg⟩ := hg.continuous.bounded_above_of_compact_support hcg
  have hpairBound (z : PParabolic.Space n × ℝ) :
      ‖η' z.2 * f z * g z‖ ≤ (C₀ / R) * (max Cf 0) * (max Cg 0) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hη'bound z.2)
        ((hCf z).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
      ((hCg z).trans (le_max_left _ _)) (by positivity) (by positivity)
  have hpairMem : MemLp (fun z : PParabolic.Space n × ℝ =>
      η' z.2 * f z * g z) 1 (μ.prod ν) :=
    MemLp.of_bound hpairCont.aestronglyMeasurable
      ((C₀ / R) * (max Cf 0) * (max Cg 0)) (Eventually.of_forall hpairBound)
  have hpairInt : Integrable (fun z : PParabolic.Space n × ℝ =>
      η' z.2 * f z * g z) (μ.prod ν) := hpairMem.integrable le_rfl
  have hpairFubini :
      (∫ z in S, η' z.2 * f z * g z) = ∫ t, η' t * J t ∂ν := by
    rw [hmeasure]
    calc
      _ = ∫ t, ∫ x, η' t * f (x, t) * g (x, t) ∂μ ∂ν :=
        by exact MeasureTheory.integral_prod_symm _ hpairInt
      _ = ∫ t, η' t * J t ∂ν := by
        apply integral_congr_ae
        filter_upwards with t
        calc
          ∫ x, η' t * f (x, t) * g (x, t) ∂μ =
              ∫ x, η' t * (f (x, t) * g (x, t)) ∂μ := by
                apply integral_congr_ae
                filter_upwards with x
                ring
          _ = η' t * J t := by rw [integral_const_mul]
  have hpairTimeInt : Integrable (fun t => η' t * J t) ν := by
    have h := hpairInt.integral_prod_right
    apply h.congr
    filter_upwards with t
    calc
      ∫ x, η' t * f (x, t) * g (x, t) ∂μ =
          ∫ x, η' t * (f (x, t) * g (x, t)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with x
            ring
      _ = η' t * J t := by rw [integral_const_mul]
  have hpairAbsInt : Integrable (fun t => |η' t * J t|) ν := by
    simpa only [Real.norm_eq_abs] using hpairTimeInt.norm
  have hProductTimeInt : Integrable (fun t => ‖HF t‖ * ‖Fg t‖) ν := by
    simpa [HF, norm_mul] using hproductTimeInt.norm
  have hmajorInt : Integrable (fun t => C_D ^ 2 * (‖HF t‖ * ‖Fg t‖)) ν :=
    hProductTimeInt.const_mul (C_D ^ 2)
  have hpointTime (t : ℝ) :
      |η' t * J t| ≤ C_D ^ 2 * (‖HF t‖ * ‖Fg t‖) := by
    rw [abs_mul]
    calc
      |η' t| * |J t| ≤ |η' t| * (C_D ^ 2 * Ff t * Fg t) :=
        mul_le_mul_of_nonneg_left (hslicePairingBound t) (abs_nonneg _)
      _ = C_D ^ 2 * (‖HF t‖ * ‖Fg t‖) := by
        simp [HF, Real.norm_eq_abs, abs_of_nonneg (hFfnonneg t), abs_of_nonneg (hFgnonneg t)]
        ring
  have hrealPair :
      |∫ z in S, η' z.2 * f z * g z| ≤
        (C₀ * C_D ^ 2 * R ^ (-(2 / p.val))) *
          (eLpNorm Ff p.q ν).toReal * (eLpNorm Fg p.q ν).toReal := by
    have hStripFinite : eLpNorm HF p.dual.q ν ≤
        ENNReal.ofReal (C₀ * R ^ (-(2 / p.val))) * eLpNorm Ff p.q ν := hstrip'
    have hRhsFinite :
        ENNReal.ofReal (C₀ * R ^ (-(2 / p.val))) * eLpNorm Ff p.q ν ≠ ⊤ := by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFfmem.eLpNorm_ne_top
    have hStripToReal := ENNReal.toReal_mono hRhsFinite hStripFinite
    have hCoeffNonneg : 0 ≤ C₀ * R ^ (-(2 / p.val)) := by positivity
    have hStripToReal' : (eLpNorm HF p.dual.q ν).toReal ≤
        (C₀ * R ^ (-(2 / p.val))) * (eLpNorm Ff p.q ν).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCoeffNonneg] using hStripToReal
    calc
      |∫ z in S, η' z.2 * f z * g z| = |∫ t, η' t * J t ∂ν| := by
        rw [hpairFubini]
      _ ≤ ∫ t, |η' t * J t| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ t, C_D ^ 2 * (‖HF t‖ * ‖Fg t‖) ∂ν :=
        integral_mono_ae hpairAbsInt hmajorInt (ae_of_all _ hpointTime)
      _ = C_D ^ 2 * ∫ t, ‖HF t‖ * ‖Fg t‖ ∂ν := by
        rw [integral_const_mul]
      _ ≤ C_D ^ 2 * ((eLpNorm HF p.dual.q ν).toReal *
          (eLpNorm Fg p.q ν).toReal) :=
        mul_le_mul_of_nonneg_left hHolder' (sq_nonneg C_D)
      _ ≤ C_D ^ 2 * ((C₀ * R ^ (-(2 / p.val)) *
          (eLpNorm Ff p.q ν).toReal) * (eLpNorm Fg p.q ν).toReal) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hStripToReal' (ENNReal.toReal_nonneg))
          (sq_nonneg C_D)
      _ = (C₀ * C_D ^ 2 * R ^ (-(2 / p.val))) *
          (eLpNorm Ff p.q ν).toReal * (eLpNorm Fg p.q ν).toReal := by ring
  have hrootF : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f ^ (1 / p.val) =
      ENNReal.ofReal ((eLpNorm Ff p.q ν).toReal) := by
    rw [← hFfEnergy]
    exact (ENNReal.ofReal_toReal hFfmem.eLpNorm_ne_top).symm
  have hrootG : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S g ^ (1 / p.val) =
      ENNReal.ofReal ((eLpNorm Fg p.q ν).toReal) := by
    rw [← hFgEnergy]
    exact (ENNReal.ofReal_toReal hFgmem.eLpNorm_ne_top).symm
  calc
    ENNReal.ofReal |∫ z in S, η' z.2 * f z * g z| ≤
        ENNReal.ofReal ((C₀ * C_D ^ 2 * R ^ (-(2 / p.val))) *
          (eLpNorm Ff p.q ν).toReal * (eLpNorm Fg p.q ν).toReal) :=
      ENNReal.ofReal_le_ofReal hrealPair
    _ = ENNReal.ofReal (C₀ * C_D ^ 2 * R ^ (-(2 / p.val))) *
        _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f ^ (1 / p.val) *
        _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S g ^ (1 / p.val) := by
      have hcoeff : 0 ≤ C₀ * C_D ^ 2 * R ^ (-(2 / p.val)) := by positivity
      rw [show C₀ * C_D ^ 2 * R ^ (-(2 / p.val)) *
        (eLpNorm Ff p.q ν).toReal * (eLpNorm Fg p.q ν).toReal =
          (C₀ * C_D ^ 2 * R ^ (-(2 / p.val))) *
            ((eLpNorm Ff p.q ν).toReal * (eLpNorm Fg p.q ν).toReal) by ring]
      rw [ENNReal.ofReal_mul hcoeff, ENNReal.ofReal_mul (ENNReal.toReal_nonneg)]
      rw [hrootF, hrootG]
      ring

/--
The literal cost of a smooth function on the positive continuation ray.
-/
def horizonRayCost {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) : ℝ≥0∞ :=
  let U := PParabolic.GeneralReference.continuation D b
  _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p U f +
    (⨆ ψ : {g : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) g ∧ HasCompactSupport g ∧
        tsupport g ⊆ U ∧ _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p U g ≤ 1},
      ENNReal.ofReal |∫ z in U, f z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^ p.dual.val

private theorem cutoff_testSpatialGradient_temporal_mul {n : ℕ}
    (q : ℝ → ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun y => q y.2 * ψ y) z =
      q z.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z := by
  apply PiLp.ext
  intro i
  have hqd : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => q y.2) z :=
    (hq.differentiable (by simp)).differentiableAt.comp z differentiableAt_snd
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
  have hdt : fderiv ℝ (fun y : PParabolic.Space n × ℝ => q y.2) z =
      (fderiv ℝ q z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hq.differentiable (by simp)).differentiableAt differentiableAt_snd)
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => q y.2) * ψ) z)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  rw [fderiv_mul hqd hψd, hdt]
  change q z.2 * (fderiv ℝ ψ z)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) +
      ψ z * (fderiv ℝ q z.2) 0 = _
  rw [map_zero, mul_zero, add_zero]
  rfl

private theorem cutoff_testTimeDerivative_temporal_mul {n : ℕ}
    (q : ℝ → ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (fun y => q y.2 * ψ y) z =
      deriv q z.2 * ψ z + q z.2 *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z := by
  have hqd : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => q y.2) z :=
    (hq.differentiable (by simp)).differentiableAt.comp z differentiableAt_snd
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
  have hdt : fderiv ℝ (fun y : PParabolic.Space n × ℝ => q y.2) z =
      (fderiv ℝ q z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hq.differentiable (by simp)).differentiableAt differentiableAt_snd)
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => q y.2) * ψ) z) (0, 1) = _
  rw [fderiv_mul hqd hψd, hdt]
  change q z.2 * (fderiv ℝ ψ z) (0, 1) +
    ψ z * (fderiv ℝ q z.2) 1 = _
  rw [fderiv_apply_one_eq_deriv]
  dsimp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative]
  ring

private theorem cutoff_time_hyperplane_null {n : ℕ} (t : ℝ) :
    (volume : Measure (PParabolic.Space n × ℝ)) {z | z.2 = t} = 0 := by
  have hset : {z : PParabolic.Space n × ℝ | z.2 = t} =
      (univ : Set (PParabolic.Space n)) ×ˢ ({t} : Set ℝ) := by
    ext z
    simp
  rw [hset, Measure.volume_eq_prod (PParabolic.Space n) ℝ, Measure.prod_prod]
  simp

/--
For each finite budget and positive additive error, there is a positive radius threshold. Every cutoff radius above or equal to that threshold gives ray cost at most the finite-window cost plus the error, provided the window ends after twice the radius.
-/
theorem infinite_horizon_cutoff_cost {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) :
    ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R H : ℝ, R₀ ≤ R → 2 * R < H →
        ∀ f : PParabolic.Space n × ℝ → ℝ,
          ContDiff ℝ (∞ : ℕ∞ω) f → HasCompactSupport f →
          tsupport f ⊆ D.carrier ×ˢ (univ : Set ℝ) →
          _root_.PParabolic.GeneralReference.truncatedWCost p D 0 H f ≤ ENNReal.ofReal B →
          let w : PParabolic.Space n × ℝ → ℝ := fun z =>
            _root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff 0 R z.2 * f z
          ContDiff ℝ (∞ : ℕ∞ω) w ∧ HasCompactSupport w ∧
          tsupport w ⊆ D.carrier ×ˢ (univ : Set ℝ) ∧
          horizonRayCost p D 0 w ≤
            _root_.PParabolic.GeneralReference.truncatedWCost p D 0 H f + ENNReal.ofReal ε := by
  classical
  intro B ε hB hε
  obtain ⟨A, hA0, hA⟩ := infinite_horizon_cutoff_pairing hn p hp D
  let r : ℝ := p.dual.val
  have hr : 0 < r := by exact p.dual.pos
  let L : ℝ := B ^ (1 / r)
  have hpowContinuous : Continuous (fun x : ℝ => x ^ r) :=
    Real.continuous_rpow_const hr.le
  have hpowUniform : UniformContinuousOn (fun x : ℝ => x ^ r) (Icc 0 (L + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hpowContinuous.continuousOn
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hpowUniform ε hε
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀δ : δ₀ ≤ δ := min_le_left _ _
  have hδ₀one : δ₀ ≤ 1 := min_le_right _ _
  have hexp : 0 < 2 / p.val := by positivity
  have hpowTail : Tendsto (fun R : ℝ => R ^ (-(2 / p.val))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hexp
  have herror : Tendsto
      (fun R : ℝ => (A * B ^ (1 / p.val)) * R ^ (-(2 / p.val)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      hpowTail.const_mul (A * B ^ (1 / p.val))
  have hsmallEvent : ∀ᶠ R : ℝ in atTop,
      (A * B ^ (1 / p.val)) * R ^ (-(2 / p.val)) < δ₀ := by
    filter_upwards [(Metric.tendsto_nhds.1 herror) δ₀ hδ₀,
      eventually_gt_atTop (0 : ℝ)] with R hR hRpos
    have hnonneg : 0 ≤ (A * B ^ (1 / p.val)) * R ^ (-(2 / p.val)) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hR
    exact hR
  obtain ⟨Rbase, hRbase⟩ := Filter.eventually_atTop.1 hsmallEvent
  refine ⟨max 1 Rbase, by positivity, ?_⟩
  intro R H hR hRH f hf hcf hsf hcost
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity : (0 : ℝ) < max 1 Rbase) hR
  have herrorR : (A * B ^ (1 / p.val)) * R ^ (-(2 / p.val)) < δ₀ :=
    hRbase R (le_trans (le_max_right 1 Rbase) hR)
  obtain ⟨Cη, hCη, hηsmooth, hηrange, hηone, hηzero, hηderiv⟩ :=
    _root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff_spec 0 hRpos
  let η : ℝ → ℝ := _root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff 0 R
  let ηsp : PParabolic.Space n × ℝ → ℝ := fun z => η z.2
  let w : PParabolic.Space n × ℝ → ℝ := fun z => ηsp z * f z
  change ContDiff ℝ (∞ : ℕ∞ω) w ∧ HasCompactSupport w ∧
      tsupport w ⊆ D.carrier ×ˢ (univ : Set ℝ) ∧
      horizonRayCost p D 0 w ≤
        _root_.PParabolic.GeneralReference.truncatedWCost p D 0 H f + ENNReal.ofReal ε
  have hηsp : ContDiff ℝ (∞ : ℕ∞ω) ηsp := hηsmooth.comp contDiff_snd
  have hw : ContDiff ℝ (∞ : ℕ∞ω) w := hηsp.mul hf
  have hwCompact : HasCompactSupport w := hcf.mono' (by
    intro z hz
    apply subset_tsupport f
    apply Function.mem_support.mpr
    exact right_ne_zero_of_mul (Function.mem_support.mp hz))
  have hwSupport : tsupport w ⊆ D.carrier ×ˢ (univ : Set ℝ) := by
    exact tsupport_mul_subset_right.trans hsf
  refine ⟨hw, hwCompact, hwSupport, ?_⟩
  let U : Set (PParabolic.Space n × ℝ) :=
    PParabolic.GeneralReference.continuation D 0
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo (0 : ℝ) H
  let S : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo R (2 * R)
  let gradCost : (PParabolic.Space n × ℝ → ℝ) →
      (PParabolic.Space n × ℝ → ℝ≥0∞) := fun g z =>
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g z‖ ^ p.val
  let FiniteTest : Type := {g : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Q ∧ (∫⁻ z in Q, gradCost g z) ≤ 1}
  let N : ℝ≥0∞ := ⨆ ψ : FiniteTest,
      ENNReal.ofReal |∫ z in Q, f z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|
  have hfiniteCostEq :
      _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f + N ^ r = _root_.PParabolic.GeneralReference.truncatedWCost p D 0 H f := by
    rfl
  have hcost' : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f + N ^ r ≤ ENNReal.ofReal B := by
    have hcost'' := hcost
    rw [← hfiniteCostEq] at hcost''
    exact hcost''
  have hfiniteGradient : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f ≤ ENNReal.ofReal B := by
    have hle : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f ≤
        _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f + N ^ r :=
      le_add_of_nonneg_right bot_le
    exact hle.trans hcost'
  have hfiniteDual : N ^ r ≤ ENNReal.ofReal B := by
    have hle : N ^ r ≤ _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f + N ^ r := by
      rw [add_comm]
      exact le_add_of_nonneg_right bot_le
    exact hle.trans hcost'
  have hNpowTop : N ^ r < (⊤ : ℝ≥0∞) := lt_of_le_of_lt hfiniteDual ENNReal.ofReal_lt_top
  have hNtop : N ≠ (⊤ : ℝ≥0∞) := by
    have hNlt : N < (⊤ : ℝ≥0∞) := (ENNReal.rpow_lt_top_iff_of_pos hr).1 hNpowTop
    exact ne_of_lt hNlt
  have hNrep : N = ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal hNtop).symm
  have hNpowReal : N.toReal ^ r ≤ B := by
    have hpowEq : N ^ r = ENNReal.ofReal (N.toReal ^ r) := by
      calc
        N ^ r = (ENNReal.ofReal N.toReal) ^ r :=
          congrArg (fun x : ℝ≥0∞ => x ^ r) hNrep
        _ = ENNReal.ofReal (N.toReal ^ r) :=
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le
    have h := hfiniteDual
    rw [hpowEq] at h
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 h
  have hNleL : N.toReal ≤ L := by
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg r)
      hNpowReal (le_of_lt (one_div_pos.mpr hr))
    have hleft : (N.toReal ^ r) ^ (1 / r) = N.toReal := by
      rw [show (1 : ℝ) / r = r⁻¹ by field_simp]
      exact Real.rpow_rpow_inv ENNReal.toReal_nonneg hr.ne'
    rw [hleft] at hroot
    exact hroot
  let dR : ℝ := A * R ^ (-(2 / p.val)) * B ^ (1 / p.val)
  have hdRnonneg : 0 ≤ dR := by dsimp [dR]; positivity
  have hdRsmall : dR < δ₀ := by
    dsimp [dR]
    calc
      A * R ^ (-(2 / p.val)) * B ^ (1 / p.val) =
          (A * B ^ (1 / p.val)) * R ^ (-(2 / p.val)) := by ring
      _ < δ₀ := herrorR
  have hpowerIncrement : (N.toReal + dR) ^ r ≤ N.toReal ^ r + ε := by
    have hNnonneg : 0 ≤ N.toReal := ENNReal.toReal_nonneg
    have hdLtOne : dR < 1 := lt_of_lt_of_le hdRsmall hδ₀one
    have hyUpper : N.toReal + dR ≤ L + 1 := by linarith
    have hNmem : N.toReal ∈ Icc (0 : ℝ) (L + 1) := ⟨hNnonneg, by linarith⟩
    have hyMem : N.toReal + dR ∈ Icc (0 : ℝ) (L + 1) :=
      ⟨by linarith, hyUpper⟩
    have hdist : dist (N.toReal + dR) N.toReal < δ := by
      rw [Real.dist_eq]
      rw [show N.toReal + dR - N.toReal = dR by ring, abs_of_nonneg hdRnonneg]
      exact lt_of_lt_of_le hdRsmall hδ₀δ
    have hmod' := hmod (N.toReal + dR) hyMem N.toReal hNmem hdist
    have hpowMono : N.toReal ^ r ≤ (N.toReal + dR) ^ r :=
      Real.rpow_le_rpow hNnonneg (by linarith) hr.le
    have hdistPow : |(N.toReal + dR) ^ r - N.toReal ^ r| < ε := by
      simpa only [Real.dist_eq] using hmod'
    rw [abs_of_nonneg (sub_nonneg.mpr hpowMono)] at hdistPow
    linarith
  let RayTest : Type := {g : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∧ _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p U g ≤ 1}
  let M : ℝ≥0∞ := ⨆ ψ : RayTest,
      ENNReal.ofReal |∫ z in U, w z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|
  have hgradWFormula (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z =
        η z.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z :=
    cutoff_testSpatialGradient_temporal_mul η f hηsmooth hf z
  have hgradWPoint (z : PParabolic.Space n × ℝ) : gradCost w z ≤ gradCost f z := by
    dsimp [gradCost]
    rw [hgradWFormula z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hηrange z.2).1]
    have hgrad : 0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ := norm_nonneg _
    have hnorm : η z.2 * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ≤
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ := by
      simpa [mul_comm] using mul_le_of_le_one_right hgrad (hηrange z.2).2
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm) p.pos.le
  have hUmeas : MeasurableSet U := D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hQmeas : MeasurableSet Q := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hQsubsetU : Q ⊆ U := by
    intro z hz
    exact ⟨hz.1, hz.2.1⟩
  have hWoutside : ∫⁻ z in U \ Q, gradCost w z = 0 := by
    have hdiffMeas : MeasurableSet (U \ Q) := hUmeas.diff hQmeas
    calc
      _ = ∫⁻ z in U \ Q, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hdiffMeas] with z hz
        rcases hz with ⟨hzU, hznotQ⟩
        change z.1 ∈ D.carrier ∧ 0 < z.2 at hzU
        change ¬ (z.1 ∈ D.carrier ∧ 0 < z.2 ∧ z.2 < H) at hznotQ
        have htime : H ≤ z.2 := by
          have hnot : ¬ z.2 < H := by
            intro hlt
            exact hznotQ ⟨hzU.1, hzU.2, hlt⟩
          exact le_of_not_gt hnot
        have hηz : η z.2 = 0 := hηzero z.2 (le_trans (by nlinarith [hRH]) htime)
        have hgradz : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z = 0 := by
          rw [hgradWFormula z, hηz, zero_smul]
        simp [gradCost, hgradz, p.pos]
      _ = 0 := by simp
  have hsplit :
      (∫⁻ z in U ∩ Q, gradCost w z) + (∫⁻ z in U \ Q, gradCost w z) =
        ∫⁻ z in U, gradCost w z :=
    lintegral_inter_add_sdiff (μ := volume) (gradCost w) U hQmeas
  have hrayGradient : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p U w ≤
      _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f := by
    have hinter : U ∩ Q = Q := Set.inter_eq_right.mpr hQsubsetU
    rw [hinter, hWoutside, add_zero] at hsplit
    change (∫⁻ z in U, gradCost w z) ≤ (∫⁻ z in Q, gradCost f z)
    rw [← hsplit]
    exact lintegral_mono hgradWPoint
  have hraySup : M ≤ N + ENNReal.ofReal dR := by
    refine iSup_le fun ψ => ?_
    let χ : PParabolic.Space n × ℝ → ℝ := fun z => ηsp z * ψ.val z
    have hψD : tsupport ψ.val ⊆ D.carrier ×ˢ (univ : Set ℝ) := by
      have : U ⊆ D.carrier ×ˢ (univ : Set ℝ) := by
        intro z hz
        exact ⟨hz.1, mem_univ z.2⟩
      exact ψ.property.2.2.1.trans this
    have hχSmooth : ContDiff ℝ (∞ : ℕ∞ω) χ := hηsp.mul ψ.property.1
    have hχCompact : HasCompactSupport χ := ψ.property.2.1.mono' (by
      intro z hz
      apply subset_tsupport ψ.val
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp hz))
    have hχUpper : tsupport χ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Iic (2 * R) := by
      change closure (Function.support χ) ⊆ _
      apply closure_minimal _ (isClosed_univ.prod isClosed_Iic)
      intro z hz
      have hχne : χ z ≠ 0 := Function.mem_support.mp hz
      have ht : z.2 ≤ 2 * R := by
        by_contra hnot
        have hgt : 2 * R < z.2 := lt_of_not_ge hnot
        have hzη := hηzero z.2 (by simpa [zero_add] using le_of_lt hgt)
        exact hχne (by simp [χ, ηsp, η, hzη])
      exact ⟨mem_univ _, ht⟩
    have hχSupport : tsupport χ ⊆ Q := by
      intro z hz
      have hzψ := (tsupport_mul_subset_right.trans ψ.property.2.2.1) hz
      have hzupper := hχUpper hz
      refine ⟨hzψ.1, ?_⟩
      exact ⟨hzψ.2, lt_of_le_of_lt hzupper.2 hRH⟩
    have hQsubsetU : Q ⊆ U := by
      intro z hz
      exact ⟨hz.1, hz.2.1⟩
    have hSsubsetQ : S ⊆ Q := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      constructor
      · exact lt_trans (by positivity : (0 : ℝ) < R) hz.2.1
      · exact lt_trans hz.2.2 (by nlinarith [hRH])
    have htestGrad (z : PParabolic.Space n × ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z =
          η z.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z :=
      cutoff_testSpatialGradient_temporal_mul η ψ.val hηsmooth ψ.property.1 z
    have htestGradCost (z : PParabolic.Space n × ℝ) : gradCost χ z ≤ gradCost ψ.val z := by
      dsimp [gradCost]
      rw [htestGrad z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hηrange z.2).1]
      have hgrad : 0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ :=
        norm_nonneg _
      have hnorm : η z.2 *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ≤
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ := by
        simpa [mul_comm] using mul_le_of_le_one_right hgrad (hηrange z.2).2
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm) p.pos.le
    have hχenergy : (∫⁻ z in Q, gradCost χ z) ≤ 1 := by
      calc
        _ ≤ ∫⁻ z in Q, gradCost ψ.val z := lintegral_mono htestGradCost
        _ ≤ ∫⁻ z in U, gradCost ψ.val z := lintegral_mono_set hQsubsetU
        _ = _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p U ψ.val := rfl
        _ ≤ 1 := ψ.property.2.2.2
    let ψH : FiniteTest := ⟨χ, hχSmooth, hχCompact, hχSupport, hχenergy⟩
    have hcommPoint (z : PParabolic.Space n × ℝ) :
        f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z =
          deriv η z.2 * f z * ψ.val z +
            w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z := by
      rw [cutoff_testTimeDerivative_temporal_mul η ψ.val hηsmooth ψ.property.1 z]
      dsimp [w, ηsp]
      ring
    have htestDerivSupport (g : PParabolic.Space n × ℝ → ℝ) :
        tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g) ⊆ tsupport g := by
      change tsupport (fderiv ℝ g · (0, 1)) ⊆ tsupport g
      exact tsupport_fderiv_apply_subset ℝ (0, 1)
    let F : PParabolic.Space n × ℝ → ℝ := fun z =>
      f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z
    let G : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv η z.2 * f z * ψ.val z
    let J : PParabolic.Space n × ℝ → ℝ := fun z =>
      w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z
    have hFsupport : Function.support F ⊆ Q := by
      intro z hz
      have hderivNe : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z ≠ 0 := by
        intro heq
        apply hz
        simp [F, heq]
      exact hχSupport (htestDerivSupport χ
        (subset_tsupport _ (Function.mem_support.mpr hderivNe)))
    have hJsupport : Function.support J ⊆ U := by
      intro z hz
      have hderivNe : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ≠ 0 := by
        intro heq
        apply hz
        simp [J, heq]
      exact ψ.property.2.2.1 (htestDerivSupport ψ.val
        (subset_tsupport _ (Function.mem_support.mpr hderivNe)))
    have hderivCont (g : PParabolic.Space n × ℝ → ℝ)
        (hg : ContDiff ℝ (∞ : ℕ∞ω) g) :
        Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g) := by
      change Continuous (fun z => fderiv ℝ g z (0, 1))
      exact (hg.continuous_fderiv_apply (by simp)).comp
        (continuous_id.prodMk continuous_const)
    have hderivCompact (g : PParabolic.Space n × ℝ → ℝ)
        (hg : HasCompactSupport g) :
        HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g) := by
      change HasCompactSupport (fderiv ℝ g · (0, 1))
      exact hg.fderiv_apply ℝ (0, 1)
    have hFcont : Continuous F := (hf.continuous.mul (hderivCont χ hχSmooth))
    have hFcompact : HasCompactSupport F := (hderivCompact χ hχCompact).mul_left
    have hFint : Integrable F volume := hFcont.integrable_of_hasCompactSupport hFcompact
    have hJcont : Continuous J := hw.continuous.mul (hderivCont ψ.val ψ.property.1)
    have hJcompact : HasCompactSupport J := (hderivCompact ψ.val ψ.property.2.1).mul_left
    have hJint : Integrable J volume := hJcont.integrable_of_hasCompactSupport hJcompact
    have hGcont : Continuous G :=
      (hηsmooth.continuous_deriv (by simp)).comp continuous_snd |>.mul hf.continuous |>.mul
        ψ.property.1.continuous
    have hGcompact : HasCompactSupport G := hcf.mono' (by
      intro z hz
      apply subset_tsupport f
      apply Function.mem_support.mpr
      have hne : deriv η z.2 * f z * ψ.val z ≠ 0 := Function.mem_support.mp hz
      by_contra hfz
      exact hne (by simp [hfz]))
    have hGint : Integrable G volume := hGcont.integrable_of_hasCompactSupport hGcompact
    have hRsingle : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), z.2 ≠ R := by
      rw [ae_iff]
      simpa only [not_not] using cutoff_time_hyperplane_null (n := n) R
    have hHsingle : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), z.2 ≠ 2 * R := by
      rw [ae_iff]
      simpa only [not_not] using cutoff_time_hyperplane_null (n := n) (2 * R)
    have hGindicator : G =ᵐ[volume] S.indicator G := by
      filter_upwards [hRsingle, hHsingle] with z hzR hzH
      by_cases hzS : z ∈ S
      · simp [hzS]
      · by_cases hspace : z.1 ∈ D.carrier
        · have htimeNot : z.2 ∉ Ioo R (2 * R) := by
            intro ht
            exact hzS ⟨hspace, ht⟩
          have hsplitTime : z.2 < R ∨ 2 * R < z.2 := by
            rcases lt_or_ge z.2 R with hleft | hleft
            · exact Or.inl hleft
            · by_cases hright : 2 * R ≤ z.2
              · exact Or.inr (lt_of_le_of_ne hright (Ne.symm hzH))
              · exfalso
                exact htimeNot ⟨lt_of_le_of_ne hleft (Ne.symm hzR), lt_of_not_ge hright⟩
          rcases hsplitTime with ht | ht
          · have hzero := _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuationCutoff_deriv_eq_zero_left 0 R z.2 hRpos (by simpa using ht)
            have hzeroη : deriv η z.2 = 0 := by simpa [η] using hzero
            have hGz : G z = 0 := by simp [G, hzeroη]
            simp [hzS, hGz]
          · have hzero := _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuationCutoff_deriv_eq_zero_right 0 R z.2 hRpos (by simpa using ht)
            have hzeroη : deriv η z.2 = 0 := by simpa [η] using hzero
            have hGz : G z = 0 := by simp [G, hzeroη]
            simp [hzS, hGz]
        · have hfz : f z = 0 := by
            by_contra hne
            exact hspace (hsf (subset_tsupport f (Function.mem_support.mpr hne)) |>.1)
          have hGz : G z = 0 := by simp [G, hfz]
          simp [hzS, hGz]
    have hGset : (∫ z, G z) = ∫ z in S, G z := by
      calc
        _ = ∫ z, S.indicator G z := integral_congr_ae hGindicator
        _ = ∫ z in S, G z := integral_indicator (D.geometry.1.measurableSet.prod measurableSet_Ioo)
    have hFindicator : F =ᵐ[volume] Q.indicator F := by
      filter_upwards [] with z
      by_cases hz : z ∈ Q
      · simp [hz]
      · have hzero : F z = 0 := by
          by_contra hne
          exact hz (hFsupport (Function.mem_support.mpr hne))
        simp [hz, hzero]
    have hJindicator : J =ᵐ[volume] U.indicator J := by
      filter_upwards [] with z
      by_cases hz : z ∈ U
      · simp [hz]
      · have hzero : J z = 0 := by
          by_contra hne
          exact hz (hJsupport (Function.mem_support.mpr hne))
        simp [hz, hzero]
    have hFset : (∫ z in Q, F z) = ∫ z, F z := by
      calc
        _ = ∫ z, Q.indicator F z := (integral_indicator hQmeas).symm
        _ = ∫ z, F z := integral_congr_ae hFindicator.symm
    have hJset : (∫ z in U, J z) = ∫ z, J z := by
      calc
        _ = ∫ z, U.indicator J z := (integral_indicator hUmeas).symm
        _ = ∫ z, J z := integral_congr_ae hJindicator.symm
    have hpairIdentity :
        (∫ z in Q, F z) = (∫ z in S, G z) + (∫ z in U, J z) := by
      calc
        (∫ z in Q, F z) = ∫ z, F z := hFset
        _ = ∫ z, (G z + J z) := by
          apply integral_congr_ae
          filter_upwards [] with z
          simpa [F, G, J] using hcommPoint z
        _ = (∫ z, G z) + (∫ z, J z) := integral_add hGint hJint
        _ = (∫ z in S, G z) + (∫ z in U, J z) := by rw [hGset, ← hJset]
    have hrealPair :
        |∫ z in U, J z| ≤ |∫ z in Q, F z| + |∫ z in S, G z| := by
      have heq : (∫ z in U, J z) = (∫ z in Q, F z) - (∫ z in S, G z) := by
        rw [hpairIdentity]
        ring
      rw [heq]
      exact abs_sub _ _
    have hfinitePair : ENNReal.ofReal |∫ z in Q, F z| ≤ N :=
      le_iSup_of_le ψH le_rfl
    have hcommBound : ENNReal.ofReal |∫ z in S, G z| ≤ ENNReal.ofReal dR := by
      have hEfS : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f ≤ ENNReal.ofReal B :=
        (lintegral_mono_set hSsubsetQ).trans hfiniteGradient
      have hEψS : _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S ψ.val ≤ 1 :=
        (lintegral_mono_set (Set.Subset.trans hSsubsetQ hQsubsetU)).trans ψ.property.2.2.2
      have hpRoot : 0 ≤ 1 / p.val := by positivity
      have hfRoot :
          (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f) ^ (1 / p.val) ≤
            ENNReal.ofReal (B ^ (1 / p.val)) := by
        calc
          _ ≤ (ENNReal.ofReal B) ^ (1 / p.val) := ENNReal.rpow_le_rpow hEfS hpRoot
          _ = ENNReal.ofReal (B ^ (1 / p.val)) :=
            ENNReal.ofReal_rpow_of_nonneg hB hpRoot
      have hψRoot :
          (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S ψ.val) ^ (1 / p.val) ≤ 1 := by
        calc
          _ ≤ (1 : ℝ≥0∞) ^ (1 / p.val) := ENNReal.rpow_le_rpow hEψS hpRoot
          _ = 1 := by simp
      have hpBound := hA R hRpos f ψ.val hf hcf hsf ψ.property.1 ψ.property.2.1 hψD
      change ENNReal.ofReal |∫ z in S,
        deriv (_root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff 0 R) z.2 * f z * ψ.val z| ≤ _ at hpBound
      dsimp [η, G] at hpBound ⊢
      calc
        ENNReal.ofReal |∫ z in S, deriv (_root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff 0 R) z.2 * f z * ψ.val z| ≤
            ENNReal.ofReal (A * R ^ (-(2 / p.val))) *
              (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S f) ^ (1 / p.val) *
              (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p S ψ.val) ^ (1 / p.val) := hpBound
        _ ≤ ENNReal.ofReal (A * R ^ (-(2 / p.val))) *
              ENNReal.ofReal (B ^ (1 / p.val)) * 1 := by
          gcongr
        _ = ENNReal.ofReal dR := by
          dsimp [dR]
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A * R ^ (-(2 / p.val))),
            ENNReal.ofReal_mul (by positivity : 0 ≤ A), mul_one]
    have htriangle : ENNReal.ofReal |∫ z in U, J z| ≤ N + ENNReal.ofReal dR := by
      calc
        _ ≤ ENNReal.ofReal (|∫ z in Q, F z| + |∫ z in S, G z|) :=
          ENNReal.ofReal_le_ofReal hrealPair
        _ = ENNReal.ofReal |∫ z in Q, F z| + ENNReal.ofReal |∫ z in S, G z| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ N + ENNReal.ofReal dR := add_le_add hfinitePair hcommBound
    change ENNReal.ofReal |∫ z in U, J z| ≤ N + ENNReal.ofReal dR
    exact htriangle
  have hrayDualPower : M ^ r ≤ N ^ r + ENNReal.ofReal ε := by
    have hMle : M ≤ ENNReal.ofReal (N.toReal + dR) := by
      calc
        M ≤ N + ENNReal.ofReal dR := hraySup
        _ = ENNReal.ofReal (N.toReal + dR) := by
          calc
            N + ENNReal.ofReal dR = ENNReal.ofReal N.toReal + ENNReal.ofReal dR :=
              congrArg (fun x : ℝ≥0∞ => x + ENNReal.ofReal dR) hNrep
            _ = ENNReal.ofReal (N.toReal + dR) :=
              (ENNReal.ofReal_add ENNReal.toReal_nonneg hdRnonneg).symm
    calc
      M ^ r ≤ (ENNReal.ofReal (N.toReal + dR)) ^ r := ENNReal.rpow_le_rpow hMle hr.le
      _ = ENNReal.ofReal ((N.toReal + dR) ^ r) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le
      _ ≤ ENNReal.ofReal (N.toReal ^ r + ε) := ENNReal.ofReal_le_ofReal hpowerIncrement
      _ = ENNReal.ofReal (N.toReal ^ r) + ENNReal.ofReal ε :=
        ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _) hε.le
      _ = N ^ r + ENNReal.ofReal ε := by
        have hNpowEq : N ^ r = ENNReal.ofReal (N.toReal ^ r) := by
          calc
            N ^ r = (ENNReal.ofReal N.toReal) ^ r :=
              congrArg (fun x : ℝ≥0∞ => x ^ r) hNrep
            _ = ENNReal.ofReal (N.toReal ^ r) :=
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le
        rw [← hNpowEq]
  change _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p U w + M ^ r ≤
      _root_.PParabolic.GeneralReference.truncatedWCost p D 0 H f + ENNReal.ofReal ε
  calc
    _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p U w + M ^ r ≤
        _root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f + (N ^ r + ENNReal.ofReal ε) :=
      add_le_add hrayGradient hrayDualPower
    _ = (_root_.PParabolic.Capacity.Internal.Variational.gradientEnergy p Q f + N ^ r) + ENNReal.ofReal ε := by ac_rfl
    _ = _root_.PParabolic.GeneralReference.truncatedWCost p D 0 H f + ENNReal.ofReal ε := by
      rw [hfiniteCostEq]

end PParabolic.GeneralReference

end
