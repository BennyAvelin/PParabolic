/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PParabolic.Equation.Weak.JointTest
import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
import Mathlib.Tactic

public section

open Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace Wiener

/-- The strict-band Hölder estimate and the final finite-band bound, with the
same fixed raw gradient and cutoff energy constant throughout. -/
private theorem dr64_step1_claim3_shared_bounds {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (m : ℕ) (hm : 1 ≤ m)
    (L0 β S C : ℝ) (hL0 : 0 < L0) (hβ : 0 < β) (_hβ1 : β ≤ 1)
    (hC : 0 < C) (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val))
    (U : Set (PParabolic.Space n × ℝ))
    (hcontain : {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U)
    (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U w G)
    (hnon : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) :
    let D : Set (PParabolic.Space n) := Metric.ball (0 : PParabolic.Space n) 4
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D (S/8) S
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let B : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
    let r : ℝ := (p.val-1)/p.val
    let H : ℝ := 8*(1+β⁻¹)*(n:ℝ)
    let E : ℝ := 8*C/(7*(volume D).toReal)
    let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
    let Cfinal : ℝ := (volume D).toReal*(1+(K*2)^r)
    ∀ (_hBandEnergy : ∀ j < m,
      (∫⁻ z in B j, (‖‖G z‖‖ₑ)^p.val ∂μ) ≤
        ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S))
      (_hSlice : ∀ j < m, ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        ((L0/(2:ℝ)^j)/2) * (PParabolic.FunctionSpaces.spatialMeasure D).real
            {x | w (x,t) < L0/(2:ℝ)^(j+1)} ≤
          H * ∫ x in {x | L0/(2:ℝ)^(j+1) ≤ w (x,t) ∧
              w (x,t) < L0/(2:ℝ)^j}, ‖G (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (_hEnergy : ∀ j < m,
        Integrable (fun z => ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val) μ ∧
        (∫ z, ‖(if w z < L0/(2:ℝ)^j then -G z else 0)‖ ^ p.val ∂μ) ≤
          E*(L0/(2:ℝ)^j)^p.val*μ.real Set.univ),
      (∀ j < m,
        (∫ z in B j, ‖G z‖ ∂μ) ≤
          (C*(L0/(2:ℝ)^j)^p.val*S)^(1/p.val)*(μ.real (B j))^r) ∧
      μ.real ({z | w z ≤ L0/(2:ℝ)^m}) ≤ Cfinal*S*(m:ℝ)^(-r) := by
  dsimp only []
  intro _hBandEnergy _hSlice _hEnergy
  let D : Set (PParabolic.Space n) := Metric.ball (0 : PParabolic.Space n) 4
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D (S/8) S
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let B : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
  let r : ℝ := (p.val-1)/p.val
  let H : ℝ := 8*(1+β⁻¹)*(n:ℝ)
  let E : ℝ := 8*C/(7*(volume D).toReal)
  let K : ℝ := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let Cfinal : ℝ := (volume D).toReal*(1+(K*2)^r)
  have hSpos : 0 < S := by rw [hS]; positivity
  have hDposENN : 0 < volume D := Metric.measure_ball_pos volume 0 (by norm_num)
  have hDtop : volume D ≠ ∞ :=
    (Metric.isBounded_ball : Bornology.IsBounded D).measure_lt_top.ne
  have hVpos : 0 < (volume D).toReal := ENNReal.toReal_pos hDposENN.ne' hDtop
  have hH : 0 < H := by dsimp [H]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (by linarith : 0 < p.val-1) (by linarith : 0 < p.val)
  have hQsub : Q ⊆ U := by
    intro z hz
    change z.1 ∈ D ∧ z.2 ∈ Ioo (S/8) S at hz
    have hx : z.1 ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} := by
      simpa [D, PParabolic.Regularity.Internal.dr64_coordinate_cube_eq_ball_export 4 (by norm_num : (0:ℝ)<4)]
        using hz.1
    exact hcontain ⟨by
      intro i
      exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
      ⟨by linarith [hSpos, hz.2.1], hz.2.2⟩⟩
  have hRawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q w G :=
    PParabolic.Regularity.Internal.dr64_raw_energy_restrict_open_export hQsub hRaw.1
  have hμtop : μ Set.univ ≠ ∞ := by
    simpa [μ, Q, Measure.restrict_apply_univ] using
      (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
  have hνtop (j : ℕ) : (μ.restrict (B j)) Set.univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact measure_ne_top_of_subset (subset_univ (B j)) hμtop
  have hholderExponent : p.val.HolderConjugate (p.val/(p.val-1)) :=
    Real.HolderConjugate.conjExponent (by linarith : 1 < p.val)
  have hqpos : 0 < p.val/(p.val-1) :=
    div_pos (by linarith : 0 < p.val) (by linarith : 0 < p.val-1)
  have hqexp : 0 ≤ 1/(p.val/(p.val-1)) := le_of_lt (one_div_pos.mpr hqpos)
  have hpexp : 0 ≤ 1/p.val := le_of_lt (one_div_pos.mpr (by linarith : 0 < p.val))
  have hStrictHolder : ∀ j < m,
      (∫ z in B j, ‖G z‖ ∂μ) ≤
        (C*(L0/(2:ℝ)^j)^p.val*S)^(1/p.val)*(μ.real (B j))^r := by
    intro j hj
    let ν : Measure (PParabolic.Space n × ℝ) := μ.restrict (B j)
    let kj : ℝ := L0/(2:ℝ)^j
    let klo : ℝ := L0/(2:ℝ)^(j+1)
    have hνmeasure : ν Set.univ ≤ ENNReal.ofReal (ν.real Set.univ) := by
      change ν Set.univ ≤ ENNReal.ofReal (ENNReal.toReal (ν Set.univ))
      rw [ENNReal.ofReal_toReal (hνtop j)]
    have hGraw : AEStronglyMeasurable G ν :=
      hRawQ.2.1.mono_measure Measure.restrict_le_self
    have hGae : AEMeasurable (fun z => ‖G z‖) ν := hGraw.norm.aemeasurable
    have hbandEnergy : (∫⁻ z, (‖‖G z‖‖ₑ)^p.val ∂ν) ≤
        ENNReal.ofReal (C*kj^p.val*S) := by
      simpa [ν, μ, Q, B, D, PParabolic.spaceTimeCylinder,
        and_assoc, and_left_comm, and_comm] using _hBandEnergy j hj
    have hholder := PParabolic.Regularity.Internal.dr64_holder_lintegral_bound_export p.val (p.val/(p.val-1))
      (by linarith : 0 < p.val) hqpos hholderExponent (fun z => ‖G z‖)
      hGae (C*kj^p.val*S) (ν.real Set.univ)
      hbandEnergy
      hνmeasure
    have hGnonneg : 0 ≤ᵐ[ν] fun z => ‖G z‖ := by
      filter_upwards with z
      positivity
    have hHolderTop :
        (ENNReal.ofReal (C*kj^p.val*S))^(1/p.val) *
          (ENNReal.ofReal (ν.real Set.univ))^(1/(p.val/(p.val-1))) ≠ ∞ := by
      apply ENNReal.mul_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg hpexp ENNReal.ofReal_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg hqexp
          ENNReal.ofReal_ne_top
    have hGfinite : (∫⁻ z, ENNReal.ofReal (‖G z‖) ∂ν) ≠ ∞ := by
      have hEq : (∫⁻ z, ENNReal.ofReal (‖G z‖) ∂ν) =
          ∫⁻ z, ‖‖G z‖‖ₑ ∂ν := by simp
      rw [hEq]
      exact ne_top_of_le_ne_top hHolderTop hholder
    have hGint : Integrable (fun z => ‖G z‖) ν :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hGraw.norm
        (by filter_upwards with z; positivity) hGfinite
    have hGintegral : ENNReal.ofReal (∫ z, ‖G z‖ ∂ν) =
        ∫⁻ z, ‖‖G z‖‖ₑ ∂ν := by
      simpa using ofReal_integral_eq_lintegral_ofReal hGint hGnonneg
    have hright : ENNReal.ofReal
        ((C*kj^p.val*S)^(1/p.val) * (ν.real Set.univ)^(1/(p.val/(p.val-1)))) =
        (ENNReal.ofReal (C*kj^p.val*S))^(1/p.val) *
          (ENNReal.ofReal (ν.real Set.univ))^(1/(p.val/(p.val-1))) := by
      have hA := ENNReal.ofReal_rpow_of_nonneg
        (by positivity : 0 ≤ C*kj^p.val*S) hpexp
      have hV := ENNReal.ofReal_rpow_of_nonneg
        (by positivity : 0 ≤ ν.real Set.univ) hqexp
      rw [ENNReal.ofReal_mul, hA.symm, hV.symm]
      positivity
    have hHolderReal :
        (∫ z, ‖G z‖ ∂ν) ≤
          (C*kj^p.val*S)^(1/p.val) * (ν.real Set.univ)^(1/(p.val/(p.val-1))) := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [hGintegral, hright]
      exact hholder
    have hνmass : ν.real Set.univ = μ.real (B j) := by
      change ((μ.restrict (B j)) Set.univ).toReal = (μ (B j)).toReal
      rw [Measure.restrict_apply_univ]
    have hqeq : 1/(p.val/(p.val-1)) = r := by
      dsimp [r]
      field_simp
    simpa [ν, μ, B, D, Q, PParabolic.spaceTimeCylinder, kj, hνmass, hqeq]
      using hHolderReal
  have hK16 : {x : PParabolic.Space n | ∀ i, |x i| < 4} = D :=
    PParabolic.Regularity.Internal.dr64_coordinate_cube_eq_ball_export 4 (by norm_num)
  have hrawNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ w z := by
    have hBigEq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S =
        volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
        ← Measure.volume_eq_prod]
    have hBig : ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S), 0 ≤ w z := by
      simpa [hBigEq] using hnon
    have hQsubBig : Q ⊆
        {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S := by
      intro z hz
      change z.1 ∈ D ∧ z.2 ∈ Ioo (S/8) S at hz
      have hx : z.1 ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} := by
        simpa [D, hK16] using hz.1
      exact ⟨by
        intro i
        exact lt_trans (hx i) (by norm_num : (4:ℝ)<16),
        ⟨by linarith [hSpos, hz.2.1], hz.2.2⟩⟩
    exact hBig.filter_mono (ae_mono (Measure.restrict_mono hQsubBig le_rfl))
  have hfinal := PParabolic.Regularity.Internal.dr64_step1_claim3c_displayed_bound hn hp m hm L0 H E S
    hL0 hH hE hS w G hRawQ hrawNonneg (by simpa [H, D] using _hSlice) _hEnergy
  refine ⟨hStrictHolder, ?_⟩
  simpa [r, H, E, K, Cfinal, D, μ, Q, PParabolic.spaceTimeCylinder] using hfinal

end Wiener
