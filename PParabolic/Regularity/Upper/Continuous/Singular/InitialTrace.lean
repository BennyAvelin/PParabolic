/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Regularity.Moser.Singular.Exponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Regularity.Upper.Physical.Singular
import PParabolic.Regularity.Upper.Continuous.Singular.Exhaustion
import PParabolic.Regularity.Power.BallCaccioppoli
import PParabolic.Regularity.LocalEnergy.Weak.Continuous.CompactCylinder
import PParabolic.Dirichlet.LocalEnergy.Weak.SolutionFamilies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Initial trace, restart, terminal limit, and ball shrink estimates for the singular upper bound. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular

/-- For p < 2 and receiver fraction θ in (0, 1), choose the intermediate radius with the specified
receiver identity, compact containment and correction factor. -/
theorem intermediate_radius_and_correction_factor
    (n : ℕ) (p : PParabolic.Exponent) (_hp : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let γ := (1 + θ) / 2
    let ϑ := θ / γ
    let A := ((γ ^ p.val)⁻¹) ^ (1 / (2 - p.val))
    0 < θ ∧ θ < γ ∧ γ < 1 ∧ 0 < ϑ ∧ ϑ < 1 ∧ 0 ≤ A ∧
      ∀ (c : PParabolic.Space n) (a R T : ℝ), 0 < R → 0 < T →
        let r := γ * R
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall c R
        let U := PParabolic.FunctionSpaces.quantitativePhysicalBall c r
        let _b := a + T
        0 < r ∧ r < R ∧
          PParabolic.FunctionSpaces.quantitativePhysicalBall c (ϑ * r) =
            PParabolic.FunctionSpaces.quantitativePhysicalBall c (θ * R) ∧
          IsCompact (closure U) ∧ closure U ⊆ D ∧ IsOpen U ∧ IsOpen D ∧
          (T / r ^ p.val) ^ (1 / (2 - p.val)) =
            A * (T / R ^ p.val) ^ (1 / (2 - p.val)) := by
  dsimp only
  let γ : ℝ := (1 + θ) / 2
  let ϑ : ℝ := θ / γ
  let A : ℝ := ((γ ^ p.val)⁻¹) ^ (1 / (2 - p.val))
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hθγ : θ < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hϑ0 : 0 < ϑ := div_pos hθ0 hγ0
  have hϑ1 : ϑ < 1 := (div_lt_iff₀ hγ0).2 (by simpa only [one_mul] using hθγ)
  have hA : 0 ≤ A :=
    Real.rpow_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hγ0.le _)) _
  refine ⟨hθ0, hθγ, hγ1, hϑ0, hϑ1, hA, ?_⟩
  intro c a R T hR hT
  let r : ℝ := γ * R
  let D : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall c R
  let U : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall c r
  let _b : ℝ := a + T
  have hr0 : 0 < r := mul_pos hγ0 hR
  have hrR : r < R := by
    change γ * R < R
    calc
      γ * R < 1 * R := mul_lt_mul_of_pos_right hγ1 hR
      _ = R := one_mul R
  have hreceiver : ϑ * r = θ * R := by
    dsimp [ϑ, r]
    field_simp [ne_of_gt hγ0]
  have hcompact : IsCompact (closure U) :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball c r
  have hclosure : closure U ⊆ D :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.closure_ball_subset c hrR
  have hUopen : IsOpen U :=
    PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall c r
  have hDopen : IsOpen D :=
    PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall c R
  have hfactor :
      (T / r ^ p.val) ^ (1 / (2 - p.val)) =
        A * (T / R ^ p.val) ^ (1 / (2 - p.val)) := by
    simpa only [A, r] using
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.amplitude_radius_factor
        (p := p.val) (a := γ) hγ0 hR hT
  refine ⟨hr0, hrR, ?_, hcompact, hclosure, hUopen, hDopen, hfactor⟩
  change PParabolic.FunctionSpaces.quantitativePhysicalBall c (ϑ * r) =
    PParabolic.FunctionSpaces.quantitativePhysicalBall c (θ * R)
  rw [hreceiver]

/-- One bounded-estimate constant controls every restart
from a compact interior window, with the same solution, gradient, and physical top. -/
theorem pointwise_smoothing_at_terminal_of_restart
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (c : PParabolic.Space n) (a R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (u : PParabolic.Space n × ℝ → ℝ)
        (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        let γ := (1 + θ) / 2
        let _ϑ := θ / γ
        let _A := ((γ ^ p.val)⁻¹) ^ (1 / (2 - p.val))
        let r := γ * R
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall c R
        let U := PParabolic.FunctionSpaces.quantitativePhysicalBall c r
        let b := a + T
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u g →
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y) →
        ContinuousOn u (D ×ˢ Ioc a b) →
        ∀ s, a < s → s < b →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c (θ * R),
          u (x,b) ≤ C₀ * ((b - s) ^ (-(n : ℝ) / lam) *
            (∫ z in U, u (z,s)) ^ (p.val / lam) +
            ((b - s) / r ^ p.val) ^ (1 / (2 - p.val))) := by
  let γ : ℝ := (1 + θ) / 2
  let ϑ : ℝ := θ / γ
  obtain ⟨_, _, _, hϑ0, hϑ1, _, hgeometry⟩ :=
    intermediate_radius_and_correction_factor n p hpHigh θ hθ0 hθ1
  obtain ⟨C₀, hC₀, hbounded⟩ :=
    PParabolic.IsPParabolic.L1_Linfty_smoothing_singular
      n hn p hpLow hpHigh ϑ hϑ0 hϑ1
  refine ⟨C₀, hC₀, ?_⟩
  intro c a R T hR hT u g
  dsimp only
  intro hsol hnonneg hcont s hs0 hsb x hx
  let r : ℝ := γ * R
  let D : Set (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall c R
  let U : Set (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.quantitativePhysicalBall c r
  let b : ℝ := a + T
  obtain ⟨hr, _, hreceiver, hcompact, hcl, hUopen, _, _⟩ :=
    hgeometry c a R T hR hT
  have hsub : U ⊆ D := subset_closure.trans hcl
  have hsmallMeas : MeasurableSet U := hUopen.measurableSet
  have hwin : closure U ×ˢ Icc s b ⊆ D ×ˢ Ioc a b := by
    intro y hy
    exact ⟨hcl hy.1, hs0.trans_le hy.2.1, hy.2.2⟩
  have hcontU : ContinuousOn u (closure U ×ˢ Icc s b) := hcont.mono hwin
  obtain ⟨M, hM, hheight⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder_of_continuousOn_Ioc
      hcompact hcl hcont hs0 (c := b) le_rfl
  have hM_ae : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U s b,
      |u y| ≤ M := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hsmallMeas.prod measurableSet_Ioo)] with y hy
    exact hheight y ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
  have hnonnegS := ae_mono
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hsub
      (show Ioo s b ⊆ Ioo a b from fun _ ht => ⟨hs0.trans ht.1, ht.2⟩))
    hnonneg
  have ⟨heach, hstart⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.strongL1_initialTrace_ball_of_continuousOn_Ioc
      c r hcl hcont hs0 hsb le_rfl
  have hsolS :=
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict
      hsol hsub hs0.le le_rfl
  have hcontS : ContinuousOn u (U ×ˢ Ioc s b) :=
    hcontU.mono (prod_mono subset_closure Ioc_subset_Icc_self)
  have hbterm : s + (b - s) = b := by ring
  have hestimate := hbounded c s r (b - s) u g M (fun z => u (z,s)) hr
    (sub_pos.mpr hsb)
    (by simpa only [hbterm] using hsolS) hM
    (by simpa only [hbterm] using hM_ae)
    (by rw [hbterm]; exact hnonnegS) heach
    (by rw [hbterm]; exact hstart)
    (by simpa only [hbterm] using hcontS) x (by rw [hreceiver]; exact hx)
  simpa only [hbterm] using hestimate

/-- retain the single restart constant while passing to the initial mass on the fixed smaller ball
and keeping the actual pointwise value at the top time. -/
theorem pointwise_smoothing_of_initial_mass_limit
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (c : PParabolic.Space n) (a R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (u : PParabolic.Space n × ℝ → ℝ)
        (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (u₀ : PParabolic.Space n → ℝ),
        let γ := (1 + θ) / 2
        let _ϑ := θ / γ
        let r := γ * R
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall c R
        let U := PParabolic.FunctionSpaces.quantitativePhysicalBall c r
        let b := a + T
        let A := ((γ ^ p.val)⁻¹) ^ (1 / (2 - p.val))
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u g →
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y) →
        Integrable u₀ (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => u (x,t) - u₀ x) 1 (volume.restrict D))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b) (𝓝 0) →
        ContinuousOn u (D ×ˢ Ioc a b) →
        (∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c (θ * R),
          u (x,b) ≤ C₀ *
            (T ^ (-(n : ℝ) / lam) * (∫ z in D, u₀ z) ^ (p.val / lam) +
              A * (T / R ^ p.val) ^ (1 / (2 - p.val)))) ∧
        (∀ᵐ x ∂volume.restrict D, 0 ≤ u₀ x) ∧
        Tendsto (fun s => ∫ z in U, u (z,s))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b)
          (𝓝 (∫ z in U, u₀ z)) ∧
        0 ≤ ∫ z in U, u₀ z ∧
        (∫ z in U, u₀ z) ≤ ∫ z in D, u₀ z ∧
        0 ≤ ∫ z in D, u₀ z := by
  obtain ⟨C₀, hC₀, hrestart⟩ :=
    pointwise_smoothing_at_terminal_of_restart n hn p hpLow hpHigh θ hθ0 hθ1
  refine ⟨C₀, hC₀, ?_⟩
  intro c a R T hR hT u g u₀
  dsimp only
  intro hsol hnonneg hu₀ htrace hcont
  let γ : ℝ := (1 + θ) / 2
  let ϑ : ℝ := θ / γ
  let r : ℝ := γ * R
  let D : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall c R
  let U : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall c r
  let b : ℝ := a + T
  let A : ℝ := ((γ ^ p.val)⁻¹) ^ (1 / (2 - p.val))
  let lam : ℝ := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
  obtain ⟨_, _, _, _, _, _, hgeometry⟩ :=
    intermediate_radius_and_correction_factor n p hpHigh θ hθ0 hθ1
  obtain ⟨_, _, _, _, hcl, _, _, hfactor⟩ :=
    hgeometry c a R T hR hT
  have htb : a < b := lt_add_of_pos_right a hT
  have hsub : U ⊆ D := subset_closure.trans hcl
  have hsmallμ : volume.restrict U ≤ volume.restrict D := Measure.restrict_mono hsub le_rfl
  have hsolU :=
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict
      hsol hsub le_rfl le_rfl
  have hnonnegU :
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b, 0 ≤ u y :=
    ae_mono
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hsub
        (Subset.refl (Ioo a b))) hnonneg
  have ⟨hu₀nonneg, _, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initial_trace_nonneg_and_mass
      htb hsol hnonneg hu₀ htrace
  have htraceU :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_restrict
      hsub htrace
  have ⟨_, _, hmass⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initial_trace_nonneg_and_mass
      htb hsolU hnonnegU (hu₀.mono_measure hsmallμ) htraceU
  have hmassMono := integral_mono_measure hsmallμ hu₀nonneg hu₀
  have hmassSmallNonneg := integral_nonneg_of_ae (ae_mono hsmallμ hu₀nonneg)
  have hmassFullNonneg := integral_nonneg_of_ae hu₀nonneg
  have hmassPow := Real.rpow_le_rpow hmassSmallNonneg hmassMono
    ((div_pos p.pos
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow)).le)
  have hmem : ∀ᶠ s in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b,
      s ∈ Ioo a b :=
    (show ∀ᶠ s in 𝓝[Ioo a b] a, s ∈ Ioo a b from self_mem_nhdsWithin).filter_mono
      (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin a b)
  constructor
  · intro x hx
    have hrestartLimit :
        ∀ᶠ s in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b,
          u (x,b) ≤ C₀ * ((b - s) ^ (-(n : ℝ) / lam) *
            (∫ z in U, u (z,s)) ^ (p.val / lam) +
              ((b - s) / r ^ p.val) ^ (1 / (2 - p.val))) := by
      filter_upwards [hmem] with s hs
      exact hrestart c a R T hR hT u g hsol hnonneg hcont s hs.1 hs.2 x
        hx
    have hδ : 0 ≤ 1 / (2 - p.val) :=
      div_nonneg zero_le_one (sub_pos.mpr hpHigh).le
    have hlimit :=
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.le_of_smoothing_limit
        htb ((div_pos p.pos
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow)).le)
        hδ hmass hrestartLimit
    have helapsed : b - a = T := by dsimp [b]; ring
    rw [helapsed] at hlimit
    rw [hfactor] at hlimit
    have hL : 0 ≤ T ^ (-(n : ℝ) / lam) := Real.rpow_nonneg hT.le _
    calc
      u (x,b) ≤ C₀ *
          (T ^ (-(n : ℝ) / lam) * (∫ z in U, u₀ z) ^ (p.val / lam) +
            A * (T / R ^ p.val) ^ (1 / (2 - p.val))) := hlimit
      _ ≤ C₀ *
          (T ^ (-(n : ℝ) / lam) * (∫ z in D, u₀ z) ^ (p.val / lam) +
            A * (T / R ^ p.val) ^ (1 / (2 - p.val))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hmassPow hL) le_rfl) hC₀.le
  · exact ⟨hu₀nonneg, hmass, hmassSmallNonneg, hmassMono, hmassFullNonneg⟩

/-- choose one through-top smoothing constant from the fixed shrink and initial mass limit. -/
theorem exists_smoothing_constant_of_continuousOn_Ioc
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : PParabolic.Space n) (a R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (u : PParabolic.Space n × ℝ → ℝ)
        (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (u₀ : PParabolic.Space n → ℝ),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall c R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a (a + T) u g →
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a + T),
          0 ≤ u y) →
        Integrable u₀ (volume.restrict D) →
        Tendsto
          (fun t => eLpNorm (fun x => u (x, t) - u₀ x) 1 (volume.restrict D))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a (a + T)) (𝓝 0) →
        ContinuousOn u (D ×ˢ Ioc a (a + T)) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c (θ * R),
          u (x, a + T) ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ z in D, u₀ z) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  let γ : ℝ := (1 + θ) / 2
  let A : ℝ := ((γ ^ p.val)⁻¹) ^ (1 / (2 - p.val))
  obtain ⟨_, _, _, _, _, hA, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.intermediate_radius_and_correction_factor n p hpHigh θ hθ0 hθ1
  change 0 ≤ A at hA
  obtain ⟨C₀, hC₀, hmassLimit⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.pointwise_smoothing_of_initial_mass_limit
      n hn p hpLow hpHigh θ hθ0 hθ1
  refine ⟨C₀ * (1 + A), mul_pos hC₀ (by nlinarith only [hA]), ?_⟩
  intro c a R T hR hT u g u₀
  dsimp only
  intro hsol hnonneg hu₀ htrace hcont x hx
  let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
  obtain ⟨hpoint, _, _, _, _, hmassNonneg⟩ :=
    hmassLimit c a R T hR hT u g u₀ hsol hnonneg hu₀ htrace hcont
  have hL : 0 ≤ T ^ (-(n : ℝ) / lam) :=
    Real.rpow_nonneg hT.le _
  have hM : 0 ≤ T ^ (-(n : ℝ) / lam) *
      (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall c R, u₀ z) ^
        (p.val / lam) :=
    mul_nonneg hL (Real.rpow_nonneg hmassNonneg _)
  have hK : 0 ≤ (T / R ^ p.val) ^ (1 / (2 - p.val)) :=
    Real.rpow_nonneg (div_nonneg hT.le (Real.rpow_nonneg hR.le _)) _
  calc
    u (x, a + T) ≤ C₀ *
        (T ^ (-(n : ℝ) / lam) *
            (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall c R, u₀ z) ^
              (p.val / lam) +
          A * (T / R ^ p.val) ^ (1 / (2 - p.val))) := hpoint x hx
    _ ≤ C₀ * ((1 + A) *
        (T ^ (-(n : ℝ) / lam) *
            (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall c R, u₀ z) ^
              (p.val / lam) +
          (T / R ^ p.val) ^ (1 / (2 - p.val)))) := by
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      nlinarith only [mul_nonneg hA hM, hK]
    _ = C₀ * (1 + A) *
        (T ^ (-(n : ℝ) / lam) *
            (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall c R, u₀ z) ^
              (p.val / lam) +
          (T / R ^ p.val) ^ (1 / (2 - p.val))) := by ring

/-- apply the common estimate at every earlier top time and pass to the prescribed pointwise
terminal limit, keeping the same constant and initial datum. -/
theorem exists_smoothing_constant_of_terminal_left_limit
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : PParabolic.Space n) (a R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (z : PParabolic.Space n × ℝ → ℝ) (z₀ zT : PParabolic.Space n → ℝ),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall c R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D a (a + T)) z →
        (∀ y ∈ PParabolic.spaceTimeCylinder D a (a + T), 0 ≤ z y) →
        Integrable z₀ (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => z (x, t) - z₀ x) 1 (volume.restrict D))
          (𝓝[Ioo a (a + T)] a) (𝓝 0) →
        (∀ x ∈ D, Tendsto (fun t => z (x, t)) (𝓝[Ioo a (a + T)] (a + T)) (𝓝 (zT x))) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall c (θ * R),
          zT x ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ y in D, z₀ y) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  obtain ⟨C, hC, hsmooth⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.exists_smoothing_constant_of_continuousOn_Ioc
      n hn p hpLow hpHigh θ hθ0 hθ1
  refine ⟨C, hC, ?_⟩
  intro c a R T hR hT z z₀ zT
  dsimp only
  intro hsol hnonneg hi ht htop x hx
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall c R
  let b := a + T
  let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
  have hab : a < b := lt_add_of_pos_right a hT
  have hxD : x ∈ D :=
    (show PParabolic.spatialLength (x - c) < θ * R from hx).trans_le
      (by nlinarith only [hR, hθ1])
  obtain ⟨g, _hg, hraw⟩ := PParabolic.IsWeakSolution.Internal.exists_local_cylinder hsol.2
  let F := 𝓝[Ioo a b] b
  have instD2SmoothingLeftLimitNeBot : NeBot F := right_nhdsWithin_Ioo_neBot hab
  have hbound : ∀ᶠ s in F, z (x, s) ≤ C * ((s - a) ^ (-(n : ℝ) / lam) *
      (∫ y in D, z₀ y) ^ (p.val / lam) + ((s - a) / R ^ p.val) ^ (1 / (2 - p.val))) := by
    filter_upwards [show ∀ᶠ s in F, s ∈ Ioo a b from self_mem_nhdsWithin] with s hs
    have hraw_s := PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict
      hraw (Subset.refl D) le_rfl hs.2.le
    have hnonneg_s : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a s, 0 ≤ z y := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem
        ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall c R).measurableSet.prod
          measurableSet_Ioo)] with y hy
      exact hnonneg y ⟨hy.1, hy.2.1, hy.2.2.trans hs.2⟩
    have hs_trace := ht.mono_left
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin a s).trans
        (nhdsWithin_mono a (show Ioo a s ⊆ Ioo a b from fun _ h => ⟨h.1, h.2.trans hs.2⟩)))
    have hcont_s : ContinuousOn z (D ×ˢ Ioc a s) :=
      hsol.1.mono (fun y hy => ⟨hy.1, hy.2.1, hy.2.2.trans_lt hs.2⟩)
    have habterm : a + (s - a) = s := by ring
    have he := hsmooth c a R (s - a) hR (sub_pos.mpr hs.1) z g z₀
      (by simpa only [habterm] using hraw_s)
      (by rw [habterm]; exact hnonneg_s) hi
      (by rw [habterm]; exact hs_trace)
      (by simpa only [habterm] using hcont_s) x hx
    simpa only [habterm] using he
  have htime : Tendsto (fun s : ℝ => s - a) F (𝓝 T) := by
    have helapsed : b - a = T := by dsimp [b]; ring
    rw [← helapsed]
    exact (tendsto_id.mono_left (show F ≤ 𝓝 b from nhdsWithin_le_nhds)).sub_const a
  have hmasslim := (htime.rpow_const (Or.inl hT.ne') (p := -(n : ℝ) / lam)).mul_const
    ((∫ y in D, z₀ y) ^ (p.val / lam))
  have hgeomlim := (htime.div_const (R ^ p.val)).rpow_const
    (Or.inl (div_pos hT (Real.rpow_pos_of_pos hR p.val)).ne') (p := 1 / (2 - p.val))
  exact le_of_tendsto_of_tendsto (htop x hxD)
    (tendsto_const_nhds.mul (hmasslim.add hgeomlim)) hbound
end PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular
