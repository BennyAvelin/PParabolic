/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Analysis.LpDuality.InnerPairing
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.TerminalTruncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smooth level removal for weighted obstacle energy primitives. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Equation.LocalEnergy.Weak

/-- The second primitive of the smooth positive-part approximation. -/
def obstacleEnergyPrimitive (ε δ r : ℝ) : ℝ :=
  ∫ s in ε..r, PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s

/-- The smooth weighted integral before removal of the artificial level. -/
def obstacleEnergyWeightedSmooth {n : ℕ} (ε δ : ℝ) (χ : ℝ → ℝ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (H F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : ℝ :=
  ∫ z, -deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z) +
    χ z.2 * PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) * inner ℝ (F z) (H z)

/-- The limiting weighted integral with the strict active-level indicator. -/
def obstacleEnergyWeighted {n : ℕ} (ε : ℝ) (χ : ℝ → ℝ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (H F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : ℝ :=
  ∫ z, -deriv χ z.2 * PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (f z) +
    χ z.2 * (if ε < f z then inner ℝ (F z) (H z) else 0)

private theorem positiveApprox_eq_zero {ε δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ ε) :
    FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s = 0 := by
  unfold FunctionSpaces.Internal.SobolevTruncation.positiveApprox
  rw [← intervalIntegral.integral_zero (a := ε) (b := s) (μ := volume)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_ge hs] at hx
  exact FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ
    (by linarith [hx.2])

private theorem obstacleEnergyPrimitive_zero {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    obstacleEnergyPrimitive ε δ 0 = 0 := by
  unfold obstacleEnergyPrimitive PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox
  rw [intervalIntegral.integral_congr]
  · exact intervalIntegral.integral_zero
  · intro s hs
    rw [Set.uIcc_of_ge (show 0 ≤ ε by linarith)] at hs
    exact positiveApprox_eq_zero hδ hs.2

private theorem integral_positivePart (ε r : ℝ) :
    (∫ s in ε..r, max (s - ε) 0) = (1 / 2) * (max (r - ε) 0) ^ 2 := by
  by_cases her : ε ≤ r
  · have hEq : EqOn (fun s : ℝ => max (s - ε) 0) (fun s => s - ε) (Set.uIcc ε r) := by
      intro s hs
      rw [Set.uIcc_of_le her] at hs
      change max (s - ε) 0 = s - ε
      rw [max_eq_left (by linarith [hs.1])]
    rw [intervalIntegral.integral_congr hEq]
    have hderiv : ∀ s ∈ Set.uIcc ε r,
        HasDerivAt (fun x : ℝ => (1 / 2) * (x - ε) ^ 2) (s - ε) s := by
      intro s hs
      convert (((hasDerivAt_id s).sub_const ε).pow 2).const_mul (1 / 2) using 1
      all_goals try rfl
      norm_num [id_eq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.sub continuous_const).intervalIntegrable ε r)]
    rw [max_eq_left (show 0 ≤ r - ε by linarith)]
    ring
  · have hre : r ≤ ε := le_of_not_ge her
    have hEq : EqOn (fun s : ℝ => max (s - ε) 0) (fun _ => 0) (Set.uIcc r ε) := by
      intro s hs
      rw [Set.uIcc_of_le hre] at hs
      change max (s - ε) 0 = 0
      rw [max_eq_right (by linarith [hs.2])]
    rw [intervalIntegral.integral_symm r ε, intervalIntegral.integral_congr hEq]
    simp [max_eq_right (by linarith : r - ε ≤ 0)]

private theorem obstacleEnergyPrimitive_error {ε δ r : ℝ} (hδ : 0 < δ) :
    |obstacleEnergyPrimitive ε δ r - PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r| ≤
      2 * δ * |r - ε| := by
  have hbeta : IntervalIntegrable (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) volume ε r := by
    exact (FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous.intervalIntegrable ε r
  have hpos : IntervalIntegrable (fun s : ℝ => max (s - ε) 0) volume ε r := by
    exact (continuous_max.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).intervalIntegrable ε r
  have hdiff := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := ε) (b := r) (C := 2 * δ)
    (f := fun s : ℝ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s - max (s - ε) 0)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le hδ s)
  have hrewrite : obstacleEnergyPrimitive ε δ r - PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r =
      ∫ s in ε..r, (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s - max (s - ε) 0) := by
    unfold obstacleEnergyPrimitive PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive
    calc
      (∫ s in ε..r, PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s) -
          (1 / 2) * (max (r - ε) 0) ^ 2 =
          (∫ s in ε..r, PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s) -
            ∫ s in ε..r, max (s - ε) 0 := by rw [integral_positivePart]
      _ = ∫ s in ε..r,
            (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s - max (s - ε) 0) := by
          rw [intervalIntegral.integral_sub hbeta hpos]
  rw [hrewrite]
  simpa only [Real.norm_eq_abs] using hdiff

private theorem obstacleEnergyPrimitive_tendsto {ι : Type*} {l : Filter ι}
    {ε r : ℝ} (δ : ι → ℝ) (hδpos : ∀ i, 0 < δ i)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => obstacleEnergyPrimitive ε (δ i) r) l
      (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r)) := by
  have hsmall : Tendsto (fun i => (2 * |r - ε|) * δ i) l (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul (2 * |r - ε|)
  have herror : Tendsto (fun i =>
      dist (obstacleEnergyPrimitive ε (δ i) r) (PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r))
      l (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hsmall
    simpa only [Real.dist_eq, abs_sub_comm, mul_comm, mul_left_comm, mul_assoc] using
      obstacleEnergyPrimitive_error (ε := ε) (δ := δ i) (r := r) (hδpos i)
  exact tendsto_iff_dist_tendsto_zero.mpr herror

private theorem obstacleEnergyStep_tendsto {ι : Type*} {l : Filter ι}
    {ε : ℝ} (δ : ι → ℝ) (hδpos : ∀ i, 0 < δ i)
    (hδ : Tendsto δ l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ i) t) l
      (𝓝 (if ε < t then 1 else 0)) := by
  by_cases hεt : ε < t
  · rw [if_pos hεt]
    have hsmall : ∀ᶠ i in l, δ i < (t - ε) / 2 :=
      hδ.eventually_lt_const (by linarith)
    have hEq : ∀ᶠ i in l, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ i) t = 1 := by
      filter_upwards [hsmall] with i hsmall
      exact FunctionSpaces.Internal.SobolevTruncation.gStep_eq_one (hδpos i) (by linarith)
    exact tendsto_const_nhds.congr' (hEq.mono fun _ hi => hi.symm)
  · rw [if_neg hεt]
    have hEq : ∀ᶠ i in l, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ i) t = 0 := by
      filter_upwards with i
      exact FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero (hδpos i)
        (by have hle := le_of_not_gt hεt; have hpos := hδpos i; linarith)
    exact tendsto_const_nhds.congr' (hEq.mono fun _ hi => hi.symm)

private theorem obstacleEnergyPrimitive_abs_bound {a ε δ r : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) (hδ : 0 < δ) (hδle : δ ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ a) :
    |obstacleEnergyPrimitive ε δ r| ≤ (1 / 2) * (a + ε) ^ 2 + 2 * (a + ε) := by
  have herr := obstacleEnergyPrimitive_error (ε := ε) (δ := δ) (r := r) hδ
  have hdist : |r - ε| ≤ a + ε := by
    rw [abs_le]
    constructor <;> linarith [hr.1, hr.2]
  have hmax : 0 ≤ max (r - ε) 0 := le_max_right _ _
  have hmaxle : max (r - ε) 0 ≤ a + ε := max_le (by linarith [hr.2]) (by linarith [ha, hε])
  have hsq : |PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r| ≤ (1 / 2) * (a + ε) ^ 2 := by
    unfold PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hlin : 2 * δ * |r - ε| ≤ 2 * (a + ε) := by
    calc
      2 * δ * |r - ε| ≤ 2 * 1 * (a + ε) := by gcongr
      _ = 2 * (a + ε) := by ring
  calc
    |obstacleEnergyPrimitive ε δ r| =
        |(obstacleEnergyPrimitive ε δ r - PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r) +
          PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r| := by congr 1; ring
    _ ≤ |obstacleEnergyPrimitive ε δ r - PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r| +
        |PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r| := abs_add_le _ _
    _ ≤ 2 * δ * |r - ε| + (1 / 2) * (a + ε) ^ 2 := add_le_add herr hsq
    _ ≤ (1 / 2) * (a + ε) ^ 2 + 2 * (a + ε) := by linarith

/-- Remove the artificial smooth level along
`δₖ = 1/(k+1)`. The primitive term converges by its uniform error estimate;
the flux term converges to the strict indicator, including zero on the level
set. Both terms are dominated on the common finite support or by the fixed
dual pairing. -/
theorem obstacle_energy_level_removal {n : ℕ} (p : Exponent)
    (f : Space n × ℝ → ℝ) (H F : Space n × ℝ → HilbertVec n)
    (hf : MemLp f 2 volume) (hfcompact : HasCompactSupport f)
    (hH : MemLp H p.q volume) (hF : MemLp F p.dual.q volume)
    (a : ℝ) (ha : 0 ≤ a) (hrange : ∀ z, 0 ≤ f z ∧ f z ≤ a)
    (ε : ℝ) (hε : 0 < ε) (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχcompact : HasCompactSupport χ) :
    Tendsto (fun k => obstacleEnergyWeightedSmooth ε
      (1 / ((k : ℝ) + 1)) χ f H F) atTop
      (𝓝 (obstacleEnergyWeighted ε χ f H F)) := by
  classical
  let δ : ℝ → ℝ := fun k => if 0 ≤ k then 1 / (k + 1) else 1
  have hδpos (k : ℝ) : 0 < δ k := by
    dsimp [δ]
    split_ifs with hk <;> positivity
  have hδle (k : ℝ) : δ k ≤ 1 := by
    dsimp [δ]
    split_ifs with hk
    · rw [div_le_one (by linarith)]
      linarith
    · norm_num
  have hden : Tendsto (fun k : ℝ => k + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_id
  have hδorig : Tendsto (fun k : ℝ => 1 / (k + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  have hδeq : (fun k : ℝ => 1 / (k + 1)) =ᶠ[atTop] δ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
    simp [δ, hk]
  have hδlim : Tendsto δ atTop (𝓝 0) := hδorig.congr' hδeq
  have hderiv : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
  obtain ⟨Cχraw, hCχraw⟩ := hχ.continuous.bounded_above_of_compact_support hχcompact
  obtain ⟨Cderivraw, hCderivraw⟩ :=
    hderiv.bounded_above_of_compact_support hχcompact.deriv
  let Cχ : ℝ := max Cχraw 0
  let Cderiv : ℝ := max Cderivraw 0
  have hCχ : 0 ≤ Cχ := le_max_right _ _
  have hCderiv : 0 ≤ Cderiv := le_max_right _ _
  have hχbound (t : ℝ) : |χ t| ≤ Cχ := by
    exact (hCχraw t).trans (le_max_left _ _)
  have hderivbound (t : ℝ) : |deriv χ t| ≤ Cderiv := by
    exact (hCderivraw t).trans (le_max_left _ _)
  have hinner : Integrable (fun z => inner ℝ (F z) (H z)) volume :=
    Analysis.Internal.integrable_dual_inner p hF hH
  have hinnernorm : Integrable (fun z => |inner ℝ (F z) (H z)|) volume := by
    simpa only [Real.norm_eq_abs] using hinner.norm
  let K : Set (Space n × ℝ) := tsupport f
  have hKcompact : IsCompact K := hfcompact
  have hKmeasure : volume K < ∞ := hKcompact.measure_lt_top
  let Cprimitive : ℝ := (1 / 2) * (a + ε) ^ 2 + 2 * (a + ε)
  have hCprimitive : 0 ≤ Cprimitive := by dsimp [Cprimitive]; positivity
  let bprimitive : Space n × ℝ → ℝ := K.indicator (fun _ => Cderiv * Cprimitive)
  have hbprimitive : Integrable bprimitive volume := by
    apply (integrable_indicator_iff hKcompact.measurableSet).2
    exact integrableOn_const hKmeasure.ne
  let bflux : Space n × ℝ → ℝ := fun z => Cχ * |inner ℝ (F z) (H z)|
  have hbflux : Integrable bflux volume := by
    simpa only [bflux, Real.norm_eq_abs] using hinnernorm.const_mul Cχ
  let bound : Space n × ℝ → ℝ := fun z => bprimitive z + bflux z
  have hboundInt : Integrable bound volume := hbprimitive.add hbflux
  let smoothIntegrand : ℝ → (Space n × ℝ) → ℝ := fun k z =>
    -deriv χ z.2 * obstacleEnergyPrimitive ε (δ k) (f z) +
      χ z.2 * PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z) * inner ℝ (F z) (H z)
  let limitIntegrand : (Space n × ℝ) → ℝ := fun z =>
    -deriv χ z.2 * PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (f z) +
      χ z.2 * (if ε < f z then inner ℝ (F z) (H z) else 0)
  have hprimitiveCont (k : ℝ) :
      Continuous (fun r => obstacleEnergyPrimitive ε (δ k) r) := by
    unfold obstacleEnergyPrimitive PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox
    apply intervalIntegral.continuous_primitive
    intro x y
    exact (FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε (δ k)).continuous.intervalIntegrable x y
  have hstepCont (k : ℝ) : Continuous (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k)) :=
    FunctionSpaces.Internal.SobolevTruncation.gStep_continuous ε (δ k)
  have hχmeas : AEStronglyMeasurable (fun z : Space n × ℝ => χ z.2) volume := by
    exact ((hχ.continuous.comp continuous_snd).measurable).aestronglyMeasurable
  have hderivmeas : AEStronglyMeasurable (fun z : Space n × ℝ => deriv χ z.2) volume := by
    exact (hderiv.comp continuous_snd).measurable.aestronglyMeasurable
  have hprimitiveMeas (k : ℝ) : AEStronglyMeasurable
      (fun z => obstacleEnergyPrimitive ε (δ k) (f z)) volume := by
    exact (hprimitiveCont k).aestronglyMeasurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable
  have hstepMeas (k : ℝ) : AEStronglyMeasurable
      (fun z => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z)) volume := by
    exact (hstepCont k).aestronglyMeasurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable
  have hsmoothMeas (k : ℝ) : AEStronglyMeasurable (smoothIntegrand k) volume := by
    exact (hderivmeas.neg.mul (hprimitiveMeas k)).add
      ((hχmeas.mul (hstepMeas k)).mul hinner.aestronglyMeasurable)
  have hsmoothBound (k : ℝ) (z : Space n × ℝ) :
      ‖smoothIntegrand k z‖ ≤ bound z := by
    have hfirst :
        |(-deriv χ z.2 * obstacleEnergyPrimitive ε (δ k) (f z))| ≤ bprimitive z := by
      by_cases hz : z ∈ K
      · have hprim := obstacleEnergyPrimitive_abs_bound ha hε (hδpos k) (hδle k) (hrange z)
        have hmul :
            |deriv χ z.2| * |obstacleEnergyPrimitive ε (δ k) (f z)| ≤
              Cderiv * Cprimitive := by
          calc
            |deriv χ z.2| * |obstacleEnergyPrimitive ε (δ k) (f z)| ≤
                Cderiv * |obstacleEnergyPrimitive ε (δ k) (f z)| :=
                  mul_le_mul_of_nonneg_right (hderivbound z.2) (abs_nonneg _)
            _ ≤ Cderiv * Cprimitive :=
                  mul_le_mul_of_nonneg_left hprim hCderiv
        calc
          |(-deriv χ z.2 * obstacleEnergyPrimitive ε (δ k) (f z))| =
              |deriv χ z.2| * |obstacleEnergyPrimitive ε (δ k) (f z)| := by rw [abs_mul, abs_neg]
          _ ≤ Cderiv * Cprimitive := hmul
          _ = bprimitive z := by simp [bprimitive, K, hz]
      · have hfz : f z = 0 := by
          by_contra hne
          apply hz
          exact subset_tsupport f (by change f z ≠ 0; exact hne)
        rw [hfz, obstacleEnergyPrimitive_zero hε (hδpos k)]
        simp [bprimitive, K, hz]
    have hstep0 := FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg ε (δ k) (f z)
    have hstep1 := FunctionSpaces.Internal.SobolevTruncation.gStep_le_one ε (δ k) (f z)
    have hsecond :
        |χ z.2 * PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z) * inner ℝ (F z) (H z)| ≤ bflux z := by
      rw [abs_mul, abs_mul]
      change 0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z) at hstep0
      change PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z) ≤ 1 at hstep1
      have hstepabs : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z)| ≤ 1 := by
        rw [abs_of_nonneg hstep0]
        exact hstep1
      calc
        |χ z.2| * |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z)| * |inner ℝ (F z) (H z)| =
            |χ z.2| * (|PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z)| * |inner ℝ (F z) (H z)|) := by ring
        _ ≤ Cχ * (|PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z)| * |inner ℝ (F z) (H z)|) :=
            mul_le_mul_of_nonneg_right (hχbound z.2)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ Cχ * (1 * |inner ℝ (F z) (H z)|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hstepabs (abs_nonneg _)) hCχ
        _ = bflux z := by simp [bflux]
    rw [Real.norm_eq_abs]
    calc
      |smoothIntegrand k z| ≤
          |(-deriv χ z.2 * obstacleEnergyPrimitive ε (δ k) (f z))| +
            |χ z.2 * PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z) * inner ℝ (F z) (H z)| := abs_add_le _ _
      _ ≤ bound z := add_le_add hfirst hsecond
  have hprimitiveLimit (z : Space n × ℝ) :
      Tendsto (fun k : ℝ => obstacleEnergyPrimitive ε (δ k) (f z)) atTop
        (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (f z))) :=
    obstacleEnergyPrimitive_tendsto δ hδpos hδlim
  have hstepLimit (z : Space n × ℝ) :
      Tendsto (fun k : ℝ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z)) atTop
        (𝓝 (if ε < f z then 1 else 0)) :=
    obstacleEnergyStep_tendsto δ hδpos hδlim (f z)
  have hpointwise (z : Space n × ℝ) :
      Tendsto (fun k : ℝ => smoothIntegrand k z) atTop (𝓝 (limitIntegrand z)) := by
    have hfirst : Tendsto
        (fun k : ℝ => -deriv χ z.2 * obstacleEnergyPrimitive ε (δ k) (f z)) atTop
        (𝓝 (-deriv χ z.2 * PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (f z))) :=
      (hprimitiveLimit z).const_mul (-deriv χ z.2)
    have hsecond' : Tendsto
        (fun k : ℝ => (χ z.2 * PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z)) *
          inner ℝ (F z) (H z)) atTop
        (𝓝 ((χ z.2 * (if ε < f z then 1 else 0)) * inner ℝ (F z) (H z))) :=
      (tendsto_const_nhds.mul (hstepLimit z)).mul_const (inner ℝ (F z) (H z))
    have hsecond : Tendsto
        (fun k : ℝ => (χ z.2 * PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε (δ k) (f z)) *
          inner ℝ (F z) (H z)) atTop
        (𝓝 (χ z.2 * (if ε < f z then inner ℝ (F z) (H z) else 0))) := by
      by_cases h : ε < f z
      · simpa [h] using hsecond'
      · simpa [h] using hsecond'
    simpa only [smoothIntegrand, limitIntegrand] using hfirst.add hsecond
  have hlimAE : ∀ᵐ z ∂volume, Tendsto (fun k : ℝ => smoothIntegrand k z) atTop (𝓝 (limitIntegrand z)) :=
    Filter.Eventually.of_forall hpointwise
  have hsmoothMeasEvent : ∀ᶠ k : ℝ in atTop, AEStronglyMeasurable (smoothIntegrand k) volume :=
    Filter.Eventually.of_forall hsmoothMeas
  have hsmoothBoundEvent : ∀ᶠ k : ℝ in atTop,
      ∀ᵐ z ∂volume, ‖smoothIntegrand k z‖ ≤ bound z :=
    Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall (hsmoothBound k)
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := bound) (F := smoothIntegrand) (f := limitIntegrand)
    hsmoothMeasEvent hsmoothBoundEvent hboundInt hlimAE
  have hseqEq : (fun k : ℝ => ∫ z, smoothIntegrand k z) =ᶠ[atTop]
      (fun k => obstacleEnergyWeightedSmooth ε (1 / (k + 1)) χ f H F) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
    simp [obstacleEnergyWeightedSmooth, smoothIntegrand, δ, hk]
  exact hDCT.congr' hseqEq


end PParabolic.Equation.LocalEnergy.Weak
