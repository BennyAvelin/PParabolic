/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Asymptotics.Lemmas
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis


/-! Actual positive-part geometry on real L² for any measure. Thresholds are
actual L² classes. The quadratic remainder is proved by integrating scalar
inequalities, with no bounded representative or time-chain hypothesis. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Wiener.Analysis

/-- The scalar quadratic positive-part energy. -/
def _root_.PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy (x : ℝ) : ℝ := (1 / 2 : ℝ) * (max x 0) ^ 2

/-- The scalar Taylor remainder is nonnegative and has the sharp L² quadratic
upper bound. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy_remainder_bounds (x y : ℝ) :
    0 ≤ PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy (x + y) - PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy x -
        max x 0 * y ∧
      PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy (x + y) - PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy x -
          max x 0 * y ≤ (1 / 2 : ℝ) * y ^ 2 := by
  by_cases hx : x ≤ 0
  · by_cases hxy : x + y ≤ 0
    · simp [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy, max_eq_right hx, max_eq_right hxy]
      nlinarith [sq_nonneg y]
    · have hxy' : 0 < x + y := lt_of_not_ge hxy
      have hy : 0 < y := by linarith
      have hsum : 0 ≤ x + 2 * y := by linarith
      have hprod : x * (x + 2 * y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hsum
      constructor
      · simp only [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy, max_eq_left (le_of_lt hxy'),
          max_eq_right hx]
        nlinarith
      · simp only [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy, max_eq_left (le_of_lt hxy'),
          max_eq_right hx]
        nlinarith
  · have hx' : 0 < x := lt_of_not_ge hx
    by_cases hxy : 0 ≤ x + y
    · constructor
      · simp [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy, max_eq_left hxy, max_eq_left hx'.le]
        nlinarith [sq_nonneg y]
      · simp [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy, max_eq_left hxy, max_eq_left hx'.le]
        nlinarith [sq_nonneg y]
    · have hxy' : x + y < 0 := lt_of_not_ge hxy
      have hprod : x * (x + 2 * y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx'.le (by linarith)
      constructor
      · simp only [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy, max_eq_right (le_of_lt hxy'),
          max_eq_left hx'.le]
        nlinarith
      · simp only [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy, max_eq_right (le_of_lt hxy'),
          max_eq_left hx'.le]
        nlinarith [sq_nonneg (x + y)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Half the squared L² norm of the positive part above an L² threshold. -/
def _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergy (u threshold : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ‖Lp.posPart (u - threshold)‖ ^ 2

/-- The actual L² derivative of the positive-part quadratic energy. -/
def _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative (u threshold : Lp ℝ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (Lp.posPart (u - threshold))

theorem _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral (u threshold : Lp ℝ 2 μ) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold =
      ∫ x, (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 ∂μ := by
  change (1 / 2 : ℝ) * ‖Lp.posPart (u - threshold)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  congr 1
  funext x
  simp

private theorem positivePartEnergy_remainder_eq_integral
    (u threshold v : Lp ℝ 2 μ) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy (u + v) threshold - PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold v =
      ∫ x,
        ((1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
          (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 -
          inner ℝ (Lp.posPart (u - threshold) x) (v x)) ∂μ := by
  have hp₁ : Integrable (fun x => (Lp.posPart (u + v - threshold) x) ^ 2) μ :=
    (Lp.memLp (Lp.posPart (u + v - threshold))).integrable_sq
  have hp₀ : Integrable (fun x => (Lp.posPart (u - threshold) x) ^ 2) μ :=
    (Lp.memLp (Lp.posPart (u - threshold))).integrable_sq
  have hv : Integrable
      (fun x => inner ℝ (Lp.posPart (u - threshold) x) (v x)) μ :=
    L2.integrable_inner (Lp.posPart (u - threshold)) v
  rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral, PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral,
    PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative, innerSL_apply_apply, L2.inner_def]
  have hA : Integrable
      (fun x => (1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2) μ :=
    hp₁.const_mul (1 / 2 : ℝ)
  have hB : Integrable
      (fun x => (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2) μ :=
    hp₀.const_mul (1 / 2 : ℝ)
  calc
    (∫ x, (1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 ∂μ) -
        (∫ x, (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 ∂μ) -
        (∫ x, inner ℝ (Lp.posPart (u - threshold) x) (v x) ∂μ) =
      (∫ x, (1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 ∂μ) -
        (∫ x, (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 ∂μ) -
        (∫ x, inner ℝ (Lp.posPart (u - threshold) x) (v x) ∂μ) := rfl
    _ = ∫ x,
        ((1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
          (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 -
          inner ℝ (Lp.posPart (u - threshold) x) (v x)) ∂μ := by
          calc
            _ = (∫ x,
                (1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
                  (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 ∂μ) -
                ∫ x, inner ℝ (Lp.posPart (u - threshold) x) (v x) ∂μ := by
                  exact congrArg (fun z : ℝ => z -
                    ∫ x, inner ℝ (Lp.posPart (u - threshold) x) (v x) ∂μ)
                    (integral_sub hA hB).symm
            _ = ∫ x,
                ((1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
                  (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 -
                  inner ℝ (Lp.posPart (u - threshold) x) (v x)) ∂μ := by
                  exact (integral_sub (hA.sub hB) hv).symm

theorem _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds
    (u threshold v : Lp ℝ 2 μ) :
    0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy (u + v) threshold - PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold v ∧
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (u + v) threshold - PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold v ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hp₁ : Integrable (fun x => (Lp.posPart (u + v - threshold) x) ^ 2) μ :=
    (Lp.memLp (Lp.posPart (u + v - threshold))).integrable_sq
  have hp₀ : Integrable (fun x => (Lp.posPart (u - threshold) x) ^ 2) μ :=
    (Lp.memLp (Lp.posPart (u - threshold))).integrable_sq
  have hv : Integrable
      (fun x => inner ℝ (Lp.posPart (u - threshold) x) (v x)) μ :=
    L2.integrable_inner (Lp.posPart (u - threshold)) v
  have hrem : Integrable
      (fun x =>
        ((1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
          (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 -
          inner ℝ (Lp.posPart (u - threshold) x) (v x))) μ := by
    have hR' : Integrable
        (fun x => (1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
          ((1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 +
            inner ℝ (Lp.posPart (u - threshold) x) (v x))) μ :=
      (hp₁.const_mul (1 / 2 : ℝ)).sub
        ((hp₀.const_mul (1 / 2 : ℝ)).add hv)
    exact hR'.congr (Filter.Eventually.of_forall fun x => by ring)
  have hySq : Integrable (fun x => (1 / 2 : ℝ) * (v x) ^ 2) μ :=
    (Lp.memLp v).integrable_sq.const_mul (1 / 2 : ℝ)
  have hpoint : ∀ᵐ x ∂μ,
      0 ≤ ((1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
          (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 -
          inner ℝ (Lp.posPart (u - threshold) x) (v x)) ∧
      ((1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
          (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 -
          inner ℝ (Lp.posPart (u - threshold) x) (v x)) ≤ (1 / 2 : ℝ) * (v x) ^ 2 := by
    filter_upwards [Lp.coeFn_posPart (u + v - threshold),
      Lp.coeFn_posPart (u - threshold), Lp.coeFn_add u v,
      Lp.coeFn_sub (u + v) threshold, Lp.coeFn_sub u threshold] with
      x h₁ h₀ ha hs₁ hs₀
    have hx : (u + v - threshold) x = (u - threshold) x + v x := by
      calc
        (u + v - threshold) x = (u + v) x - threshold x := hs₁
        _ = (u x + v x) - threshold x := by
          simpa only [Pi.add_apply] using congrArg (fun z : ℝ => z - threshold x) ha
        _ = (u x - threshold x) + v x := by ring
        _ = (u - threshold) x + v x :=
          (congrArg (fun z : ℝ => z + v x) hs₀).symm
    have hs := PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy_remainder_bounds ((u - threshold) x) (v x)
    rw [h₁, h₀, hx]
    simpa [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy, Pi.add_apply, Pi.sub_apply, mul_comm] using hs
  have hlowAE : ∀ᵐ x ∂μ,
      0 ≤ ((1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
          (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 -
          inner ℝ (Lp.posPart (u - threshold) x) (v x)) := hpoint.mono fun _ h => h.1
  have huppAE : ∀ᵐ x ∂μ,
      ((1 / 2 : ℝ) * (Lp.posPart (u + v - threshold) x) ^ 2 -
          (1 / 2 : ℝ) * (Lp.posPart (u - threshold) x) ^ 2 -
          inner ℝ (Lp.posPart (u - threshold) x) (v x)) ≤ (1 / 2 : ℝ) * (v x) ^ 2 :=
    hpoint.mono fun _ h => h.2
  have hlow := integral_nonneg_of_ae hlowAE
  have hupp := integral_mono_ae hrem hySq huppAE
  have hnorm : ∫ x, (1 / 2 : ℝ) * (v x) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with x
    simp
  rw [Wiener.Analysis.positivePartEnergy_remainder_eq_integral]
  exact ⟨by simpa using hlow, by rw [hnorm] at hupp; exact hupp⟩

/-- The positive-part quadratic energy is Fréchet differentiable on actual L².
Its derivative is the L² inner product with the positive part above the
threshold; the quadratic Taylor remainder is bounded by half the squared L²
increment. -/
private theorem positivePartEnergy_hasFDerivAt (u threshold : Lp ℝ 2 μ) :
    HasFDerivAt (fun v : Lp ℝ 2 μ => PParabolic.Analysis.Internal.Analysis.positivePartEnergy v threshold)
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hball : ∀ᶠ v : Lp ℝ 2 μ in 𝓝 0, ‖v‖ < 2 * c := by
    exact Metric.eventually_nhds_iff.mpr ⟨2 * c, by positivity, by
      intro v hv
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg v)] using hv⟩
  filter_upwards [hball] with v hv
  have hbound := PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds u threshold v
  have hnorm : ‖PParabolic.Analysis.Internal.Analysis.positivePartEnergy (u + v) threshold - PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold -
      PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold v‖ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hbound.1]
    exact hbound.2
  have hvnorm : ‖v‖ ≤ 2 * c := le_of_lt hv
  have hcalc : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ c * ‖v‖ := by
    nlinarith [norm_nonneg v]
  exact hnorm.trans hcalc

/-- Chain rule for the actual positive-part energy along a differentiable L² path. -/
private theorem positivePartEnergy_hasDerivAt {F F' : ℝ → Lp ℝ 2 μ} {t : ℝ}
    (hF : HasDerivAt F (F' t) t) (threshold : Lp ℝ 2 μ) :
    HasDerivAt (fun s => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (F s) threshold)
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative (F t) threshold (F' t)) t := by
  exact (positivePartEnergy_hasFDerivAt (F t) threshold).comp_hasDerivAt t hF


/-- The actual positive-part map on L² is a contraction. -/
private theorem positivePart_lipschitz :
    LipschitzWith 1 (Lp.posPart : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
  Lp.lipschitzWith_pos_part.lipschitzWith_compLp (max_eq_right le_rfl)

/-- Contraction in the norm form used by energy paths. -/
private theorem norm_positivePart_sub_le (u v : Lp ℝ 2 μ) :
    ‖Lp.posPart u - Lp.posPart v‖ ≤ ‖u - v‖ := by
  simpa only [one_mul, NNReal.coe_one] using
    (positivePart_lipschitz (μ := μ)).norm_sub_le u v

/-- The derivative evaluates to the literal L² inner product. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative_apply (u threshold v : Lp ℝ 2 μ) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold v = inner ℝ (Lp.posPart (u - threshold)) v :=
  rfl

/-- Integral representation in terms of the genuine input representatives. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral_max (u threshold : Lp ℝ 2 μ) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold =
      ∫ x, (1 / 2 : ℝ) * (max (u x - threshold x) 0) ^ 2 ∂μ := by
  rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart (u - threshold), Lp.coeFn_sub u threshold]
    with x hp hs
  rw [hp, hs]
  rfl

/-- The Riesz derivative is itself a contraction in operator norm. -/
private theorem positivePartEnergyDerivative_lipschitz (threshold : Lp ℝ 2 μ) :
    LipschitzWith 1 (fun u => PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative]
  rw [← map_sub, innerSL_apply_norm]
  calc
    ‖Lp.posPart (u - threshold) - Lp.posPart (v - threshold)‖ ≤
        ‖(u - threshold) - (v - threshold)‖ := norm_positivePart_sub_le _ _
    _ = ‖u - v‖ := by rw [sub_sub_sub_cancel_right]

/-- Continuity in operator norm, derived from positive-part contraction. -/
private theorem continuous_positivePartEnergyDerivative (threshold : Lp ℝ 2 μ) :
    Continuous (fun u => PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold) :=
  (positivePartEnergyDerivative_lipschitz threshold).continuous

/-- The energy is continuous on its whole carrier. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.continuous_positivePartEnergy (threshold : Lp ℝ 2 μ) :
    Continuous (fun u => PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold) :=
  continuous_iff_continuousAt.mpr fun u =>
    (Wiener.Analysis.positivePartEnergy_hasFDerivAt u threshold).continuousAt

/-- The actual Fréchet derivative equals the displayed Riesz map. -/
private theorem fderiv_positivePartEnergy (u threshold : Lp ℝ 2 μ) :
    fderiv ℝ (fun v => PParabolic.Analysis.Internal.Analysis.positivePartEnergy v threshold) u =
      PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold :=
  (positivePartEnergy_hasFDerivAt u threshold).fderiv

/-- Convexity follows from the proved supporting-plane remainder inequality. -/
private theorem convexOn_positivePartEnergy (threshold : Lp ℝ 2 μ) :
    ConvexOn ℝ univ (fun u => PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  let L := PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative z threshold
  have hx := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds z threshold (x - z)).1
  have hy := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds z threshold (y - z)).1
  rw [add_sub_cancel] at hx hy
  have hz : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    exact sub_self z
  have hL : a * L (x - z) + b * L (y - z) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hz, map_zero]
  change PParabolic.Analysis.Internal.Analysis.positivePartEnergy z threshold ≤ a * PParabolic.Analysis.Internal.Analysis.positivePartEnergy x threshold +
    b * PParabolic.Analysis.Internal.Analysis.positivePartEnergy y threshold
  change 0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy x threshold - PParabolic.Analysis.Internal.Analysis.positivePartEnergy z threshold - L (x-z) at hx
  change 0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy y threshold - PParabolic.Analysis.Internal.Analysis.positivePartEnergy z threshold - L (y-z) at hy
  have hax := mul_nonneg ha hx
  have hby := mul_nonneg hb hy
  have heq : a * PParabolic.Analysis.Internal.Analysis.positivePartEnergy z threshold + b * PParabolic.Analysis.Internal.Analysis.positivePartEnergy z threshold =
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy z threshold := by rw [← add_mul, hab, one_mul]
  linarith only [hax, hby, hL, heq]

/-- A scalar constant is a genuine L² threshold on every finite measure,
including the zero measure. -/
def _root_.PParabolic.Analysis.Internal.Analysis.constantThreshold [IsFiniteMeasure μ] (a : ℝ) : Lp ℝ 2 μ :=
  (memLp_const a).toLp (fun _ => a)

/-- The constant threshold has its specified value almost everywhere. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold [IsFiniteMeasure μ] (a : ℝ) :
    (PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := μ) a : α → ℝ) =ᵐ[μ] fun _ => a :=
  (memLp_const a).coeFn_toLp

/-- Finite volume gives the integral formula for a constant threshold. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergy_constantThreshold_eq_integral [IsFiniteMeasure μ]
    (u : Lp ℝ 2 μ) (a : ℝ) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy u (PParabolic.Analysis.Internal.Analysis.constantThreshold a) =
      ∫ x, (1 / 2 : ℝ) * (max (u x - a) 0) ^ 2 ∂μ := by
  rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral_max]
  apply integral_congr_ae
  filter_upwards [PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold (μ := μ) a] with x hx
  rw [hx]

/-- Vanishing positive part is precisely almost-everywhere order of L² classes. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.positivePart_sub_eq_zero_iff (u v : Lp ℝ 2 μ) :
    Lp.posPart (u - v) = 0 ↔ ∀ᵐ x ∂μ, u x ≤ v x := by
  constructor
  · intro h
    have hz : (Lp.posPart (u-v) : α → ℝ) =ᵐ[μ] 0 := by
      rw [h]
      exact Lp.coeFn_zero ℝ 2 μ
    filter_upwards [hz, Lp.coeFn_posPart (u-v), Lp.coeFn_sub u v] with x hz hp hs
    have hmax : max (u x - v x) 0 = 0 := by simpa only [hp, hs, Pi.sub_apply, Pi.zero_apply] using hz
    exact sub_nonpos.mp ((le_max_left (u x - v x) 0).trans_eq hmax)
  · intro h
    apply Lp.ext
    filter_upwards [h, Lp.coeFn_posPart (u-v), Lp.coeFn_sub u v,
      Lp.coeFn_zero ℝ 2 μ] with x hx hp hs hz
    rw [hp, hs, hz]
    exact max_eq_right (sub_nonpos.mpr hx)

/-- Almost-everywhere interior-time order propagates to every closed time,
including both endpoints, by continuity of the positive-part norm. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.order_on_closed_interval_of_ae {a b : ℝ} (hab : a < b)
    (u v : ℝ → Lp ℝ 2 μ) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (horder : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ∀ᵐ x ∂μ, u t x ≤ v t x) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, u t x ≤ v t x := by
  have hc : ContinuousOn (fun t => ‖Lp.posPart (u t - v t)‖) (Icc a b) :=
    ((Wiener.Analysis.positivePart_lipschitz (μ := μ)).continuous.comp_continuousOn (hu.sub hv)).norm
  have heq : (fun t => ‖Lp.posPart (u t - v t)‖) =ᵐ[volume.restrict (Ioo a b)]
      fun _ => (0 : ℝ) := by
    filter_upwards [horder] with t ht
    rw [(PParabolic.Analysis.Internal.Analysis.positivePart_sub_eq_zero_iff _ _).mpr ht, norm_zero]
  have hi := Measure.eqOn_open_of_ae_eq heq isOpen_Ioo
    (hc.mono Ioo_subset_Icc_self) continuousOn_const
  have hall : EqOn (fun t => ‖Lp.posPart (u t - v t)‖) (fun _ => 0) (Icc a b) :=
    hi.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  intro t ht
  apply (PParabolic.Analysis.Internal.Analysis.positivePart_sub_eq_zero_iff _ _).mp
  exact norm_eq_zero.mp (hall ht)


/-- The energy is continuously Fréchet differentiable on all of L². -/
private theorem contDiff_positivePartEnergy (threshold : Lp ℝ 2 μ) :
    ContDiff ℝ 1 (fun u => PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨fun u => PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold,
    continuous_positivePartEnergyDerivative threshold,
    fun u => positivePartEnergy_hasFDerivAt u threshold⟩

/-- Strong L² convergence preserves actual positive parts and their energies.
This is the class-level form of the L² convergence argument. -/
private theorem tendsto_positivePart_and_energy {ι : Type*} {l : Filter ι}
    {f : ι → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (hf : Tendsto f l (𝓝 u))
    (threshold : Lp ℝ 2 μ) :
    Tendsto (fun i => Lp.posPart (f i - threshold)) l
      (𝓝 (Lp.posPart (u - threshold))) ∧
    Tendsto (fun i => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (f i) threshold) l
      (𝓝 (PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold)) :=
  ⟨Lp.continuous_posPart.continuousAt.tendsto.comp (hf.sub_const threshold),
    (PParabolic.Analysis.Internal.Analysis.continuous_positivePartEnergy threshold).continuousAt.tendsto.comp hf⟩

/-- The same endpoint order theorem for paths whose domain is literally the
closed interval. The input time measure lives on the open-interval subtype. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae {a b : ℝ} (hab : a < b)
    (u v : Icc a b → Lp ℝ 2 μ) (hu : Continuous u) (hv : Continuous v)
    (horder : ∀ᵐ t ∂(volume.comap (Subtype.val : Ioo a b → ℝ)),
      ∀ᵐ x ∂μ, u ⟨t.val, Ioo_subset_Icc_self t.property⟩ x ≤
        v ⟨t.val, Ioo_subset_Icc_self t.property⟩ x) :
    ∀ t : Icc a b, ∀ᵐ x ∂μ, u t x ≤ v t x := by
  have hreal : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ∀ᵐ x ∂μ, IccExtend hab.le u t x ≤ IccExtend hab.le v t x := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    filter_upwards [horder] with t ht
    simpa only [IccExtend_of_mem hab.le u (Ioo_subset_Icc_self t.property),
      IccExtend_of_mem hab.le v (Ioo_subset_Icc_self t.property)] using ht
  have h := PParabolic.Analysis.Internal.Analysis.order_on_closed_interval_of_ae hab (IccExtend hab.le u) (IccExtend hab.le v)
    (hu.Icc_extend' (h := hab.le)).continuousOn (hv.Icc_extend' (h := hab.le)).continuousOn hreal
  intro t
  simpa only [IccExtend_of_mem hab.le u t.property, IccExtend_of_mem hab.le v t.property] using h t.val t.property

/-- Assuming `hu` and `hv` are continuous, `hur` and `hvr` identify the
representatives with the L² paths, and `horder` gives product-almost-everywhere
order, the paths are ordered almost everywhere at every closed time, including
both endpoints. -/
private theorem order_closed_paths_of_ae_prod [SFinite μ] {a b : ℝ} (hab : a < b)
    (u v : Icc a b → Lp ℝ 2 μ) (hu : Continuous u) (hv : Continuous v)
    (ur vr : Ioo a b → α → ℝ)
    (hur : ∀ᵐ t ∂(volume.comap (Subtype.val : Ioo a b → ℝ)),
      ur t =ᵐ[μ] (u ⟨t.val, Ioo_subset_Icc_self t.property⟩ : α → ℝ))
    (hvr : ∀ᵐ t ∂(volume.comap (Subtype.val : Ioo a b → ℝ)),
      vr t =ᵐ[μ] (v ⟨t.val, Ioo_subset_Icc_self t.property⟩ : α → ℝ))
    (horder : ∀ᵐ z ∂((volume.comap (Subtype.val : Ioo a b → ℝ)).prod μ),
      ur z.1 z.2 ≤ vr z.1 z.2) :
    ∀ t : Icc a b, ∀ᵐ x ∂μ, u t x ≤ v t x := by
  apply PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hab u v hu hv
  filter_upwards [hur, hvr, Measure.ae_ae_of_ae_prod horder] with t hut hvt hot
  filter_upwards [hut, hvt, hot] with x hux hvx hx
  simpa only [hux, hvx] using hx

/-- Nonnegativity has no measure-finiteness premise. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg (u threshold : Lp ℝ 2 μ) :
    0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold :=
  mul_nonneg (by norm_num) (sq_nonneg _)

/-- Zero energy is exactly the order relation on the actual L² classes. -/
theorem _root_.PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff (u threshold : Lp ℝ 2 μ) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy u threshold = 0 ↔ ∀ᵐ x ∂μ, u x ≤ threshold x := by
  constructor
  · intro h
    change (1/2 : ℝ) * ‖Lp.posPart (u-threshold)‖^2 = 0 at h
    have hn := (mul_eq_zero.mp h).resolve_left (by norm_num : (1/2 : ℝ) ≠ 0)
    exact (PParabolic.Analysis.Internal.Analysis.positivePart_sub_eq_zero_iff _ _).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
  · intro h
    rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy, (PParabolic.Analysis.Internal.Analysis.positivePart_sub_eq_zero_iff _ _).mpr h, norm_zero]
    norm_num

/-- The operator norm of the derivative is the norm of its Riesz vector. -/
private theorem norm_positivePartEnergyDerivative (u threshold : Lp ℝ 2 μ) :
    ‖PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative u threshold‖ = ‖Lp.posPart (u-threshold)‖ :=
  innerSL_apply_norm _ _

end Wiener.Analysis
