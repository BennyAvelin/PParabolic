/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
public import PParabolic.Analysis.TestFunctions.PositiveSmoothFunctionalMeasureProvider
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.Analysis.Standard.Measure
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Family
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.Analysis.EpsilonYoung
public import PParabolic.Analysis.MovingTimeAverages
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.LeftRightNhds
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
namespace Wiener
end Wiener

/-! Absolute values and bounded truncations of the actual zero-trace carrier. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

private theorem lipschitz_abs : LipschitzWith 1 (fun t : ℝ => |t|) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

/-- Absolute value preserves the physical gradient norm almost everywhere,
including on the zero set of the original Sobolev representative. -/
private theorem exists_w10p_abs_gradient_norm {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      v.toFun = (fun x => |u x|) ∧
      ∀ᵐ x ∂volume.restrict D,
        ‖PParabolic.HilbertVec.ofVec (v.grad x)‖ = ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ := by
  obtain ⟨v, hv, hg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_lipschitz D hD hb p u
    (fun t => |t|) 1 lipschitz_abs (abs_zero)
  refine ⟨v, hv, ?_⟩
  have hz := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p u.toW1pFunction
    {0} (measure_singleton 0)
  filter_upwards [hz] with x hx
  have heq : PParabolic.HilbertVec.ofVec (v.grad x) =
      deriv (fun t : ℝ => |t|) (u x) • PParabolic.HilbertVec.ofVec (u.grad x) := by
    rw [hg]
    rfl
  rw [heq, norm_smul, Real.norm_eq_abs]
  rcases lt_trichotomy (u x) 0 with hn | hz | hp
  · rw [deriv_abs_neg hn]
    norm_num
  · have hh : u.grad x = 0 := hx (by simpa only [Set.mem_singleton_iff] using hz)
    rw [hh]
    simp only [PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero, mul_zero]
  · rw [deriv_abs_pos hp]
    norm_num

/-- The literal source truncation `min (|u|) k`, retaining the original
zero-trace carrier and a pointwise bound by the original physical gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_abs_truncation {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (k : ℝ) (hk : 0 ≤ k) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      v.toFun = (fun x => min |u x| k) ∧
      (∀ x, 0 ≤ v x ∧ v x ≤ k ∧ v x ≤ |u x|) ∧
      (∀ x, ‖PParabolic.HilbertVec.ofVec (v.grad x)‖ ≤ ‖PParabolic.HilbertVec.ofVec (u.grad x)‖) := by
  let F : ℝ → ℝ := fun t => min |t| k
  have hF : LipschitzWith 1 F := Wiener.lipschitz_abs.min_const k
  have hF0 : F 0 = 0 := by simp only [F, abs_zero, min_eq_left hk]
  obtain ⟨v, hv, hg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_lipschitz D hD hb p u F 1 hF hF0
  refine ⟨v, hv, ?_, ?_⟩
  · intro x
    rw [hv]
    exact ⟨le_min (abs_nonneg _) hk, min_le_right _ _, min_le_left _ _⟩
  · intro x
    have heq : PParabolic.HilbertVec.ofVec (v.grad x) =
        deriv F (u x) • PParabolic.HilbertVec.ofVec (u.grad x) := by
      rw [hg]
      rfl
    rw [heq, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by simpa only [Real.norm_eq_abs, NNReal.coe_one] using
        norm_deriv_le_of_lipschitz hF (x₀ := u x))

/-- Monotone convergence of the literal absolute-value truncations, for every
nonnegative moment. This applies separately to the target and L2 moments. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.lintegral_abs_truncation_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun k : ℕ => ∫⁻ x, ‖min |f x| (k:ℝ)‖ₑ ^ q ∂μ)
      atTop (𝓝 (∫⁻ x, ‖f x‖ₑ ^ q ∂μ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro k
    exact ((continuous_abs.min continuous_const).comp_aestronglyMeasurable hf).enorm.pow_const q
  · exact Eventually.of_forall fun x i j hij => ENNReal.rpow_le_rpow
      (by
        rw [Real.enorm_eq_ofReal (le_min (abs_nonneg _) (Nat.cast_nonneg i)),
          Real.enorm_eq_ofReal (le_min (abs_nonneg _) (Nat.cast_nonneg j))]
        exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij))) hq
  · apply Eventually.of_forall
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge |f x|
    have heq : ∀ᶠ k : ℕ in atTop,
        ‖min |f x| (k:ℝ)‖ₑ ^ q = ‖f x‖ₑ ^ q := by
      filter_upwards [eventually_ge_atTop N] with k hk
      rw [min_eq_left (hN.trans (by exact_mod_cast hk))]
      simp only [Real.enorm_eq_ofReal_abs, abs_abs]
    exact tendsto_const_nhds.congr' (heq.mono fun k hk => hk.symm)

end Wiener
