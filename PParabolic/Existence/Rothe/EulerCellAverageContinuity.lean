/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellContinuity
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Actual time representatives and continuity of abstract Euler cell averages. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- Dominated convergence for a scaled integral of a family represented by
continuous operators on almost every good time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.continuous_average_good_time {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W)
    (Good : ℝ → Prop) (A : ∀ t, Good t → V → W)
    (hgood : ∀ᵐ t ∂μ, Good t)
    (hsm : ∀ v, AEStronglyMeasurable (f v) μ)
    (hrep : ∀ v, ∀ᵐ t ∂μ, ∀ ht : Good t, A t ht v = f v t)
    (hcont : ∀ t ht, Continuous (A t ht))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
      ∀ᵐ t ∂μ, ∀ ht : Good t, ∀ v, ‖v‖ ≤ R → ‖A t ht v‖ ≤ M)
    (c : ℝ) : Continuous (fun v => c • ∫ t, f v t ∂μ) := by
  exact continuous_const.smul
    (PParabolic.Existence.Internal.Existence.Rothe.eulerContinuousIntegralGoodTime μ f Good A hgood hsm hrep hcont hbound)

/-- The graph-ball bound for the actual common-time Euler operator. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonB_uniform_ball {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (R : ℝ)
    (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d, ∀ v : d.V,
        ‖v‖ ≤ R → ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤ M := by
  obtain ⟨K, hK, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth d epsilon he
  refine ⟨K * (1 + R ^ (p.val - 1)), by positivity, ?_⟩
  filter_upwards [hk] with t ht
  intro ht' v hv
  have hp := Real.rpow_le_rpow (norm_nonneg v) hv (sub_nonneg.mpr p.one_lt.le)
  exact (ht ht' v).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hK)

private theorem integral_average_good_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W)
    (Good : ℝ → Prop) (A : ∀ t, Good t → V → W)
    (hgood : ∀ᵐ t ∂μ, Good t)
    (hrep : ∀ v, ∀ᵐ t ∂μ, ∀ ht : Good t, A t ht v = f v t)
    (R M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂μ, ∀ ht : Good t, ∀ v, ‖v‖ ≤ R → ‖A t ht v‖ ≤ M)
    (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖v‖ ≤ R → ‖c • ∫ t, f v t ∂μ‖ ≤ C := by
  refine ⟨|c| * (M * μ.real Set.univ), by positivity, ?_⟩
  intro v hv
  have hvbound : ∀ᵐ t ∂μ, ‖f v t‖ ≤ M := by
    filter_upwards [hgood, hrep v, hbound] with t ht hr hb
    rw [← hr ht]
    exact hb ht v hv
  have hint := norm_integral_le_of_norm_le_const hvbound
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hint (abs_nonneg c)

/-- The actual source Euler cell average is continuous in its graph input.
The time measurability and representative identities are supplied by `eulerB`. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_continuous_actual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    Continuous (fun v : d.V =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k) := by
  letI : NormedAddCommGroup d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure μ := inferInstance
  apply PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_continuous_of_good_time d epsilon he N hN k
    (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he)
  · exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d)
  · intro v
    exact (PParabolic.Existence.Internal.Existence.Rothe.eulerB_aestronglyMeasurable d epsilon he v).mono_measure
      Measure.restrict_le_self
  · intro v
    exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he v)
  · intro R hR
    obtain ⟨M, _, hM⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonB_uniform_ball d epsilon he R hR
    exact ⟨M, ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) hM⟩

/-- Every graph ball has bounded image under the actual source Euler cell
average. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_bounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V, ‖v‖ ≤ R →
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k‖ ≤ C := by
  letI : NormedAddCommGroup d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure μ := inferInstance
  obtain ⟨M, hM, hbound⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonB_uniform_ball d epsilon he R hR
  have hgood : ∀ᵐ t ∂μ, t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d :=
    ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d)
  have hrep : ∀ v, ∀ᵐ t ∂μ, ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v = PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t := by
    intro v
    exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he v)
  have hbound' : ∀ᵐ t ∂μ, ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d, ∀ v,
      ‖v‖ ≤ R → ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤ M :=
    ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) hbound
  exact @Wiener.Existence.Rothe.integral_average_good_bound d.V (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
    μ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he)
    (fun t => t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)
    (fun t ht v => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v)
    hgood hrep R M hM hbound' ((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹)

end Wiener.Existence.Rothe
end
