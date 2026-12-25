/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Integral.Prod
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HPath
end Wiener.Evolution.HPath
namespace Wiener.Evolution.HasDistributionalTimeDerivative
end Wiener.Evolution.HasDistributionalTimeDerivative
namespace Wiener.Evolution.IsBoundedNonincreasingReaction
end Wiener.Evolution.IsBoundedNonincreasingReaction
namespace Wiener.Evolution.IsEvolutionSolution
end Wiener.Evolution.IsEvolutionSolution
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness


/-! Restriction of the original finite-horizon solution class. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Evolution
variable {b T₁ T₂ : ℝ}

/-- The source inclusion between the open time intervals. -/
def _root_.PParabolic.Existence.Evolution.horizonTimeInclusion (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.Time b T₁) : PParabolic.FunctionSpaces.Evolution.Time b T₂ :=
  ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 hT⟩

/-- The same inclusion retains every closed time, including both endpoints. -/
def _root_.PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₂ :=
  ⟨t.val, t.property.1, t.property.2.trans hT⟩

private theorem continuous_horizonTimeInclusion (hT : T₁ ≤ T₂) :
    Continuous (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hT) :=
  continuous_subtype_val.subtype_mk _

theorem _root_.PParabolic.Existence.Internal.Evolution.continuous_horizonClosedTimeInclusion (hT : T₁ ≤ T₂) :
    Continuous (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := b) hT) :=
  continuous_subtype_val.subtype_mk _

/-- Exact pushforward of the short source time measure. -/
private theorem map_timeMeasure_horizonTimeInclusion (hT : T₁ ≤ T₂) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁).map (PParabolic.Existence.Evolution.horizonTimeInclusion hT) =
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂).restrict {t : PParabolic.FunctionSpaces.Evolution.Time b T₂ | t.val < T₁} := by
  have hS : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b T₂ | t.val < T₁} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  ext s hs
  rw [Measure.map_apply (continuous_horizonTimeInclusion hT).measurable hs,
    Measure.restrict_apply hs,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.preimage (continuous_horizonTimeInclusion hT).measurable),
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.inter hS)]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨PParabolic.Existence.Evolution.horizonTimeInclusion hT t, ⟨ht, t.property.2⟩, rfl⟩
  · rintro ⟨t, ⟨ht, ht₁⟩, rfl⟩
    exact ⟨⟨t.val, t.property.1, ht₁⟩, ht, rfl⟩

private theorem map_timeMeasure_horizonTimeInclusion_le (hT : T₁ ≤ T₂) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁).map (PParabolic.Existence.Evolution.horizonTimeInclusion hT) ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂ := by
  rw [map_timeMeasure_horizonTimeInclusion hT]
  exact Measure.restrict_le_self

theorem _root_.PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion (hT : T₁ ≤ T₂) :
    Measure.QuasiMeasurePreserving (PParabolic.Existence.Evolution.horizonTimeInclusion hT) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂) :=
  ⟨(Wiener.Evolution.continuous_horizonTimeInclusion hT).measurable.aemeasurable,
    Measure.absolutelyContinuous_of_le (Wiener.Evolution.map_timeMeasure_horizonTimeInclusion_le hT)⟩

/-- Original Bochner memberships restrict at every exponent. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion {X : Type*} [NormedAddCommGroup X]
    (hT : T₁ ≤ T₂) {f : PParabolic.FunctionSpaces.Evolution.Time b T₂ → X} {r : ENNReal}
    (hf : MemLp f r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂)) :
    MemLp (fun t => f (PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁) :=
  (hf.mono_measure (Wiener.Evolution.map_timeMeasure_horizonTimeInclusion_le hT)).comp_of_map
    (Wiener.Evolution.continuous_horizonTimeInclusion hT).measurable.aemeasurable

/-- Literal restriction of the original closed H path. -/
def _root_.PParabolic.FunctionSpaces.Evolution.HPath.restrictHorizon {n : ℕ} {D : Set (PParabolic.Space n)}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T₂) (hT : T₁ ≤ T₂) : PParabolic.FunctionSpaces.Evolution.HPath D b T₁ :=
  ⟨fun t => u (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hT t),
    u.continuous.comp (PParabolic.Existence.Internal.Evolution.continuous_horizonClosedTimeInclusion hT)⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.Evolution.HPath.interior_restrictHorizon {n : ℕ} {D : Set (PParabolic.Space n)}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T₂) (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.Time b T₁) :
    PParabolic.FunctionSpaces.Evolution.HPath.interior (u.restrictHorizon hT) t =
      PParabolic.FunctionSpaces.Evolution.HPath.interior u (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) := rfl

/-- The original completed reaction conditions restrict to a shorter cylinder. -/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.restrictHorizon
    {n : ℕ} {D : Set (PParabolic.Space n)} {M : ℝ}
    (hb : Bornology.IsBounded D) (hT : T₁ ≤ T₂)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T₂ M g) :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T₁ M
      (fun x t s => g x (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) s) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hQ := MeasureTheory.QuasiMeasurePreserving.prodMap
    (Measure.QuasiMeasurePreserving.id (PParabolic.FunctionSpaces.spatialMeasure D))
    (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion (b := b) hT)
  refine ⟨⟨fun s => ?_, ?_⟩, ?_⟩
  · exact (hg.1.1 s).comp_quasiMeasurePreserving hQ
  · exact hQ.ae hg.1.2
  · exact hQ.ae hg.2

/-- Exact integral transport for an integrable long profile vanishing on the terminal strip. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_horizonTimeInclusion (hT : T₁ ≤ T₂)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂))
    (hz : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T₂, ¬ t.val < T₁ → f t = 0) :
    (∫ t, f (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁) =
      ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂ := by
  rw [← integral_map (Wiener.Evolution.continuous_horizonTimeInclusion hT).measurable.aemeasurable
    (hf.aestronglyMeasurable.mono_measure (Wiener.Evolution.map_timeMeasure_horizonTimeInclusion_le hT)),
    Wiener.Evolution.map_timeMeasure_horizonTimeInclusion hT]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hz

private theorem integrable_test_mul {f : PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- Compact source tests and their derivatives vanish at and above the short terminal time. -/
private theorem compact_test_zero_above_horizon {φ : ℝ → ℝ}
    (hs : tsupport φ ⊆ Ioo b T₁) {x : ℝ} (hx : ¬ x < T₁) :
    φ x = 0 ∧ deriv φ x = 0 := by
  have hn : x ∉ tsupport φ := fun h => hx (hs h).2
  exact ⟨Function.notMem_support.mp (fun h => hn (subset_tsupport φ h)),
    Function.notMem_support.mp (fun h => hn (support_deriv_subset h))⟩

/-- Restriction of the original compact-test derivative; integrability comes from
its original Bochner derivative profile when this is consumed by a witness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.restrictHorizon
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T₂} {d : PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) (hT : T₁ ≤ T₂) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (u.restrictHorizon hT)
      (fun t => d (PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) := by
  intro v φ hφ hc hs
  have hs₂ : tsupport φ ⊆ Ioo b T₂ := fun x hx =>
    ⟨(hs hx).1, lt_of_lt_of_le (hs hx).2 hT⟩
  have hleft : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T₂ =>
      inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((u.continuous.inner continuous_const).mul
        ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val))
  have hright : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T₂ => d t v * φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂) :=
    Wiener.Evolution.integrable_test_mul ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd) hφ.continuous
  have hl := PParabolic.Existence.Internal.Evolution.integral_horizonTimeInclusion hT hleft (fun t ht => by
    rw [(Wiener.Evolution.compact_test_zero_above_horizon hs ht).2, mul_zero])
  have hr := PParabolic.Existence.Internal.Evolution.integral_horizonTimeInclusion hT hright (fun t ht => by
    rw [(Wiener.Evolution.compact_test_zero_above_horizon hs ht).1, mul_zero])
  exact hl.trans ((hweak v φ hφ hc hs₂).trans (congrArg Neg.neg hr.symm))

/-- Both original Bochner profiles, their shared H value, and the PDE on one
common full-measure time set restrict with the original witnesses. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.restrictHorizon
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T₂}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T₂ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) (hT : T₁ ≤ T₂) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp
      (fun x t s => g x (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) s) (u.restrictHorizon hT)
      (fun t => z (PParabolic.Existence.Evolution.horizonTimeInclusion hT t))
      (fun t => d (PParabolic.Existence.Evolution.horizonTimeInclusion hT t)) := by
  have hq := PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion (b := b) hT
  refine ⟨PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion hT hw.1, PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion hT hw.2.1,
    MeasureTheory.QuasiMeasurePreserving.ae hq hw.2.2.1, ?_, MeasureTheory.QuasiMeasurePreserving.ae hq hw.2.2.2.2⟩
  exact hw.2.2.2.1.restrictHorizon
    (hw.2.1.integrable (ENNReal.one_le_ofReal.mpr
      (Real.HolderConjugate.conjExponent p.one_lt).symm.lt.le)) hT

/-- The original solution class restricts, retaining its original initial H datum.
No energy identity, joint representatives, or boundary geometry is required. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.restrictHorizon
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T₂ → ℝ → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T₂}
    (hbt : b < T₁) (hT : T₁ ≤ T₂)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (lt_of_lt_of_le hbt hT) u0 g u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0
      (fun x t s => g x (PParabolic.Existence.Evolution.horizonTimeInclusion hT t) s) (u.restrictHorizon hT) := by
  refine ⟨hu.1, ?_⟩
  obtain ⟨z, d, hw⟩ := hu.2
  exact ⟨_, _, hw.restrictHorizon hT⟩

end Wiener.Evolution
