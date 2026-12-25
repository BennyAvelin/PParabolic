/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Reaction.HorizonRestriction
import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Restriction to a later bottom time retains the original energy equation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution
variable {b c T : ℝ}

/-- Literal time inclusion, retaining the real time coordinate. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime (hbc : b ≤ c) (t : PParabolic.FunctionSpaces.Evolution.Time c T) : PParabolic.FunctionSpaces.Evolution.Time b T :=
  ⟨t.val,hbc.trans_lt t.property.1,t.property.2⟩

/-- Literal closed time inclusion, retaining both endpoint values. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartClosedTime (hbc : b ≤ c) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨t.val,hbc.trans t.property.1,t.property.2⟩

private theorem continuous_massRestartTime (hbc : b ≤ c) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime (T := T) hbc) :=
  continuous_subtype_val.subtype_mk _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.continuous_massRestartClosedTime (hbc : b ≤ c) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartClosedTime (T := T) hbc) :=
  continuous_subtype_val.subtype_mk _

/-- Restriction evaluates the original path at the same real time. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath {n : ℕ} {D : Set (PParabolic.Space n)} (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hbc : b ≤ c) : PParabolic.FunctionSpaces.Evolution.HPath D c T :=
  ⟨fun t => u (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartClosedTime hbc t),
    u.continuous.comp (PParabolic.Regularity.Internal.LocalEnergy.Singular.continuous_massRestartClosedTime hbc)⟩

private theorem map_timeMeasure_massRestartTime (hbc : b ≤ c) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure c T).map (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc) =
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict {t : PParabolic.FunctionSpaces.Evolution.Time b T | c < t.val} := by
  have hS : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b T | c < t.val} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  ext s hs
  rw [Measure.map_apply (continuous_massRestartTime hbc).measurable hs,
    Measure.restrict_apply hs,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.preimage (continuous_massRestartTime hbc).measurable),
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.inter hS)]
  congr 1
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc t,⟨ht,t.property.1⟩,rfl⟩
  · rintro ⟨t,⟨ht,hct⟩,rfl⟩
    exact ⟨⟨t.val,hct,t.property.2⟩,ht,rfl⟩

private theorem map_timeMeasure_massRestartTime_le (hbc : b ≤ c) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure c T).map (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc) ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [map_timeMeasure_massRestartTime]
  exact Measure.restrict_le_self

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.quasiMeasurePreserving_massRestartTime (hbc : b ≤ c) :
    Measure.QuasiMeasurePreserving (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc) (PParabolic.FunctionSpaces.Evolution.timeMeasure c T)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  ⟨(Wiener.LocalEnergy.Singular.continuous_massRestartTime hbc).measurable.aemeasurable,
    Measure.absolutelyContinuous_of_le (Wiener.LocalEnergy.Singular.map_timeMeasure_massRestartTime_le hbc)⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_massRestartTime {X : Type*} [NormedAddCommGroup X]
    (hbc : b ≤ c) {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {r : ℝ≥0∞}
    (hf : MemLp f r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (fun t => f (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure c T) :=
  (hf.mono_measure (Wiener.LocalEnergy.Singular.map_timeMeasure_massRestartTime_le hbc)).comp_of_map
    (Wiener.LocalEnergy.Singular.continuous_massRestartTime hbc).measurable.aemeasurable

private theorem integral_massRestartTime (hbc : b ≤ c)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ¬ c < t.val → f t = 0) :
    (∫ t, f (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T) =
      ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [← integral_map (continuous_massRestartTime hbc).measurable.aemeasurable
    (hf.aestronglyMeasurable.mono_measure (map_timeMeasure_massRestartTime_le hbc)),
    map_timeMeasure_massRestartTime]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hz

private theorem mass_integrable_test_mul {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le,t.property.2.le⟩)

private theorem mass_compact_test_zero_below {φ : ℝ → ℝ}
    (hs : tsupport φ ⊆ Ioo c T) {x : ℝ} (hx : ¬ c < x) :
    φ x = 0 ∧ deriv φ x = 0 := by
  have hn : x ∉ tsupport φ := fun h => hx (hs h).1
  exact ⟨Function.notMem_support.mp (fun h => hn (subset_tsupport φ h)),
    Function.notMem_support.mp (fun h => hn (support_deriv_subset h))⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_distributional_derivative
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val}
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) (hbc : b ≤ c) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u hbc)
      (fun t => d (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc t)) := by
  intro v φ hφ hc hs
  have hs' : tsupport φ ⊆ Ioo b T := fun x hx =>
    ⟨hbc.trans_lt (hs hx).1,(hs hx).2⟩
  have hl : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (u.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((u.continuous.inner continuous_const).mul
        ((hφ.continuous_deriv (by norm_num)).comp continuous_subtype_val))
  have hr : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Wiener.LocalEnergy.Singular.mass_integrable_test_mul ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd)
      hφ.continuous
  have hleft := Wiener.LocalEnergy.Singular.integral_massRestartTime hbc hl (fun t ht => by
    rw [(Wiener.LocalEnergy.Singular.mass_compact_test_zero_below hs ht).2,mul_zero])
  have hright := Wiener.LocalEnergy.Singular.integral_massRestartTime hbc hr (fun t ht => by
    rw [(Wiener.LocalEnergy.Singular.mass_compact_test_zero_below hs ht).1,mul_zero])
  exact hleft.trans ((hweak v φ hφ hc hs').trans (congrArg Neg.neg hright.symm))

/-- The same original profiles and PDE restrict to a later initial time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_witness
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) (hbc : b ≤ c) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp
      (fun x t s => g x (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc t) s) (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u hbc)
      (fun t => z (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc t)) (fun t => d (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc t)) := by
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Singular.quasiMeasurePreserving_massRestartTime (T := T) hbc
  exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_massRestartTime hbc hw.1,PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_massRestartTime hbc hw.2.1,
    MeasureTheory.QuasiMeasurePreserving.ae hq hw.2.2.1,
    PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_distributional_derivative (hw.2.1.integrable p.dual.q_one_lt.le)
      hw.2.2.2.1 hbc,MeasureTheory.QuasiMeasurePreserving.ae hq hw.2.2.2.2⟩

/-- The bottom datum after restart is the actual original closed L2 slice.
There is no chosen representative at the new bottom and no new PDE premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_solution
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val}
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (hbc : b ≤ c) (hcT : c < T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (hbc.trans_lt hcT) u0 g u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hcT (u ⟨c,hbc,hcT.le⟩)
      (fun x t s => g x (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hbc t) s) (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u hbc) := by
  refine ⟨rfl,?_⟩
  obtain ⟨z,d,hw⟩ := hu.2
  exact ⟨_,_,PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_witness hw hbc⟩

end Wiener.LocalEnergy.Singular
