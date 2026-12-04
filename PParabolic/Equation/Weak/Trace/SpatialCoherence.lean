/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.Coherence
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Spatial restriction of actual local H paths and agreement across overlapping
domains. The restriction uses the same raw AE class and is contractive in L2. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

variable {n : ℕ} {D U W : Set (PParabolic.Space n)} {a c : ℝ}

/-- Restriction of the literal L2 class to a smaller spatial set. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue (hUD : U ⊆ D) : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] PParabolic.FunctionSpaces.ValueLp U :=
  LinearMap.mkContinuous
    { toFun v := ((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp v
      map_add' v w := by
        apply Lp.ext
        filter_upwards [((Lp.memLp (v+w)).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          ((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          ((Lp.memLp w).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          Lp.coeFn_add
            (((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp v)
            (((Lp.memLp w).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp w),
          ae_mono (Measure.restrict_mono hUD le_rfl) (Lp.coeFn_add v w)]
          with x hsum hv hw hadd hvw
        rw [hadd, Pi.add_apply, hsum, hv, hw, hvw, Pi.add_apply]
      map_smul' r v := by
        apply Lp.ext
        filter_upwards [((Lp.memLp (r • v)).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          ((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp,
          Lp.coeFn_smul r (((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp v),
          ae_mono (Measure.restrict_mono hUD le_rfl) (Lp.coeFn_smul r v)]
          with x hscalar hv hr hrv
        simp only [RingHom.id_apply]
        rw [hr, Pi.smul_apply, hscalar, hv, hrv, Pi.smul_apply] }
    1 (fun v => by
      change ‖((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).toLp v‖ ≤ 1 * ‖v‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hUD le_rfl)))

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae (hUD : U ⊆ D) (v : PParabolic.FunctionSpaces.ValueLp D) :
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (v : PParabolic.Space n → ℝ) :=
  ((Lp.memLp v).mono_measure (Measure.restrict_mono hUD le_rfl)).coeFn_toLp

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (hUD : U ⊆ D) (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) : PParabolic.FunctionSpaces.Evolution.HPath U a c :=
  ⟨fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (P t), (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD).continuous.comp P.continuous⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw (hUD : U ⊆ D) (P : PParabolic.FunctionSpaces.Evolution.HPath D a c)
    {R : PParabolic.Space n × ℝ → ℝ}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD P).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        fun x => R (x,t.val) := by
  filter_upwards [hP] with t ht
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (P.interior t)).trans
    (ae_mono (Measure.restrict_mono hUD le_rfl) ht)

/-- Path selection is independent of the larger spatial domain wherever both
paths represent the same raw local value. -/
private theorem spatialRestrictions_eq_of_raw (hac : a < c) (hUD : U ⊆ D) (hUW : U ⊆ W)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (Q : PParabolic.FunctionSpaces.Evolution.HPath W a c) {R : PParabolic.Space n × ℝ → ℝ}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => R (x,t.val))
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure W] fun x => R (x,t.val)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD P = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUW Q :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw (R := R) hac _ _
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw hUD P hP) (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw hUW Q hQ)

end Wiener.LocalEnergy.Weak.Trace
end
