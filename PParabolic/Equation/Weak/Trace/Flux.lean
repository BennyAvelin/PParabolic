/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.LocalizedDual
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Construction of the localized conjugate-Bochner dual directly from the
physical gradient energy. The flux section and all tests share one AE time set.
No derivative, path, or dual measurability is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The actual raw energy produces its localized homogeneous flux dual. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_localizedFlux_of_raw
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D)
    {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x))
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hF := PParabolic.Equation.Internal.memLp_pFlux p hG
  let F := hF.toLp (fun y => PParabolic.Equation.pFlux p (G y))
  obtain ⟨e, he, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T
    (E := PParabolic.HilbertVec n) p.dual
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun t =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.localizedFluxToDual q hq hcq hsq (e F t)
  refine ⟨d, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_localizedFlux q hq hcq hsq (Lp.memLp (e F)), ?_⟩
  have hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      F (x,t) = PParabolic.Equation.pFlux p (G (x,t)) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hF.coeFn_toLp
  filter_upwards [he F, hraw] with t ht htraw
  intro v
  have heq : (fun x => inner ℝ (e F t x)
      (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x))
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
        (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x) := by
    filter_upwards [ht, htraw] with x hx hxraw
    rw [hx, hxraw]
  refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.integrable_localizedFlux q hq hcq hsq (e F t) v).congr heq, ?_⟩
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.localizedFluxToDual_apply q hq hcq hsq (e F t) v).trans
    (congrArg Neg.neg (integral_congr_ae heq))

end Wiener.LocalEnergy.Weak.Trace
end
