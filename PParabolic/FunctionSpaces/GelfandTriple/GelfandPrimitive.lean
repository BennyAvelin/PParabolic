/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.DistributionalPrimitive
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.LipschitzBoundary
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import PParabolic.Analysis.QuadraticMidpointCauchy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The V*-continuous trace from the raw V profile, its dual derivative, and
the scalar compact-time identities.
This module proves neither H continuity nor the energy identity. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Finite time and the actual exponent greater than one make the raw canonical
V*-valued profile and the dual derivative Bochner integrable. -/
private theorem integrable_gelfand_profiles
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  constructor
  · exact (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp).integrable_comp
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).integrable_comp
        (hz.integrable p.q_one_lt.le))
  · exact hd.integrable p.dual.q_one_lt.le

/-- Actual canonical bidual surjectivity turns the original fixed V tests into
all continuous dual tests on V*. The witness is selected only inside the proof. -/
private theorem gelfand_full_dual_test_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)}
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ (L : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) →L[ℝ] ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro L φ hφ hφc hφs
  obtain ⟨v, hv⟩ := PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual
    (hn := hn) (p := p) (ho := ho) (hb := hb) L
  rw [← hv]
  exact hweak v φ hφ hφc hφs

/-- The original raw profiles produce a continuous closed V* path, agreeing
almost everywhere with I(Jz), with every ordered closed-interval increment.
No continuous representative, trace, or energy identity is an input. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_gelfand_primitive
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)),
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)))
        =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t - U s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨hIz, hid⟩ := Wiener.Evolution.integrable_gelfand_profiles hp hz hd
  exact PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_representative_of_weak_derivative hbt hIz hid
    (Wiener.Evolution.gelfand_full_dual_test_identity hp hweak)

end Wiener.Evolution
end
