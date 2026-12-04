/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartDistributionalIdentity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The source truncated chain rule for every `p > 1`, from the literal
continuous inclusion into `H` and the original distributional data.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The actual scalar positive-part energy has its source `W^{1,1}`
representative, derivative, and endpoint increments. No numerical Sobolev
threshold is imposed on `p`; the only spatial assumption is the standing
dimension bound.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_truncated_chain_rule
    (hbt : b < T) (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J.toValue v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t-c)) :
    ∃ E : ℝ → ℝ,
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Analysis.Internal.Analysis.positivePartEnergy
        (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) c) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t (w t)) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      AbsolutelyContinuousOnInterval E b T ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Analysis.Internal.Analysis.positivePartEnergy
        (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) c) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => E t.val) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        HasDerivAt E (d t (w t)) t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        E t.val - E s.val = ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, E t.val =
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) c) := by
  let energyPath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) c,
      PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U c⟩
  let energy : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t =>
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) c
  have henergy : Integrable energy (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    obtain ⟨C, hC⟩ :=
      (isCompact_range energyPath.continuous).isBounded.exists_norm_le
    exact (integrable_const C).mono'
      (energyPath.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  have hpair : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t (w t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hw
  have htest := PParabolic.FunctionSpaces.Internal.Evolution.source_positivePartEnergy_test_identity hbt J U c hd hw
    hweak hshared
  have hscalar : ∀ (L : StrongDual ℝ ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (energy t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t (w t)) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro L φ hφ hc hs
    have hL (x : ℝ) : L x = L 1 * x := by
      simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul x 1
    have h₁ : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => L (energy t) * deriv φ t.val) =
        fun t => L 1 * (energy t * deriv φ t.val) := by
      funext t
      rw [hL]
      ring
    have h₂ : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => L (d t (w t)) * φ t.val) =
        fun t => L 1 * (d t (w t) * φ t.val) := by
      funext t
      rw [hL]
      ring
    have hid : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, energy t * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      simpa only [energy, energyPath, PParabolic.FunctionSpaces.Evolution.HPath.interior] using htest φ hφ hc hs
    rw [h₁, h₂, integral_const_mul, integral_const_mul, hid, mul_neg]
  obtain ⟨E, hEac, hEae, hEderiv, hEincrements⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative
      hbt henergy hpair hscalar
  have hEcontinuous : ContinuousOn E (Icc b T) := by
    simpa only [uIcc_of_le hbt.le] using hEac.continuousOn
  let Epath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => E t.val, hEcontinuous.domRestrict⟩
  have hclosed : energyPath = Epath := by
    apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt energyPath Epath
    filter_upwards [hEae] with t ht
    change energy t = E t.val
    exact ht
  refine ⟨E, memLp_one_iff_integrable.mpr henergy,
    memLp_one_iff_integrable.mpr hpair, hEac, hEae, hEderiv, hEincrements, ?_⟩
  intro t
  have ht := congrArg (fun f : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) => f t) hclosed
  change energyPath t = E t.val at ht
  change E t.val = energyPath t
  exact ht.symm

end Wiener.Evolution
end
