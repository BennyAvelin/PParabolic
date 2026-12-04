/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.PrimitiveDifference.Cutoff
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
end Wiener.LocalEnergy.Weak.PrimitiveDifference


/-! Exact transfer of a primitive forward difference onto its compact C1 test.
All real pairings are genuinely integrable from the original L1 datum. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
variable {n : ℕ}

private theorem shifted_pairing_eq (D : Set (PParabolic.Space n)) (f q : PParabolic.Space n × ℝ → ℝ) (h : ℝ) :
    (∫ y, f (y.1,y.2+h)*q y ∂(volume.restrict D).prod volume) =
      ∫ y, f y*q (y.1,y.2-h) ∂(volume.restrict D).prod volume := by
  let w : PParabolic.Space n × ℝ → ℝ := fun y => f y*q (y.1,y.2-h)
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving (volume.restrict D) h
  have hemb : MeasurableEmbedding (fun y : PParabolic.Space n × ℝ => (y.1,y.2+h)) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (PParabolic.Space n))
      (MeasurableEquiv.addRight h)).measurableEmbedding
  have he := ht.integral_comp hemb w
  simpa only [w, Function.comp_def, add_sub_cancel_right, Prod.mk.eta] using he

/-- All terms in transferring an actual L1 primitive's forward difference to a
compact C1 cutoff are integrable, and the transfer is an exact identity. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.forwardPairing_eq_backward {D : Set (PParabolic.Space n)} {f q : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f 1 ((volume.restrict D).prod volume))
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (h : ℝ) :
    Integrable (fun y => h⁻¹*(f (y.1,y.2+h)-f y)*q y)
      ((volume.restrict D).prod volume) ∧
    Integrable (fun y => f y*PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference h q y)
      ((volume.restrict D).prod volume) ∧
    (∫ y, h⁻¹*(f (y.1,y.2+h)-f y)*q y ∂(volume.restrict D).prod volume) =
      ∫ y, f y*PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference h q y ∂(volume.restrict D).prod volume := by
  have hfi := memLp_one_iff_integrable.mp hf
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hq.continuous
  have hqback : Continuous (fun y : PParabolic.Space n × ℝ => q (y.1,y.2-h)) :=
    hq.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  have hforward : Integrable (fun y => f (y.1,y.2+h)*q y)
      ((volume.restrict D).prod volume) :=
    (memLp_one_iff_integrable.mp (hf.comp_measurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving (volume.restrict D) h))).mul_bdd hq.continuous.aestronglyMeasurable
      (Eventually.of_forall hC)
  have hbase : Integrable (fun y => f y*q y) ((volume.restrict D).prod volume) :=
    hfi.mul_bdd hq.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hback : Integrable (fun y => f y*q (y.1,y.2-h)) ((volume.restrict D).prod volume) :=
    hfi.mul_bdd hqback.aestronglyMeasurable (Eventually.of_forall fun y => hC _)
  have hleft := (hforward.sub hbase).const_mul h⁻¹
  have hright := (hback.sub hbase).const_mul h⁻¹
  have hleftEq (y : PParabolic.Space n × ℝ) :
      h⁻¹*(f (y.1,y.2+h)*q y-f y*q y) = h⁻¹*(f (y.1,y.2+h)-f y)*q y := by ring
  have hrightEq (y : PParabolic.Space n × ℝ) :
      h⁻¹*(f y*q (y.1,y.2-h)-f y*q y) = f y*PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference h q y := by
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference
    ring
  refine ⟨hleft.congr (Eventually.of_forall hleftEq),
    hright.congr (Eventually.of_forall hrightEq), ?_⟩
  simp_rw [← hleftEq, ← hrightEq]
  rw [integral_const_mul, integral_const_mul,
    integral_sub hforward hbase, integral_sub hback hbase, Wiener.LocalEnergy.Weak.PrimitiveDifference.shifted_pairing_eq D f q h]

end Wiener.LocalEnergy.Weak.PrimitiveDifference
