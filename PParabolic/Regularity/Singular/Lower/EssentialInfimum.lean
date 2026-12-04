/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! A bounded nonnegative spatial slice has a genuine finite essential infimum. -/

public section
noncomputable section
open MeasureTheory Set
namespace Wiener.LocalEnergy.Singular.Lower

/-- Positive-radius Euclidean balls have nonzero restricted Lebesgue measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.spatialMeasure_ball_ne_zero {n : ℕ} {R : ℝ} (hR : 0 < R) :
    PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) ≠ 0 := by
  apply mt Measure.restrict_eq_zero.mp
  apply (PParabolic.Analysis.isOpen_euclideanBall R).measure_ne_zero volume
  refine ⟨0, ?_⟩
  change PParabolic.spatialLength (0 : PParabolic.Space n) < R
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  change ‖(0 : PParabolic.HilbertVec n)‖ < R
  simpa only [norm_zero] using hR

/-- This real number is obtained only after proving both finite essential bounds.
No global real-valued representative or fallback value is defined. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_real_essInf_of_ae_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : μ ≠ 0) (V : α → ℝ) (M : ℝ)
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x ∧ V x ≤ M) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ M ∧
      (b : EReal) = essInf (fun x => (V x : EReal)) μ := by
  let b := essInf (fun x => (V x : EReal)) μ
  have hl : (0 : EReal) ≤ b :=
    le_essInf_of_ae_le _ (hV.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx.1)
  have hu : b ≤ (M : EReal) := by
    have hmono : b ≤ essInf (fun _ : α => (M : EReal)) μ :=
      essInf_mono_ae (hV.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx.2)
    exact hmono.trans_eq (essInf_const _ hμ)
  have htop : b ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hu
  have hbot : b ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hl
  have hb : (b.toReal : EReal) = b := EReal.coe_toReal htop hbot
  refine ⟨b.toReal, ?_, ?_, hb⟩
  · exact EReal.coe_le_coe_iff.mp (hb.symm ▸ hl)
  · exact EReal.coe_le_coe_iff.mp (hb.symm ▸ hu)

end Wiener.LocalEnergy.Singular.Lower
