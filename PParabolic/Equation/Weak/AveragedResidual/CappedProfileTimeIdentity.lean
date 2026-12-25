/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.JointTimeIdentity
import Mathlib.Tactic

/-! The joint-time identity for a capped backward profile. The cap supplies the
bounded input required by the identity. -/
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak.Testing
open AveragedResidual

/-- Assuming `hQ` gives source-cylinder Lᵖ membership, the capped backward
profile is bounded and satisfies the boundedness hypothesis for the joint-time
identity applied to its auxiliary backward smoothing. -/
private theorem capped_backward_profile_joint_time_identity
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T) (p : PParabolic.Exponent)
    (Q : PParabolic.Space n × ℝ → ℝ)
    (hQ : MemLp Q p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (k : ℝ) (hk : 0 ≤ k)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) :
    let H : PParabolic.Space n × ℝ → ℝ := fun z =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q (z.1,t)) z.2)
    let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H
    let f := fun z : PParabolic.Space n × ℝ =>
      η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun t => v0 (z.1,t)) z.2)
    let q := fun z : PParabolic.Space n × ℝ => deriv (fun t => f (z.1,t)) z.2
    Integrable q (volume.restrict (D ×ˢ Ioo b T)) ∧
    ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z*fderiv ℝ φ z (0,1)
        ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, q z*φ z ∂volume.restrict (D ×ˢ Ioo b T)) := by
  dsimp only
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let V0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q
  let W : PParabolic.Space n × ℝ → ℝ := fun z =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => V0 (z.1,t)) z.2
  let H : PParabolic.Space n × ℝ → ℝ := fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)
  let : SFinite μ := inferInstance
  have hQ0 : MemLp V0 p.q (μ.prod volume) := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp Q hQ
  have hW : MemLp W p.q (μ.prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μ p hQ0 hh
  have hHfull : AEStronglyMeasurable H (μ.prod volume) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ μ.prod volume := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) ≤ _
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hH : AEStronglyMeasurable H (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    hHfull.mono_measure hμ
  have hHbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖H z‖ ≤ k := by
    filter_upwards [] with z
    have hpos : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z) :=
      le_min hk (le_max_right _ _)
    change ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)‖ ≤ k
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact min_le_left _ _
  have hcap := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.capped_backward_test_joint_time_identity_of_bound hDb b T hbt H hH
    k hk hHbound hδ k hk η hη hcη hη01
  simpa only [V0,W,H,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using hcap

end Wiener.LocalEnergy.Weak.Testing
end
