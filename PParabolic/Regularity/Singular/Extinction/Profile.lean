/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Extinction.Torsion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! The literal torsion profile as full Sobolev and L2 classes. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {f : PParabolic.Space n → E} (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp f q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable.restrict C
    ((ae_restrict_mem ho.measurableSet).mono fun x hx => hC x (subset_closure hx))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_memLp {n : ℕ} (p : PParabolic.Exponent) (R R₁ : ℝ) (q : ℝ≥0∞) :
    MemLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile (n := n) p R₁) q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R₁).continuous q

private theorem torsionGradient_continuous {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient (n := n) p) := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  exact (continuous_const.mul (hc.rpow_const
    (fun _ => Or.inr (sub_pos.mpr (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_two p hp)).le))).smul
      (PParabolic.HilbertVec.ofVecL n).continuous

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_memLp {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (R : ℝ) (q : ℝ≥0∞) :
    MemLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient (n := n) p) q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    (Wiener.LocalEnergy.Singular.torsionGradient_continuous p hp) q

/-- The actual value/weak-gradient pair of the source torsion function. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (R R₁ : ℝ) (hR : 0 < R) (hR₁ : R < R₁) :
    PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) := by
  let hf := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_memLp (n := n) p R R₁ p.q
  let hg := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_memLp (n := n) p hp R p.q
  refine ⟨WithLp.toLp p.q (hf.toLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁), hg.toLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p)), ?_⟩
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_weak_gradient p hp R R₁ hR hR₁)) hf.coeFn_toLp.symm)
  intro i
  filter_upwards [hg.coeFn_toLp] with x hx
  exact congrArg (fun v : PParabolic.HilbertVec n => v i) hx.symm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass_value_ae {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (R R₁ : ℝ) (hR : 0 < R) (hR₁ : R < R₁) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass (n := n) p hp R R₁ hR hR₁).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ :=
  (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_memLp p R R₁ p.q).coeFn_toLp

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass_gradient_ae {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (R R₁ : ℝ) (hR : 0 < R) (hR₁ : R < R₁) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass (n := n) p hp R R₁ hR hR₁).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p :=
  (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_memLp p hp R p.q).coeFn_toLp

/-- The same literal profile as an L2 class, with no trace restriction. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue {n : ℕ} (p : PParabolic.Exponent) (R R₁ : ℝ) : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) :=
  (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_memLp p R R₁ 2).toLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue_ae {n : ℕ} (p : PParabolic.Exponent) (R R₁ : ℝ) :
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue (n := n) p R R₁ : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ :=
  (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_memLp p R R₁ 2).coeFn_toLp

end Wiener.LocalEnergy.Singular
