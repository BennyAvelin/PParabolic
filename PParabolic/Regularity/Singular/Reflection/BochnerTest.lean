/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Trace
public import PParabolic.Regularity.Singular.Reflection.PositivePart
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Actual whole-carrier cap positive-part tests and their Bochner membership.
The formula first takes the source positive part, so it has genuine cap zero
trace for every source Dirichlet input and agrees with the required difference
on nonnegative source profiles. No default representative is chosen. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Replacement.Order

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {R a : ℝ}

/-- Literal positive reflected difference of the source positive part,
constructed as the actual approximation-defined cap Dirichlet class. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest (hR : 0 < R) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a) :=
  PParabolic.FunctionSpaces.DirichletSpace.fromClass
    ⟨(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v))).val,
      PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifference_positivePart_mem_zeroTrace hR e he ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart_nonneg v)⟩

private theorem capPositivePartTest_toSobolev (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest hR e he ha v) =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v)) := rfl

/-- On the source nonnegative profile, this is the actual required positive
reflected difference, without altering its value or physical gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest_toSobolev_of_nonneg (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)))
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ v.scalarLp x) :
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest hR e he ha v) =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha v) := by
  rw [Wiener.LocalEnergy.Singular.capPositivePartTest_toSobolev,PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart_eq_of_nonneg v hv]

private theorem continuous_capPositivePartTest (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest (hn := hn) (p := p) hR e he ha) := by
  have hF : Continuous (fun v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
      (PParabolic.Analysis.isBounded_euclideanBall (6*R)) =>
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v))) :=
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a)).comp
      ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha).continuous.comp PParabolic.Regularity.Internal.LocalEnergy.Singular.continuous_dirichletPositivePart)
  have hC : Continuous (fun v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
      (PParabolic.Analysis.isBounded_euclideanBall (6*R)) => (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest hR e he ha v).toClass) :=
    (continuous_subtype_val.comp hF).subtype_mk _
  exact PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.symm.continuous.comp hC

private theorem norm_capPositivePartTest_le (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest hR e he ha v‖ ≤
      ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev (hn := hn) (p := p) hR e he ha‖ * ‖v‖ := by
  change ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v))).val.snd‖ ≤ _
  calc
    _ ≤ ‖(PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v)).val.snd‖ :=
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le _
    _ ≤ ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v)‖ := WithLp.norm_snd_le _ _
    _ ≤ ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev (hn := hn) (p := p) hR e he ha‖ * ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v‖ :=
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Singular.norm_dirichletPositivePart_le v)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev (hn := hn) (p := p) hR e he ha).opNorm_nonneg

/-- The actual cap tests are Bochner Lp, with no separate trace/measurability
witness assumed by the caller. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_capPositivePartTest {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hR : 0 < R) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    {z : α → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))}
    (hz : MemLp z p.q μ) : MemLp (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest hR e he ha (z t)) p.q μ :=
  hz.of_le_mul (c := ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev (hn := hn) (p := p) hR e he ha‖)
    ((Wiener.LocalEnergy.Singular.continuous_capPositivePartTest hR e he ha).comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Eventually.of_forall (fun t => Wiener.LocalEnergy.Singular.norm_capPositivePartTest_le hR e he ha (z t)))

end Wiener.LocalEnergy.Singular
