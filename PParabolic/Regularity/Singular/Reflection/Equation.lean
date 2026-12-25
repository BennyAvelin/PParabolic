/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Equation.Pairing
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Full-energy witnesses and homogeneous equations on the actual cap paths,
produced from the original evolution witness on the ball. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {R a b T : ℝ}

/-- The two independently constructed literal L² restrictions coincide. -/
private theorem capRestrictedPath_eq_spatialRestrictPath (e : PParabolic.HilbertVec n) (a : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) b T) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedPath e a u = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_subset_ball R e a) u := by
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  exact (PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capRestrictionL2 R e a (u t)).trans
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_subset_ball R e a) (u t)).symm

/-- Actual restricted fixed-V dual derivative. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedDual (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ) :
    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)) →L[ℝ]
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_subset_ball R e a)

/-- Actual reflected fixed-V dual derivative: act on the reflected, zero-extended test. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedDual (hR : 0 < R) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a) :
    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)) →L[ℝ]
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a) :=
  (ContinuousLinearMap.compL ℝ
    (PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a))
    (PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) ℝ).flip
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha)

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedDual_apply (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (d : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a)) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedDual hR e he ha d v = d (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v) := rfl

/-- Restriction of the original homogeneous witness; no compact-containment,
trace-agreement, or restricted-equation premise is added. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.cap_restricted_homogeneous_witness
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (e : PParabolic.HilbertVec n) (a : ℝ)
    {u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) b T}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
      hp (fun _ _ _ => 0) u z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a) hp
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedPath e a u) (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedDual R e a (d t)) ∧
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a) hp (fun _ => 0)
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)) (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedDual R e a (d t)) := by
  rw [Wiener.LocalEnergy.Singular.capRestrictedPath_eq_spatialRestrictPath]
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrict_homogeneous_witness hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_subset_ball R e a) h

/-- The original homogeneous evolution produces the reflected cap Sobolev
profile, its actual fixed-V time derivative, and its all-test homogeneous PDE. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.cap_reflected_homogeneous_witness
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hR : 0 < R) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    {u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) b T}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
      hp (fun _ _ _ => 0) u z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a) hp
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedPath hR e he ha u) (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedDual hR e he ha (d t)) ∧
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a) hp (fun _ => 0)
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedDual hR e he ha (d t)) := by
  constructor
  · refine ⟨(PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha).comp_memLp' h.1,
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedDual hR e he ha).comp_memLp' h.2.1, ?_, ?_⟩
    · filter_upwards [h.2.2.1] with t ht
      have hsource : ((z t).scalarLp : PParabolic.Space n → ℝ)
          =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))] (u.interior t : PParabolic.Space n → ℝ) := by
        exact ((z t).toValueLp_ae hp).symm.trans (by rw [ht])
      have hQ : MeasureTheory.QuasiMeasurePreserving (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a)
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) :=
        ⟨(PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_planeReflection e he a).measurable.aemeasurable,
          Measure.absolutelyContinuous_of_le (PParabolic.Regularity.Internal.LocalEnergy.Singular.map_reflectionCap_le hR e he ha)⟩
      have hcomp : (fun x => (z t).scalarLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))
          =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)]
          fun x => u.interior t (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) := hQ.ae hsource
      exact (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev_value_ae hR e he ha (z t)).trans
        (hcomp.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capReflectionL2 hR e he ha (u.interior t)).symm)
    · intro v φ hφ hc hs
      have heq := h.2.2.2.1 (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v) φ hφ hc hs
      calc
        _ = (∫ t, inner ℝ (u.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v)) hp)) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t => congrArg (fun x : ℝ => x * deriv φ t.val)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflection_inner_test hp hR e he ha (u.interior t) v)
        _ = _ := heq
  · filter_upwards [h.2.2.2.2] with t ht
    intro v
    have heq := ht (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v)
    rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflection_flux_pairing hR e he ha (z t) v] at heq
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedDual_apply, zero_mul, integral_zero] using heq

end Wiener.LocalEnergy.Singular
