/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Equation
public import PParabolic.Regularity.Singular.Reflection.BochnerTest
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.UpperComparison
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! The actual Bochner cap positive-part profile of the original energy witness. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement Wiener.Replacement.Order

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {R a b T : ℝ}

/-- The original nonnegative Dirichlet profile produces the actual cap
positive-part test, its Bochner membership and strict physical gradient mask.
No cap trace, reflected PDE or auxiliary test profile is supplied by the caller. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_cap_positivePart_profile
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hR : 0 < R) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    {u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) b T}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
      hp (fun _ _ _ => 0) u z d)
    (hnn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ (z t).scalarLp x) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a),
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) =
        Lp.posPart ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedPath e a u-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedPath hR e he ha u).interior t-0)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)]
          (fun x => if 0 < (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedPath e a u).interior t x-(PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedPath hR e he ha u).interior t x then
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)).val.snd x-(PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)).val.snd x else 0) := by
  obtain ⟨hvr,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.cap_restricted_homogeneous_witness hp e a h
  obtain ⟨hvf,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.cap_reflected_homogeneous_witness hp hR e he ha h
  let w := fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest hR e he ha (z t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_capPositivePartTest hR e he ha h.1
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) =
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)) := by
    filter_upwards [hnn] with t ht
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev,sub_apply] using
      PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositivePartTest_toSobolev_of_nonneg hR e he ha (z t) ht
  refine ⟨w,hw,?_,?_⟩
  · filter_upwards [hclass,hvr.2.2.1,hvf.2.2.1] with t ht hvalr hvalf
    have hs : (w t).scalarLp =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t))).val.fst :=
      congrArg (fun s : PParabolic.Sobolev p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) => s.val.fst) ht
    apply Lp.ext
    filter_upwards [(w t).toValueLp_ae hp,
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)),
      Lp.coeFn_sub (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)).val.fst (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)).val.fst,
      hvalr,hvalf,
      Lp.coeFn_posPart ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedPath e a u-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedPath hR e he ha u).interior t-0),
      Lp.coeFn_sub ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedPath e a u).interior t) ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedPath hR e he ha u).interior t)]
      with x hJ hpos hsub hrv hfv hHpos hHsub
    rw [hJ,hs,hpos]
    change max (((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)).val.fst-(PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)).val.fst) x) 0 = _
    rw [hsub,Pi.sub_apply,hrv,hfv,hHpos]
    simp only [sub_zero,PParabolic.FunctionSpaces.Evolution.HPath.interior,ContinuousMap.sub_apply] at hHsub ⊢
    rw [hHsub]
    rfl
  · filter_upwards [hclass,hvr.2.2.1,hvf.2.2.1] with t ht hvalr hvalf
    have hg : (w t).gradientLp =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t))).val.snd :=
      congrArg (fun s : PParabolic.Sobolev p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) => s.val.snd) ht
    rw [hg]
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)),
      Lp.coeFn_sub (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)).val.fst (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)).val.fst,
      Lp.coeFn_sub (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)).val.snd (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)).val.snd,
      hvalr,hvalf] with x hpos hsubv hsubg hrv hfv
    rw [hpos]
    change (if 0 < ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)).val.fst-(PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)).val.fst) x then
      ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a (z t)).val.snd-(PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha (z t)).val.snd) x else 0) = _
    rw [hsubv,Pi.sub_apply,hsubg,Pi.sub_apply,hrv,hfv]

end Wiener.LocalEnergy.Singular
