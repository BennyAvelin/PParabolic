/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.BackwardResidual
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import Mathlib.Tactic
public import PParabolic.Regularity.Singular.RawEnergyComparison
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel
public import PParabolic.Regularity.Singular.Extinction.BarrierEquation
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Translation
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Regularity.Singular.Reception.BeforeSource
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! The backward averaged difference PDE from the original evolution witness
and the supplied full-energy gradient of its weak supersolution. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak

/-- The full energy gradient supplied in the comparison class gives exactly
the original supersolution tests; local gradient uniqueness supplies this
identification rather than selecting a different gradient. -/
private theorem IsWeakSupersolutionOn.test_with_full_gradient
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (ho : IsOpen D) {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (hφ : ∀ y, 0 ≤ φ.val y) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  have hG := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hve)).open_carriers.2
  obtain ⟨_,_,_,_,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p
    (ho.prod isOpen_Ioo) v hv.1
  obtain ⟨H,hH,hineq⟩ := hv.2
  have hGK := (huniq G hG.1 hG.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  have hHK := (huniq H hH.1 hH.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  have hmeasure : volume.restrict (PParabolic.spaceTimeCylinder D b T) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [PParabolic.spaceTimeCylinder,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.volume_eq_prod,Measure.prod_restrict]
  rw [← hmeasure]
  refine ⟨hGK.1,?_⟩
  change 0 ≤ ∫ y in D ×ˢ Ioo b T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val y
  rw [← hGK.2.2,hHK.2.2]
  exact hineq φ hφ

namespace AveragedResidual
/-- Extending the three original coefficients by zero in time preserves the
same joint compact-test residual, with the original cylinder integral. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.zeroExtended_forced_residual
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (Q : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
        (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (hφ : ∀ y, 0 ≤ φ.val y) :
    (∫ y, -PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (F i) y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R y*φ.val y
      ∂(volume.restrict D).prod volume) ≤ 0 := by
  let A := fun y => -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
    (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y
  have he : (fun y => -PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (F i) y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R y*φ.val y) = PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T A := by
    funext y
    by_cases hy : y ∈ univ ×ˢ Ioo b T
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_mem hy,A]
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_notMem hy,zero_mul,neg_zero,
        Finset.sum_const_zero,add_zero,sub_zero]
  rw [he]
  have hpair := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := volume.restrict D) (a := b) (b := T) A (fun _ => 1)
  simp only [mul_one] at hpair
  rw [← hpair]
  exact hres φ hφ
end AveragedResidual
end Wiener.LocalEnergy.Weak

namespace Wiener.Evolution
open LocalEnergy.Weak LocalEnergy.Weak.Testing LocalEnergy.Weak.AveragedResidual

/-- The actual backward averaged difference residual, with all memberships,
is produced from an original source witness and the original weak majorant.
No time path or time derivative of the majorant is required. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.backward_difference_residual_of_joint_energy
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    (U : PParabolic.Space n × ℝ → ℝ) (Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U Gu)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n))
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) :
    ∃ R : PParabolic.Space n × ℝ → ℝ,
      (∀ x (t : PParabolic.FunctionSpaces.Evolution.Time b T), R (x,t.val) = g x t (U (x,t.val))) ∧
      (∀ q : ℝ≥0∞, MemLp R q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      ∀ (h : ℝ), 0 < h → ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T),
        (∀ y, 0 ≤ φ.val y) →
        let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => U y-v y)
        let F := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => PParabolic.Equation.pFlux p (Gu y) i-PParabolic.Equation.pFlux p (G y) i)
        let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
        let A := fun y : PParabolic.Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))*φ.val y+
          (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*φ.val y
        Integrable A ((volume.restrict D).prod volume) ∧
          (∫ y, A y ∂(volume.restrict D).prod volume) ≤ 0 := by
  let Z := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u Z du := hu.toFullEnergyWitness hp
  have hUm := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
    hU.value_memLp).aestronglyMeasurable
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => g y.1 y.2 (U (y.1,y.2.val))
  have hreact (q : ℝ≥0∞) : MemLp f q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp (hg := hg) hb hUm q)
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f Z du := by
    filter_upwards [hu.2.2.2.2,hshare] with t ht hs
    intro w
    change du t w+(∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).gradientLp x)) (w.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [ht w]
    apply integral_congr_ae
    filter_upwards [hs.1] with x hx
    dsimp only [f]
    rw [hx]
  have hEq := PParabolic.Regularity.Internal.Evolution.fullEnergy_forced_joint_equation_nonnegative hp hbt u Z du hfull f
    (hreact p.dual.q) heq U Gu hU hshare
  let R : PParabolic.Space n × ℝ → ℝ := fun y => if ht : y.2 ∈ Ioo b T then
    g y.1 ⟨y.2,ht⟩ (U y) else 0
  have hRval (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : R (x,t.val) = g x t (U (x,t.val)) := by
    simp only [R,dif_pos t.property]
  have hRmem (q : ℝ≥0∞) : MemLp R q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
    have he : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => R (y.1,y.2.val)) =
        fun y => g y.1 y.2 (U (y.1,y.2.val)) := funext fun y => hRval y.1 y.2
    rw [he]
    exact hreact q
  have hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -(U y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
        (∑ i, (PParabolic.Equation.pFlux p (Gu y) i-PParabolic.Equation.pFlux p (G y) i)*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
    intro φ hφ
    obtain ⟨hUi,hRi,hUeq⟩ := hEq φ hφ
    obtain ⟨hVi,hVineq⟩ := (Wiener.LocalEnergy.Weak.IsWeakSupersolutionOn.test_with_full_gradient (hv := hv) ho hve φ hφ)
    have hRpair : (∫ y, R y*φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T (fun y => R y*φ.val y)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [hRval y.1 y.2]
    have hRprod' : Integrable (fun y => R y*φ.val y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      apply memLp_one_iff_integrable.mp
      apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
      apply memLp_one_iff_integrable.mpr
      exact hRi.congr (Eventually.of_forall fun y => by
        dsimp only
        rw [hRval y.1 y.2])
    have halg (y : PParabolic.Space n × ℝ) :
        -(U y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
          (∑ i, (PParabolic.Equation.pFlux p (Gu y) i-PParabolic.Equation.pFlux p (G y) i)*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U Gu φ.val y-PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val y-R y*φ.val y := by
      have hi : (∑ i, (PParabolic.Equation.pFlux p (Gu y) i-PParabolic.Equation.pFlux p (G y) i)*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) =
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply,conj_trivial]
        apply Finset.sum_congr rfl
        intro i _
        simp only [PiLp.sub_apply]
        ring
      rw [hi,inner_sub_left]
      dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      ring
    rw [integral_congr_ae (Eventually.of_forall halg),
      integral_sub (f := fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U Gu φ.val y-PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val y)
        (g := fun y => R y*φ.val y) (hUi.sub hVi) hRprod',
      integral_sub (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U Gu φ.val) (g := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val)
        hUi hVi,hUeq,← hRpair]
    linarith only [hVineq]
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hQ : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => U y-v y)) p.q
      ((volume.restrict D).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hU.value_memLp.sub hve.value_memLp)
  have hQi : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => U y-v y))
      ((volume.restrict D).prod volume) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
      (memLp_one_iff_integrable.mpr ((hU.value_memLp.sub hve.value_memLp).integrable p.q_one_lt.le)))
  have hF : ∀ i, MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
      (fun y => PParabolic.Equation.pFlux p (Gu y) i-PParabolic.Equation.pFlux p (G y) i)) p.dual.q
      ((volume.restrict D).prod volume) := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _
    (((PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp).eval_piLp i).sub
      ((PParabolic.Equation.Internal.memLp_pFlux p hve.gradient_memLp).eval_piLp i))
  have hR0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp R (hRmem p.dual.q)
  refine ⟨R,hRval,hRmem,?_⟩
  intro h hh φ hφ
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backwardDifference_forced_residual p _ _ _ hQ hQi hF hR0
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.zeroExtended_forced_residual _ _ _ hres) hh φ hφ

/-- The original witness internally constructs the joint representatives used
by the backward forced residual. -/
private theorem IsEvolutionWitness.exists_backward_difference_residual
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) :
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (R : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U Gu ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ x (t : PParabolic.FunctionSpaces.Evolution.Time b T), R (x,t.val) = g x t (U (x,t.val))) ∧
      (∀ q : ℝ≥0∞, MemLp R q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      ∀ (h : ℝ), 0 < h → ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T),
        (∀ y, 0 ≤ φ.val y) →
        let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => U y-v y)
        let F := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => PParabolic.Equation.pFlux p (Gu y) i-PParabolic.Equation.pFlux p (G y) i)
        let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
        let A := fun y : PParabolic.Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))*φ.val y+
          (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*φ.val y
        Integrable A ((volume.restrict D).prod volume) ∧
          (∫ y, A y ∂(volume.restrict D).prod volume) ≤ 0 := by
  obtain ⟨U,Gu,hU,hshare,_hreact,_hEq⟩ := hu.exists_forced_raw_joint_equation hp hbt hg
  obtain ⟨R,hRval,hRmem,hback⟩ := hu.backward_difference_residual_of_joint_energy
    hp hbt hg U Gu hU hshare v G hv hve
  exact ⟨U,Gu,R,hU,hshare,hRval,hRmem,hback⟩

end Wiener.Evolution
