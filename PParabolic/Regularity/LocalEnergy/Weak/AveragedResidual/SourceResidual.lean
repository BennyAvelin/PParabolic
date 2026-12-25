/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Upper.Energy.JointEquation
public import PParabolic.Existence.Reaction.JointEnergyIdentity
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Equation.Evolution.PositivePartTestAdapter
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import Mathlib.Tactic
public import PParabolic.Equation.Weak.RawCoherentAdapters
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness


/-! Forced compact joint testing from the original energy witness.
 -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution

/-- A zero-trace test with the physical gradient of a compact smooth joint
section has that section as its value as well. -/
private theorem dirichlet_value_eq_joint_test_of_gradient
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T))
    (r : ℝ) (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hw : w.gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,r)) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,r) := by
  let q : PParabolic.Space n → ℝ := fun x => φ.val (x,r)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    φ.property.1.comp (contDiff_id.prodMk contDiff_const)
  have hcq : HasCompactSupport q :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section φ.property.2.1 r
  have hsq : tsupport q ⊆ D := fun x hx => (φ.property.2.2
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset φ.val r hx)).1
  let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth q hq hcq hsq
  have hv : v.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q :=
    ((hq.continuous.memLp_of_hasCompactSupport hcq).restrict D).coeFn_toLp
  have hvg := PParabolic.Equation.Internal.Evolution.dirichlet_gradient_eq_joint_test φ.property.1 φ.property.2.1
    φ.property.2.2 r v hv
  have he : w = v := PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective (Lp.ext (hw.trans hvg.symm))
  rw [he]
  exact (v.toValueLp_ae hp).trans hv

/-- The original forced variational equation yields the genuine compact joint
weak equation. Both integrability conclusions are part of the result. -/
theorem _root_.PParabolic.Regularity.Internal.Evolution.fullEnergy_forced_joint_equation_nonnegative
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T))
    (hφ0 : ∀ y, 0 ≤ φ.val y) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f y*φ.val (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f y*φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let A : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y*U y
  let B : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
  let C : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => f y*φ.val (y.1,y.2.val)
  have hAi : Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (hraw.value_memLp.integrable p.q_one_lt.le).smul_of_top_right
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 ∞ _)
  have hBi : Integrable B (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hraw.gradient_memLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  have hAs : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => A (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hAi))
  have hBs : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => B (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hBi))
  have hφp : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => φ.val (y.1,y.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
    (φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hCi : Integrable C (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hf.integrable_mul hφp
  obtain ⟨w,hw,hgrad,hid⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_nonnegative_joint_identity
    hp hbt P z d hE φ hφ0
  have hvalue (t : PParabolic.FunctionSpaces.Evolution.Time b T) := Wiener.Evolution.dirichlet_value_eq_joint_test_of_gradient hp φ t.val (w t) (hgrad t)
  have hdwi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hE.2.1 hw
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, A (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*
        P.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hshare] with t ht
    apply integral_congr_ae
    exact ht.1.mono fun x hx => congrArg (fun a => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*a) hx
  have hpoint : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t (w t)+∫ x, B (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] fun t => ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [heq,hshare] with t ht hs
    have he := ht (w t)
    have hbval : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) ((w t).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, B (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs.2,hgrad t] with x hx hg
      dsimp only [B]
      rw [hx,hg]
    have hcval : (∫ x, f (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      exact (hvalue t).mono fun x hx => congrArg (fun a => f (x,t)*a) hx
    rwa [hbval,hcval] at he
  have hi := integral_congr_ae hpoint
  rw [integral_add hdwi hBs.integral_prod_right] at hi
  have hAt : (∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, A (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T A]
    exact integral_prod_symm _ hAs
  have hBt : (∫ y, B y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, B (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T B]
    exact integral_prod_symm _ hBs
  have hCt : (∫ y, C y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_prod_symm _ hCi
  have hfun : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ = fun y => -A y+B y := by
    funext y
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,A,B]
    ring
  refine ⟨?_,hCi,?_⟩
  · rw [hfun]
    exact hAi.neg.add hBi
  · rw [hfun,integral_add (f := fun y => -A y) (g := B) hAi.neg hBi,
      integral_neg,hAt,hBt,hCt,hleft]
    linarith only [hi,hid]

/-- The original evolution witness internally constructs physical raw energy
representatives and their forced joint equation. No joint-test or representative
existence premise is added to the source solution class. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.exists_forced_raw_joint_equation
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g P z d) :
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ q : ℝ≥0∞, MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g y.1 y.2 (U (y.1,y.2.val)))
        q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ φ.val y) →
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let Z := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P Z d := hw.toFullEnergyWitness hp
  obtain ⟨U,G,hraw,hsec⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile ho hb Z hfull.1
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hsec,hfull.2.2.1] with t ht hv
    exact ⟨ht.1.trans hv,ht.2⟩
  have hUm := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hraw.value_memLp).aestronglyMeasurable
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => g y.1 y.2 (U (y.1,y.2.val))
  have hf (q : ℝ≥0∞) : MemLp f q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp (hg := hg) hb hUm q)
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f Z d := by
    filter_upwards [hw.2.2.2.2,hshare] with t ht hs
    intro v
    change d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hs.1] with x hx
    dsimp only [f]
    rw [hx]
  refine ⟨U,G,hraw,?_,hf,?_⟩
  · exact hshare
  · intro φ hφ0
    exact PParabolic.Regularity.Internal.Evolution.fullEnergy_forced_joint_equation_nonnegative hp hbt P Z d hfull f (hf p.dual.q)
      heq U G hraw hshare φ hφ0

/-- Subtracting an original weak supersolution produces the literal forced
residual of the difference. The positive Radon residual is constructed from
that supersolution, and no time trace of it is assumed. -/
private theorem IsEvolutionWitness.exists_difference_residual_measure
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g P z d)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v) :
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (ν : Measure (PParabolic.spaceTimeCylinder D b T)),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U Gu ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D b T) v Gv ∧
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
        Integrable (fun y => -(U y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        Integrable (fun y : PParabolic.spaceTimeCylinder D b T => φ.val y.val) ν ∧
        (∫ y, -(U y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) - ∫ y : PParabolic.spaceTimeCylinder D b T, φ.val y.val ∂ν := by
  obtain ⟨U,Gu,hU,hshare,_hreact,hEq⟩ := hw.exists_forced_raw_joint_equation hp hbt hg
  obtain ⟨Gv,hvraw⟩ := PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw hv
  have hOpen : IsOpen (PParabolic.spaceTimeCylinder D b T) := ho.prod isOpen_Ioo
  obtain ⟨ν,hνfinite,hνregular,hν⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_riesz_measure (hu := hvraw) hOpen)
  refine ⟨U,Gu,Gv,ν,hU,hshare,hvraw,hνfinite,hνregular,?_⟩
  intro φ hφ0
  obtain ⟨hUi,hRi,hUeq⟩ := hEq φ hφ0
  obtain ⟨hVi,hνi,hVeq⟩ := hν φ
  have hmeasure : volume.restrict (PParabolic.spaceTimeCylinder D b T) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [PParabolic.spaceTimeCylinder,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.volume_eq_prod,Measure.prod_restrict]
  rw [hmeasure] at hVi hVeq
  have halg : (fun y => -(U y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) =
      (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U Gu φ y-
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) := by
    funext y
    rw [inner_sub_left]
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  refine ⟨?_,hRi,hνi,?_⟩
  · rw [halg]
    exact hUi.sub hVi
  · rw [halg,integral_sub hUi hVi,hUeq,hVeq]

/-- The actual forced difference inequality on every nonnegative smooth joint
test follows from the positive residual measure just constructed. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.exists_difference_residual_nonpos
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g P z d)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v) :
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U Gu ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D b T) v Gv ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
        Integrable (fun y => -(U y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∫ y, -(U y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
          ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, g y.1 y.2 (U (y.1,y.2.val))*φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  obtain ⟨U,Gu,Gv,ν,hU,hshare,hvraw,_hfinite,_hregular,hres⟩ :=
    (Wiener.Evolution.IsEvolutionWitness.exists_difference_residual_measure (hw := hw) hp hbt hg v hv)
  refine ⟨U,Gu,Gv,hU,hshare,hvraw,?_⟩
  intro φ hφ0
  obtain ⟨hΔ,hR,_hν,heq⟩ := hres φ hφ0
  refine ⟨hΔ,hR,?_⟩
  rw [heq]
  exact sub_le_self _ (integral_nonneg fun y => hφ0 y.val)

end Wiener.Evolution
