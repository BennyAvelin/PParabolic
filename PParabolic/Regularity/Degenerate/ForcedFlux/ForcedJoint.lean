/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.JointTests
public import PParabolic.Regularity.Upper.Energy.Raw
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution
open LocalEnergy

/-- The ORIGINAL bounded forcing is retained in the actual smooth joint-test
identity. All three product densities are proved integrable internally. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_nonnegative {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (A : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A G)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (hφ0 : ∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) :
    (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, -(A (y.1,y.2.val))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val)+
      inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val)) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f y*(φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val)*A (y.1,y.2.val)
  let Q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val))
  let H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => f y*(φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)
  have hFi : Integrable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply memLp_one_iff_integrable.mp
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z*A z) (y.1,y.2.val)) 1 _
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff (D := D) (b := b) (T := T)
      (f := fun z : PParabolic.Space n × ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z*A z)).mpr
    apply memLp_one_iff_integrable.mpr
    exact (hraw.value_memLp.integrable p.q_one_lt.le).smul_of_top_right
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 ∞ _)
  have hQi : Integrable Q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply memLp_one_iff_integrable.mp
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (fun z : PParabolic.Space n × ℝ => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) (y.1,y.2.val)) 1 _
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff (D := D) (b := b) (T := T)
      (f := fun z : PParabolic.Space n × ℝ => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z))).mpr
    apply memLp_one_iff_integrable.mpr
    exact PParabolic.Equation.Internal.integrable_pFlux_inner p hraw.gradient_memLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  obtain ⟨B,hB⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
  have htest : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (φ.property.1.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
  have hHi : Integrable H (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [H,mul_comm] using (hf.integrable le_top).bdd_mul htest
      (ae_of_all _ (fun y => hB (y.1,y.2.val)))
  obtain ⟨w,_,hvalue,hgrad,hid⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_nonnegative_joint_identity_with_value hp hbt P z d hE φ hφ0
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, F (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*P.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hshare] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1] with x hx
    exact congrArg (fun a : ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*a) hx
  have hright : (fun t => d t (w t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => (∫ x, H (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)-(∫ x, Q (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
    filter_upwards [heq,hshare] with t ht hs
    have he := ht (w t)
    have hq : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, Q (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs.2,hgrad t] with x hx hdx
      dsimp only [Q]
      rw [hx,hdx]
    have hh : (∫ x, f (x,t)*((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, H (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [(w t).toValueLp_ae hp,hvalue t] with x hx hval
      dsimp only [H]
      rw [hx,hval]
    rw [hq,hh] at he
    linarith only [he]
  have hbala : -(∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)+(∫ y, Q y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y, H y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    rw [integral_congr_ae hright,integral_sub hHi.integral_prod_right hQi.integral_prod_right] at hid
    rw [← hleft] at hid
    rw [← integral_prod_symm _ hFi,← integral_prod_symm _ hQi,← integral_prod_symm _ hHi] at hid
    change (∫ y, H y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)-(∫ y, Q y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)+(∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = 0 at hid
    linarith only [hid]
  have hefun : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => -(A (y.1,y.2.val))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val)+
      inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val))) = fun y => -F y+Q y := by funext y; dsimp only [F,Q]; ring
  rw [hefun]
  calc
    _ = -(∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)+(∫ y, Q y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa only [Pi.neg_apply,integral_neg] using integral_add hFi.neg hQi
    _ = _ := hbala
end Wiener.Necessity
