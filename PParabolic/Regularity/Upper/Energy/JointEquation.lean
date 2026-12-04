/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Energy.JointSections
public import PParabolic.Regularity.Upper.Energy.RawProfiles
public import PParabolic.Regularity.Nonlinear.Time.FullVariable
public import PParabolic.Equation.Weak.ForcedEnergyEquation
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Equation.Weak.PrimitiveDifference.Cutoff
import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy


/-! Full-energy integration by parts for genuine compact joint tests. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal CompactlySupported BoundedContinuousFunction
namespace Wiener.LocalEnergy.Upper.Energy
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The physical spatial section has exactly the joint spatial derivative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.spatialGradient_joint_section {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (t : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun z => φ (z,t)) x = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t) := by
  apply PiLp.ext
  intro i
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
    (hφ.differentiable (by simp)) x t (PParabolic.FunctionSpaces.Internal.basisVec i)

/-- Assuming a full energy witness (`hE`), every nonnegative compact smooth
joint test has a time-dependent Dirichlet-space representative with the stated
gradient and time-energy identity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_nonnegative_joint_identity
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (hφ0 : ∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val)) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val) *
          P.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
  let f : C_c(PParabolic.Space n × ℝ,ℝ) := ⟨⟨φ,φ.property.1.continuous⟩,φ.property.2.1⟩
  let q := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f
  have hqt : ContDiff ℝ 1 q := (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_C1 f φ.property.1).1
  let gf : C_c(PParabolic.Space n × ℝ,PParabolic.HilbertVec n) :=
    ⟨⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 (φ.property.1.of_le (by simp))⟩,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient φ.property.2.1⟩
  let dq : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n →ᵇ PParabolic.HilbertVec n := fun t => PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection gf t.val
  have hqc (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : ContDiff ℝ 1 (q t.val : PParabolic.Space n → ℝ) :=
    (φ.property.1.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hcq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : HasCompactSupport (q t.val : PParabolic.Space n → ℝ) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section φ.property.2.1 t.val
  have hsq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : tsupport (q t.val : PParabolic.Space n → ℝ) ⊆ D := by
    change tsupport (fun x => (φ : PParabolic.Space n × ℝ → ℝ) (x,t.val)) ⊆ D
    intro x hx
    have hm : (x,t.val) ∈ tsupport (φ : PParabolic.Space n × ℝ → ℝ) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset _ t.val hx
    exact (φ.property.2.2 hm).1
  have hdq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) :
      dq t x = PParabolic.FunctionSpaces.smoothSpatialGradient (q t.val) x :=
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.spatialGradient_joint_section φ.property.1 t.val x).symm
  have hdqc : Continuous dq := (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.continuous_compactSection gf).comp continuous_subtype_val
  have hJ (s : ℝ) : HasDerivAt (fun r : ℝ => r) (1:ℝ) s := hasDerivAt_id s
  have hG : ContDiff ℝ 1 (fun _ : ℝ => (1:ℝ)) := contDiff_const
  have hB : ∀ s : ℝ, |deriv (fun _ : ℝ => (1:ℝ)) s| ≤ (0:ℝ) := by
    intro s
    simp only [deriv_const,abs_zero,le_refl]
  have hchain := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.fullEnergy_variable_primitive_time_identity hp hbt hE
    (fun s : ℝ => s) (fun _ : ℝ => (1:ℝ)) hJ hG monotone_const hB q hqt dq
      hqc hcq hsq hdq hdqc (fun t x => hφ0 (x,t.val))
  let w := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)
    (hqc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hcq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hsq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (fun _ : ℝ => (1:ℝ)) hG hB (z t)
  refine ⟨w,hchain.1,?_,?_⟩
  · intro t
    filter_upwards [hchain.2.1 t] with x hx
    have hx' : (w t).gradientLp x = dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := by
      simpa only [deriv_const,mul_zero,zero_smul,one_smul,zero_add] using hx
    exact hx' 
  · have hzero (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (ht : t.val = b ∨ t.val = T) :
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) (fun s : ℝ => s) (P t) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      change (φ : PParabolic.Space n × ℝ → ℝ) (x,t.val) * P t x = 0
      have hn : (x,t.val) ∉ tsupport (φ : PParabolic.Space n × ℝ → ℝ) := by
        intro hm
        have htime := (φ.property.2.2 hm).2
        rcases ht with he | he
        · exact (ne_of_gt htime.1) he
        · exact (ne_of_lt htime.2) he
      rw [image_eq_zero_of_notMem_tsupport hn,zero_mul]
    have he := hchain.2.2.2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
    rw [hzero _ (Or.inr rfl),hzero _ (Or.inl rfl),sub_self] at he
    have hd (t : PParabolic.FunctionSpaces.Evolution.Time b T) (x : PParabolic.Space n) :
        deriv (fun s => q s x) t.val = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val) := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.deriv_cutoff_apply q hqt]
      exact (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_C1 f φ.property.1).2 t.val x
    simp_rw [hd] at he
    have hm : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      change (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) = _
      have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = univ := by
        ext t
        exact iff_true_intro ⟨t.property.1,t.property.2.le⟩
      rw [hs,Measure.restrict_univ]
    rw [hm] at he
    exact he.symm



/-- Assuming a full energy witness (`hE`), the homogeneous equation (`heq`), raw
energy data (`hraw`), and almost-everywhere agreement with the energy path
(`hshare`), the raw weak equation holds for every nonnegative compact smooth
joint test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_joint_equation_nonnegative
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T))
    (hφ0 : ∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let F : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y * u y
  let G : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
  have hFi : Integrable F (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    exact (hraw.value_memLp.integrable p.q_one_lt.le).smul_of_top_right
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 ∞ _)
  have hGi : Integrable G (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hraw.gradient_memLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  have hFsub : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => F (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hFi))
  have hGsub : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hGi))
  obtain ⟨w,_,hgrad,hid⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_nonnegative_joint_identity hp hbt P z d hE φ hφ0
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, F (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val) *
        P.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hshare] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1] with x hx
    exact congrArg (fun a : ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*a) hx
  have hright : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t (w t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      fun t => -(∫ x, G (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [heq,hshare] with t ht hs
    have he := ht (w t)
    simp only [zero_mul,integral_zero] at he
    have hgi : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) ((w t).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, G (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs.2,hgrad t] with x hx hdx
      dsimp only [G]
      rw [hx,hdx]
    rw [hgi] at he
    exact eq_neg_of_add_eq_zero_left he
  have hbalance : (∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T F,
      ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T G]
    change (∫ y, F (y.1,y.2.val) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      ∫ y, G (y.1,y.2.val) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    rw [integral_prod_symm _ hFsub,integral_prod_symm _ hGsub,hleft]
    rw [integral_congr_ae hright,integral_neg] at hid
    exact eq_of_sub_eq_zero (by linarith only [hid])
  have hfun : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ = fun y => -F y+G y := by
    funext y
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,F,G]
    ring
  rw [hfun]
  calc
    _ = -(∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)+
        ∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      simpa only [Pi.neg_apply,integral_neg] using integral_add hFi.neg hGi
    _ = 0 := by rw [hbalance,neg_add_cancel]

end Wiener.LocalEnergy.Upper.Energy
