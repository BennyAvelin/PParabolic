/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Upper.Energy.JointEquation
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
public import PParabolic.Equation.Weak.PrimitiveDifference.Cutoff
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal CompactlySupported BoundedContinuousFunction
namespace Wiener.LocalEnergy.Upper.Energy
open Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
/-- The public joint primitive construction also retains its literal scalar
value. Adapted from the PUBLIC fullEnergy_nonnegative_joint_identity proof. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_nonnegative_joint_identity_with_value
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (hφ0 : ∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t, (w t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (φ : PParabolic.Space n × ℝ → ℝ) (x,t.val)) ∧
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
  refine ⟨w,hchain.1,?_,?_,?_⟩
  · intro t
    have hh := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)
      (hqc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hcq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hsq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (fun _ : ℝ => (1:ℝ)) hG hB (z t)
    filter_upwards [hh] with x hx
    change (w t).scalarLp x = (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val x)*(1:ℝ) at hx
    rw [mul_one,show q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val x = (φ : PParabolic.Space n × ℝ → ℝ) (x,t.val) from PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_apply f _ x] at hx
    exact hx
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



end Wiener.LocalEnergy.Upper.Energy
