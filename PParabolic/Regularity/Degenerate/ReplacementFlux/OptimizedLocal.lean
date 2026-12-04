/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.BallVolume
public import PParabolic.Regularity.Degenerate.ReplacementFlux.AEUpperFromMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- The optimized radius yields the true AE mass-smoothing bound on each
interior spatial/time cylinder, from actual original raw homogeneous data. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_optimized_local_mass_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R b T S : ℝ), 0 < R → b < T → 0 < S →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (4*R)) b T V G →
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (4*R)) b T V G → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T, 0 ≤ V y ∧ V y ≤ M) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∫ x in PParabolic.euclideanBall (4*R), V (x,t) ≤ S) →
      (T-b)*S^(p.val-2) ≤ (16:ℝ)^(-((n:ℝ)*(p.val-2)+p.val))*R^((n:ℝ)*(p.val-2)+p.val) →
      ∀ tau ∈ Ioo 0 (T-b), ∀ x ∈ PParabolic.euclideanBall (3*R),
      let lambda := (n:ℝ)*(p.val-2)+p.val
      let r := (tau*S^(p.val-2))^(1/lambda)
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x r) (b+3*tau/4) (b+tau),
        V y ≤ C*tau^(-(n:ℝ)/lambda)*S^(p.val/lambda) := by
  obtain ⟨C0,hC0,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_ae_upper_from_raw_mass_constant n hn p hp
  let B := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  let A := (2:ℝ)^(1/(p.val-2))
  let C := C0*(A+B^(-(p.val-1)))
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 < B := by
    simpa only [B,PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (by norm_num : (0:ℝ)<1)
  have hC : 0 < C := mul_pos hC0 (add_pos_of_pos_of_nonneg hA (Real.rpow_nonneg hB.le _))
  refine ⟨C,hC,?_⟩
  intro R b T S hR hbt hS V G hraw hweak M hr hm hsmall tau htau x hx
  let lambda := (n:ℝ)*(p.val-2)+p.val
  let r := (tau*S^(p.val-2))^(1/lambda)
  obtain ⟨hrpos,hmargin,hfirst,hsecond⟩ := PParabolic.Regularity.Internal.Necessity.optimized_mass_radius n p hp R (T-b) S hR (sub_pos.mpr hbt) hS hsmall tau htau
  have hBD : PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r) ⊆ PParabolic.euclideanBall (4*R) := by
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      PParabolic.Regularity.Internal.Necessity.mass_smoothing_ball_containment n R r hR hmargin x (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hx)
  have hup := H (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)) b T V G hraw hweak M S hr hm
    x (b+tau/2) r (tau/2) (tau/2) hrpos (by linarith [htau.1]) le_rfl (by linarith [htau.1]) (by linarith [htau.2]) hBD
  have hvol := PParabolic.Regularity.Internal.Necessity.inverse_double_ball_volume_le n x r hrpos
  have hav : (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r))).toReal⁻¹*S ≤ B⁻¹*(S*r^(-(n:ℝ))) := by
    calc
      _ ≤ (B⁻¹*r^(-(n:ℝ)))*S := mul_le_mul_of_nonneg_right hvol hS.le
      _ = _ := by ring
  have hf : (r^p.val/(tau/2))^(1/(p.val-2)) = A*(tau^(-(n:ℝ)/lambda)*S^(p.val/lambda)) := by
    rw [show r^p.val/(tau/2) = 2*(r^p.val/tau) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (div_nonneg (Real.rpow_nonneg hrpos.le _) htau.1.le),hfirst]
  have hpw := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hS.le) hav (sub_nonneg.mpr p.one_lt.le)
  have hs : C0*(tau/2)/r^p.val*((volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r))).toReal⁻¹*S)^(p.val-1) ≤
      C0*B^(-(p.val-1))*(tau^(-(n:ℝ)/lambda)*S^(p.val/lambda)) := by
    calc
      _ ≤ C0*(tau/2)/r^p.val*(B⁻¹*(S*r^(-(n:ℝ))))^(p.val-1) :=
        mul_le_mul_of_nonneg_left hpw (div_nonneg (mul_nonneg hC0.le (by linarith [htau.1])) (Real.rpow_nonneg hrpos.le _))
      _ ≤ C0*tau/r^p.val*(B⁻¹*(S*r^(-(n:ℝ))))^(p.val-1) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [htau.1] : tau/2 ≤ tau) hC0.le) (Real.rpow_nonneg hrpos.le _))
          (Real.rpow_nonneg (by positivity) _)
      _ = C0*B^(-(p.val-1))*(tau*r^(-p.val)*(S*r^(-(n:ℝ)))^(p.val-1)) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hB.le) (by positivity),Real.inv_rpow hB.le,
          ← Real.rpow_neg hB.le,Real.rpow_neg hrpos.le p.val]
        ring
      _ = _ := by rw [hsecond]
  have ht1 : b+tau/2+tau/2/2 = b+3*tau/4 := by ring
  have ht2 : b+tau/2+tau/2 = b+tau := by ring
  rw [ht1,ht2] at hup
  filter_upwards [hup] with y hy
  calc
    V y ≤ _ := hy
    _ ≤ C0*(A*(tau^(-(n:ℝ)/lambda)*S^(p.val/lambda))) +
        C0*B^(-(p.val-1))*(tau^(-(n:ℝ)/lambda)*S^(p.val/lambda)) := by
      rw [hf]
      exact add_le_add le_rfl hs
    _ = _ := by dsimp only [C]; ring
end Wiener.Necessity
