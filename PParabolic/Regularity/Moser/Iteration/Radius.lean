/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.Geometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Iteration
end Wiener.LocalEnergy.Moser.Iteration


/-! Radius iteration with polynomial exponent costs. The constant depends only
on the displayed scalar parameters, and the gap exponent is exact. -/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Wiener.LocalEnergy.Moser.Iteration

/-- Constant after summing all polynomial-in-exponent and geometric costs. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant (a m0 rstar p c S E : ℝ) : ℝ :=
  Real.exp ((Real.log (S*E*m0^c*2^p)*a/(a-1)+
    Real.log (a^c*2^p)*a/(a-1)^2)/(m0-rstar))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant_pos (a m0 rstar p c S E : ℝ) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant a m0 rstar p c S E := Real.exp_pos _

/-- Source outer radii decrease to the desired inner radius. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius (rlo rhi : ℝ) (j : ℕ) : ℝ :=
  rlo+(rhi-rlo)*(1/2)^j

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius_zero (rlo rhi : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius rlo rhi 0 = rhi := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius, pow_zero, mul_one, add_sub_cancel]

private theorem descendingRadius_mem {rlo rhi : ℝ} (hr : rlo < rhi) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius rlo rhi j ∈ Icc rlo rhi := by
  have h0 : 0 < (1/2:ℝ)^j := pow_pos (by norm_num) j
  have h1 : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr.le) h0.le)
  · change rlo+(rhi-rlo)*(1/2)^j ≤ rhi
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hr.le)]

private theorem descendingRadius_gap (rlo rhi : ℝ) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius rlo rhi j-PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius rlo rhi (j+1) =
      (rhi-rlo)*(1/2)*(1/2)^j := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius, pow_succ]
  ring

private theorem affineExponent_le_geometric {a m0 rstar : ℝ}
    (ha : 1 ≤ a) (hrstar : 0 ≤ rstar) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j ≤ m0*a^j := by
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := j) ha) hrstar
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent]
  nlinarith only [h]

/-- The source step for all radii and exponents is sufficient for the full
quantitative iteration. This helper does not assert the PDE step. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_moser
    {X : Type*} [MeasurableSpace X] {nu : ℝ → Measure X}
    {f : X → ℝ} {a m0 rstar p c S E H rlo rhi : ℝ}
    (ha : 1 < a) (hrstar : 0 ≤ rstar) (hm : rstar < m0)
    (hm0 : 1 ≤ m0) (hc : 0 ≤ c) (hS : 1 ≤ S) (hE : 1 ≤ E)
    (hradii : rlo < rhi)
    (hfinite : ∀ r ∈ Icc rlo rhi, IsFiniteMeasure (nu r))
    (hmeas : ∀ r ∈ Icc rlo rhi, AEStronglyMeasurable f (nu r))
    (hmono : ∀ r s, rlo ≤ r → r ≤ s → s ≤ rhi → nu r ≤ nu s)
    (hf : ∀ r ∈ Icc rlo rhi, ∀ᵐ x ∂nu r, 1 ≤ f x)
    (hheight : ∀ r ∈ Icc rlo rhi, ∀ᵐ x ∂nu r, f x ≤ H)
    (hstep : ∀ r s m, rlo ≤ r → r < s → s ≤ rhi → m0 ≤ m →
      (∫ x, (f x)^(a*m+(1-a)*rstar) ∂nu r) ≤
        S*(E*m^c*(s-r)^(-p)*(∫ x, (f x)^m ∂nu s))^a) :
    ∀ᵐ x ∂nu rlo, f x ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant a m0 rstar p c S E *
      (rhi-rlo)^(-(p*a/((m0-rstar)*(a-1)))) *
        (∫ x, (f x)^m0 ∂nu rhi)^((m0-rstar)⁻¹) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hm00 : 0 < m0 := lt_of_lt_of_le zero_lt_one hm0
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hgap : 0 < rhi-rlo := sub_pos.mpr hradii
  let r : ℕ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius rlo rhi
  have hr (j : ℕ) : r j ∈ Icc rlo rhi := Wiener.LocalEnergy.Moser.Iteration.descendingRadius_mem hradii j
  have hrgap (j : ℕ) : r j-r (j+1) = (rhi-rlo)*(1/2)*(1/2)^j :=
    Wiener.LocalEnergy.Moser.Iteration.descendingRadius_gap _ _ j
  have hstrict (j : ℕ) : r (j+1) < r j := by
    apply lt_of_sub_pos
    rw [hrgap]
    exact mul_pos (mul_pos hgap (by norm_num)) (pow_pos (by norm_num) j)
  have hmpos (j : ℕ) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j :=
    hm00.trans_le (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_ge_initial ha.le hm.le j)
  have hcoeff (j : ℕ) :
      E*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)^c*(r j-r (j+1))^(-p) ≤
        E*m0^c*2^p*(rhi-rlo)^(-p)*(a^c*2^p)^j := by
    have hmupper := Real.rpow_le_rpow (hmpos j).le
      (Wiener.LocalEnergy.Moser.Iteration.affineExponent_le_geometric ha.le hrstar j) hc
    have hhalf : (1/2:ℝ)^(-p) = 2^p := by
      rw [one_div, Real.rpow_neg_eq_inv_rpow, inv_inv]
    have hgapcost : (r j-r (j+1))^(-p) =
        (rhi-rlo)^(-p)*2^p*(2^p)^j := by
      rw [hrgap, Real.mul_rpow (mul_nonneg hgap.le (by norm_num))
        (pow_nonneg (by norm_num) j), Real.mul_rpow hgap.le (by norm_num),
        ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 1/2), hhalf]
    calc
      E*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)^c*(r j-r (j+1))^(-p) ≤
          E*(m0*a^j)^c*(r j-r (j+1))^(-p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmupper hE0.le)
          (Real.rpow_nonneg (sub_pos.mpr (hstrict j)).le _)
      _ = E*m0^c*2^p*(rhi-rlo)^(-p)*(a^c*2^p)^j := by
        rw [Real.mul_rpow hm00.le (pow_nonneg ha0.le j),
          ← Real.rpow_pow_comm ha0.le, hgapcost, mul_pow]
        ring
  have hseq (j : ℕ) :
      (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar (j+1)) ∂nu (r (j+1))) ≤
        ((S*E*m0^c*2^p)*(rhi-rlo)^(-p)*(a^c*2^p)^j*
          (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu (r j)))^a := by
    have hI : 0 ≤ ∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu (r j) :=
      integral_nonneg_of_ae ((hf _ (hr j)).mono fun _ hx =>
        Real.rpow_nonneg (zero_le_one.trans hx) _)
    have hn : 0 ≤ E*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)^c*(r j-r (j+1))^(-p)*
        (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu (r j)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hE0.le (Real.rpow_nonneg (hmpos j).le _))
        (Real.rpow_nonneg (sub_pos.mpr (hstrict j)).le _)) hI
    have h := hstep _ _ _ (hr (j+1)).1 (hstrict j) (hr j).2
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_ge_initial ha.le hm.le j)
    rw [← PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_succ] at h
    calc
      _ ≤ S*(E*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)^c*(r j-r (j+1))^(-p)*
          (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu (r j)))^a := h
      _ ≤ S^a*(E*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)^c*(r j-r (j+1))^(-p)*
          (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu (r j)))^a :=
        mul_le_mul_of_nonneg_right
          (by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hS ha.le) (Real.rpow_nonneg hn _)
      _ = (S*(E*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)^c*(r j-r (j+1))^(-p)*
          (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu (r j))))^a :=
        (Real.mul_rpow hS0.le hn).symm
      _ ≤ ((S*E*m0^c*2^p)*(rhi-rlo)^(-p)*(a^c*2^p)^j*
          (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu (r j)))^a := by
        apply Real.rpow_le_rpow (mul_nonneg hS0.le hn) _ ha0.le
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hcoeff j) hI) hS0.le
        simpa only [mul_assoc] using h
  have := hfinite rlo ⟨le_rfl, hradii.le⟩
  have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.ae_moser_of_geometric_step
    (fun j => hfinite _ (hr j)) (fun j => hmeas _ (hr j))
    (fun j => hmono _ _ le_rfl (hr j).1 (hr j).2)
    (fun j => hf _ (hr j)) (fun j => hheight _ (hr j)) ha hm hm00
    (mul_pos (mul_pos (mul_pos hS0 hE0) (Real.rpow_pos_of_pos hm00 _))
      (Real.rpow_pos_of_pos (by norm_num) _))
    (mul_pos (Real.rpow_pos_of_pos ha0 _) (Real.rpow_pos_of_pos (by norm_num) _))
    hgap hseq
  simpa only [r, PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.descendingRadius_zero, PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant] using h

end Wiener.LocalEnergy.Moser.Iteration
