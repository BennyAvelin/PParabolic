/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Analysis.QuantitativeSobolev.ParabolicSourceRanges
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.PlanarEndpoint
namespace Wiener
end Wiener

/-! The exact signed parabolic Sobolev inequality, valid for every exponent `p`. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

/-- The exact source exponent and L2 moment exponent, for every p>1 and n>=2.
The coefficient precedes the domain, time measure, and original functions. -/
theorem _root_.PParabolic.Regularity.Internal.exists_parabolic_sobolev_all_exponents (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ) (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
      (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        f t =ᵐ[volume.restrict D] u.toFun ∧
        g t =ᵐ[volume.restrict D] (fun x => PParabolic.HilbertVec.ofVec (u.grad x))) →
      essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ν ≠ ⊤ →
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val*(n+2)/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        ENNReal.ofReal C *
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ν) ^
            (p.val/(n:ℝ)) := by
  by_cases hpN : p.val < (n:ℝ)
  · obtain ⟨C,hC,hsource⟩ := PParabolic.Regularity.Internal.exists_parabolic_sobolev_subcritical n hn p hpN
    exact ⟨C,hC,fun D _hD hb => hsource D hb⟩
  by_cases hp2 : 2 < p.val
  · exact PParabolic.Regularity.Internal.exists_parabolic_sobolev_gt_two n hn p hp2
  have hn2 : n = 2 := by
    have hnR : (n:ℝ) ≤ 2 := (le_of_not_gt hpN).trans (le_of_not_gt hp2)
    have hnN : n ≤ 2 := by exact_mod_cast hnR
    omega
  subst n
  have hpval : p.val = 2 := le_antisymm (le_of_not_gt hp2) (le_of_not_gt hpN)
  refine ⟨16,by norm_num,?_⟩
  intro D _hD _hb ν f g hslices hM
  let M := essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ν
  have hcoef : (16:ℝ≥0∞)*M ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hM
  have hpoint : ∀ᵐ t ∂ν, (∫⁻ x, ‖f t x‖ₑ ^ (4:ℝ) ∂volume.restrict D) ≤
      ((16:ℝ≥0∞)*M) * (∫⁻ x, ‖g t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) := by
    filter_upwards [hslices, ENNReal.ae_le_essSup
      (μ := ν) (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D)] with t ht hm
    obtain ⟨u,hfu,hgu⟩ := ht
    have hs := PParabolic.FunctionSpaces.Internal.spatial_ladyzhenskaya_zeroTrace p hpval u
    have heq (q : ℝ) : (∫⁻ x, ‖u x‖ₑ ^ q ∂volume.restrict D) =
        ∫⁻ x, ‖f t x‖ₑ ^ q ∂volume.restrict D :=
      lintegral_congr_ae (hfu.symm.mono fun x hx => congrArg (fun z : ℝ => ‖z‖ₑ^q) hx)
    have hgeq : (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ (2:ℝ) ∂volume.restrict D) =
        ∫⁻ x, ‖g t x‖ₑ ^ (2:ℝ) ∂volume.restrict D :=
      lintegral_congr_ae (hgu.symm.mono fun x hx =>
        congrArg (fun z : PParabolic.HilbertVec 2 => ‖z‖ₑ^(2:ℝ)) hx)
    rw [heq _,heq _,hgeq] at hs
    exact hs.trans (by
      calc
        _ ≤ 16 * (∫⁻ x, ‖g t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) * M := mul_le_mul' le_rfl hm
        _ = _ := by ac_rfl)
  have h := (lintegral_mono_ae hpoint).trans_eq (lintegral_const_mul' _ _ hcoef)
  simpa only [hpval,Nat.cast_ofNat,show (2:ℝ)*(2+2)/2=4 by norm_num,
    div_self (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_one,ENNReal.ofReal_ofNat,
    M,mul_assoc,mul_left_comm,mul_comm] using h

/-- The inequality is finite on the original source energy class. This clause
prevents a real-integral interpretation from losing nonintegrable moments. -/
theorem _root_.PParabolic.Regularity.Internal.exists_parabolic_sobolev_finite_source (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ) (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
      (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        f t =ᵐ[volume.restrict D] u.toFun ∧
        g t =ᵐ[volume.restrict D] (fun x => PParabolic.HilbertVec.ofVec (u.grad x))) →
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) ≠ ⊤ →
      essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ν ≠ ⊤ →
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val*(n+2)/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        ENNReal.ofReal C *
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ν) ^
            (p.val/(n:ℝ)) ∧
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val*(n+2)/(n:ℝ)) ∂volume.restrict D ∂ν) ≠ ⊤ := by
  obtain ⟨C,hC,hsource⟩ := PParabolic.Regularity.Internal.exists_parabolic_sobolev_all_exponents n hn p
  refine ⟨C,hC,?_⟩
  intro D hD hb ν f g hslices hG hM
  have h := hsource D hD hb ν f g hslices hM
  refine ⟨h,ne_top_of_le_ne_top ?_ h⟩
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG)
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg p.pos.le (Nat.cast_nonneg n)) hM)

end Wiener
