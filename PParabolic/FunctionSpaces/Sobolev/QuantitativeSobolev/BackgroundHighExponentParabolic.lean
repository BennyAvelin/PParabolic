/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundHighExponentGN
namespace Wiener
end Wiener

public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_zeroTrace_highExponent_parabolic_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpn : (n : ℝ) ≤ p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ (d : ℝ), 1 ≤ d → d ≤ p.val →
      ∀ (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ) (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
      (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        f t =ᵐ[volume.restrict D] u.toFun ∧
        g t =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x)) →
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) ≠ ⊤ →
      essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν ≠ ⊤ →
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ))
        ∂volume.restrict D ∂ν) < ⊤ ∧
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ))
        ∂volume.restrict D ∂ν) ≤
        (C : ℝ≥0∞) * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^
            (p.val / (n : ℝ)) := by
  obtain ⟨C, hC, H⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_highExponent_gn_constant hn p hpn
  refine ⟨C, hC, ?_⟩
  intro D hD d hd hdp ν f g hslices hEnergy hM
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hθ : 0 ≤ p.val / (n : ℝ) := div_nonneg p.pos.le hn0.le
  let μ := volume.restrict D
  let M := essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂μ) ν
  have hcoef : (C : ℝ≥0∞) * M ^ (p.val / (n : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ hM)
  have hpoint : ∀ᵐ t ∂ν,
      (∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂μ) ≤
        ((C : ℝ≥0∞) * M ^ (p.val / (n : ℝ))) *
          (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) := by
    filter_upwards [hslices, ENNReal.ae_le_essSup
      (μ := ν) (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂μ)] with t hs ht
    obtain ⟨u, hfu, hgu⟩ := hs
    have hval (a : ℝ) : (∫⁻ x, ‖f t x‖ₑ ^ a ∂μ) =
        (∫⁻ x, ‖u.toFun x‖ₑ ^ a ∂μ) := by
      apply lintegral_congr_ae
      filter_upwards [hfu] with x hx
      rw [hx]
    have hgr : (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) =
        (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂μ) := by
      apply lintegral_congr_ae
      filter_upwards [hgu] with x hx
      rw [hx]
    have hmoment : (∫⁻ x, ‖u.toFun x‖ₑ ^ d ∂μ) ≤ M := by
      rw [← hval d]
      exact ht
    have hmu : MemLp u.toFun (ENNReal.ofReal d) μ := by
      refine ⟨u.memLp.1, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hd0).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hd0.le)
        (hmoment.trans_lt (lt_top_iff_ne_top.mpr hM)).ne
    have h := H d hd hdp D hD u hmu
    have hi := h.2
    rw [← hval (p.val + p.val * d / (n : ℝ)), ← hgr, ← hval d] at hi
    calc
      _ ≤ (C : ℝ≥0∞) * (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) *
          (∫⁻ x, ‖f t x‖ₑ ^ d ∂μ) ^ (p.val / (n : ℝ)) := hi
      _ ≤ (C : ℝ≥0∞) * (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) * M ^ (p.val / (n : ℝ)) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ht hθ)
      _ = _ := by ac_rfl
  have hineq : (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂μ ∂ν) ≤
      (C : ℝ≥0∞) * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) * M ^ (p.val / (n : ℝ)) := by
    calc
      _ ≤ ∫⁻ t, ((C : ℝ≥0∞) * M ^ (p.val / (n : ℝ))) *
          (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) ∂ν := lintegral_mono_ae hpoint
      _ = ((C : ℝ≥0∞) * M ^ (p.val / (n : ℝ))) *
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) :=
        lintegral_const_mul' _ _ hcoef
      _ = _ := by ac_rfl
  have hfinite : (C : ℝ≥0∞) *
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) * M ^ (p.val / (n : ℝ)) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr hEnergy))
      (ENNReal.rpow_lt_top_of_nonneg hθ hM)
  exact ⟨hineq.trans_lt hfinite, hineq⟩

end Wiener
