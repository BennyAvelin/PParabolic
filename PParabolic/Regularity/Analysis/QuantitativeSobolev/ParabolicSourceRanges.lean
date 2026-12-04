/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Analysis.QuantitativeSobolev.SignedSpatialGN
namespace Wiener
end Wiener

/-! The source parabolic exponent in the subcritical and p>2 ranges. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.exists_parabolic_sobolev_subcritical (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpN : p.val < (n:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), Bornology.IsBounded D →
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
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  let r : ℝ≥0 := ⟨p.val,p.pos.le⟩
  let q : ℝ≥0 := ⟨p.val*(n:ℝ)/((n:ℝ)-p.val),
    div_nonneg (mul_nonneg p.pos.le hn0.le) (sub_pos.mpr hpN).le⟩
  have hq : (q:ℝ)⁻¹ = (r:ℝ)⁻¹-(n:ℝ)⁻¹ := by
    change (p.val*(n:ℝ)/((n:ℝ)-p.val))⁻¹ = p.val⁻¹-(n:ℝ)⁻¹
    field_simp [p.pos.ne',hn0.ne',(sub_pos.mpr hpN).ne']
  have hqp : p.val < (q:ℝ) := by
    change p.val < p.val*(n:ℝ)/((n:ℝ)-p.val)
    apply (lt_div_iff₀ (sub_pos.mpr hpN)).2
    nlinarith only [sq_pos_of_pos p.pos]
  have htheta : 1-p.val/(q:ℝ) = p.val/(n:ℝ) := by
    change 1-p.val/(p.val*(n:ℝ)/((n:ℝ)-p.val)) = p.val/(n:ℝ)
    field_simp [p.pos.ne',hn0.ne',(sub_pos.mpr hpN).ne']
    ring
  have hexp : p.val+2*(1-p.val/(q:ℝ)) = p.val*(n+2)/(n:ℝ) := by
    rw [htheta]
    field_simp
  let K : ℝ≥0∞ :=
    ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) p.val : ℝ≥0∞) * n)^p.val
  have hKtop : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg p.pos.le
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))
  have hKle : K ≤ ENNReal.ofReal (K.toReal+1) := by
    calc
      K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hKtop).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  refine ⟨K.toReal+1, by positivity, ?_⟩
  intro D hb ν f g hslices hM
  have h := PParabolic.FunctionSpaces.Internal.parabolic_sobolev hb p r q (by exact_mod_cast p.one_lt.le)
    le_rfl hpN hq hqp 2 (by norm_num) ν f g hslices hM
  have hz : 1/(r:ℝ)-1/p.val = 0 := sub_self _
  rw [hexp,htheta,hz,ENNReal.rpow_zero,mul_one] at h
  exact h.trans (by
    calc
      _ = K * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ν) ^
            (p.val/(n:ℝ)) := by dsimp only [K,r]; ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' hKle le_rfl) le_rfl)

theorem _root_.PParabolic.Regularity.Internal.exists_parabolic_sobolev_gt_two (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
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
  obtain ⟨C,hC,hsp⟩ := PParabolic.Regularity.Internal.exists_spatial_gn_signed_gt_two n hn p hp
  refine ⟨C,hC,?_⟩
  intro D hD hb ν f g hslices hM
  let M := essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ν
  let θ := p.val/(n:ℝ)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hcoef : ENNReal.ofReal C * M^θ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ hM)
  have hexp : p.val+2*p.val/(n:ℝ) = p.val*(n+2)/(n:ℝ) := by
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hpoint : ∀ᵐ t ∂ν,
      (∫⁻ x, ‖f t x‖ₑ ^ (p.val*(n+2)/(n:ℝ)) ∂volume.restrict D) ≤
        (ENNReal.ofReal C*M^θ) *
          (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D) := by
    filter_upwards [hslices, ENNReal.ae_le_essSup
      (μ := ν) (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2:ℝ) ∂volume.restrict D)] with t ht hm
    obtain ⟨u,hfu,hgu⟩ := ht
    have hs := hsp D hD hb u
    have heq (q : ℝ) : (∫⁻ x, ‖u x‖ₑ ^ q ∂volume.restrict D) =
        ∫⁻ x, ‖f t x‖ₑ ^ q ∂volume.restrict D :=
      lintegral_congr_ae (hfu.symm.mono fun x hx => congrArg (fun z : ℝ => ‖z‖ₑ ^ q) hx)
    have hgeq : (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂volume.restrict D) =
        ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D :=
      lintegral_congr_ae (hgu.symm.mono fun x hx => congrArg (fun z : PParabolic.HilbertVec n => ‖z‖ₑ ^ p.val) hx)
    rw [hexp,heq _,heq _,hgeq] at hs
    exact hs.trans (by
      calc
        _ ≤ ENNReal.ofReal C * (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D) * M^θ :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hm hθ)
        _ = _ := by ac_rfl)
  exact (lintegral_mono_ae hpoint).trans_eq (by
    rw [lintegral_const_mul' _ _ hcoef]
    ac_rfl)

end Wiener
