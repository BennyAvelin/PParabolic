/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.AbsoluteTruncation
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Parabolic
public import PParabolic.Regularity.Degenerate.Cold.SpatialGN
namespace Wiener
end Wiener

/-! Signed, unbounded spatial Gagliardo–Nirenberg inequality. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

/-- The all-exponent bounded Gagliardo–Nirenberg inequality extends to arbitrary signed
zero-trace functions by absolute-value truncation and monotone convergence.
The constant is chosen before the domain and the function. -/
theorem _root_.PParabolic.Regularity.Internal.exists_spatial_gn_signed_gt_two (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      Bornology.IsBounded D → ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫⁻ x, ‖u x‖ₑ ^ (p.val+2*p.val/(n:ℝ)) ∂volume.restrict D) ≤
        ENNReal.ofReal C *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂volume.restrict D) *
          (∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ^ (p.val/(n:ℝ)) := by
  obtain ⟨r, hr1, hrP, hrN, hrT⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gn_subcritical_exponent n hn p hp
  let K : ℝ≥0∞ :=
    ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
      (n:ℝ≥0∞)*ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/
        (r*(n:ℝ)/((n:ℝ)-r)))+1)^p.val
  have hKtop : K ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg p.pos.le
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)) ENNReal.ofReal_ne_top, by simp⟩
  have hKle : K ≤ ENNReal.ofReal (K.toReal+1) := by
    calc
      K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hKtop).symm
      _ ≤ ENNReal.ofReal (K.toReal+1) :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  refine ⟨K.toReal+1, by positivity, ?_⟩
  intro D hD hb u
  choose v hv hbound hgrad using fun k : ℕ =>
    PParabolic.FunctionSpaces.Internal.exists_w10p_abs_truncation hD hb p u (k:ℝ) (Nat.cast_nonneg k)
  let E := ∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂volume.restrict D
  let M := ∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂volume.restrict D
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hgm : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  have hEtop : E ≠ ⊤ := by
    have hlt := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (show p.q ≠ 0 from (ENNReal.ofReal_pos.mpr p.pos).ne')
      (show p.q ≠ ⊤ from ENNReal.ofReal_ne_top) hgm.eLpNorm_lt_top
    simpa only [PParabolic.Exponent.q_toReal] using hlt.ne
  have h2 : MemLp u.toFun (2:ℝ≥0∞) (volume.restrict D) := by
    apply u.memLp.mono_exponent
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,PParabolic.Exponent.q]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hMtop : M ≠ ⊤ := by
    have hlt := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤) h2.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat] using hlt.ne
  have hstep (k : ℕ) :
      (∫⁻ x, ‖min |u x| (k:ℝ)‖ₑ ^ (p.val+2*p.val/(n:ℝ)) ∂volume.restrict D) ≤
        ENNReal.ofReal (K.toReal+1) * E *
          (∫⁻ x, ‖min |u x| (k:ℝ)‖ₑ ^ (2:ℝ) ∂volume.restrict D) ^ (p.val/(n:ℝ)) := by
    have hgn := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_spatial_gn_zeroTrace hn p hp hD hb
      r hr1 hrP hrN hrT 2 (by norm_num) le_rfl (v k) (k:ℝ) (Nat.cast_nonneg k)
      (Eventually.of_forall fun x => ⟨(hbound k x).1, (hbound k x).2.1⟩)
    have hE : (∫⁻ x, ‖PParabolic.HilbertVec.ofVec ((v k).grad x)‖ₑ ^ p.val
        ∂volume.restrict D) ≤ E := by
      apply lintegral_mono
      intro x
      apply ENNReal.rpow_le_rpow _ p.pos.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hgrad k x)
    have hbnd := mul_le_mul' (mul_le_mul' hKle hE)
      (le_refl ((∫⁻ x, ‖v k x‖ₑ ^ (2:ℝ) ∂volume.restrict D)^(p.val/(n:ℝ))))
    have hh : (∫⁻ x, ‖v k x‖ₑ ^ (p.val+2*p.val/(n:ℝ)) ∂volume.restrict D) ≤
        ENNReal.ofReal (K.toReal+1) * E *
          (∫⁻ x, ‖v k x‖ₑ ^ (2:ℝ) ∂volume.restrict D) ^ (p.val/(n:ℝ)) := by
      simpa only [mul_comm p.val (2:ℝ)] using hgn.trans hbnd
    simpa only [hv k] using hh
  have hQ : 0 ≤ p.val+2*p.val/(n:ℝ) := by positivity
  have hleft := PParabolic.FunctionSpaces.Internal.lintegral_abs_truncation_tendsto (volume.restrict D)
    u.toFun u.memLp.aestronglyMeasurable _ hQ
  have hmoment := PParabolic.FunctionSpaces.Internal.lintegral_abs_truncation_tendsto (volume.restrict D)
    u.toFun u.memLp.aestronglyMeasurable 2 (by norm_num)
  have hθ : 0 ≤ p.val/(n:ℝ) := div_nonneg p.pos.le (Nat.cast_nonneg n)
  have hmomentpow := (ENNReal.continuous_rpow_const (y := p.val/(n:ℝ))).tendsto _ |>.comp hmoment
  have hcoef : ENNReal.ofReal (K.toReal+1)*E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEtop
  have hright := ENNReal.Tendsto.mul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => ENNReal.ofReal (K.toReal+1)*E)
      atTop (𝓝 (ENNReal.ofReal (K.toReal+1)*E)))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ hMtop)) hmomentpow (Or.inr hcoef)
  exact le_of_tendsto_of_tendsto' hleft hright hstep

end Wiener
