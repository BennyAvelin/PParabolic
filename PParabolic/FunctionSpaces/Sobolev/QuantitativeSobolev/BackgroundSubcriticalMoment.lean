/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundCritical
namespace Wiener
end Wiener

public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

/-- The all-domain critical spatial moment estimate, recovered from its
already proved time-integrated form using a Dirac time measure. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_zeroTrace_subcritical_spatial_moment_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ (d : ℝ), 0 < d → ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        MemLp u.toFun (ENNReal.ofReal d) (volume.restrict D) →
        MemLp u.toFun (ENNReal.ofReal (p.val + p.val * d / (n : ℝ)))
          (volume.restrict D) ∧
        (∫⁻ x, ‖u.toFun x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂volume.restrict D) ≤
          (C : ℝ≥0∞) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂volume.restrict D) *
          (∫⁻ x, ‖u.toFun x‖ₑ ^ d ∂volume.restrict D) ^ (p.val / (n : ℝ)) := by
  obtain ⟨C, hC, H⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_critical_parabolic_constant hn p hpn
  refine ⟨C, hC, ?_⟩
  intro D hD d hd u hu
  have hgrad : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp (fun i => u.gradMemLp i)
  have hE : (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂volume.restrict D) ≠ ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top hgrad.2
    simpa only [ENNReal.toReal_ofReal p.pos.le] using ht.ne
  have hM : (∫⁻ x, ‖u.toFun x‖ₑ ^ d ∂volume.restrict D) ≠ ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top hu.2
    simpa only [ENNReal.toReal_ofReal hd.le] using ht.ne
  have hslices : ∀ᵐ _t ∂(Measure.dirac (0 : ℝ)), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      u.toFun =ᵐ[volume.restrict D] w.toFun ∧
      (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) =ᵐ[volume.restrict D]
        fun x => PParabolic.HilbertVec.ofVec (w.grad x) :=
    Eventually.of_forall fun _ => ⟨u, EventuallyEq.rfl, EventuallyEq.rfl⟩
  have h := H D hD d hd (Measure.dirac (0 : ℝ)) (fun _ => u.toFun)
    (fun _ x => PParabolic.HilbertVec.ofVec (u.grad x)) hslices
    (by simpa only [lintegral_const, measure_univ, mul_one] using hE)
    (by simpa only [essSup_const'] using hM)
  simp only [lintegral_const, measure_univ, mul_one, essSup_const'] at h
  have hs0 : 0 < p.val + p.val * d / (n : ℝ) := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact add_pos p.pos (div_pos (mul_pos p.pos hd) hn0)
  refine ⟨⟨u.memLp.1, ?_⟩, h.2⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hs0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs0.le]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hs0.le) h.1.ne

end Wiener
