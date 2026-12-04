/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundHighExponentGN
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundSubcriticalMoment
namespace Wiener
end Wiener


public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_zeroTrace_energy_gn_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q, MemLp u.toFun 2 (volume.restrict D) →
        MemLp u.toFun (ENNReal.ofReal (p.val * ((n : ℝ) + 2) / (n : ℝ)))
          (volume.restrict D) ∧
        (∫⁻ x, ‖u.toFun x‖ₑ ^ (p.val * ((n : ℝ) + 2) / (n : ℝ)) ∂volume.restrict D) ≤
          (C : ℝ≥0∞) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂volume.restrict D) *
          (∫⁻ x, ‖u.toFun x‖ₑ ^ (2 : ℝ) ∂volume.restrict D) ^ (p.val / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : p.val * ((n : ℝ) + 2) / (n : ℝ) = p.val + p.val * 2 / (n : ℝ) := by
    field_simp
  by_cases hpn : p.val < (n : ℝ)
  · obtain ⟨C, hC, H⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_subcritical_spatial_moment_constant hn p hpn
    refine ⟨C, hC, ?_⟩
    intro D hD u hu
    simpa only [he] using H D hD 2 (by norm_num) u (by norm_num; exact hu)
  · have hnp : (n : ℝ) ≤ p.val := le_of_not_gt hpn
    obtain ⟨C, hC, H⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_highExponent_gn_constant hn p hnp
    refine ⟨C, hC, ?_⟩
    intro D hD u hu
    have hp2 : 2 ≤ p.val := (show (2 : ℝ) ≤ n by exact_mod_cast hn).trans hnp
    simpa only [he] using H 2 (by norm_num) hp2 D hD u (by norm_num; exact hu)

end Wiener
