/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.SpatialMoment
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Wiener.Necessity

/-- Actual zero-trace slices, actual mass and actual gradient energy give
parabolic interpolation on the ORIGINAL domain for ALL source p>2. No
parabolic interpolation/test/convergence premise is introduced. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_parabolic_moment_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D)
      (ν : Measure ℝ) (K : ℝ) (w : ℝ → PParabolic.Space n → ℝ) (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n)
      (A : ℝ≥0∞), A ≠ ⊤ →
      (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        w t =ᵐ[volume.restrict D] u.toFun ∧
        g t =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x)) →
      (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict D, 0 ≤ w t x ∧ w t x ≤ K) →
      (∀ᵐ t ∂ν, (∫⁻ x, ‖w t x‖ₑ ∂volume.restrict D) ≤ A) →
      (∫⁻ t, ∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        (C:ℝ≥0∞)*A^(p.val/(n:ℝ))*(∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D ∂ν) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_spatial_moment_constant n hn p hp
  refine ⟨C,hC,?_⟩
  intro D ho hb ν K w g A hA htrace hrange hmass
  have hslice : ∀ᵐ t ∂ν, (∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤
      ((C:ℝ≥0∞)*A^(p.val/(n:ℝ)))*(∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D) := by
    filter_upwards [htrace,hrange,hmass] with t ht hrt hmt
    obtain ⟨u,huv,hug⟩ := ht
    have hurange : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x ∧ u x ≤ K := by
      filter_upwards [hrt,huv] with x hx hux
      rwa [← hux]
    have Ht := H D ho hb K u hurange
    have heV : (∫⁻ x, ‖u x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) =
        ∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D :=
      lintegral_congr_ae (huv.fun_comp (fun s : ℝ => ‖s‖ₑ^(p.val+p.val/(n:ℝ))) |>.symm)
    have heM : (∫⁻ x, ‖u x‖ₑ ∂volume.restrict D) = ∫⁻ x, ‖w t x‖ₑ ∂volume.restrict D :=
      lintegral_congr_ae (huv.fun_comp (fun s : ℝ => ‖s‖ₑ) |>.symm)
    have heG : (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ^p.val ∂volume.restrict D) =
        ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D :=
      lintegral_congr_ae (hug.fun_comp (fun z : PParabolic.HilbertVec n => ‖z‖ₑ^p.val) |>.symm)
    rw [heV,heM,heG] at Ht
    exact Ht.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmt (div_nonneg p.pos.le (Nat.cast_nonneg n)))) le_rfl)
  apply (lintegral_mono_ae hslice).trans_eq
  exact lintegral_const_mul' _ _ ((ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg p.pos.le (Nat.cast_nonneg n)) hA)).ne)
end Wiener.Necessity
