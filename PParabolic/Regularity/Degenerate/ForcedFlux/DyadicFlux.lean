/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicBound
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicScale
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Function
namespace Wiener.Necessity
/-- Actual band summation at the optimized positive height yields the exact
source mass/duration powers, with a structural constant before all data. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_dyadic_flux_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (L H : ℝ) (hL : 0 < L) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w : α → ℝ), AEStronglyMeasurable w μ → (∀ᵐ y ∂μ, 0 ≤ w y) →
    ∀ (g : α → PParabolic.HilbertVec n), Integrable (fun y => ‖g y‖^(p.val-1)) μ →
    (∀ᵐ y ∂μ, w y=0 → g y=0) → ∀ (M D : ℝ), 0 < M → 0 < D →
    (∀ k : ℝ, 0 < k →
      (∫ y in {y | k < w y ∧ w y ≤ 2*k}, ‖g y‖^(p.val-1) ∂μ) ≤ L*M*D^(1/p.val)*k^((p.val-2)/p.val)) →
    (∀ k : ℝ, 0 < k →
      (∫ y in {y | k < w y ∧ w y ≤ 2*k}, ‖g y‖^(p.val-1) ∂μ) ≤ H*M^(1+1/(n:ℝ))*k^(-1/(n:ℝ))) →
    (∫ y, ‖g y‖^(p.val-1) ∂μ) ≤
      C*D^(1/((n:ℝ)*(p.val-2)+p.val))*M^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨_,_,_,hr1,_,hr2,_,_⟩ := PParabolic.Regularity.Internal.Necessity.forced_flux_geometric_tails n hn p hp
  let C := H*(1-(2:ℝ)^(-(1/(n:ℝ))))⁻¹ + L*(1-(2:ℝ)^(-((p.val-2)/p.val)))⁻¹
  have hC : 0 < C := add_pos (mul_pos hH (inv_pos.mpr (sub_pos.mpr hr2)))
    (mul_pos hL (inv_pos.mpr (sub_pos.mpr hr1)))
  refine ⟨C,hC,?_⟩
  intro α _ μ w hw hnw g hi hz M D hM hD hlo hhi
  let lam := (n:ℝ)*(p.val-2)+p.val
  let k0 := M^(p.val/lam)*D^(-(n:ℝ)/lam)
  obtain ⟨_,hk0,hscale1,hscale2⟩ := PParabolic.Regularity.Internal.Necessity.forced_flux_splitting_scale n hn p hp D M hD hM
  have hbound := PParabolic.Regularity.Internal.Necessity.forced_dyadic_integral_bound μ n hn p hp w hw hnw g hi hz L H M D k0 hL.le hH.le hM hD hk0 hlo hhi
  apply hbound.trans_eq

  rw [show H*M^(1+1/(n:ℝ))*k0^(-1/(n:ℝ)) = H*(M^(1+1/(n:ℝ))*k0^(-1/(n:ℝ))) by ring,
    show L*M*D^(1/p.val)*k0^((p.val-2)/p.val) = L*(M*D^(1/p.val)*k0^((p.val-2)/p.val)) by ring,
    hscale1,hscale2]
  dsimp only [C]
  ring
end Wiener.Necessity
