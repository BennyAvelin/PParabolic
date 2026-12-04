/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicIntegral
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicPowers
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicSeries
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Function
namespace Wiener.Necessity
/-- Summation of the ACTUAL original-gradient level integrals, using the
proved cover, zero-level endpoint and both strict geometric tails. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_dyadic_integral_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (w : α → ℝ) (hw : AEStronglyMeasurable w μ) (hnw : ∀ᵐ y ∂μ, 0 ≤ w y)
    (g : α → PParabolic.HilbertVec n) (hi : Integrable (fun y => ‖g y‖^(p.val-1)) μ)
    (hz : ∀ᵐ y ∂μ, w y=0 → g y=0)
    (L H M D k0 : ℝ) (hL : 0 ≤ L) (_hH : 0 ≤ H) (hM : 0 < M) (hD : 0 < D) (hk0 : 0 < k0)
    (hlow : ∀ k : ℝ, 0 < k →
      (∫ y in {y | k < w y ∧ w y ≤ 2*k}, ‖g y‖^(p.val-1) ∂μ) ≤
        L*M*D^(1/p.val)*k^((p.val-2)/p.val))
    (hhigh : ∀ k : ℝ, 0 < k →
      (∫ y in {y | k < w y ∧ w y ≤ 2*k}, ‖g y‖^(p.val-1) ∂μ) ≤
        H*M^(1+1/(n:ℝ))*k^(-1/(n:ℝ))) :
    (∫ y, ‖g y‖^(p.val-1) ∂μ) ≤
      (H*M^(1+1/(n:ℝ))*k0^(-1/(n:ℝ)))*(1-(2:ℝ)^(-(1/(n:ℝ))))⁻¹ +
      (L*M*D^(1/p.val)*k0^((p.val-2)/p.val))*(1-(2:ℝ)^(-((p.val-2)/p.val)))⁻¹ := by
  obtain ⟨ha,hb,hr1,hr1lt,hr2,hr2lt,hs1,hs2⟩ := PParabolic.Regularity.Internal.Necessity.forced_flux_geometric_tails n hn p hp
  have hh := (PParabolic.Regularity.Internal.Necessity.forced_dyadic_integral_hasSum μ p w hw hnw g hi hz k0 hk0).nat_add_neg_add_one
  have hbase : 0 ≤ L*M*D^(1/p.val)*k0^((p.val-2)/p.val) := by positivity
  apply hasSum_le _ hh ((hs2.mul_left (H*M^(1+1/(n:ℝ))*k0^(-1/(n:ℝ)))).add
    (hs1.mul_left (L*M*D^(1/p.val)*k0^((p.val-2)/p.val))))
  intro j
  have hhi := hhigh (k0*(2:ℝ)^(j:ℤ)) (mul_pos hk0 (zpow_pos (by norm_num) _))
  have hlo := hlow (k0*(2:ℝ)^(-((j:ℤ)+1))) (mul_pos hk0 (zpow_pos (by norm_num) _))
  simp only [neg_div] at hhi
  rw [(PParabolic.Regularity.Internal.Necessity.forced_dyadic_height_powers k0 (1/(n:ℝ)) hk0 j).1] at hhi
  rw [(PParabolic.Regularity.Internal.Necessity.forced_dyadic_height_powers k0 ((p.val-2)/p.val) hk0 j).2] at hlo
  have hhi' : (∫ y in {y | k0*(2:ℝ)^(j:ℤ) < w y ∧ w y ≤ 2*(k0*(2:ℝ)^(j:ℤ))},
      ‖g y‖^(p.val-1) ∂μ) ≤
      (H*M^(1+1/(n:ℝ))*k0^(-1/(n:ℝ)))*((2:ℝ)^(-(1/(n:ℝ))))^j := by
    convert hhi using 1
    simp only [neg_div]
    ring
  have hlo' : (∫ y in {y | k0*(2:ℝ)^(-((j:ℤ)+1)) < w y ∧ w y ≤ 2*(k0*(2:ℝ)^(-((j:ℤ)+1)))},
      ‖g y‖^(p.val-1) ∂μ) ≤
      (L*M*D^(1/p.val)*k0^((p.val-2)/p.val))*((2:ℝ)^(-((p.val-2)/p.val)))^j := by
    apply hlo.trans
    calc
      _ = (L*M*D^(1/p.val)*k0^((p.val-2)/p.val))*((2:ℝ)^(-((p.val-2)/p.val)))^(j+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr1.le hr1lt.le (Nat.le_succ j)) hbase
  exact add_le_add hhi' hlo'
end Wiener.Necessity
