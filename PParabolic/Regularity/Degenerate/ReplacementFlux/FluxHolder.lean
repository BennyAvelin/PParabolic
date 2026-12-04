/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.HolderRoots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.Necessity

/-- Exact cancellation in the source's positive-regularized Holder densities.
The gradient may be zero; only the ACTUAL regularized state/time are positive. -/
private theorem homogeneous_flux_density_factor (p : PParabolic.Exponent) (hp : 2 < p.val)
    (v t g : ℝ) (hv : 0 < v) (ht : 0 < t) (hg : 0 ≤ g) :
    let beta := (p.val-2)/(2*(p.val-1))
    let gamma := 1/(2*(p.val-1))
    (v^(p.val/2)*t^(-(1:ℝ)/2))^(1/p.val)*
      (v^(beta-1)*g^p.val*t^gamma)^(1/p.conjugate) = g^(p.val-1) := by
  dsimp only
  let beta := (p.val-2)/(2*(p.val-1))
  let gamma := 1/(2*(p.val-1))
  have h1 : p.val-1 ≠ 0 := by linarith
  have hp0 := p.pos.ne'
  have es : (p.val/2)*(1/p.val)+(beta-1)*(1/p.conjugate) = 0 := by
    dsimp only [beta,PParabolic.Exponent.conjugate]
    field_simp [h1,hp0]
    ring
  have et : (-(1:ℝ)/2)*(1/p.val)+gamma*(1/p.conjugate) = 0 := by
    dsimp only [gamma,PParabolic.Exponent.conjugate]
    field_simp [h1,hp0]
    ring
  have eg : p.val*(1/p.conjugate) = p.val-1 := by
    dsimp only [PParabolic.Exponent.conjugate]
    field_simp [h1,hp0]
  rw [Real.mul_rpow (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg ht.le _),
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg hg _)) (Real.rpow_nonneg ht.le _),
    Real.mul_rpow (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg hg _)]
  simp only [← Real.rpow_mul hv.le,← Real.rpow_mul ht.le,← Real.rpow_mul hg]
  calc
    _ = (v^((p.val/2)*(1/p.val))*v^((beta-1)*(1/p.conjugate)))*
        (t^((-(1:ℝ)/2)*(1/p.val))*t^(gamma*(1/p.conjugate)))*g^(p.val*(1/p.conjugate)) := by ring
    _ = _ := by rw [← Real.rpow_add hv,← Real.rpow_add ht,es,et,eg,Real.rpow_zero,Real.rpow_zero,one_mul,one_mul]

/-- Analytic Holder controls the ORIGINAL gradient flux from the actual two
source moment densities. Both integrable roots and the flux membership follow. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integral_flux_of_power_moments {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (v t g : α → ℝ) (hv : ∀ᵐ x ∂μ, 0 < v x) (ht : ∀ᵐ x ∂μ, 0 < t x)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hA : Integrable (fun x => (v x)^(p.val/2)*(t x)^(-(1:ℝ)/2)) μ)
    (hB : Integrable (fun x => (v x)^((p.val-2)/(2*(p.val-1))-1)*(g x)^p.val*(t x)^(1/(2*(p.val-1)))) μ) :
    Integrable (fun x => (g x)^(p.val-1)) μ ∧
      (∫ x, (g x)^(p.val-1) ∂μ) ≤
        (∫ x, (v x)^(p.val/2)*(t x)^(-(1:ℝ)/2) ∂μ)^(1/p.val)*
        (∫ x, (v x)^((p.val-2)/(2*(p.val-1))-1)*(g x)^p.val*(t x)^(1/(2*(p.val-1))) ∂μ)^((p.val-1)/p.val) := by
  have hnA : ∀ᵐ x ∂μ, 0 ≤ (v x)^(p.val/2)*(t x)^(-(1:ℝ)/2) := by
    filter_upwards [hv,ht] with x hx htx
    exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg htx.le _)
  have hnB : ∀ᵐ x ∂μ, 0 ≤ (v x)^((p.val-2)/(2*(p.val-1))-1)*(g x)^p.val*(t x)^(1/(2*(p.val-1))) := by
    filter_upwards [hv,ht,hg] with x hx htx hgx
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hgx _)) (Real.rpow_nonneg htx.le _)
  obtain ⟨hi,H⟩ := PParabolic.Regularity.Internal.Necessity.integral_holder_roots μ p hA hB hnA hnB
  have he : (fun x => ((v x)^(p.val/2)*(t x)^(-(1:ℝ)/2))^(1/p.val)*
      ((v x)^((p.val-2)/(2*(p.val-1))-1)*(g x)^p.val*(t x)^(1/(2*(p.val-1))))^(1/p.conjugate))
      =ᵐ[μ] (fun x => (g x)^(p.val-1)) := by
    filter_upwards [hv,ht,hg] with x hx htx hgx
    exact Wiener.Necessity.homogeneous_flux_density_factor p hp (v x) (t x) (g x) hx htx hgx
  have hq : 1/p.conjugate = (p.val-1)/p.val := by
    dsimp only [PParabolic.Exponent.conjugate]
    field_simp [p.pos.ne',(sub_pos.mpr p.one_lt).ne']
  rw [integral_congr_ae he,hq] at H
  exact ⟨hi.congr he,H⟩
end Wiener.Necessity
