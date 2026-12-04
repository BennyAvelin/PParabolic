/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
namespace Wiener.Resolutivity.Obstacle

/-- Convert a truncation gradient mask into the corresponding localized flux integral. -/
private theorem c9_flux_mask_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure α) (A B G H Z : α → E) (v : α → ℝ)
    (hZ : ∀ᵐ y ∂μ, Z y = if v y > 0 then G y - H y else 0) :
    (∫ y, inner ℝ (A y - B y) (Z y) ∂μ) =
      ∫ y, (if v y > 0 then inner ℝ (A y - B y) (G y - H y) else 0) ∂μ := by
  apply integral_congr_ae
  filter_upwards [hZ] with y hy
  rw [hy]
  split <;> simp only [inner_zero_right]

/-- Subtract the weak equations after localizing to the same test. -/
private theorem c9_abstract_weak_subtraction {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A B q R h v beta : α → ℝ) (D E : ℝ)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hq : Integrable (fun y => q y * v y) μ)
    (hR : Integrable (fun y => R y * v y) μ)
    (hh : Integrable (fun y => h y * v y) μ)
    (hv : ∀ᵐ y ∂μ, 0 ≤ v y)
    (hs : ∀ᵐ y ∂μ, 0 < v y → -beta y = h y)
    (hres : D + (∫ y, A y ∂μ) = ∫ y, (R y + q y) * v y ∂μ)
    (hpen : (D - E) + (∫ y, B y ∂μ) + (∫ y, beta y * v y ∂μ) =
      ∫ y, q y * v y ∂μ) :
    E + (∫ y, (A y - B y) ∂μ) = ∫ y, (R y - h y) * v y ∂μ := by
  have hsatur : (∫ y, beta y * v y ∂μ) = -(∫ y, h y * v y ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hv, hs] with y hyv hys
    by_cases hy : 0 < v y
    · have h := hys hy
      nlinarith
    · have hzero : v y = 0 := le_antisymm (le_of_not_gt hy) hyv
      simp only [hzero, mul_zero, neg_zero]
  have hsplit : (∫ y, (R y + q y) * v y ∂μ) =
      (∫ y, R y * v y ∂μ) + ∫ y, q y * v y ∂μ := by
    simp_rw [add_mul]
    exact integral_add hR hq
  have hsplit' : (∫ y, (R y - h y) * v y ∂μ) =
      (∫ y, R y * v y ∂μ) - ∫ y, h y * v y ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub hR hh
  rw [hsplit] at hres
  rw [hsatur] at hpen
  rw [integral_sub hA hB, hsplit']
  linarith

/-- Localized energy subtraction with the truncation mask and sign included. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_masked_energy_abstract {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure α) (A B G H Z : α → E) (q R h v beta : α → ℝ) (D energy : ℝ)
    (hA : Integrable (fun y => inner ℝ (A y) (Z y)) μ)
    (hB : Integrable (fun y => inner ℝ (B y) (Z y)) μ)
    (hq : Integrable (fun y => q y * v y) μ)
    (hR : Integrable (fun y => R y * v y) μ)
    (hh : Integrable (fun y => h y * v y) μ)
    (hv : ∀ᵐ y ∂μ, 0 ≤ v y)
    (hs : ∀ᵐ y ∂μ, 0 < v y → -beta y = h y)
    (hRh : ∀ᵐ y ∂μ, R y ≤ h y)
    (hZ : ∀ᵐ y ∂μ, Z y = if v y > 0 then G y - H y else 0)
    (hres : D + (∫ y, inner ℝ (A y) (Z y) ∂μ) =
      ∫ y, (R y + q y) * v y ∂μ)
    (hpen : (D - energy) + (∫ y, inner ℝ (B y) (Z y) ∂μ) +
        (∫ y, beta y * v y ∂μ) = ∫ y, q y * v y ∂μ) :
    energy + (∫ y, (if v y > 0 then inner ℝ (A y - B y) (G y - H y) else 0) ∂μ) =
      (∫ y, (R y - h y) * v y ∂μ) ∧
      (∫ y, (R y - h y) * v y ∂μ) ≤ 0 := by
  have hid := Wiener.Resolutivity.Obstacle.c9_abstract_weak_subtraction μ (fun y => inner ℝ (A y) (Z y))
    (fun y => inner ℝ (B y) (Z y)) q R h v beta D energy
    hA hB hq hR hh hv hs hres hpen
  have hinner : (∫ y, (inner ℝ (A y) (Z y) - inner ℝ (B y) (Z y)) ∂μ) =
      ∫ y, inner ℝ (A y - B y) (Z y) ∂μ := by
    apply integral_congr_ae
    filter_upwards with y
    exact (inner_sub_left (A y) (B y) (Z y)).symm
  rw [hinner, Wiener.Resolutivity.Obstacle.c9_flux_mask_integral μ A B G H Z v hZ] at hid
  refine ⟨hid, ?_⟩
  apply integral_nonpos_of_ae
  filter_upwards [hv, hRh] with y hyv hyr
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyr) hyv

end Wiener.Resolutivity.Obstacle
