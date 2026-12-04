/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Output
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The pointwise monotonicity product for the same fixed shift. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_sub_mul_nonnegative {α : Type*} (epsilon : ℝ) (he : 0 < epsilon)
    (h : α → ℝ) (x : α) (hh : 0 ≤ h x) (psi a b : ℝ) :
    0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x (a - psi) -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x (b - psi)) * (a - b) := by
  have hm : Monotone (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_monotone he hh
  by_cases hab : a ≤ b
  · have harg : a - psi ≤ b - psi := sub_le_sub_right hab psi
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm harg)) (sub_nonpos.mpr hab)
  · have hba : b ≤ a := le_of_not_ge hab
    have harg : b - psi ≤ a - psi := sub_le_sub_right hba psi
    exact mul_nonneg (sub_nonneg.mpr (hm harg)) (sub_nonneg.mpr hba)

/-- The source pointwise product has a nonnegative product-space integral. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_integral_nonnegative {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent) (epsilon : ℝ) (he : 0 < epsilon)
    (h psi : α → ℝ) (hh : MemLp h ∞ μ) (hpsi : AEStronglyMeasurable psi μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ h x) (u v : Lp ℝ p.q μ) :
    0 ≤ ∫ x, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi u -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi v) x * (u - v) x ∂μ := by
  apply integral_nonneg_of_ae
  filter_upwards [hnonneg,
    Lp.coeFn_sub (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi u)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual p epsilon he h psi hh hpsi v),
    Lp.coeFn_sub u v, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi u,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputDual_ae p epsilon he h psi hh hpsi v] with x hx hg hu hgu hgv
  simp only [Pi.sub_apply] at hg hu
  rw [hg, hu, hgu, hgv]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_sub_mul_nonnegative epsilon he h x hx (psi x) (u x) (v x)
end Wiener.Resolutivity.Obstacle
end
