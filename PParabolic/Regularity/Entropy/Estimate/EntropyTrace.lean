/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Calculus.Scalar
public import PParabolic.Regularity.Entropy.Estimate.MassConversion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Bottom trace passage for the actual source entropy, including its mass comparison. -/

public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace Wiener.LocalEnergy.Entropy.Estimate

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Assuming eventual nonnegativity `hnonneg` and L¹ convergence `htrace`, the
weighted source entropy converges; the entropy equals its source integral on
nonnegative states. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tendsto_actual_entropy_of_L1 {l : Filter ι} [NeBot l]
    {e : ℝ} (he : 0 ≤ e) {q : X → ℝ}
    (hq : AEStronglyMeasurable q μ) (hq1 : ∀ᵐ x ∂μ, |q x| ≤ 1)
    {u : ι → X → ℝ} {u0 : X → ℝ} (hu0 : Integrable u0 μ)
    (hu : ∀ᶠ i in l, Integrable (u i) μ)
    (hnonneg : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ u i x)
    (htrace : Tendsto (fun i => ∫ x, |u i x - u0 x| ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, q x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u i x) ∂μ) l
      (𝓝 (∫ x, q x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u0 x) ∂μ)) :=
  PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tendsto_integral_weighted_entropy_of_L1 (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_entropy e) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_zero e)
    (fun _ _ ha hb => PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_entropy_sub_le he ha hb) hq hq1 hu0 hu hnonneg htrace

/-- The limiting entropy is the literal source entropy of the initial datum,
and is bounded by its initial mass, rather than by an L2 energy or a height. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.actual_initial_entropy_le_mass {l : Filter ι} [NeBot l]
    {e : ℝ} (he : 0 ≤ e) {q : X → ℝ}
    (hq : AEStronglyMeasurable q μ)
    (hq01 : ∀ᵐ x ∂μ, 0 ≤ q x ∧ q x ≤ 1)
    {u : ι → X → ℝ} {u0 : X → ℝ} (hu0 : Integrable u0 μ)
    (hu : ∀ᶠ i in l, Integrable (u i) μ)
    (hnonneg : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ u i x)
    (htrace : Tendsto (fun i => ∫ x, |u i x - u0 x| ∂μ) l (𝓝 0)) :
    (∫ x, q x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u0 x) ∂μ) ≤ ∫ x, u0 x ∂μ :=
  PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integral_weighted_entropy_le_mass (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_entropy e) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_zero e)
    (fun _ _ ha hb => PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_entropy_sub_le he ha hb)
    (fun _ ha => PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_nonneg he ha) (fun _ ha => PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_le ha)
    hq hq01 hu0 (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.nonneg_of_tendsto_L1 hu0 hu hnonneg htrace)

/-- The linear comparison constant is fixed solely by the entropy parameter,
before the solution, cutoff, plateau set or initial mass. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_actual_entropy_mass_constant [IsFiniteMeasure μ]
    {e : ℝ} (he : 0 < e) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q u : X → ℝ), AEStronglyMeasurable q μ →
        (∀ᵐ x ∂μ, 0 ≤ q x ∧ q x ≤ 1) → Integrable u μ →
        (∀ᵐ x ∂μ, 0 ≤ u x) →
        ∀ (A : Set X), MeasurableSet A → (∀ x ∈ A, q x = 1) →
          (∫ x in A, u x ∂μ) ≤
            2 * (∫ x, q x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u x) ∂μ) + C * μ.real A := by
  obtain ⟨C, hC, hlinear⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.exists_entropy_linear_lower he
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, fun q u hq hq01 hu hu0 A hA hp => ?_⟩
  exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integral_on_plateau_le_entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_entropy e) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_zero e)
    (fun _ _ ha hb => PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_entropy_sub_le he.le ha hb)
    (fun _ ha => PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_nonneg he.le ha) hlinear hq hq01 hu hu0 hA hp

end Wiener.LocalEnergy.Entropy.Estimate
