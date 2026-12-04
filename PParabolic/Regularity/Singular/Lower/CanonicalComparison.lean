/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Lower.CanonicalOrder
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

private theorem canonical_regularization_order
    {n : ℕ} (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (u v : PParabolic.Space n × ℝ → EReal) (hu : Measurable u) (hv : Measurable v)
    (g : PParabolic.Space n × ℝ → ℝ) (hg : ContinuousOn g O) :
    ((u ≤ᵐ[volume.restrict O] v) → ∀ z : O, PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O u z ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O v z) ∧
    (∀ z : O, PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O (fun y => (g y : EReal)) z = (g z : EReal)) ∧
    ((∀ z : O, u z = PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower O u z) →
      (((fun y => (g y : EReal)) ≤ᵐ[volume.restrict O] u) →
        ∀ z : O, (g z : EReal) ≤ u z) ∧
      ((u ≤ᵐ[volume.restrict O] (fun y => (g y : EReal))) →
        ∀ z : O, u z ≤ (g z : EReal))) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.essentialLower_order_and_continuous_barriers O hO u v hu hv g hg

private theorem full_past_essential_lower_sandwich {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (hD : IsOpen D) (u : PParabolic.Space n × ℝ → ℝ) (z : D)
    (hu : LowerSemicontinuousOn u D)
    (hbound : ∃ (s : Set (PParabolic.Space n × ℝ)) (M : ℝ),
      s ∈ 𝓝 z.val ∧ ∀ y ∈ s ∩ D, |u y| ≤ M) :
    ∃ l : ℝ, PParabolic.pastEssLiminf D u z = (l : EReal) ∧
      (u z.val : EReal) ≤ PParabolic.essLiminf D u z ∧
      PParabolic.essLiminf D u z ≤ (l : EReal) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonical_easy_sandwich D hD u z hu hbound

end Wiener.LocalEnergy.Singular.Lower
