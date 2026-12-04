/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.Argument.CutoffProduct
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! Exact source cutoff family for the resolutivity construction. -/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Wiener.Resolutivity

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.exists_resolutivity_cutoff_family {n : ℕ} {Θ Q : Set (PParabolic.Space n × ℝ)}
    (hΘ : IsOpen Θ) (hΘQ : Θ ⊆ Q) :
    ∃ K : ℕ → Set (PParabolic.Space n × ℝ), ∃ η : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ ρ : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, IsCompact (K j) ∧ K j ⊆ Θ) ∧ Monotone K ∧
      (∀ E, IsCompact E → E ⊆ Θ → ∃ j, E ⊆ interior (K j)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (η j) ∧ HasCompactSupport (η j) ∧
        tsupport (η j) ⊆ Θ ∧ (∀ z, η j z ∈ Icc 0 1) ∧
        ∀ᶠ z in 𝓝ˢ (K j), η j z = 1) ∧
      (∀ j, ρ j = (fun z => 1 - ∏ i ∈ Finset.range j, (1 - η i z)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ρ j) ∧ HasCompactSupport (ρ j) ∧
        tsupport (ρ j) ⊆ Θ ∧ (∀ z, ρ j z ∈ Icc 0 1)) ∧
      Monotone ρ ∧
      (∀ E, IsCompact E → E ⊆ Θ → ∃ j, ∀ᶠ z in 𝓝ˢ E,
        ∀ m, j ≤ m → ρ m z = 1) ∧
      (∀ j, tsupport (ρ j) ⊆ Q) :=
  PParabolic.Regularity.Internal.Resolutivity.exists_source_cutoff_products hΘ hΘQ

end Wiener.Resolutivity
