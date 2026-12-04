/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.LowerPerronPastShift
public import PParabolic.Perron.LowerPerronPastFutureExtension
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter Wiener Wiener.Comparison
open scoped Topology

/-- Restricting the lower Perron envelope to the negative-time part. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.lower_perron_past_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (hDne : (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ).Nonempty) (g : ContinuousMap (closure Θ) ℝ) :
    let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
    let fΘ : ContinuousMap (frontier Θ) ℝ :=
      ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun ζ => frontier_subset_closure ζ.property))⟩
    let fD : ContinuousMap (frontier D) ℝ :=
      ⟨fun ζ => g ⟨ζ.1, (closure_mono (show D ⊆ Θ from inter_subset_left))
          (frontier_subset_closure ζ.property)⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun ζ => (closure_mono (show D ⊆ Θ from inter_subset_left))
            (frontier_subset_closure ζ.property)))⟩
    ∀ z ∈ D, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ fΘ z = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D fD z := by
  have hΘne : Θ.Nonempty := by
    obtain ⟨z,hz⟩ := hDne
    exact ⟨z,hz.1⟩
  obtain ⟨_m,_M,_hmin,_hmax,_hshift,hforward⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.lower_perron_past_shift_source hn p hp Θ hΘne hΘ hΘbdd g
  obtain ⟨_m',_M',_hmin',_hmax',_hext,hback⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.lower_perron_past_future_extension_source hn p hp Θ hΘne hΘ hΘbdd g
  dsimp only
  intro z hz
  exact le_antisymm (hforward z hz) (hback z hz)

end Wiener.PotentialTheory
end
