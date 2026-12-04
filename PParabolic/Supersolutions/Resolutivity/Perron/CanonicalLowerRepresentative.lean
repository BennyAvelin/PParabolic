/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Supersolutions.Resolutivity.Perron.CanonicalRepresentativeIdentification
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron


public section
noncomputable section

open MeasureTheory Set Wiener
open scoped Topology ENNReal

namespace Wiener.Resolutivity.Perron

/-- For a locally essentially bounded weak supersolution `u`, the canonical lower
representative equals the full-neighborhood essential lower limit of `u`, is finite,
is lower semicontinuous, and agrees with `u` almost everywhere. -/
theorem _root_.PParabolic.Supersolutions.Internal.Resolutivity.Perron.canonical_lower_representative_D6 {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (_hmeas : Measurable u)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hloc : ∀ z : U, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ z.val ∈ O ∧ O ⊆ U ∧
      ∃ M : ℝ, ∀ᵐ y ∂volume.restrict O, |u y| ≤ M) :
    (∀ z : U, PParabolic.essLiminf U u z =
      ⨆ s : Set (PParabolic.Space n × ℝ), ⨆ _hs : s ∈ 𝓝 z.val,
        essInf (fun y => (u y : EReal)) ((volume.restrict U).restrict s)) ∧
    (∀ z : U,
      PParabolic.essLiminf U u z ≠ ⊥ ∧
        PParabolic.essLiminf U u z ≠ ⊤) ∧
    LowerSemicontinuous (fun z : U =>
      (PParabolic.essLiminf U u z).toReal) ∧
    (∀ᵐ y ∂volume.restrict U, ∀ hy : y ∈ U,
      (PParabolic.essLiminf U u ⟨y,hy⟩).toReal = u y) := by
  have hsource := PParabolic.Supersolutions.Internal.Resolutivity.Perron.canonical_representative_identification_all_dimensions
    hn p U hU u hu hloc
  rcases hsource with ⟨hfinite, hlsc, hae, _, _⟩
  exact ⟨by
    intro z
    rfl, hfinite, hlsc, hae⟩

end Wiener.Resolutivity.Perron
