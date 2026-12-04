/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.CompactCapacityHeightConsistency
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity
open scoped ENNReal

/-- Set inclusion and height increase give monotonicity of the compact
capacity. -/
theorem _root_.PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n) (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hsub : K ⊆ d.compactSet) :
    let dK : PParabolic.CapacityDatum n := { d with compactSet := K, isCompact := hK, subset := hsub.trans d.subset }
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d ∧
    ∀ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), a₁ ≤ a₂ →
      let dA₁ : PParabolic.CapacityDatum n := { d with height := a₁, height_pos := ha₁ }
      let dA₂ : PParabolic.CapacityDatum n := { d with height := a₂, height_pos := ha₂ }
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂).toReal := by
  classical
  dsimp only
  let dK : PParabolic.CapacityDatum n := { d with compactSet := K, isCompact := hK, subset := hsub.trans d.subset }
  have h1 := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p hp dK
  have h2 := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p hp d
  dsimp only at h1 h2
  rcases h1 with ⟨μ1, _, _, _, _, hmem1, _, _, _, _, _, hcap1, _⟩
  rcases h2 with ⟨μ2, _, _, _, _, _, hupper2, _, _, _, _, hcap2, _⟩
  have hupper : μ1 (Subtype.val ⁻¹' d.compactSet) ≤
      μ2 (Subtype.val ⁻¹' d.compactSet) := by
    apply hupper2 μ1
    rcases hmem1 with ⟨hloc, hreg, hsupp, u, G, hbound, hlocal, hG, hsource, hinit, htrace⟩
    refine ⟨hloc, hreg, ?_, u, G, hbound, hlocal, hG, hsource, hinit, htrace⟩
    intro z hz
    exact hsub (hsupp hz)
  constructor
  · calc
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK = μ1 (Subtype.val ⁻¹' K) := hcap1
      _ ≤ μ1 (Subtype.val ⁻¹' d.compactSet) := measure_mono (Set.preimage_mono hsub)
      _ ≤ μ2 (Subtype.val ⁻¹' d.compactSet) := hupper
      _ = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d := hcap2.symm
  · intro a₁ a₂ ha₁ ha₂ ha
    have h := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_monotonicity hn p hp d a₁ a₂ ha₁ ha₂ ha
    exact ⟨h.1, h.2.1⟩

end Wiener.Necessity
