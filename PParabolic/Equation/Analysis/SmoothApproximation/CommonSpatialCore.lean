/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Analysis.SmoothApproximation.RawTripleSelection
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.Equation.Internal.exists_common_compact_of_capped_spatial_simple_function
    {α : Type*} [MeasurableSpace α] {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (M : ℝ) (nonneg : Bool)
    (s : SimpleFunc α ((Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) ×
      Lp ℝ 1 (volume.restrict D)))
    (hs : ∀ t, s t ∈ PParabolic.Equation.Internal.cappedSpatialSmoothTriples p D M nonneg) :
    ∃ (K : Set (PParabolic.Space n)) (a : {z // z ∈ s.range} → PParabolic.Space n → ℝ),
      IsCompact K ∧ K ⊆ D ∧
      ∀ z : {z // z ∈ s.range},
        ContDiff ℝ (⊤ : ℕ∞) (a z) ∧ HasCompactSupport (a z) ∧ tsupport (a z) ⊆ K ∧
        (∀ x, |a z x| ≤ M) ∧ (nonneg = true → ∀ x, 0 ≤ a z x) ∧
        (z.val.1.1 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] a z ∧
        (z.val.1.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] PParabolic.FunctionSpaces.smoothSpatialGradient (a z) ∧
        (z.val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] a z := by
  classical
  have hvalues (z : {z // z ∈ s.range}) : z.val ∈ PParabolic.Equation.Internal.cappedSpatialSmoothTriples p D M nonneg := by
    obtain ⟨t,ht⟩ := SimpleFunc.mem_range.mp z.property
    rw [← ht]
    exact hs t
  have hw (z : {z // z ∈ s.range}) := (hvalues z).1
  choose a ha hc hsD hcap hpos hv hg using hw
  let K := ⋃ z : {z // z ∈ s.range}, tsupport (a z)
  have hK : IsCompact K := isCompact_iUnion (fun z => (hc z).isCompact)
  have hKD : K ⊆ D := iUnion_subset hsD
  refine ⟨K,a,hK,hKD,?_⟩
  intro z
  exact ⟨ha z,hc z,subset_iUnion (fun z => tsupport (a z)) z,hcap z,hpos z,hv z,hg z,
    (hvalues z).2.trans (hv z)⟩

end Wiener
end
