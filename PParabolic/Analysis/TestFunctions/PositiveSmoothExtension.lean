/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.PositiveSmoothLimits
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! The unique positive extension of an algebraic positive smooth-test functional. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
  (T : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
  (hT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ x, 0 ≤ φ.val x) → 0 ≤ T φ)
  (hU : IsOpen U)

include hT hU

/-- There is exactly one scalar value compatible with every compactly supported smooth
approximation of a given continuous compact test. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.existsUnique_extension_value (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) :
    ∃! l : ℝ, ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K → K ⊆ U →
      ∀ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U, (∀ j, tsupport (φ j).val ⊆ K) →
        Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 f.val) →
          Tendsto (fun j ↦ T (φ j)) atTop (𝓝 l) := by
  obtain ⟨K, φ, hK, hKU, hφK, hφ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_common_support_sequence hU f
  obtain ⟨l, hl⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_scalar_limit T hT hU hK hKU φ hφK hφ
  refine ⟨l, ?_, ?_⟩
  · intro L hL hLU ψ hψL hψ
    have hdiff := PParabolic.Analysis.Internal.PotentialTheory.tendsto_sub_zero_of_common_limit T hT hU hK hKU hL hLU φ ψ hφK hψL hφ hψ
    simpa only [sub_sub_cancel, sub_zero] using hl.sub hdiff
  · intro l' hl'
    exact tendsto_nhds_unique (hl' K hK hKU φ hφK hφ) hl

/-- The uniquely determined extension value, defined only after its complete well-definedness
and independence of approximating sequence have been proved. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.PotentialTheory.extensionValue (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) : ℝ :=
  (PParabolic.Analysis.Internal.PotentialTheory.existsUnique_extension_value T hT hU f).choose

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U) (hφK : ∀ j, tsupport (φ j).val ⊆ K)
    (hφ : Tendsto (fun j ↦ PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j)) atTop (𝓝 f.val)) :
    Tendsto (fun j ↦ T (φ j)) atTop (𝓝 (PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU f)) :=
  (PParabolic.Analysis.Internal.PotentialTheory.existsUnique_extension_value T hT hU f).choose_spec.1 K hK hKU φ hφK hφ

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.extensionValue_add (f g : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) :
    PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU (f + g) =
      PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU f + PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU g := by
  obtain ⟨K, φ, hK, hKU, hφK, hφ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_common_support_sequence hU f
  obtain ⟨L, ψ, hL, hLU, hψL, hψ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_common_support_sequence hU g
  have hsum := PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU (f + g) (hK.union hL) (union_subset hKU hLU)
    (fun j ↦ φ j + ψ j)
    (fun j ↦ (tsupport_add _ _).trans (union_subset_union (hφK j) (hψL j)))
    (by simpa only [map_add, Submodule.coe_add] using hφ.add hψ)
  have hvalues := (PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU f hK hKU φ hφK hφ).add
    (PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU g hL hLU ψ hψL hψ)
  exact tendsto_nhds_unique (by simpa only [map_add] using hsum) hvalues

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.extensionValue_smul (c : ℝ) (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) :
    PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU (c • f) = c * PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU f := by
  obtain ⟨K, φ, hK, hKU, hφK, hφ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_common_support_sequence hU f
  have hsmul := PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU (c • f) hK hKU (fun j ↦ c • φ j)
    (fun j ↦ (tsupport_smul_subset_right (fun _ ↦ c) _).trans (hφK j))
    (by simpa only [map_smul, SetLike.val_smul] using hφ.const_smul c)
  have hvalues := (PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU f hK hKU φ hφK hφ).const_mul c
  exact tendsto_nhds_unique (by simpa only [map_smul, smul_eq_mul] using hsmul) hvalues

/-- Agreement with every original literal smooth test, using its constant approximation. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.extensionValue_smooth (φ : PParabolic.Analysis.smoothTestSubmodule U) :
    PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest φ) = T φ := by
  have hlim := PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest φ)
    φ.property.2.1 φ.property.2.2 (fun _ ↦ φ) (fun _ ↦ subset_rfl) tendsto_const_nhds
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.extensionValue_nonneg (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) (hf : ∀ x, 0 ≤ f.val x) :
    0 ≤ PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU f := by
  obtain ⟨K, φ, hK, hKU, hφK, hφ0, hφ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_nonneg_common_support_sequence hU f hf
  exact ge_of_tendsto (PParabolic.Analysis.Internal.PotentialTheory.tendsto_extensionValue T hT hU f hK hKU φ hφK hφ)
    (Eventually.of_forall (fun j ↦ hT (φ j) (hφ0 j)))

/-- The algebraic linear extension on continuous compact tests; no global norm bound is assumed. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.PotentialTheory.extensionLinear : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U →ₗ[ℝ] ℝ where
  toFun := PParabolic.Analysis.Internal.PotentialTheory.extensionValue T hT hU
  map_add' := PParabolic.Analysis.Internal.PotentialTheory.extensionValue_add T hT hU
  map_smul' c f := PParabolic.Analysis.Internal.PotentialTheory.extensionValue_smul T hT hU c f

end Wiener.PotentialTheory
