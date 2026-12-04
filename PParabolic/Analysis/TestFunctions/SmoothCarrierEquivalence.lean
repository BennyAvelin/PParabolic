/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.UniformTestCarrier
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! Intrinsic smooth compact tests and their ambient zero extensions.

On an open Euclidean set, smoothness means `ContDiffOn` in the identity chart. An intrinsic
function is evaluated in that chart using its zero extension; the smoothness condition is
imposed only on U. Global smoothness across the complement is proved from compact support.
-/

public section

open Set Filter Function
open scoped Topology ContDiff CompactlySupported

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}

/-- Smoothness only on U and intrinsic compact support imply global smoothness of zero extension. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.contDiff_extendContinuousTest (hU : IsOpen U) (f : C_c(U, ℝ))
    (hf : ContDiffOn ℝ ∞ (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f) U) :
    ContDiff ℝ ∞ (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hf x hx).contDiffAt (hU.mem_nhds hx)
  · have hxK : x ∉ tsupport (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f) :=
      fun h ↦ hx (PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU f h)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxK] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

/-- Intrinsic Cc-infinity on the open Euclidean set, with smoothness tested only on that set. -/
@[expose] def _root_.PParabolic.Analysis.Internal.PotentialTheory.intrinsicSmoothTestSubmodule (hU : IsOpen U) : Submodule ℝ C_c(U, ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f) U}
  zero_mem' := by
    apply contDiffOn_const.congr
    intro x hx
    rw [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU _ x hx]
    rfl
  add_mem' := by
    intro f g hf hg
    apply (hf.add hg).congr
    intro x hx
    simp only [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU _ x hx,
      CompactlySupportedContinuousMap.add_apply]
  smul_mem' := by
    intro c f hf
    apply (hf.const_smul c).congr
    intro x hx
    simp only [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU _ x hx,
      CompactlySupportedContinuousMap.smul_apply]

/-- Restriction into the intrinsic smooth carrier. -/
@[expose] def _root_.PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTestLinear (hU : IsOpen U) :
    PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] PParabolic.Analysis.Internal.PotentialTheory.intrinsicSmoothTestSubmodule hU where
  toFun φ := ⟨PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ, φ.property.1.contDiffOn.congr (by
    intro x hx
    exact PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU _ x hx)⟩
  map_add' _ _ := by apply Subtype.ext; ext z; rfl
  map_smul' _ _ := by apply Subtype.ext; ext z; rfl

/-- Global smooth zero extension from the intrinsic smooth carrier. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.PotentialTheory.extendSmoothTestLinear (hU : IsOpen U) :
    PParabolic.Analysis.Internal.PotentialTheory.intrinsicSmoothTestSubmodule hU →ₗ[ℝ] PParabolic.Analysis.smoothTestSubmodule U where
  toFun f := ⟨PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f.val,
    PParabolic.Analysis.Internal.PotentialTheory.contDiff_extendContinuousTest hU f.val f.property,
    (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f.val).hasCompactSupport,
    PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU f.val⟩
  map_add' f g := by
    apply Subtype.ext
    exact congrArg (fun g : BoundedContinuousFunction (PParabolic.Space n × ℝ) ℝ ↦ (g : (PParabolic.Space n × ℝ) → ℝ))
      (congrArg Subtype.val ((PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU).map_add f.val g.val))
  map_smul' c f := by
    apply Subtype.ext
    exact congrArg (fun g : BoundedContinuousFunction (PParabolic.Space n × ℝ) ℝ ↦ (g : (PParabolic.Space n × ℝ) → ℝ))
      (congrArg Subtype.val ((PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU).map_smul c f.val))

/-- Restriction and zero extension are mutually inverse real linear maps on the full source
smooth carriers. There is no global smoothness assumption on the intrinsic input. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.PotentialTheory.smoothTestLinearEquiv (hU : IsOpen U) :
    PParabolic.Analysis.smoothTestSubmodule U ≃ₗ[ℝ] PParabolic.Analysis.Internal.PotentialTheory.intrinsicSmoothTestSubmodule hU where
  __ := PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTestLinear hU
  invFun := PParabolic.Analysis.Internal.PotentialTheory.extendSmoothTestLinear hU
  left_inv φ := by
    apply Subtype.ext
    exact congrArg (fun g : BoundedContinuousFunction (PParabolic.Space n × ℝ) ℝ ↦ (g : (PParabolic.Space n × ℝ) → ℝ))
      (congrArg Subtype.val (PParabolic.Analysis.Internal.PotentialTheory.extend_restrictSmoothTest hU φ))
  right_inv f := by
    apply Subtype.ext
    ext z
    exact PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply hU f.val z

private theorem extendSmoothTest_tsupport (hU : IsOpen U) (f : PParabolic.Analysis.Internal.PotentialTheory.intrinsicSmoothTestSubmodule hU) :
    tsupport (PParabolic.Analysis.Internal.PotentialTheory.extendSmoothTestLinear hU f).val = Subtype.val '' tsupport f.val :=
  PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest hU f.val

/-- The relative support of restriction has exactly the original ambient support as image. -/
private theorem restrictSmoothTest_tsupport (hU : IsOpen U) (φ : PParabolic.Analysis.smoothTestSubmodule U) :
    Subtype.val '' tsupport (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) = tsupport φ.val := by
  rw [← PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest hU (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ)]
  exact congrArg (fun f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U ↦ tsupport f.val)
    (PParabolic.Analysis.Internal.PotentialTheory.extend_restrictSmoothTest hU φ)

/-- Pointwise order on U is exactly pointwise order between the ambient smooth tests. -/
private theorem smoothTest_restrict_le_iff (hU : IsOpen U) (φ ψ : PParabolic.Analysis.smoothTestSubmodule U) :
    (∀ z : U, (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTestLinear hU φ).val z ≤
      (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTestLinear hU ψ).val z) ↔ ∀ x, φ.val x ≤ ψ.val x := by
  constructor
  · intro h x
    by_cases hx : x ∈ U
    · exact h ⟨x, hx⟩
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.property.2.2 h)),
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ψ.property.2.2 h))]
  · exact fun h z ↦ h z.val

end Wiener.PotentialTheory
