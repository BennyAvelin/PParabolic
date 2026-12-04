/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.TestCarrier
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! Normed ambient carriers for the common-support extension argument. -/

public section

open Set
open scoped CompactlySupported BoundedContinuousFunction

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}

/-- Ambient continuous compact tests, with the genuine uniform norm. -/
@[expose] def _root_.PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule (U : Set (PParabolic.Space n × ℝ)) :
    Submodule ℝ ((PParabolic.Space n × ℝ) →ᵇ ℝ) where
  carrier := {f | HasCompactSupport f ∧ tsupport f ⊆ U}
  zero_mem' := ⟨HasCompactSupport.zero, by
    change tsupport (fun _ : PParabolic.Space n × ℝ ↦ (0 : ℝ)) ⊆ U
    rw [tsupport_fun_zero]
    exact empty_subset U⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1,
    (tsupport_add _ _).trans (union_subset hf.2 hg.2)⟩
  smul_mem' := fun c f hf ↦ ⟨hf.1.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c) f).trans hf.2⟩

/-- The bounded continuous function attached to a literal ambient smooth test. -/
@[expose] def _root_.PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ((PParabolic.Space n × ℝ) →ᵇ ℝ) where
  toFun φ := (⟨⟨φ.val, φ.property.1.continuous⟩, φ.property.2.1⟩ :
    C_c(PParabolic.Space n × ℝ, ℝ)).toBoundedContinuousFunction
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

@[simp] theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF_apply (φ : PParabolic.Analysis.smoothTestSubmodule U) (x : PParabolic.Space n × ℝ) :
    PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF φ x = φ.val x := rfl

/-- Smooth tests belong to the continuous compact carrier. -/
@[expose] def _root_.PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U :=
  PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF.codRestrict (PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) (fun φ ↦ φ.property.2)

/-- Intrinsic continuous compact tests are zero extended into the ambient normed carrier. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear (hU : IsOpen U) :
    C_c(U, ℝ) →ₗ[ℝ] PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U where
  toFun f := ⟨(PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f).toBoundedContinuousFunction,
    (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f).hasCompactSupport, PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU f⟩
  map_add' f g := by
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ U
    · change PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU (f + g) x =
        PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x + PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU g x
      simp only [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU _ x hx,
        CompactlySupportedContinuousMap.add_apply]
    · have hz (f : C_c(U, ℝ)) : PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU f h))
      change PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU (f + g) x =
        PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x + PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU g x
      rw [hz, hz, hz, zero_add]
  map_smul' c f := by
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ U
    · change PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU (c • f) x = c * PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x
      simp only [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU _ x hx,
        CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
    · have hz (f : C_c(U, ℝ)) : PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU f h))
      change PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU (c • f) x = c * PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x
      rw [hz, hz, mul_zero]

/-- Restriction of ambient continuous compact tests back to U. -/
@[expose] def _root_.PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U →ₗ[ℝ] C_c(U, ℝ) where
  toFun f :=
    { toFun z := f.val z.val
      continuous_toFun := f.val.continuous.comp continuous_subtype_val
      hasCompactSupport' := by
        have hpre : IsCompact (Subtype.val ⁻¹' tsupport f.val : Set U) :=
          Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' f.property.1
            (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using f.property.2)
        exact hpre.of_isClosed_subset isClosed_closure
          (tsupport_comp_subset_preimage f.val continuous_subtype_val) }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

@[simp] theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest_apply (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) (z : U) :
    PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest f z = f.val z.val := rfl

@[simp] theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.restrict_extendContinuousTest (hU : IsOpen U) (f : C_c(U, ℝ)) :
    PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f) = f := by
  ext z
  exact PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply hU f z

@[simp] theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.extend_restrictSmoothTest (hU : IsOpen U) (φ : PParabolic.Analysis.smoothTestSubmodule U) :
    PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) = PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest φ := by
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ U
  · change PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) x = φ.val x
    exact PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) x hx
  · change PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ) x = φ.val x
    rw [image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx (PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU _ h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.property.2.2 h))]

@[simp] theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.extend_restrictContinuousTest (hU : IsOpen U) (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) :
    PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU (PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest f) = f := by
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ U
  · change PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU (PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest f) x = f.val x
    exact PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hU _ x hx
  · change PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU (PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest f) x = f.val x
    rw [image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx (PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset hU _ h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (f.property.2 h))]

/-- The continuous compact carriers are identified by the actual restriction/extension maps. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.PotentialTheory.continuousTestLinearEquiv (hU : IsOpen U) :
    C_c(U, ℝ) ≃ₗ[ℝ] PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U where
  __ := PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU
  invFun := PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest
  left_inv := PParabolic.Analysis.Internal.PotentialTheory.restrict_extendContinuousTest hU
  right_inv := PParabolic.Analysis.Internal.PotentialTheory.extend_restrictContinuousTest hU

/-- Restriction contracts the uniform norm, including when the subtype is empty. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.norm_restrictContinuousTest_le (f : PParabolic.Analysis.Internal.PotentialTheory.continuousTestSubmodule U) :
    ‖(PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest f).toBoundedContinuousFunction‖ ≤ ‖f.val‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
    (fun z ↦ f.val.norm_coe_le_norm z.val)

end Wiener.PotentialTheory
