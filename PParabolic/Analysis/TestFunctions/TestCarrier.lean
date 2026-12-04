/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.SmoothTest
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! Restriction and zero extension for the actual smooth and continuous test carriers. -/

public section

open Set Function
open scoped CompactlySupported

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}

/-- Restriction of a literal ambient smooth test to its intrinsic continuous compact test. -/
@[expose] def _root_.PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ : PParabolic.Analysis.smoothTestSubmodule U) : C_c(U, ℝ) where
  toFun z := φ.val z.val
  continuous_toFun := φ.property.1.continuous.comp continuous_subtype_val
  hasCompactSupport' := by
    have hpre : IsCompact (Subtype.val ⁻¹' tsupport φ.val : Set U) :=
      (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage'
        φ.property.2.1 (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
          φ.property.2.2)
    exact hpre.of_isClosed_subset isClosed_closure
      (tsupport_comp_subset_preimage φ.val continuous_subtype_val)

@[simp] theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest_apply (φ : PParabolic.Analysis.smoothTestSubmodule U) (z : U) :
    PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ z = φ.val z.val := rfl

/-- Zero extension of an intrinsic continuous compact test. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest (hU : IsOpen U) (f : C_c(U, ℝ)) :
    C_c(PParabolic.Space n × ℝ, ℝ) where
  toFun := Subtype.val.extend f 0
  continuous_toFun := f.hasCompactSupport.continuous_extend_zero hU f.continuous
  hasCompactSupport' := f.hasCompactSupport.extend_zero continuous_subtype_val

@[simp] theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply (hU : IsOpen U) (f : C_c(U, ℝ)) (z : U) :
    PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f z.val = f z :=
  congrFun (Function.extend_comp Subtype.val_injective f 0) z

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest (hU : IsOpen U) (f : C_c(U, ℝ)) :
    tsupport (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f) = Subtype.val '' tsupport f :=
  f.hasCompactSupport.tsupport_extend_zero continuous_subtype_val Subtype.val_injective

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest_subset (hU : IsOpen U) (f : C_c(U, ℝ)) :
    tsupport (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f) ⊆ U := by
  rw [PParabolic.Analysis.Internal.PotentialTheory.tsupport_extendContinuousTest]
  exact Subtype.coe_image_subset U _

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem (hU : IsOpen U) (f : C_c(U, ℝ))
    (x : PParabolic.Space n × ℝ) (hx : x ∈ U) : PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f x = f ⟨x, hx⟩ :=
  PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply hU f ⟨x, hx⟩

end Wiener.PotentialTheory
