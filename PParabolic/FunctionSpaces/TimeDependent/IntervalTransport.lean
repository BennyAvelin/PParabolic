/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
public import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PParabolic.Analysis.BidualTransfer

/-! Bidual surjectivity of the zero-trace Sobolev class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section


set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology


namespace PParabolic.FunctionSpaces.Evolution

/-- The canonical map from the zero-trace Sobolev class into its double dual is surjective. -/
theorem zero_trace_bidual_surjective {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD)) := by
  let S := PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD
  let f : PParabolic.FunctionSpaces.ZeroTraceClass p hD →ₗᵢ[ℝ] S :=
    { toFun := fun v => ⟨PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD v, v.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      norm_map' := by intros; rfl }
  have hsurj : Function.Surjective f := by
    intro v
    refine ⟨⟨v.val.val, v.property⟩, ?_⟩
    rfl
  let e : PParabolic.FunctionSpaces.ZeroTraceClass p hD ≃ₗᵢ[ℝ] S :=
    LinearIsometryEquiv.ofSurjective f hsurj
  have hs := PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule S
    (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD)
    (PParabolic.FunctionSpaces.Internal.SobolevFoundations.full_sobolev_banach p hD).2.2.2.2.1
  exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
    (X := S) (Y := PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    e.symm.toContinuousLinearEquiv hs

end PParabolic.FunctionSpaces.Evolution

end
