-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage
public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame

public import PParabolic.Wiener.Reception.WholeSpaceCompactBalayageLeCumulativeSingular.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

namespace PParabolic.GeneralReference

/-- The singular cumulative upper estimate at the selected reception constants. -/
theorem wholeSpaceCompactBalayage_le_cumulative_singular
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) :
    let F := PParabolic.Internal.TierC.tc_c79_selected_frame hn p hp
    ∃ C : ℝ, 0 < C ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero,
        F.hL, F.hCstar, F.hLsing⟩
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      let K := ⋃ j ∈ Finset.Icc N m,
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      ∃ hK : IsCompact K,
        wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0 ≤
          ((min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierD.wholeSpaceCompactBalayage_le_cumulative_singular ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
