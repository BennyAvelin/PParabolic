-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Dirichlet.Comparison.LowerObstacleBoundarySeeds
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum

public import PParabolic.Obstacle.Approximation.ExistsBoundedContinuousLowerObstacleSeed.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set

namespace PParabolic

/-- A bounded continuous weak subsolution below a superparabolic function can
approximate the prescribed lower datum on the parabolic boundary.

Source (manuscript, `full:lower-obstacle-seed`) and
(manuscript, `full:barrier-seed`), in the setting of the subsection
“An initial subsolution”. -/
theorem exists_bounded_continuous_lower_obstacle_seed {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : IsConnected D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ) (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ v₀ : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v₀ (closure D ×ˢ Icc a b) ∧
      (∃ M : ℝ, ∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ M) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ ∧
      (∀ z ∈ closure D ×ˢ Icc a b, (v₀ z : EReal) ≤ u z) ∧
      ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), h z - δ ≤ v₀ z :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierE.lower_obstacle_seed (hδ := hδ) (hbd := hbd) (hh := hh) (hu := hu) (hKU := hKU) (hU := hU) (hab := hab) (hDl := hDl) (hDc := hDc) (hDb := hDb) (hD := hD) (hp := hp) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
