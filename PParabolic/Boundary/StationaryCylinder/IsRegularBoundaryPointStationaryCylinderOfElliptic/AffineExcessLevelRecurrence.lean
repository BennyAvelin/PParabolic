/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Elliptic.Comparison.AffineLoadBounds

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineExcessEnergy
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundCritical

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open MeasureTheory
open PParabolic
open scoped ContDiff ENNReal

namespace PParabolic.Internal.TierE

/-- One Sobolev constant controls the
physical-volume distribution of every ordered affine excess. -/
theorem te_e2a_level_recurrence {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
        (g₁ g₂ : Space n → ℝ) (_hg₁ : ContDiff ℝ ∞ g₁) (_hg₂ : ContDiff ℝ ∞ g₂)
        (f₁ f₂ : ℝ) (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
        (_hb₁ : te_e2a_load_pred p D g₁ f₁ b₁)
        (_hb₂ : te_e2a_load_pred p D g₂ f₂ b₂)
        (_horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
        (ℓ k : ℝ) (_hk : 0 ≤ k) (_hkℓ : k < ℓ),
        let pstar : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
        (volume (OrderedAffineTruncationGradient.excessSet p b₁ b₂ ℓ)).toReal ≤
          (C * (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) / (ℓ - k)) ^ pstar *
            (volume (OrderedAffineTruncationGradient.excessSet p b₁ b₂ k)).toReal ^
              ((pstar - 1) / (p.val - 1)) := @PParabolic.Elliptic.Internal.Comparison.exists_affine_excess_volume_recurrence n hn p hp hpn


end PParabolic.Internal.TierE

end

