-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Hot.BoundedEnergyHarnack
public import PParabolic.Equation.Weak.OpenDomain

public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAe.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

theorem weakHarnack_degenerate_ae
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ u : Space n × ℝ → ℝ,
        IsWeakSupersolution p (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)) u →
        (∀ᵐ z ∂volume.restrict
          (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)), 0 ≤ u z) →
        ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
          let B := Regularity.LocalEnergy.Hot.spatialBall x
          let S := b + T - t
          let M := (volume (B R)).toReal⁻¹ * ∫ y in B R, u (y, t)
          IntegrableOn (fun y => u (y, t)) (B R) ∧
          (M = 0 ∨ (0 < M ∧
            let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
            (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
              (C2 : EReal) * essInf (fun z => (u z : EReal))
                (volume.restrict (B (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ))))) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierD.weakHarnack_degenerate_ae (hp := hp) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
