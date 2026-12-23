/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Hot.BoundedEnergyHarnack
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierD

/-- In dimension at least two and for p > 2, the p-Laplace weak Harnack estimate holds for
nonnegative weak supersolutions on the buffered cylinder at almost every initial time with
positive spatial average (forthcoming revision of arXiv:2610.26466, `eq:weak-harnack`). The slice is integrable, and
its average may also be zero. -/
theorem weakHarnack_degenerate_ae
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ u : Space n × ℝ → ℝ,
        IsWeakSupersolution p
          (Regularity.LocalEnergy.Hot.spatialBall x (8 * R) ×ˢ Ioo b (b + T)) u →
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
                (volume.restrict (B (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ))))) := by
  obtain ⟨C1, C2, hC1, hC2, _hbounded, hweak⟩ :=
    PParabolic.weakHarnack_degenerate_ae_with_energy_constants n hn p hp
  exact ⟨C1, C2, hC1, hC2, hweak⟩

end PParabolic.Internal.TierD
