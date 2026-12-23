/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Hot.BoundedEnergyHarnack
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.Centering

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierD

/-- In dimension at least two and for p > 2, the almost-everywhere weak Harnack estimate for
nonnegative p-Laplace weak supersolutions on the buffered cylinder uses the constants of the
bounded-energy estimates. -/
theorem weakHarnack_degenerate_ae_with_energy_constants
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    let B := @Regularity.LocalEnergy.Hot.spatialBall n
    let Q := fun x (R b T : ℝ) => B x (8 * R) ×ˢ Ioo b (b + T)
    let estimate := fun (C1 C2 : ℝ) (x : Space n) (R b T t : ℝ)
        (u : Space n × ℝ → ℝ) (f : Space n → ℝ) =>
      let S := b + T - t
      let M := (volume (B x R)).toReal⁻¹ * ∫ y in B x R, f y
      M = 0 ∨ (0 < M ∧
        let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
        (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
          (C2 : EReal) * essInf (fun z => (u z : EReal))
            (volume.restrict (B x (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ))))
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      (∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
        ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSupersolutionWith p (Q x R b T) u G →
        (∀ᵐ z ∂volume.restrict (Q x R b T), 0 ≤ u z) →
        MemLp u ∞ (volume.restrict (Q x R b T)) →
        Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
          (Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (B x (8 * R)) b (b + T) u G →
        (∀ r : ℝ, 0 < r → r < 8 * R → ∀ t ∈ Ioo b (b + T),
          MemLp (fun y => u (y, t)) 2 (volume.restrict (B x r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - u (y, t)) 2 (volume.restrict (B x r)))
            (𝓝[Ioo b (b + T)] t) (𝓝 0)) →
        (∀ t ∈ Ioo b (b + T), estimate C1 C2 x R b T t u (fun y => u (y, t))) ∧
        (∀ f : Space n → ℝ,
          (∀ r : ℝ, 0 < r → r < 8 * R →
            MemLp f 2 (volume.restrict (B x r)) ∧
            Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - f y) 2 (volume.restrict (B x r)))
              (Equation.LocalEnergy.Weak.initialTraceFilter b (b + T)) (𝓝 0)) →
          estimate C1 C2 x R b T b u f)) ∧
      (∀ (x : Space n) (R b T : ℝ), 0 < R → 0 < T →
        ∀ u : Space n × ℝ → ℝ, IsWeakSupersolution p (Q x R b T) u →
        (∀ᵐ z ∂volume.restrict (Q x R b T), 0 ≤ u z) →
        ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
          IntegrableOn (fun y => u (y, t)) (B x R) ∧
          estimate C1 C2 x R b T t u (fun y => u (y, t))) :=
  by exact PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.weak_harnack_with_shared_energy_constants n hn p hp

end PParabolic.Internal.TierD
