/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.DivergenceRegularityGlobalPerronBound
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.Capacity Wiener.PotentialTheory
open scoped Topology ENNReal
/-- Perron comparison for the actual divergence competitors. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.divergence_regularity_global_perron_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (d : PParabolic.CapacityDatum n) (htop : 0 < d.top) (hKoutside : d.compactSet ⊆ Θᶜ)
    (f : ContinuousMap (frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)) ℝ)
    (hOrigin : ((0 : PParabolic.Space n), 0) ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ))
    (ε M : ℝ) (_hε : 0 < ε)
    (hM : (by
      letI : CompactSpace (frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)) :=
        isCompact_iff_compactSpace.mp
          ((hΘbdd.subset (show PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Θ from inter_subset_left)).isCompact_closure.of_isClosed_subset
            isClosed_frontier frontier_subset_closure)
      exact ‖f‖ + |f ⟨((0 : PParabolic.Space n), 0),hOrigin⟩| + 2 < M))
    (hUpper : M + 1 < f ⟨((0 : PParabolic.Space n), 0),hOrigin⟩ + ε + d.height)
    (hLower : f ⟨((0 : PParabolic.Space n), 0),hOrigin⟩ - ε - d.height < -M - 1)
    (hOsc : ∀ ξ : frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ),
      (ξ : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Capacity.cylinder d) →
        |f ξ - f ⟨((0 : PParabolic.Space n), 0),hOrigin⟩| < ε) :
    let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
    let G := D ∩ PParabolic.Capacity.cylinder d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let U : PParabolic.Space n × ℝ → EReal := PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
      (fun y => ((min M (f ⟨((0 : PParabolic.Space n), 0),hOrigin⟩ + ε + d.height - P y) : ℝ) : EReal))
    let V : PParabolic.Space n × ℝ → EReal := fun z =>
      -PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (M : EReal))
        (fun y => ((min M (-f ⟨((0 : PParabolic.Space n), 0),hOrigin⟩ + ε + d.height - P y) : ℝ) : EReal)) z
    ∀ z ∈ D, V z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ∧
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ∧
      PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p D f z ≤ U z := by
  classical
  let : CompactSpace (frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)) :=
    isCompact_iff_compactSpace.mp
      ((hΘbdd.subset (show PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Θ from inter_subset_left)).isCompact_closure.of_isClosed_subset
        isClosed_frontier frontier_subset_closure)
  let f0 := f ⟨((0 : PParabolic.Space n), 0),hOrigin⟩
  have hMbound : ∀ ξ, |f ξ| < M := by
    intro ξ
    have hnorm := ContinuousMap.norm_coe_le_norm f ξ
    rw [Real.norm_eq_abs] at hnorm
    have hM' : ‖f‖ + |f0| + 2 < M := hM
    linarith [abs_nonneg f0]
  have hUp : M < f0 + ε + d.height := by linarith
  have hDown : M < -f0 + ε + d.height := by linarith
  have h := PParabolic.Boundary.Internal.Sufficiency.divergenceRegularity_sourcePotential_globalPerronUseSite hn p hp Θ hΘ hΘbdd
    d htop hKoutside f hOrigin f0 ε M hMbound hUp hDown (by simpa [f0] using hOsc)
  exact h.2.2.2.2.2.2
end Wiener.Sufficiency
