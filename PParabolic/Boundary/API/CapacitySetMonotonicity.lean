/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.CapacityMonotonicityUse

/-! Public boundary theorem with the named vocabulary. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators NNReal
noncomputable section

/-- The boundary comparison statement with its original witnesses and hypotheses. -/
theorem _root_.PParabolic.parabolicCapacity_mono {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n) (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hsub : K ⊆ d.compactSet) :
    let dK : PParabolic.CapacityDatum n := { d with compactSet := K, isCompact := hK, subset := hsub.trans d.subset }
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d ∧
    ∀ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), a₁ ≤ a₂ →
      let dA₁ : PParabolic.CapacityDatum n := { d with height := a₁, height_pos := ha₁ }
      let dA₂ : PParabolic.CapacityDatum n := { d with height := a₂, height_pos := ha₂ }
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂).toReal :=
  PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p hp d K hK hsub
