/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.IntrinsicNecessitySummary

/-! Public boundary theorem with the named vocabulary. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators NNReal
noncomputable section

/-- The boundary comparison statement with its original witnesses and hypotheses. -/
theorem _root_.PParabolic.not_isRegularBoundaryPoint_of_summable_intrinsicWiener {n : ℕ} (hn : 2 ≤ n) :
  (∀ p : {p : PParabolic.Exponent // 2 < p.val},
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a),
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ¬ PParabolic.IsRegularBoundaryPoint p.val T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩) ∧
  (∀ (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2),
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a),
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ¬ PParabolic.IsRegularBoundaryPoint p T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩) :=
  PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_capacity_necessity_source hn
