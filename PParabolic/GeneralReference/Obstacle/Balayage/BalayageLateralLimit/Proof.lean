/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.Balayage
public import PParabolic.Obstacle.Reduction.ContinuousEnvelope
public import PParabolic.Obstacle.Reduction.StationaryCapComparison

/-! The real representative of the reference balayage has zero lateral limits on the positive-time boundary. (manuscript, `def:reduction`) (arXiv:2610.26466v1, `subsec:capacity-foundations`) -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open PParabolic.GeneralReference
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC

/-- The time-uniform stationary-cap estimate gives the boundary control needed for the lateral-limit argument. -/
private theorem c_lateral_stationary_cap_boundary_collar {n : ℕ}
    (D : ReferenceDomain n) (b a c ε : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hε : 0 < ε)
    (v : Space n → ℝ) (hvcont : ContinuousOn v (closure D.carrier))
    (hvboundary : ∀ x ∈ frontier D.carrier, v x = 0)
    (hvnonneg : ∀ x ∈ closure D.carrier, 0 ≤ v x)
    (W : Space n × ℝ → EReal)
    (hW : W = fun z => ((min a (c * v z.1) : ℝ) : EReal)) :
    ∃ N : Set (Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
      ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
        (0 : EReal) ≤ W (x, t) ∧ W (x, t) < ε := by
  have hclosureCompact : IsCompact (closure D.carrier) :=
    D.geometry.2.2.1.isCompact_closure
  have hvuniform : UniformContinuousOn v (closure D.carrier) :=
    hclosureCompact.uniformContinuousOn_of_continuous hvcont
  let η : ℝ := ε / (c + 1)
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos hε (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hvuniform η hη
  let N : Set (Space n) :=
    ⋃ y : {y : Space n // y ∈ frontier D.carrier}, Metric.ball y.1 δ
  have hNopen : IsOpen N := isOpen_iUnion fun y => Metric.isOpen_ball
  have hfront : frontier D.carrier ⊆ N := by
    intro x hx
    change x ∈ ⋃ y : {y : Space n // y ∈ frontier D.carrier}, Metric.ball y.1 δ
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self hδ⟩
  refine ⟨N, hNopen, hfront, ?_⟩
  intro x hxD hxN t _ht
  have hxclosure : x ∈ closure D.carrier := subset_closure hxD
  obtain ⟨y, hxy⟩ := Set.mem_iUnion.mp hxN
  have hyclosure : y.1 ∈ closure D.carrier := frontier_subset_closure y.2
  have hdist : dist x y.1 < δ := Metric.mem_ball.mp hxy
  have hvsmallAbs : |v x| < η := by
    simpa [Real.dist_eq, hvboundary y.1 y.2] using
      hclose x hxclosure y.1 hyclosure hdist
  have hvsmall : v x < η := by
    rw [abs_of_nonneg (hvnonneg x hxclosure)] at hvsmallAbs
    exact hvsmallAbs
  have hfrac : c / (c + 1) < 1 := by
    apply (div_lt_one (by positivity)).2
    linarith
  have hcv : c * v x < ε := by
    have hmul : c * v x ≤ c * η := mul_le_mul_of_nonneg_left hvsmall.le hc
    have hbound : c * η < ε := by
      calc
        c * η = ε * (c / (c + 1)) := by dsimp [η]; ring
        _ < ε * 1 := mul_lt_mul_of_pos_left hfrac hε
        _ = ε := by ring
    exact lt_of_le_of_lt hmul hbound
  have hminNonneg : 0 ≤ min a (c * v x) :=
    le_min ha (mul_nonneg hc (hvnonneg x hxclosure))
  have hminSmall : min a (c * v x) < ε :=
    lt_of_le_of_lt (min_le_right a (c * v x)) hcv
  constructor
  · rw [hW]
    change (0 : EReal) ≤ ((min a (c * v x) : ℝ) : EReal)
    exact_mod_cast hminNonneg
  · rw [hW]
    change ((min a (c * v x) : ℝ) : EReal) < (ε : EReal)
    exact_mod_cast hminSmall

/-- The literal balayage has one real
representative with zero lateral limits on the positive-time lateral boundary. (manuscript, `def:reduction`) (arXiv:2610.26466v1, `subsec:capacity-foundations`) -/
theorem balayage_lateral_limit {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b,
        (u z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z) ∧
      (∀ x ∈ frontier D.carrier, ∀ t : ℝ, b < t →
        Tendsto u (𝓝[continuation D b] (x,t)) (𝓝 0)) := by
  obtain ⟨u, huEq, _huSuper, _huWeak, _huNonneg,
      _huBound, a, ha, _hψa, _B, v, c, W, _htrace, _hpoisson, _hva,
      hvcont, hvboundary, hvnonneg, _hvpos, hc, hWform, _hWweak, _hWcont,
      _hWsuper, _hWnonneg, _hWdom, _hWboundary, hcompare⟩ :=
    PParabolic.GeneralReference.obstacle_cap_comparison hn p hp D b ψ
  refine ⟨u, huEq, ?_⟩
  intro x hx t hbt
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hNopen, hfront, hNsmall⟩ :=
    c_lateral_stationary_cap_boundary_collar D b a c ε ha hc hε
      v hvcont hvboundary hvnonneg W hWform
  let V : Set (Space n × ℝ) := Prod.fst ⁻¹' N
  have hVopen : IsOpen V := hNopen.preimage continuous_fst
  have hVnhds : V ∈ 𝓝 (x, t) := hVopen.mem_nhds (hfront hx)
  have hVwithin : ∀ᶠ z in 𝓝[continuation D b] (x, t), z ∈ V :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hVnhds
  filter_upwards [hVwithin, self_mem_nhdsWithin] with z hzV hzU
  have hzD : z.1 ∈ D.carrier := hzU.1
  have hzt : b < z.2 := hzU.2
  obtain ⟨_hWnonneg, hWsmall⟩ := hNsmall z.1 hzD hzV z.2 hzt
  have huW : (u z : EReal) ≤ W z := (hcompare ⟨z, hzU⟩).2
  have huSmall : (u z : EReal) < (ε : EReal) := huW.trans_lt hWsmall
  have huRealSmall : u z < ε := EReal.coe_lt_coe_iff.mp huSmall
  have huRealNonneg : 0 ≤ u z := by
    apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_zero] using (hcompare ⟨z, hzU⟩).1
  calc
    dist (u z) 0 = u z := by rw [Real.dist_eq, sub_zero, abs_of_nonneg huRealNonneg]
    _ < ε := huRealSmall

end PParabolic.Internal.TierC
