/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CylinderCapacitySource
public import PParabolic.Boundary.Necessity.CapacityMonotonicityUse
public import PParabolic.Boundary.Necessity.DomainCapacityDisplay
public import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Set Wiener Wiener.Sufficiency Wiener.Selection Wiener.Necessity
open Wiener.Capacity PotentialTheory Filter
open scoped Topology BigOperators

/-! Soda-can domain and the irregular (`l < p`) Wiener-series argument. -/

@[expose] def _root_.PParabolic.Examples.cuspDomain {n : ℕ} (l θ : ℝ) : Set (PParabolic.Space n × ℝ) :=
  {z | 0 < -z.2 ∧ -z.2 < θ * PParabolic.spatialLength z.1 ^ l ∧
    θ * PParabolic.spatialLength z.1 ^ l < θ}

private theorem soda_can_domain_definition {n : ℕ} (l θ : ℝ) :
    PParabolic.Examples.cuspDomain l θ =
      ({z : PParabolic.Space n × ℝ | 0 < -z.2 ∧ -z.2 < θ * PParabolic.spatialLength z.1 ^ l ∧
        θ * PParabolic.spatialLength z.1 ^ l < θ}) := rfl

private theorem soda_can_spatial_length_continuous {n : ℕ} :
    Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  exact hlen.comp continuous_fst

@[expose] def _root_.PParabolic.Examples.Internal.Examples.sodaCanTime (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

@[expose] def _root_.PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius (l θ : ℝ) (j : ℕ) : ℝ :=
  (4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ) ^ (1 / l)

@[expose] def _root_.PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius (p l θ : ℝ) (j : ℕ) : ℝ :=
  PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j / PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p)

private theorem soda_can_time_tendsto_zero :
    Tendsto PParabolic.Examples.Internal.Examples.sodaCanTime atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem soda_can_normalized_radius_formula (p l θ : ℝ)
    (_hl : 0 < l) (_hp : 0 < p) (hθ : 0 < θ) (j : ℕ) :
    PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p l θ j =
      (4 / θ) ^ (1 / l) * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l - 1 / p) := by
  have hs : 0 < PParabolic.Examples.Internal.Examples.sodaCanTime j := by
    dsimp [PParabolic.Examples.Internal.Examples.sodaCanTime]
    positivity
  have hfactor : 4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ = (4 / θ) * PParabolic.Examples.Internal.Examples.sodaCanTime j := by
    field_simp
  unfold PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius
  rw [hfactor, Real.mul_rpow (by positivity) hs.le]
  calc
    (4 / θ) ^ (1 / l) * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l) /
        PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p) =
        (4 / θ) ^ (1 / l) *
          (PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l) / PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p)) := by ring
    _ = (4 / θ) ^ (1 / l) * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l - 1 / p) := by
      congr 1
      exact (Real.rpow_sub hs _ _).symm

private theorem soda_can_normalized_radius_tendsto (p l θ : ℝ)
    (hl : 0 < l) (hlp : l < p) (hθ : 0 < θ) :
    0 < 1 / l - 1 / p ∧
      Tendsto (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p l θ) atTop (𝓝 0) := by
  have hp : 0 < p := lt_trans hl hlp
  have hα : 0 < 1 / l - 1 / p := by
    rw [sub_pos, div_lt_div_iff₀ hp hl]
    norm_num
    exact hlp
  have hpow : Tendsto (fun j : ℕ => PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l - 1 / p))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) ^ (1 / l - 1 / p) = 0 :=
      Real.zero_rpow (ne_of_gt hα)
    change Tendsto ((fun x : ℝ => x ^ (1 / l - 1 / p)) ∘ PParabolic.Examples.Internal.Examples.sodaCanTime)
      atTop (𝓝 0)
    simpa only [Function.comp_apply, hzero] using
      (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp
        soda_can_time_tendsto_zero
  have hclosed (j : ℕ) := soda_can_normalized_radius_formula p l θ hl hp hθ j
  have hformula : PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p l θ =
      fun j : ℕ => (4 / θ) ^ (1 / l) *
        PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l - 1 / p) := by
    funext j
    exact hclosed j
  have hlimit : Tendsto (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p l θ) atTop (𝓝 0) := by
    rw [hformula]
    simpa only [mul_zero] using hpow.const_mul ((4 / θ) ^ (1 / l))
  exact ⟨hα, hlimit⟩

private theorem soda_can_scales {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : 2 < p.val) (_hpn : p.val < n) (l θ : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    (∀ j : ℕ, 1 ≤ j →
      PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j = (4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ) ^ (1 / l) ∧
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j =
        PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j / PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val) ∧
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j =
        (4 / θ) ^ (1 / l) * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l - 1 / p.val)) ∧
    0 < 1 / l - 1 / p.val ∧
    Tendsto (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ) atTop (𝓝 0) := by
  have hcore := soda_can_normalized_radius_tendsto p.val l θ hl hlp hθ
  have hclosed (j : ℕ) :=
    soda_can_normalized_radius_formula p.val l θ hl p.pos hθ j
  refine ⟨?_, hcore.1, hcore.2⟩
  intro j _hj
  exact ⟨rfl, rfl, hclosed j⟩

theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_j0_choice_core (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (l θ a : ℝ) (hl : 0 < l) (hlp : l < p.val)
    (hθ : 0 < θ) (ha : 0 < a) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      ∀ j : ℕ, j₀ ≤ j →
        PParabolic.intrinsicRadius p j a ha < 1 ∧
        PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val ≤ a ^ (p.val - 2) := by
  have ⟨_hα, hd⟩ :=
    Wiener.Examples.soda_can_normalized_radius_tendsto p.val l θ hl hlp hθ
  have hs := Wiener.Examples.soda_can_time_tendsto_zero
  have hbase : Tendsto (fun j : ℕ => a ^ (p.val - 2) * PParabolic.Examples.Internal.Examples.sodaCanTime j)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hs)
  have hrad : Tendsto (fun j : ℕ => PParabolic.intrinsicRadius p j a ha)
      atTop (𝓝 0) := by
    have hroot := (Real.continuous_rpow_const
      (one_div_nonneg.mpr p.pos.le)).continuousAt.tendsto.comp hbase
    have hzero : (0 : ℝ) ^ (1 / p.val) = 0 :=
      Real.zero_rpow (ne_of_gt (one_div_pos.mpr p.pos))
    convert hroot using 1
    · ext j
      simp [PParabolic.intrinsicRadius,
        PParabolic.intrinsicTime, PParabolic.Examples.Internal.Examples.sodaCanTime]
    · exact congrArg (fun x : ℝ => 𝓝 x) hzero.symm
  have hradEvent : ∀ᶠ j : ℕ in atTop, PParabolic.intrinsicRadius p j a ha < 1 :=
    hrad.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpowlimit : Tendsto
      (fun j : ℕ => PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val)
      atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const p.pos.le).continuousAt.tendsto.comp hd
    have hzero : (0 : ℝ) ^ p.val = 0 := Real.zero_rpow (ne_of_gt p.pos)
    convert h using 1
    · ext j
      rfl
    · exact congrArg (fun x : ℝ => 𝓝 x) hzero.symm
  have hpowEvent : ∀ᶠ j : ℕ in atTop,
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val < a ^ (p.val - 2) :=
    hpowlimit.eventually (Iio_mem_nhds (Real.rpow_pos_of_pos ha _))
  obtain ⟨j₁, hj₁⟩ := Filter.eventually_atTop.1 hradEvent
  obtain ⟨j₂, hj₂⟩ := Filter.eventually_atTop.1 hpowEvent
  let j₀ := max 1 (max j₁ j₂)
  refine ⟨j₀, ?_, ?_⟩
  · dsimp [j₀]
    omega
  · intro j hj
    have hj₁' : j₁ ≤ j := by dsimp [j₀] at hj; omega
    have hj₂' : j₂ ≤ j := by dsimp [j₀] at hj; omega
    exact ⟨hj₁ j hj₁', (hj₂ j hj₂').le⟩

@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold (p : PParabolic.Exponent) (l θ a : ℝ)
    (hp : 2 < p.val) (hl : 0 < l) (hlp : l < p.val)
    (hθ : 0 < θ) (ha : 0 < a) : ℕ :=
  Classical.choose (PParabolic.Examples.Internal.Examples.soda_can_j0_choice_core p hp l θ a hl hlp hθ ha)

private theorem soda_can_index_threshold_spec (p : PParabolic.Exponent) (l θ a : ℝ)
    (hp : 2 < p.val) (hl : 0 < l) (hlp : l < p.val)
    (hθ : 0 < θ) (ha : 0 < a) :
    1 ≤ PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha ∧
      ∀ j : ℕ, PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha ≤ j →
        PParabolic.intrinsicRadius p j a ha < 1 ∧
        PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val ≤ a ^ (p.val - 2) := by
  unfold PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold
  exact Classical.choose_spec (PParabolic.Examples.Internal.Examples.soda_can_j0_choice_core p hp l θ a hl hlp hθ ha)

private theorem soda_can_j0_choice {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (_hpn : p.val < n) (l θ a : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) (ha : 0 < a) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      ∀ j : ℕ, j₀ ≤ j →
        PParabolic.intrinsicRadius p j a ha < 1 ∧
        PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val ≤ a ^ (p.val - 2) := by
  exact ⟨PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha,
    soda_can_index_threshold_spec p l θ a hp hl hlp hθ ha⟩

theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_domain_bounded_open_boundary {n : ℕ} (_hn : 2 ≤ n)
    (_p : PParabolic.Exponent) (_hp : 2 < _p.val) (_hpn : _p.val < n)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    IsOpen (PParabolic.Examples.cuspDomain (n := n) l θ) ∧
    PParabolic.Examples.cuspDomain (n := n) l θ ⊆ PParabolic.euclideanBall (n := n) 1 ×ˢ Ioo (-θ) 0 ∧
    Bornology.IsBounded (PParabolic.Examples.cuspDomain (n := n) l θ) ∧
    (0 : PParabolic.Space n × ℝ) ∉ PParabolic.Examples.cuspDomain (n := n) l θ ∧
    (0 : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Examples.cuspDomain (n := n) l θ) ∧
    (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l θ) := by
  have hlen := Wiener.Examples.soda_can_spatial_length_continuous (n := n)
  have hpower : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1 ^ l) :=
    hlen.rpow_const (fun _ => Or.inr hl.le)
  have hboundaryFn : Continuous (fun z : PParabolic.Space n × ℝ =>
      θ * PParabolic.spatialLength z.1 ^ l) := continuous_const.mul hpower
  have htimeFn : Continuous (fun z : PParabolic.Space n × ℝ => -z.2) :=
    continuous_neg.comp continuous_snd
  have hopen : IsOpen (PParabolic.Examples.cuspDomain (n := n) l θ) := by
    change IsOpen {z : PParabolic.Space n × ℝ | 0 < -z.2 ∧
      -z.2 < θ * PParabolic.spatialLength z.1 ^ l ∧ θ * PParabolic.spatialLength z.1 ^ l < θ}
    exact (isOpen_lt continuous_const htimeFn).inter
      ((isOpen_lt htimeFn hboundaryFn).inter
        (isOpen_lt hboundaryFn continuous_const))
  have hsubset : PParabolic.Examples.cuspDomain (n := n) l θ ⊆
      PParabolic.euclideanBall (n := n) 1 ×ˢ Ioo (-θ) 0 := by
    intro z hz
    rcases hz with ⟨hz0, hzt, hzr⟩
    have hnorm : 0 ≤ PParabolic.spatialLength z.1 := Real.sqrt_nonneg _
    have hlt : PParabolic.spatialLength z.1 < 1 := by
      by_contra hnot
      have hone : 1 ≤ PParabolic.spatialLength z.1 := le_of_not_gt hnot
      have hpow : 1 ≤ PParabolic.spatialLength z.1 ^ l := Real.one_le_rpow hone hl.le
      have : θ ≤ θ * PParabolic.spatialLength z.1 ^ l := by
        nlinarith [hθ, hpow]
      linarith
    refine ⟨hlt, ?_⟩
    constructor <;> linarith
  have hbounded : Bornology.IsBounded (PParabolic.Examples.cuspDomain (n := n) l θ) := by
    have htime_subset : Ioo (-θ) 0 ⊆ Icc (-θ) 0 := by
      intro t ht
      exact ⟨ht.1.le, ht.2.le⟩
    have htime : Bornology.IsBounded (Ioo (-θ) 0) :=
      (Metric.isBounded_Icc (-θ) 0).subset htime_subset
    have hprod : Bornology.IsBounded
        (PParabolic.euclideanBall (n := n) 1 ×ˢ Ioo (-θ) 0) :=
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) 1).prod
        htime
    exact hprod.subset hsubset
  have hzero_not : (0 : PParabolic.Space n × ℝ) ∉ PParabolic.Examples.cuspDomain (n := n) l θ := by
    simp [PParabolic.Examples.cuspDomain]
  let i0 : Fin n := ⟨0, by omega⟩
  let v : PParabolic.Space n := Pi.single i0 (1 : ℝ)
  have hvnorm : PParabolic.spatialLength v = 1 := by
    simp [PParabolic.spatialLength, v, i0, Pi.single_apply]
  let γ : ℝ → PParabolic.Space n × ℝ := fun r =>
    (r • v, -(θ / 2) * PParabolic.spatialLength (r • v) ^ l)
  have hcurve_cont : Continuous γ := by
    have hx : Continuous (fun r : ℝ => r • v) := continuous_id.smul continuous_const
    have hxpair : Continuous (fun r : ℝ => (r • v, (0 : ℝ))) :=
      hx.prodMk continuous_const
    have hlenr : Continuous (fun r : ℝ => PParabolic.spatialLength (r • v)) :=
      (Wiener.Examples.soda_can_spatial_length_continuous (n := n)).comp hxpair
    have hpowr : Continuous (fun r : ℝ => PParabolic.spatialLength (r • v) ^ l) :=
      hlenr.rpow_const (fun _ => Or.inr hl.le)
    change Continuous (fun r : ℝ => (r • v, -(θ / 2) * PParabolic.spatialLength (r • v) ^ l))
    exact hx.prodMk (continuous_const.mul hpowr)
  have hcurve_member {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
      (r • v, -(θ / 2) * PParabolic.spatialLength (r • v) ^ l)
        ∈ PParabolic.Examples.cuspDomain (n := n) l θ := by
    have hspace : PParabolic.spatialLength (r • v) = r := by
      rw [PParabolic.Analysis.spatialLength_eq_norm,
        show PParabolic.HilbertVec.ofVec (r • v) = r • PParabolic.HilbertVec.ofVec v by simp,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        ← PParabolic.Analysis.spatialLength_eq_norm, hvnorm, mul_one]
    have hrpow : 0 < r ^ l := Real.rpow_pos_of_pos hr l
    have hrpow_lt : r ^ l < 1 := by
      calc
        r ^ l < (1 : ℝ) ^ l := Real.rpow_lt_rpow (by linarith) hr1 hl
        _ = 1 := Real.one_rpow l
    change 0 < -(-(θ / 2) * PParabolic.spatialLength (r • v) ^ l) ∧
      -(-(θ / 2) * PParabolic.spatialLength (r • v) ^ l) <
        θ * PParabolic.spatialLength (r • v) ^ l ∧
      θ * PParabolic.spatialLength (r • v) ^ l < θ
    rw [hspace]
    constructor
    · nlinarith [hθ, hrpow]
    constructor
    · nlinarith [hθ, hrpow]
    · nlinarith [hθ, hrpow_lt]
  have harg : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    convert hpow.comp (tendsto_add_atTop_nat 1) using 1 <;> rfl
  have hcurve : Tendsto (fun j : ℕ =>
      γ ((1 / 2 : ℝ) ^ (j + 1))) atTop (𝓝 (0 : PParabolic.Space n × ℝ)) := by
    have hzero : γ 0 = 0 := by
      dsimp [γ]
      ext <;> simp [PParabolic.spatialLength, hl.ne']
    rw [← hzero]
    change Tendsto (fun j : ℕ => γ ((1 / 2 : ℝ) ^ (j + 1)))
      atTop (𝓝 (γ 0))
    exact hcurve_cont.continuousAt.tendsto.comp harg
  have hclosure : (0 : PParabolic.Space n × ℝ) ∈ closure (PParabolic.Examples.cuspDomain (n := n) l θ) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (Metric.tendsto_nhds.mp hcurve ε hε)
    let j := N
    let r : ℝ := (1 / 2 : ℝ) ^ (j + 1)
    have hr : 0 < r := by positivity
    have hr1 : r < 1 := by
      dsimp [r]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j)
    refine ⟨γ r,
      hcurve_member hr hr1, ?_⟩
    simpa [r, j, γ, dist_comm] using hN N le_rfl
  have hfrontier : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l θ) := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hclosure, subset_closure hzero_not⟩
  exact ⟨hopen, hsubset, hbounded, hzero_not, hclosure, hfrontier⟩

private theorem soda_can_time_pos (j : ℕ) : 0 < PParabolic.Examples.Internal.Examples.sodaCanTime j := by
  dsimp [PParabolic.Examples.Internal.Examples.sodaCanTime]
  positivity

private theorem soda_can_time_eq_intrinsic_time (j : ℕ) :
    PParabolic.Examples.Internal.Examples.sodaCanTime j = PParabolic.intrinsicTime j := by
  simp [PParabolic.Examples.Internal.Examples.sodaCanTime, PParabolic.intrinsicTime]

private theorem soda_can_closure_ball_bound {n : ℕ} (r : ℝ) :
    closure (PParabolic.euclideanBall (n := n) r) ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} := by
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  apply closure_minimal
  · intro x hx
    change PParabolic.spatialLength x < r at hx
    exact hx.le
  · exact isClosed_le hlen continuous_const

private theorem soda_can_intrinsic_radius_mono (p : PParabolic.Exponent)
    (hp : 2 < p.val) (j : ℕ) (q a : ℝ) (hq : 0 < q) (ha : 0 < a)
    (hqa : q ≤ a) :
    PParabolic.intrinsicRadius p j q hq ≤ PParabolic.intrinsicRadius p j a ha := by
  unfold PParabolic.intrinsicRadius
  have hqpow : q ^ (p.val - 2) ≤ a ^ (p.val - 2) :=
    Real.rpow_le_rpow hq.le hqa (by linarith)
  have ht : 0 < PParabolic.intrinsicTime j := by
    dsimp [PParabolic.intrinsicTime]
    positivity
  apply Real.rpow_le_rpow
  · exact mul_nonneg (Real.rpow_nonneg hq.le _) ht.le
  · exact mul_le_mul_of_nonneg_right hqpow ht.le
  · exact one_div_nonneg.mpr p.pos.le

private theorem soda_can_boundary_radius_power (l θ : ℝ) (j : ℕ)
    (hl : 0 < l) (hθ : 0 < θ) :
    PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ^ l = 4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ := by
  have hx : 0 < 4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ :=
    div_pos (mul_pos (by norm_num) (soda_can_time_pos j)) hθ
  unfold PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius
  calc
    ((4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ) ^ (1 / l)) ^ l =
        (4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ) ^ ((1 / l) * l) := by
          exact (Real.rpow_mul hx.le _ _).symm
    _ = 4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ := by
      rw [show (1 / l) * l = 1 by field_simp [hl.ne'], Real.rpow_one]

private theorem soda_can_test_set_containment {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ)
    (a : ℝ) (ha : 0 < a) (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.cuspDomain l θ) (j : ℕ)
    (hj : PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha ≤ j)
    (q : ℝ) (hq : 0 < q) (hqa : q ≤ a) :
    (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j a ha)) ∩
      {x : PParabolic.Space n | 1 ≤ PParabolic.spatialLength x} = ∅) ∧
    PParabolic.intrinsicTestSet T j q hq ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j} ×ˢ
        Icc (-4 * PParabolic.Examples.Internal.Examples.sodaCanTime j) (-2 * PParabolic.Examples.Internal.Examples.sodaCanTime j) := by
  have hidx := soda_can_index_threshold_spec p l θ a hp hl hlp hθ ha
  have hja := (hidx.2 j hj).1
  have hradmono := soda_can_intrinsic_radius_mono p hp j q a hq ha hqa
  have hball1 := soda_can_closure_ball_bound (n := n) (PParabolic.intrinsicRadius p j a ha)
  have hout : closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j a ha)) ∩
      {x : PParabolic.Space n | 1 ≤ PParabolic.spatialLength x} = ∅ := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hball, hout⟩
      have hlen := hball1 hball
      have hlt : PParabolic.spatialLength x < 1 := hlen.trans_lt hja
      exact (not_le_of_gt hlt) hout
    · intro hx
      simp at hx
  refine ⟨hout, ?_⟩
  intro z hz
  rcases hz with ⟨hzE, ⟨hzball, hztime⟩⟩
  have hxlen := soda_can_closure_ball_bound (n := n) _ hzball
  have hxlen1 : PParabolic.spatialLength z.1 < 1 :=
    (hxlen.trans hradmono).trans_lt hja
  have hxnonneg : 0 ≤ PParabolic.spatialLength z.1 := Real.sqrt_nonneg _
  have hxpowlt : PParabolic.spatialLength z.1 ^ l < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hxnonneg hxlen1 hl
  have hxlast : θ * PParabolic.spatialLength z.1 ^ l < θ := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hxpowlt hθ
  have htimepos : 0 < -z.2 := by
    have ht : 0 < PParabolic.intrinsicTime j := by
      rw [← soda_can_time_eq_intrinsic_time]
      exact soda_can_time_pos j
    rcases hztime with ⟨hlo, hhi⟩
    linarith
  have htimele : -z.2 ≤ 4 * PParabolic.Examples.Internal.Examples.sodaCanTime j := by
    rcases hztime with ⟨hlo, hhi⟩
    have hlo' : -4 * PParabolic.Examples.Internal.Examples.sodaCanTime j ≤ z.2 := by
      simpa only [soda_can_time_eq_intrinsic_time] using hlo
    linarith
  have hzout : z ∉ PParabolic.Examples.cuspDomain l θ := by
    rw [hT] at hzE
    simpa only [Set.mem_compl_iff] using hzE
  have hxthreshold : θ * PParabolic.spatialLength z.1 ^ l ≤ -z.2 := by
    by_contra h
    have hstrict : -z.2 < θ * PParabolic.spatialLength z.1 ^ l := lt_of_not_ge h
    exact hzout ⟨htimepos, hstrict, hxlast⟩
  have hxpowle : PParabolic.spatialLength z.1 ^ l ≤ 4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ := by
    apply (le_div_iff₀ hθ).2
    calc
      PParabolic.spatialLength z.1 ^ l * θ = θ * PParabolic.spatialLength z.1 ^ l := by ring
      _ ≤ -z.2 := hxthreshold
      _ ≤ 4 * PParabolic.Examples.Internal.Examples.sodaCanTime j := htimele
  have hxbound : PParabolic.spatialLength z.1 ≤ PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j := by
    have hbbase : 0 < 4 * PParabolic.Examples.Internal.Examples.sodaCanTime j / θ :=
      div_pos (mul_pos (by norm_num) (soda_can_time_pos j)) hθ
    have hbpos : 0 < PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j := by
      unfold PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius
      exact Real.rpow_pos_of_pos hbbase _
    by_contra h
    have hlt := Real.rpow_lt_rpow
      hbpos.le
      (lt_of_not_ge h) hl
    have hpowid := soda_can_boundary_radius_power l θ j hl hθ
    have hpowle : PParabolic.spatialLength z.1 ^ l ≤ PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ^ l := by
      rw [hpowid]
      exact hxpowle
    exact (not_lt_of_ge hpowle) hlt
  exact ⟨hxbound, by simpa only [soda_can_time_eq_intrinsic_time] using hztime⟩

private theorem soda_can_intrinsic_radius_power_identity (p : PParabolic.Exponent)
    (j : ℕ) (q : ℝ) (hq : 0 < q) :
    PParabolic.intrinsicRadius p j q hq ^ p.val =
      PParabolic.Examples.Internal.Examples.sodaCanTime j * q ^ (p.val - 2) := by
  obtain ⟨_, _, hrecip⟩ := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have hflip : q ^ (p.val - 2) * q ^ (2 - p.val) = 1 := by
    calc
      q ^ (p.val - 2) * q ^ (2 - p.val) =
          q ^ ((p.val - 2) + (2 - p.val)) := (Real.rpow_add hq _ _).symm
      _ = 1 := by rw [show (p.val - 2) + (2 - p.val) = 0 by ring,
        Real.rpow_zero]
  calc
    PParabolic.intrinsicRadius p j q hq ^ p.val =
        (q ^ (p.val - 2) * q ^ (2 - p.val)) *
          PParabolic.intrinsicRadius p j q hq ^ p.val := by rw [hflip, one_mul]
    _ = q ^ (p.val - 2) *
        (q ^ (2 - p.val) * PParabolic.intrinsicRadius p j q hq ^ p.val) := by ring
    _ = q ^ (p.val - 2) * PParabolic.intrinsicTime j := by rw [hrecip]
    _ = PParabolic.Examples.Internal.Examples.sodaCanTime j * q ^ (p.val - 2) := by
      rw [← soda_can_time_eq_intrinsic_time]
      ring

@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) : ℝ :=
  Classical.choose (PParabolic.parabolicCapacity_cylinder_le hn p hp)

private theorem soda_can_cylinder_constant_spec {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    0 < PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp ∧
      ∀ R s a b t c : ℝ, 0 < R → 0 < s → 0 < a → b < t → t+s < c →
        ∃ d : PParabolic.CapacityDatum n,
          d.radius = 2*R ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧
          d.compactSet = {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t (t+s) ∧
          PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d < ⊤ ∧
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal ≤
            PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
              (a*R^n + a^(p.val-1)*(s*R^((n:ℝ)-p.val))) := by
  have hc := Classical.choose_spec (PParabolic.parabolicCapacity_cylinder_le hn p hp)
  refine ⟨hc.1, ?_⟩
  intro R s a b t c hR hs ha hbt htc
  obtain ⟨d, hdR, hdb, hdc, hda, hdK, hfinite, hbound, _, _⟩ :=
    hc.2 R s a b t c hR hs ha hbt htc
  exact ⟨d, hdR, hdb, hdc, hda, hdK, hfinite, hbound⟩

@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) : ℝ :=
  2 * PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp

private theorem soda_can_normalized_power_scale {n : ℕ} (p : PParabolic.Exponent)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) (j : ℕ) (α : ℝ) :
    PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ α *
      PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (α / p.val) = PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ^ α := by
  have hs : 0 < PParabolic.Examples.Internal.Examples.sodaCanTime j := soda_can_time_pos j
  have hb : 0 < PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j := by
    unfold PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius
    exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) hs) hθ) _
  have hd : 0 < PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j := by
    rw [PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
    exact div_pos hb (Real.rpow_pos_of_pos hs _)
  have hroot : 0 < PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val) := Real.rpow_pos_of_pos hs _
  have hfactor : PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j =
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val) := by
    dsimp [PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
    field_simp [hroot.ne']
  calc
    PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ α * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (α / p.val) =
        (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val)) ^ α := by
          rw [Real.mul_rpow hd.le hroot.le, ← Real.rpow_mul hs.le]
          congr 1
          field_simp [p.pos.ne']
    _ = PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ^ α := by rw [hfactor]

private theorem soda_can_q_radius_power_identity {n : ℕ} (p : PParabolic.Exponent)
    (j : ℕ) (q : ℝ) (hq : 0 < q) :
    let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
    q * PParabolic.intrinsicRadius p j q hq ^ n =
      q ^ (lam / p.val) * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((n : ℝ) / p.val) := by
  dsimp only
  let r := PParabolic.intrinsicRadius p j q hq
  have hs : 0 < PParabolic.Examples.Internal.Examples.sodaCanTime j := soda_can_time_pos j
  have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hrad := soda_can_intrinsic_radius_power_identity p j q hq
  have hrpow : r ^ (n : ℝ) = (r ^ p.val) ^ ((n : ℝ) / p.val) := by
    calc
      r ^ (n : ℝ) = r ^ (p.val * ((n : ℝ) / p.val)) := by
        congr 1
        field_simp [p.pos.ne']
      _ = (r ^ p.val) ^ ((n : ℝ) / p.val) :=
        Real.rpow_mul hr.le p.val ((n : ℝ) / p.val)
  have hmul :
      (PParabolic.Examples.Internal.Examples.sodaCanTime j * q ^ (p.val - 2)) ^ ((n : ℝ) / p.val) =
        PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((n : ℝ) / p.val) *
          q ^ ((p.val - 2) * ((n : ℝ) / p.val)) := by
    rw [Real.mul_rpow hs.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
  have hexp : 1 + (p.val - 2) * ((n : ℝ) / p.val) =
      ((n : ℝ) * (p.val - 2) + p.val) / p.val := by
    field_simp [p.pos.ne']
    ring
  have hqcombine : q * q ^ ((p.val - 2) * ((n : ℝ) / p.val)) =
      q ^ (1 + (p.val - 2) * ((n : ℝ) / p.val)) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_add hq (1 : ℝ) ((p.val - 2) * ((n : ℝ) / p.val))).symm
  calc
    q * PParabolic.intrinsicRadius p j q hq ^ n = q * r ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
    _ = q * (r ^ p.val) ^ ((n : ℝ) / p.val) := by rw [hrpow]
    _ = q * (PParabolic.Examples.Internal.Examples.sodaCanTime j * q ^ (p.val - 2)) ^ ((n : ℝ) / p.val) := by rw [hrad]
    _ = q * (PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((n : ℝ) / p.val) *
          q ^ ((p.val - 2) * ((n : ℝ) / p.val))) := by rw [hmul]
    _ = q ^ (1 + (p.val - 2) * ((n : ℝ) / p.val)) *
          PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((n : ℝ) / p.val) := by
            calc
              q * (PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((n : ℝ) / p.val) *
                  q ^ ((p.val - 2) * ((n : ℝ) / p.val))) =
                  (q * q ^ ((p.val - 2) * ((n : ℝ) / p.val))) *
                    PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((n : ℝ) / p.val) := by ring
              _ = _ := by rw [hqcombine]
    _ = q ^ (((n : ℝ) * (p.val - 2) + p.val) / p.val) *
          PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((n : ℝ) / p.val) := by rw [hexp]

private theorem soda_can_irregular_cylinder_upper {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.cuspDomain l θ)
    (a : ℝ) (ha : 0 < a) (j : ℕ)
    (hj : PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha ≤ j)
    (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (hlarge : 2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j < PParabolic.intrinsicRadius p j q hq) :
    ∃ dSmall dBig : PParabolic.CapacityDatum n,
      dSmall.radius = 2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ∧
      dSmall.bottom = -(9 / 2 : ℝ) * PParabolic.Examples.Internal.Examples.sodaCanTime j ∧
      dSmall.top = PParabolic.Examples.Internal.Examples.sodaCanTime j / 2 ∧ dSmall.height = a ∧
      dSmall.compactSet =
        {x : PParabolic.Space n | PParabolic.spatialLength x ≤ PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j} ×ˢ
          Icc (-4 * PParabolic.Examples.Internal.Examples.sodaCanTime j) (-2 * PParabolic.Examples.Internal.Examples.sodaCanTime j) ∧
      dBig.radius = 8 * T.scale * PParabolic.intrinsicRadius p j q hq ∧
      dBig.bottom = -5 * PParabolic.Examples.Internal.Examples.sodaCanTime j ∧ dBig.top = PParabolic.Examples.Internal.Examples.sodaCanTime j ∧
      dBig.height = a ∧ dBig.compactSet = dSmall.compactSet ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dBig).toReal ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dBig).toReal ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dSmall).toReal ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dSmall).toReal ≤
        2 * PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
          (a * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ^ n +
            a ^ (p.val - 1) * (PParabolic.Examples.Internal.Examples.sodaCanTime j *
              PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ^ ((n : ℝ) - p.val))) := by
  classical
  let s := PParabolic.Examples.Internal.Examples.sodaCanTime j
  let b := PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j
  let r := PParabolic.intrinsicRadius p j q hq
  let K := PParabolic.intrinsicTestSet T j q hq
  let Box : Set (PParabolic.Space n × ℝ) :=
    {x : PParabolic.Space n | PParabolic.spatialLength x ≤ b} ×ˢ Icc (-4*s) (-2*s)
  have hs : 0 < s := by dsimp [s]; exact soda_can_time_pos j
  have hb : 0 < b := by
    dsimp [b, PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius]
    exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) hs) hθ) _
  have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  obtain ⟨dSmall, hdR, hdBot, hdTop, hdA, hdK, hdFinite, hdBound⟩ :=
    (soda_can_cylinder_constant_spec hn p hp).2 b (2*s) a
      (-(9/2 : ℝ)*s) (-4*s) (s/2)
      hb (by positivity) ha (by nlinarith [hs]) (by nlinarith [hs])
  have hdSmallRadius : dSmall.radius = 2*b := by simpa [s, b] using hdR
  have hdSmallBot : dSmall.bottom = -(9/2 : ℝ)*s := by simpa [s] using hdBot
  have hdSmallTop : dSmall.top = s/2 := by simpa [s] using hdTop
  have hdSmallHeight : dSmall.height = a := hdA
  have hdSmallSet : dSmall.compactSet = Box := by
    rw [hdK]
    ext z
    simp only [Set.mem_prod, Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hx, ⟨ht1, ht2⟩⟩
      constructor
      · exact hx
      · constructor <;> nlinarith [hs, ht1, ht2]
    · rintro ⟨hx, ht⟩
      exact ⟨hx, ⟨by nlinarith [hs, ht.1], by nlinarith [hs, ht.2]⟩⟩
  have htest := soda_can_test_set_containment hn p hp hpn l θ hl hlp hθ a ha T hT j hj q hq hqa
  have hKbox : K ⊆ Box := by
    simpa [K, Box, s, b] using htest.2
  have hKcompact : IsCompact K := (PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry T j q hq).2.2.1
  have hRbig : 2*b < 8*T.scale*r := by
    have hscale : 1 < 8*T.scale := by nlinarith [T.four_lt_scale]
    have hbr : b < r := by nlinarith [hlarge]
    nlinarith [hr, hscale, hbr]
  have hR0 : 0 < 2*b := by positivity
  have hTscale : 0 < T.scale := by linarith [T.four_lt_scale]
  have hR1 : 0 < 8*T.scale*r := by positivity
  have hclosureR : closure (PParabolic.euclideanBall (n := n) (2*b)) ⊆
      PParabolic.euclideanBall (8*T.scale*r) := by
    intro x hx
    have hlen : PParabolic.spatialLength x ≤ 2*b :=
      soda_can_closure_ball_bound (n := n) (2*b) hx
    exact hlen.trans_lt hRbig
  let dBig : PParabolic.CapacityDatum n := {
    radius := 8*T.scale*r
    bottom := -5*PParabolic.intrinsicTime j
    top := PParabolic.intrinsicTime j
    height := dSmall.height
    compactSet := dSmall.compactSet
    radius_pos := hR1
    bottom_lt_top := by
      have ht : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
      linarith
    height_pos := dSmall.height_pos
    isCompact := dSmall.isCompact
    subset := by
      intro z hz
      have hz' : z ∈ Box := by simpa [hdSmallSet] using hz
      rcases hz' with ⟨hx, ⟨ht1, ht2⟩⟩
      constructor
      · exact (show PParabolic.spatialLength z.1 ≤ b from hx).trans_lt
          (lt_trans (by nlinarith [hb]) hRbig)
      · have htime : -5*s < z.2 ∧ z.2 < s := by
          exact ⟨by nlinarith [hs, ht1], by nlinarith [hs, ht2]⟩
        change -5 * PParabolic.intrinsicTime j < z.2 ∧ z.2 < PParabolic.intrinsicTime j
        simpa only [s, soda_can_time_eq_intrinsic_time] using htime
  }
  have hBoxCompact : IsCompact Box := by simpa [hdSmallSet] using dSmall.isCompact
  have hb0 : -5*s < -(9/2 : ℝ)*s := by nlinarith [hs]
  have hbc : -(9/2 : ℝ)*s < s/2 := by nlinarith [hs]
  have hc : s/2 < s := by nlinarith [hs]
  have hBoxSub : Box ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (2*b))
      (-(9/2 : ℝ)*s) (s/2) := by
    intro z hz
    rw [← hdSmallSet] at hz
    simpa [hdSmallRadius, hdSmallBot, hdSmallTop] using dSmall.subset hz
  have hdomain := PParabolic.Boundary.Internal.Necessity.necessity_domain_capacity_display hn p (Or.inr hp)
    dSmall.radius (8*T.scale*r) dSmall.bottom dSmall.top
    (-5*PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j) dSmall.height
    dSmall.radius_pos hR1 (by simpa [hdSmallRadius] using hclosureR)
    (by rw [← soda_can_time_eq_intrinsic_time, hdSmallBot]; exact hb0)
    dSmall.bottom_lt_top
    (by rw [← soda_can_time_eq_intrinsic_time, hdSmallTop]; exact hc)
    dSmall.height_pos dSmall.compactSet dSmall.isCompact dSmall.subset
  have hdomainReal :
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dBig).toReal ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dSmall).toReal := by
    cases hdSmallHeight
    simpa [dBig] using hdomain.2
  have hbigFinite : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dBig < ⊤ := by
    cases hdSmallHeight
    simpa [dBig] using
      lt_of_le_of_lt hdomain.1 hdFinite
  have hKsubset : K ⊆ dBig.compactSet := by
    simpa [dBig, hdSmallSet] using hKbox
  have hset := (PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p (Or.inr hp)
    dBig K hKcompact hKsubset).1
  let dK : PParabolic.CapacityDatum n := {dBig with compactSet := K, isCompact := hKcompact, subset :=
    (fun z hz => dBig.subset (hKsubset hz))}
  have hsetK : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dK ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dBig := by
    simpa [dK] using hset
  have hdataK : dK = PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq := by
    cases hdSmallHeight
    dsimp only [dK, dBig, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, r, K, s]
  have hsetReal :
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)).toReal ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dBig).toReal :=
    ENNReal.toReal_mono hbigFinite.ne (by rw [← hdataK]; exact hsetK)
  have hcapReal : PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq =
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)).toReal := by
    have hnonneg : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq := by
      change 0 ≤ _
      exact ENNReal.toReal_nonneg
    have hcons := PParabolic.Capacity.Internal.Capacity.compactCapacity_intrinsic_consistency hn p (Or.inr hp)
      T a ha j q hq
    have hreal0 :
        (ENNReal.ofReal (PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq)).toReal =
          PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq :=
      ENNReal.toReal_ofReal hnonneg
    exact hreal0.symm.trans (congrArg ENNReal.toReal hcons)
  have hsourceBound :
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dSmall).toReal ≤
        2 * PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
          (a*b^n + a^(p.val-1)*(s*b^((n:ℝ)-p.val))) := by
    have hraw := hdBound
    have hmul :
        PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
            (a*b^n + a^(p.val-1)*(2*s*b^((n:ℝ)-p.val))) ≤
          2 * PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
            (a*b^n + a^(p.val-1)*(s*b^((n:ℝ)-p.val))) := by
      have hC := (soda_can_cylinder_constant_spec hn p hp).1
      have hA : 0 ≤ a*b^n := by positivity
      let A := a*b^n
      let B := a^(p.val-1)*(s*b^((n:ℝ)-p.val))
      have hA' : 0 ≤ A := by dsimp [A]; exact hA
      have hCA : 0 ≤ PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A :=
        mul_nonneg hC.le hA'
      have hCAle : PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A ≤
          2 * (PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A) := by
        calc
          PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A ≤
              PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A +
                PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A := le_add_of_nonneg_right hCA
          _ = 2 * (PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A) := by ring
      have hcalc : PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * (A + 2*B) ≤
          2*PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp*(A+B) := by
        calc
          PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * (A + 2*B) =
              PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A +
                2 * (PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * B) := by ring
          _ ≤ 2 * (PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * A) +
                2 * (PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp * B) :=
            add_le_add_left hCAle _
          _ = 2*PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp*(A+B) := by ring
      convert hcalc using 1 <;> ring
    exact hraw.trans hmul
  refine ⟨dSmall, dBig, ?_, ?_, ?_, hdSmallHeight, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [s, b] using hdSmallRadius
  · simpa [s] using hdSmallBot
  · simpa [s] using hdSmallTop
  · exact hdSmallSet
  · change 8 * T.scale * r = 8 * T.scale * PParabolic.intrinsicRadius p j q hq
    rfl
  · change -5 * PParabolic.intrinsicTime j = -5 * s
    rw [← soda_can_time_eq_intrinsic_time]
  · change PParabolic.intrinsicTime j = s
    rw [← soda_can_time_eq_intrinsic_time]
  · simpa [dBig] using hdSmallHeight
  · rfl
  · exact hcapReal.trans_le hsetReal
  · exact ⟨hdomainReal, by simpa [s, b] using hsourceBound⟩

private theorem soda_can_irregular_large_radius {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.cuspDomain l θ)
    (a : ℝ) (ha : 0 < a) (j : ℕ)
    (hj : PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha ≤ j)
    (q : ℝ) (hq : 0 < q)
    (hqAdm : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j)
    (hlarge : 2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j < PParabolic.intrinsicRadius p j q hq) :
    let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
    q ^ (lam / p.val) <
        (PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / T.threshold) *
          (a * PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ n +
            a ^ (p.val - 1) *
              PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ ((n : ℝ) - p.val)) ∧
      a * PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ n +
          a ^ (p.val - 1) * PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ ((n : ℝ) - p.val) ≤
        2 * a ^ (p.val - 1) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ ((n : ℝ) - p.val) := by
  dsimp only
  let s := PParabolic.Examples.Internal.Examples.sodaCanTime j
  let b := PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j
  let d := PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  have hs : 0 < s := by dsimp [s]; exact soda_can_time_pos j
  have hb : 0 < b := by
    dsimp [b, PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius]
    exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) hs) hθ) _
  have hd : 0 < d := by
    dsimp [d, PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
    exact div_pos hb (Real.rpow_pos_of_pos hs _)
  have hdata : 1 ≤ j ∧
      ∃ hq' : 0 < q, q ≤ a ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq' >
          T.threshold * q * PParabolic.intrinsicRadius p j q hq' ^ n := by
    simpa only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet, Set.mem_setOf_eq] using hqAdm
  rcases hdata with ⟨_, hq', hqa, hadm⟩
  have hqeq : hq' = hq := Subsingleton.elim _ _
  subst hq'
  have hcap := soda_can_irregular_cylinder_upper hn p hp hpn l θ hl hlp hθ
    T hT a ha j hj q hq hqa hlarge
  rcases hcap with ⟨_dSmall, _dBig, _, _, _, _, _, _, _, _, _, _, hCapK,
    hCapDomain, hCapBound⟩
  have hstrict : T.threshold * (q * PParabolic.intrinsicRadius p j q hq ^ n) <
      2 * PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
        (a*b^n + a^(p.val-1)*(s*b^((n:ℝ)-p.val))) := by
    calc
      T.threshold * (q * PParabolic.intrinsicRadius p j q hq ^ n) =
          T.threshold * q * PParabolic.intrinsicRadius p j q hq ^ n := by ring
      _ < PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq := hadm
      _ ≤ 2 * PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
          (a*b^n + a^(p.val-1)*(s*b^((n:ℝ)-p.val))) :=
        le_trans hCapK (le_trans hCapDomain hCapBound)
  have hqr : q * PParabolic.intrinsicRadius p j q hq ^ n =
      q^(lam/p.val) * s^((n:ℝ)/p.val) := by
    simpa [lam, s] using
      (soda_can_q_radius_power_identity (n := n) p j q hq)
  have hbn : d^n * s^((n:ℝ)/p.val) = b^n := by
    simpa [d, s, b] using
      soda_can_normalized_power_scale (n := n) p l θ hl hθ j (n : ℝ)
  have hbnmp : d^((n:ℝ)-p.val) * s^(((n:ℝ)-p.val)/p.val) =
      b^((n:ℝ)-p.val) := by
    simpa [d, s, b] using
      soda_can_normalized_power_scale (n := n) p l θ hl hθ j ((n:ℝ)-p.val)
  have hboxscale :
      a*b^n + a^(p.val-1)*(s*b^((n:ℝ)-p.val)) =
        (a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val))*s^((n:ℝ)/p.val) := by
    have hsecond : s*b^((n:ℝ)-p.val) =
        d^((n:ℝ)-p.val) * s^((n:ℝ)/p.val) := by
      have hscombine : s * s ^ (((n : ℝ) - p.val) / p.val) =
          s ^ (1 + ((n : ℝ) - p.val) / p.val) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_add hs (1 : ℝ) (((n : ℝ) - p.val) / p.val)).symm
      calc
        s*b^((n:ℝ)-p.val) =
            s*(d^((n:ℝ)-p.val)*s^(((n:ℝ)-p.val)/p.val)) := by rw [hbnmp]
        _ = d^((n:ℝ)-p.val) * s^(1+((n:ℝ)-p.val)/p.val) := by
          calc
            s*(d^((n:ℝ)-p.val)*s^(((n:ℝ)-p.val)/p.val)) =
                d^((n:ℝ)-p.val) *
                  (s*s^(((n:ℝ)-p.val)/p.val)) := by ring
            _ = _ := by rw [hscombine]
        _ = d^((n:ℝ)-p.val) * s^((n:ℝ)/p.val) := by
          congr 1
          field_simp [p.pos.ne']
          ring
    calc
      a*b^n + a^(p.val-1)*(s*b^((n:ℝ)-p.val)) =
          a*(d^n*s^((n:ℝ)/p.val)) +
            a^(p.val-1)*(d^((n:ℝ)-p.val)*s^((n:ℝ)/p.val)) := by rw [hbn, hsecond]
      _ = (a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val))*s^((n:ℝ)/p.val) := by ring
  have hS : 0 < s^((n:ℝ)/p.val) := Real.rpow_pos_of_pos hs _
  have hstrictNorm :
      T.threshold * (q^(lam/p.val) * s^((n:ℝ)/p.val)) <
        2*PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
          ((a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val))*s^((n:ℝ)/p.val)) := by
    simpa [hqr, hboxscale] using hstrict
  have hcancel : T.threshold * q^(lam/p.val) <
      2*PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
        (a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val)) := by
    have hfactored :
        (T.threshold * q^(lam/p.val)) * s^((n:ℝ)/p.val) <
          (2*PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
            (a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val))) *
              s^((n:ℝ)/p.val) := by
      simpa [mul_assoc] using hstrictNorm
    exact lt_of_mul_lt_mul_right hfactored hS.le
  have hqdiv : q^(lam/p.val) <
      (2*PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
        (a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val))) / T.threshold :=
    (lt_div_iff₀ T.threshold_pos).2 (by simpa [mul_comm] using hcancel)
  have hqbound : q^(lam/p.val) <
      (PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / T.threshold) *
        (a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val)) := by
    have heq :
        (2*PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant hn p hp *
          (a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val))) / T.threshold =
        (PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / T.threshold) *
          (a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val)) := by
      dsimp [PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant]
      field_simp [ne_of_gt T.threshold_pos]
    exact hqdiv.trans_eq heq
  have hdp : d^p.val ≤ a^(p.val-2) :=
    ((soda_can_index_threshold_spec p l θ a hp hl hlp hθ ha).2 j hj).2
  have hDsplit : d^((n:ℝ)-p.val) * d^p.val = d^n := by
    calc
      d^((n:ℝ)-p.val) * d^p.val = d^(((n:ℝ)-p.val)+p.val) :=
        (Real.rpow_add hd _ _).symm
      _ = d^(n:ℝ) := by
        congr 1
        exact sub_add_cancel (n : ℝ) p.val
      _ = d^n := Real.rpow_natCast d n
  have haDp : a*d^p.val ≤ a^(p.val-1) := by
    calc
      a*d^p.val ≤ a*a^(p.val-2) := mul_le_mul_of_nonneg_left hdp ha.le
      _ = a^(p.val-1) := by
        calc
          a*a^(p.val-2) = a^(1+(p.val-2)) := by
            simpa only [Real.rpow_one] using
              (Real.rpow_add ha (1 : ℝ) (p.val-2)).symm
          _ = a^(p.val-1) := by congr 1; ring
  have hterm : a*d^n ≤ a^(p.val-1)*d^((n:ℝ)-p.val) := by
    rw [← hDsplit]
    calc
      a*(d^((n:ℝ)-p.val)*d^p.val) =
          (a*d^p.val)*d^((n:ℝ)-p.val) := by ring
      _ ≤ a^(p.val-1)*d^((n:ℝ)-p.val) :=
        mul_le_mul_of_nonneg_right haDp (Real.rpow_nonneg hd.le _)
  have hsum : a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val) ≤
      2*a^(p.val-1)*d^((n:ℝ)-p.val) := by
    calc
      a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val) =
          a^(p.val-1)*d^((n:ℝ)-p.val) + a*d^n := by ring
      _ ≤ a^(p.val-1)*d^((n:ℝ)-p.val) +
          a^(p.val-1)*d^((n:ℝ)-p.val) := by
            calc
              a^(p.val-1)*d^((n:ℝ)-p.val) + a*d^n =
                  a*d^n + a^(p.val-1)*d^((n:ℝ)-p.val) := by ring
              _ ≤ a^(p.val-1)*d^((n:ℝ)-p.val) +
                  a^(p.val-1)*d^((n:ℝ)-p.val) := add_le_add_left hterm _
      _ = 2*a^(p.val-1)*d^((n:ℝ)-p.val) := by ring
  exact ⟨hqbound, hsum⟩

private theorem soda_can_irregular_small_radius {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (_hpn : p.val < n) (l θ : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ)
    (j : ℕ) (_hj : 1 ≤ j) (q : ℝ) (hq : 0 < q)
    (hsmall : PParabolic.intrinsicRadius p j q hq ≤ 2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j) :
    q ≤ 2 ^ (p.val / (p.val - 2)) *
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val / (p.val - 2)) := by
  have hs : 0 < PParabolic.Examples.Internal.Examples.sodaCanTime j := soda_can_time_pos j
  have hb : 0 < PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j := by
    unfold PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius
    exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) hs) hθ) _
  have hr : 0 < PParabolic.intrinsicRadius p j q hq :=
    (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hpminus : 0 < p.val - 2 := by linarith
  have hpowrad : PParabolic.intrinsicRadius p j q hq ^ p.val ≤
      (2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j) ^ p.val :=
    Real.rpow_le_rpow hr.le hsmall p.pos.le
  have htwopow : (2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j) ^ p.val =
      2 ^ p.val * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ^ p.val :=
    Real.mul_rpow (by norm_num) hb.le
  have hscale : PParabolic.Examples.Internal.Examples.sodaCanTime j * q ^ (p.val - 2) ≤
      PParabolic.Examples.Internal.Examples.sodaCanTime j *
        (2 ^ p.val * PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) := by
    rw [← soda_can_intrinsic_radius_power_identity p j q hq]
    calc
      PParabolic.intrinsicRadius p j q hq ^ p.val ≤
          (2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j) ^ p.val := hpowrad
      _ = 2 ^ p.val * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j ^ p.val := htwopow
      _ = PParabolic.Examples.Internal.Examples.sodaCanTime j *
          (2 ^ p.val * PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) := by
        have hroot : 0 < PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val) :=
          Real.rpow_pos_of_pos hs _
        have hdpos : 0 < PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j := by
          rw [PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
          exact div_pos hb hroot
        have hbrel : PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j =
            PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val) := by
          dsimp [PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
          field_simp [hroot.ne']
        have htimeRootNonneg : 0 ≤ PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val) := hroot.le
        rw [hbrel, Real.mul_rpow hdpos.le htimeRootNonneg]
        have htimepow : (PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val)) ^ p.val = PParabolic.Examples.Internal.Examples.sodaCanTime j := by
          calc
            (PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / p.val)) ^ p.val =
                PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((1 / p.val) * p.val) :=
                  (Real.rpow_mul hs.le _ _).symm
            _ = PParabolic.Examples.Internal.Examples.sodaCanTime j := by
              rw [show (1 / p.val) * p.val = 1 by field_simp [p.pos.ne'],
                Real.rpow_one]
        rw [htimepow]
        ring
  have hqpow : q ^ (p.val - 2) ≤
      2 ^ p.val * PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val :=
    le_of_mul_le_mul_left hscale hs
  have hexp : (p.val - 2) * (1 / (p.val - 2)) = 1 := by
    field_simp [ne_of_gt hpminus]
  have hleft : (q ^ (p.val - 2)) ^ (1 / (p.val - 2)) = q := by
    rw [← Real.rpow_mul hq.le, hexp, Real.rpow_one]
  have hright :
      (2 ^ p.val * PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^
          (1 / (p.val - 2)) =
        2 ^ (p.val / (p.val - 2)) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val / (p.val - 2)) := by
    have hdpos : 0 < PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j := by
      rw [PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
      exact div_pos hb (Real.rpow_pos_of_pos hs _)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hdpos.le _)]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul hdpos.le]
    congr 1 <;> ring
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) hqpow
    (one_div_nonneg.mpr hpminus.le)
  calc
    q = (q ^ (p.val - 2)) ^ (1 / (p.val - 2)) := hleft.symm
    _ ≤ (2 ^ p.val * PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^
        (1 / (p.val - 2)) := hroot
    _ = _ := hright

private theorem soda_can_small_radius_unified {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ a : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) (ha : 0 < a)
    (j : ℕ)
    (hj : PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha ≤ j)
    (q : ℝ) (hq : 0 < q)
    (hsmall : PParabolic.intrinsicRadius p j q hq ≤ 2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j) :
    let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
    q ≤ 2 ^ (p.val / (p.val - 2)) *
        PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val / (p.val - 2)) ∧
      2 ^ (p.val / (p.val - 2)) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val / (p.val - 2)) =
        2 ^ (p.val / (p.val - 2)) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val * ((n : ℝ) - p.val) / lam) *
          (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^
            (p.val * (p.val - 1) / (lam * (p.val - 2))) ∧
      2 ^ (p.val / (p.val - 2)) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val * ((n : ℝ) - p.val) / lam) *
          (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^
            (p.val * (p.val - 1) / (lam * (p.val - 2))) ≤
        2 ^ (p.val / (p.val - 2)) * a ^ (p.val * (p.val - 1) / lam) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val * ((n : ℝ) - p.val) / lam) := by
  dsimp only
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  have hpminus : 0 < p.val - 2 := by linarith
  have hLam : 0 < lam := by dsimp [lam]; positivity
  have hdpos : 0 < PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j := by
    rw [PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
    exact div_pos
      (Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num)
        (soda_can_time_pos j)) hθ) _)
      (Real.rpow_pos_of_pos (soda_can_time_pos j) _)
  have hidx := soda_can_index_threshold_spec p l θ a hp hl hlp hθ ha
  have hj1 : 1 ≤ j := by omega
  have hsmall' := soda_can_irregular_small_radius (n := n) _hn p hp hpn l θ hl hlp hθ
    j hj1 q hq hsmall
  have hdp : PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val ≤ a ^ (p.val - 2) :=
    (hidx.2 j hj).2
  let A : ℝ := p.val * ((n : ℝ) - p.val) / lam
  let B : ℝ := p.val * (p.val - 1) / (lam * (p.val - 2))
  have hApos : 0 < A := by dsimp [A, lam]; positivity
  have hpminus1 : 0 < p.val - 1 := by linarith
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hexp : A + p.val * B = p.val / (p.val - 2) := by
    dsimp [A, B, lam]
    field_simp [ne_of_gt hLam, ne_of_gt hpminus]
    ring
  have hcombine :
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ A *
        (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^ B =
        PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val / (p.val - 2)) := by
    calc
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ A *
          (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^ B =
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (A + p.val * B) := by
            calc
              _ = PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ A *
                    PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val * B) := by
                  rw [(Real.rpow_mul hdpos.le p.val B).symm]
              _ = _ := (Real.rpow_add hdpos A (p.val * B)).symm
      _ = PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val / (p.val - 2)) := by
        rw [hexp]
  have hAheight :
      (a ^ (p.val - 2)) ^ B = a ^ (p.val * (p.val - 1) / lam) := by
    rw [← Real.rpow_mul ha.le (p.val - 2) B]
    congr 1
    dsimp [B]
    field_simp [ne_of_gt hLam, ne_of_gt hpminus]
  have hBmono :
      (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^ B ≤
        (a ^ (p.val - 2)) ^ B :=
    Real.rpow_le_rpow (Real.rpow_nonneg hdpos.le _) hdp hBpos.le
  refine ⟨hsmall', ?_, ?_⟩
  · change 2 ^ (p.val / (p.val - 2)) *
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val / (p.val - 2)) =
        2 ^ (p.val / (p.val - 2)) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ A *
            (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^ B
    rw [← hcombine]
    ring
  · calc
      2 ^ (p.val / (p.val - 2)) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ A *
          (PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ p.val) ^ B ≤
          2 ^ (p.val / (p.val - 2)) *
            PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ A *
            (a ^ (p.val - 2)) ^ B := by
              apply mul_le_mul_of_nonneg_left hBmono
              positivity
      _ = 2 ^ (p.val / (p.val - 2)) * a ^
            (p.val * (p.val - 1) / lam) *
            PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ A := by
              rw [hAheight]
              ring

@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Cstar : ℝ) (hCstar : 0 < Cstar) : ℝ :=
  max (2 ^ (p.val / (p.val - 2)))
    ((2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) ^
      (p.val / ((n : ℝ) * (p.val - 2) + p.val)))

private theorem soda_can_admissible_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n)
    (Cstar : ℝ) (hCstar : 0 < Cstar)
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.cuspDomain l θ)
    (hTstar : T.threshold = Cstar)
    (a : ℝ) (ha : 0 < a) (j : ℕ)
    (hj : PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha ≤ j)
    (q : ℝ) (hq : 0 < q)
    (hqAdm : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j) :
    let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
    let C := PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant hn p hp Cstar hCstar
    q ≤ C * a ^ (p.val * (p.val - 1) / lam) *
      PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ (p.val * ((n : ℝ) - p.val) / lam) := by
  dsimp only
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let d := PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j
  let C := PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant hn p hp Cstar hCstar
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hpminus : 0 < p.val - 2 := by linarith
  have hnp : 0 < (n : ℝ) - p.val := by exact_mod_cast (sub_pos.mpr hpn)
  have hd : 0 < d := by
    dsimp [d, PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
    exact div_pos
      (Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (soda_can_time_pos j)) hθ) _)
      (Real.rpow_pos_of_pos (soda_can_time_pos j) _)
  have hboundAll :
      q ≤ C * a ^ (p.val * (p.val - 1) / lam) *
        d ^ (p.val * ((n : ℝ) - p.val) / lam) := by
    have hdata : 1 ≤ j ∧ ∃ hq' : 0 < q, q ≤ a ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq' >
          T.threshold * q * PParabolic.intrinsicRadius p j q hq' ^ n := by
      simpa only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet, Set.mem_setOf_eq] using hqAdm
    rcases hdata with ⟨_, hq', hqa, _hadm⟩
    have hqeq : hq' = hq := Subsingleton.elim _ _
    subst hq'
    have hradiusPos : 0 < PParabolic.intrinsicRadius p j q hq :=
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    by_cases hsmall : PParabolic.intrinsicRadius p j q hq ≤ 2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j
    · have hbound := soda_can_small_radius_unified hn p hp hpn l θ a hl hlp hθ ha
        j hj q hq hsmall
      have hsmallRaw :
          q ≤ 2 ^ (p.val / (p.val - 2)) *
            a ^ (p.val * (p.val - 1) / lam) *
              d ^ (p.val * ((n : ℝ) - p.val) / lam) := by
       calc
        q ≤ 2 ^ (p.val / (p.val - 2)) * d ^ (p.val / (p.val - 2)) := by
          simpa [d] using hbound.1
        _ = 2 ^ (p.val / (p.val - 2)) * d ^ (p.val * ((n : ℝ) - p.val) / lam) *
            (d ^ p.val) ^ (p.val * (p.val - 1) /
              (lam * (p.val - 2))) := by simpa [d, lam] using hbound.2.1
        _ ≤ 2 ^ (p.val / (p.val - 2)) * a ^ (p.val * (p.val - 1) / lam) *
            d ^ (p.val * ((n : ℝ) - p.val) / lam) := by
          simpa [d, lam, mul_assoc, mul_left_comm, mul_comm] using hbound.2.2
      have hCgeSmall : 2 ^ (p.val / (p.val - 2)) ≤ C := by
        dsimp [C, PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant]
        exact le_max_left _ _
      calc
        q ≤ 2 ^ (p.val / (p.val - 2)) *
            a ^ (p.val * (p.val - 1) / lam) *
              d ^ (p.val * ((n : ℝ) - p.val) / lam) := hsmallRaw
        _ ≤ C * a ^ (p.val * (p.val - 1) / lam) *
            d ^ (p.val * ((n : ℝ) - p.val) / lam) := by
          calc
            (2 ^ (p.val / (p.val - 2)) *
                a ^ (p.val * (p.val - 1) / lam)) *
                  d ^ (p.val * ((n : ℝ) - p.val) / lam) ≤
                (C * a ^ (p.val * (p.val - 1) / lam)) *
                  d ^ (p.val * ((n : ℝ) - p.val) / lam) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCgeSmall (Real.rpow_nonneg ha.le _))
                (Real.rpow_nonneg hd.le _)
            _ = _ := by ring
    · have hlarge : 2 * PParabolic.Examples.Internal.Examples.sodaCanBoundaryRadius l θ j < PParabolic.intrinsicRadius p j q hq :=
        lt_of_not_ge hsmall
      have hbound := soda_can_irregular_large_radius hn p hp hpn l θ hl hlp hθ
        T hT a ha j hj q hq hqAdm hlarge
      have hbase := hbound.1
      have hsum := hbound.2
      have hcoeff : 0 < PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar := by
        apply div_pos
        · unfold PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant
          exact mul_pos (by norm_num) (soda_can_cylinder_constant_spec hn p hp).1
        · exact hCstar
      have hlargePow : q ^ (lam / p.val) <
          (2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) *
            (a ^ (p.val - 1) * d ^ ((n : ℝ) - p.val)) := by
        calc
          q ^ (lam / p.val) <
              (PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) *
                (a * d ^ n + a ^ (p.val - 1) * d ^ ((n : ℝ) - p.val)) := by
            simpa [lam, d, hTstar] using hbase
          _ ≤ (PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) *
              (2 * a ^ (p.val - 1) * d ^ ((n : ℝ) - p.val)) :=
            mul_le_mul_of_nonneg_left (by simpa [d] using hsum) hcoeff.le
          _ = _ := by ring
      have he : (lam / p.val) * (p.val / lam) = 1 := by
        field_simp [ne_of_gt p.pos, ne_of_gt hlam]
      have hroot := Real.rpow_lt_rpow
        (Real.rpow_nonneg hq.le _) hlargePow (div_pos p.pos hlam)
      have hqroot : q ≤
          ((2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) *
            (a ^ (p.val - 1) * d ^ ((n : ℝ) - p.val))) ^ (p.val / lam) := by
        calc
          q = (q ^ (lam / p.val)) ^ (p.val / lam) := by
            rw [← Real.rpow_mul hq.le, he, Real.rpow_one]
          _ ≤ _ := hroot.le
      have hconstPos : 0 <
          2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar := by
        unfold PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant PParabolic.Examples.Internal.Examples.sodaCanCylinderConstant
        have hcy := (soda_can_cylinder_constant_spec hn p hp).1
        positivity
      have haPowPos : 0 < a ^ (p.val - 1) := Real.rpow_pos_of_pos ha _
      have hdPowPos : 0 < d ^ ((n : ℝ) - p.val) := Real.rpow_pos_of_pos hd _
      have hfactor :
          ((2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) *
            (a ^ (p.val - 1) * d ^ ((n : ℝ) - p.val))) ^ (p.val / lam) =
          ((2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) ^ (p.val / lam)) *
            a ^ (p.val * (p.val - 1) / lam) *
              d ^ (p.val * ((n : ℝ) - p.val) / lam) := by
        have heA : (p.val - 1) * (p.val / lam) =
            p.val * (p.val - 1) / lam := by
          field_simp [ne_of_gt hlam]
        have heD : ((n : ℝ) - p.val) * (p.val / lam) =
            p.val * ((n : ℝ) - p.val) / lam := by
          field_simp [ne_of_gt hlam]
        rw [Real.mul_rpow hconstPos.le (mul_nonneg haPowPos.le hdPowPos.le),
          Real.mul_rpow haPowPos.le hdPowPos.le,
          ← Real.rpow_mul ha.le, ← Real.rpow_mul hd.le, heA, heD]
        ring
      have hlargeTerm :
          q ≤ ((2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) ^
              (p.val / lam)) * a ^ (p.val * (p.val - 1) / lam) *
            d ^ (p.val * ((n : ℝ) - p.val) / lam) := by
        rw [← hfactor]
        exact hqroot
      have hCge :
          (2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) ^
              (p.val / lam) ≤ C := by
        dsimp [C, PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant]
        exact le_max_right _ _
      have hCscale :
          ((2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) ^
              (p.val / lam)) * a ^ (p.val * (p.val - 1) / lam) *
            d ^ (p.val * ((n : ℝ) - p.val) / lam) ≤
          C * a ^ (p.val * (p.val - 1) / lam) *
            d ^ (p.val * ((n : ℝ) - p.val) / lam) := by
        calc
          ((2 * PParabolic.Examples.Internal.Examples.sodaCanIrregularCapacityConstant hn p hp / Cstar) ^
                (p.val / lam) * a ^ (p.val * (p.val - 1) / lam)) *
              d ^ (p.val * ((n : ℝ) - p.val) / lam) ≤
            (C * a ^ (p.val * (p.val - 1) / lam)) *
              d ^ (p.val * ((n : ℝ) - p.val) / lam) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCge (Real.rpow_nonneg ha.le _))
              (Real.rpow_nonneg hd.le _)
          _ = _ := by ring
      exact hlargeTerm.trans hCscale
  exact hboundAll

private theorem soda_can_time_dyadic_rpow (j : ℕ) :
    PParabolic.Examples.Internal.Examples.sodaCanTime j = (2 : ℝ) ^ (-(j : ℝ)) := by
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
    norm_num [Real.rpow_neg, Real.rpow_one]
  calc
    PParabolic.Examples.Internal.Examples.sodaCanTime j = (1 / 2 : ℝ) ^ j := rfl
    _ = ((2 : ℝ) ^ (-1 : ℝ)) ^ (j : ℝ) := by
      rw [hhalf, ← Real.rpow_natCast]
    _ = (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-1 : ℝ) (j : ℝ)]
      congr 1
      push_cast
      ring

private theorem soda_can_normalized_decay_power {n : ℕ} (p : PParabolic.Exponent)
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ)
    (j : ℕ) (γ : ℝ) :
    PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ γ =
      (4 / θ) ^ (γ / l) *
        (2 : ℝ) ^ (-(j : ℝ) * γ * (1 / l - 1 / p.val)) := by
  have hp : 0 < p.val := by linarith
  have hs : 0 < PParabolic.Examples.Internal.Examples.sodaCanTime j := soda_can_time_pos j
  have hb : 0 < 4 / θ := by positivity
  have hδ : 0 < 1 / l - 1 / p.val := by
    rw [sub_pos, div_lt_div_iff₀ hp hl]
    norm_num
    exact hlp
  have hformula := soda_can_normalized_radius_formula p.val l θ hl hp hθ j
  calc
    PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ γ =
        ((4 / θ) ^ (1 / l) * PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l - 1 / p.val)) ^ γ := by
      rw [hformula]
    _ = ((4 / θ) ^ (1 / l)) ^ γ *
        (PParabolic.Examples.Internal.Examples.sodaCanTime j ^ (1 / l - 1 / p.val)) ^ γ :=
      Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hs.le _)
    _ = (4 / θ) ^ (γ / l) *
        PParabolic.Examples.Internal.Examples.sodaCanTime j ^ ((1 / l - 1 / p.val) * γ) := by
      rw [← Real.rpow_mul hb.le, ← Real.rpow_mul hs.le]
      congr 1 <;> ring
    _ = (4 / θ) ^ (γ / l) *
        ((2 : ℝ) ^ (-(j : ℝ))) ^ ((1 / l - 1 / p.val) * γ) := by
      rw [soda_can_time_dyadic_rpow]
    _ = (4 / θ) ^ (γ / l) *
        (2 : ℝ) ^ (-(j : ℝ) * γ * (1 / l - 1 / p.val)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_irregular_decay {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n)
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ)
    (a : ℝ) (ha : 0 < a) :
    let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      ∀ (Cstar : ℝ) (hCstar : 0 < Cstar) (T : PParabolic.IntrinsicData n p)
        (hT : T.theta = PParabolic.Examples.cuspDomain l θ) (hTstar : T.threshold = Cstar),
        let C := PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant hn p hp Cstar hCstar
        ∀ j : ℕ, j₀ ≤ j →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤
            C * a ^ (p.val * (p.val - 1) / lam) *
              (4 / θ) ^ (p.val * ((n : ℝ) - p.val) / (l * lam)) *
              (2 : ℝ) ^ (-(j : ℝ) * ((n : ℝ) - p.val) * (p.val - l) /
                (l * lam)) := by
  let j₀ := PParabolic.Examples.Internal.Examples.sodaCanIndexThreshold p l θ a hp hl hlp hθ ha
  have hidx := Wiener.Examples.soda_can_index_threshold_spec p l θ a hp hl hlp hθ ha
  refine ⟨j₀, hidx.1, ?_⟩
  intro Cstar hCstar T hT hTstar
  dsimp only
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let C := PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant hn p hp Cstar hCstar
  let gamma : ℝ := p.val * ((n : ℝ) - p.val) / lam
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hnp : 0 < (n : ℝ) - p.val := by exact_mod_cast (sub_pos.mpr hpn)
  have hpminus : 0 < p.val - 2 := by linarith
  have hgammaPos : 0 < gamma := by
    dsimp [gamma]
    exact div_pos (mul_pos p.pos hnp) hlam
  have hd : 0 < PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ 1 := by
    dsimp [PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
    exact div_pos
      (Real.rpow_pos_of_pos
        (div_pos (mul_pos (by norm_num) (Wiener.Examples.soda_can_time_pos 1)) hθ) _)
      (Real.rpow_pos_of_pos (Wiener.Examples.soda_can_time_pos 1) _)
  intro j hj
  have hqbound : ∀ q : ℝ, q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j →
      q ≤ C * a ^ (p.val * (p.val - 1) / lam) *
        PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ gamma := by
    intro q hqmem
    have hqmem' := hqmem
    rcases hqmem with ⟨_, hq, _, _⟩
    have hidxj : j₀ ≤ j := hj
    exact Wiener.Examples.soda_can_admissible_bound hn p hp hpn Cstar hCstar l θ hl hlp hθ
      T hT hTstar a ha j hidxj q hq hqmem'
  have hCnonneg : 0 ≤ C := by
    dsimp [C, PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant]
    positivity
  have hcoeff : 0 ≤ C * a ^ (p.val * (p.val - 1) / lam) :=
    mul_nonneg hCnonneg (Real.rpow_nonneg ha.le _)
  have hscale := Wiener.Examples.soda_can_normalized_decay_power (n := n) p l θ hl hlp hθ j gamma
  have hboundSup : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤
      C * a ^ (p.val * (p.val - 1) / lam) *
        PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ gamma := by
    change sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∪ {0}) ≤ _
    apply csSup_le (s := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∪ {0})
      ⟨0, Or.inr (Set.mem_singleton 0)⟩
    intro x hx
    rcases hx with hx | hx
    · exact hqbound x hx
    · simpa only [Set.mem_singleton_iff.mp hx] using
        (mul_nonneg hcoeff (Real.rpow_nonneg
          (le_of_lt (by
            dsimp [PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius]
            exact div_pos
              (Real.rpow_pos_of_pos
                (div_pos (mul_pos (by norm_num) (Wiener.Examples.soda_can_time_pos j)) hθ) _)
              (Real.rpow_pos_of_pos (Wiener.Examples.soda_can_time_pos j) _))) _))
  have hdecay := hboundSup
  rw [hscale] at hdecay
  have hbeta :
      gamma * (1 / l - 1 / p.val) =
        ((n : ℝ) - p.val) * (p.val - l) / (l * lam) := by
    dsimp [gamma]
    field_simp [ne_of_gt hl, ne_of_gt p.pos, ne_of_gt hlam]
  have hpowexp : -(j : ℝ) * gamma * (1 / l - 1 / p.val) =
      -(j : ℝ) * ((n : ℝ) - p.val) * (p.val - l) / (l * lam) := by
    calc
      -(j : ℝ) * gamma * (1 / l - 1 / p.val) =
          -(j : ℝ) * (gamma * (1 / l - 1 / p.val)) := by ring
      _ = -(j : ℝ) * (((n : ℝ) - p.val) * (p.val - l) / (l * lam)) := by
        rw [hbeta]
      _ = _ := by ring
  have hF : gamma / l =
      p.val * ((n : ℝ) - p.val) / (l * lam) := by
    dsimp [gamma]
    field_simp [ne_of_gt hl, ne_of_gt hlam]
  calc
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤
        C * a ^ (p.val * (p.val - 1) / lam) *
          PParabolic.Examples.Internal.Examples.sodaCanNormalizedRadius p.val l θ j ^ gamma := hboundSup
    _ = C * a ^ (p.val * (p.val - 1) / lam) *
        ((4 / θ) ^ (gamma / l) *
          (2 : ℝ) ^ (-(j : ℝ) * gamma * (1 / l - 1 / p.val))) := by
      rw [hscale]
    _ = C * a ^ (p.val * (p.val - 1) / lam) *
        (4 / θ) ^ (p.val * ((n : ℝ) - p.val) / (l * lam)) *
          (2 : ℝ) ^ (-(j : ℝ) * ((n : ℝ) - p.val) * (p.val - l) /
            (l * lam)) := by
      rw [hF, hpowexp]
      ring

private theorem soda_can_omega_le_height {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      2 < p.val) (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  classical
  let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}
  have hB : BddAbove S := by
    refine ⟨a, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · rcases hx with ⟨_, _, hqa, _⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  have hzero : (0 : ℝ) ∈ S := Or.inr (Set.mem_singleton 0)
  constructor
  · change 0 ≤ sSup S
    exact le_csSup hB hzero
  · change sSup S ≤ a
    apply csSup_le ⟨0, hzero⟩
    intro x hx
    rcases hx with hx | hx
    · rcases hx with ⟨_, _, hqa, _⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le

theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_irregular_series_converges {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (Cstar : ℝ) (hCstar : 0 < Cstar)
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.cuspDomain l θ)
    (hTstar : T.threshold = Cstar) (a : ℝ) (ha : 0 < a) :
    Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  classical
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let C := PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant hn p hp Cstar hCstar
  let beta : ℝ := ((n : ℝ) - p.val) * (p.val - l) / (l * lam)
  let A : ℝ := C * a ^ (p.val * (p.val - 1) / lam) *
    (4 / θ) ^ (p.val * ((n : ℝ) - p.val) / (l * lam))
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hnp : 0 < (n : ℝ) - p.val := by exact_mod_cast (sub_pos.mpr hpn)
  have hpl : 0 < p.val - l := by linarith
  have hbeta : 0 < beta := by
    dsimp [beta]
    exact div_pos (mul_pos hnp hpl) (mul_pos hl hlam)
  have hz : 0 < (2 : ℝ) ^ (-beta) := Real.rpow_pos_of_pos (by norm_num) _
  have hzlt : (2 : ℝ) ^ (-beta) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hbeta)
  have hgeo : Summable (fun j : ℕ => ((2 : ℝ) ^ (-beta)) ^ j) :=
    summable_geometric_of_lt_one hz.le hzlt
  obtain ⟨j₀, hj₀, hdecayAll⟩ :=
    PParabolic.Examples.Internal.Examples.soda_can_irregular_decay hn p hp hpn l θ hl hlp hθ a ha
  have hdecay := hdecayAll Cstar hCstar T hT hTstar
  have hhead : Summable (fun j : ℕ => if j < j₀ then a else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range j₀)
    intro j hj
    have hj' : j₀ ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    simp [not_lt.mpr hj']
  have hmajorSeries : Summable (fun j : ℕ =>
      (if j < j₀ then a else 0) + A * ((2 : ℝ) ^ (-beta)) ^ j) := by
    exact hhead.add (hgeo.mul_left A)
  have hAnonneg : 0 ≤ A := by
    dsimp [A, C, PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant]
    positivity
  have hExp (j : ℕ) :
      -(j : ℝ) * ((n : ℝ) - p.val) * (p.val - l) / (l * lam) =
        -(j : ℝ) * beta := by
    dsimp [beta]
    field_simp [ne_of_gt hl, ne_of_gt hlam]
  have hωnonneg (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j :=
    (Wiener.Examples.soda_can_omega_le_height hn p (Or.inr hp) T a ha j).1
  have hmajor (j : ℕ) :
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤
        (if j < j₀ then a else 0) + A * ((2 : ℝ) ^ (-beta)) ^ j := by
    by_cases hj : j < j₀
    · calc
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤ a :=
          (Wiener.Examples.soda_can_omega_le_height hn p (Or.inr hp) T a ha j).2
        _ ≤ a + A * ((2 : ℝ) ^ (-beta)) ^ j := by
          exact le_add_of_nonneg_right (mul_nonneg hAnonneg (pow_nonneg hz.le j))
        _ = (if j < j₀ then a else 0) + A * ((2 : ℝ) ^ (-beta)) ^ j := by simp [hj]
    · have hj' : j₀ ≤ j := by omega
      have htail := hdecay j hj'
      have hpow : ((2 : ℝ) ^ (-beta)) ^ j =
          (2 : ℝ) ^ (-(j : ℝ) * beta) := by
        calc
          ((2 : ℝ) ^ (-beta)) ^ j =
              ((2 : ℝ) ^ (-beta)) ^ (j : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (2 : ℝ) ^ ((-beta) * (j : ℝ)) :=
            (Real.rpow_mul (x := (2 : ℝ)) (by norm_num) (-beta) (j : ℝ)).symm
          _ = (2 : ℝ) ^ (-(j : ℝ) * beta) := by congr 1 <;> ring
      have htail' : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤
          A * ((2 : ℝ) ^ (-beta)) ^ j := by
        calc
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤
              C * a ^ (p.val * (p.val - 1) / lam) *
                (4 / θ) ^ (p.val * ((n : ℝ) - p.val) / (l * lam)) *
                  (2 : ℝ) ^ (-(j : ℝ) * ((n : ℝ) - p.val) * (p.val - l) /
                    (l * lam)) := by simpa [C, lam] using htail
          _ = A * ((2 : ℝ) ^ (-beta)) ^ j := by
            rw [hpow]
            rw [← hExp j]
      simpa [not_lt.mpr hj'] using htail'
  exact Summable.of_nonneg_of_le hωnonneg hmajor hmajorSeries

theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_irregular_application {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.cuspDomain l θ)
      ⟨0, (PParabolic.Examples.Internal.Examples.soda_can_domain_bounded_open_boundary hn p hp hpn l θ hl hθ).2.2.2.2.2⟩ := by
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.Examples.cuspDomain l θ
  have hdom := PParabolic.Examples.Internal.Examples.soda_can_domain_bounded_open_boundary hn p hp hpn l θ hl hθ
  have hfront : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
    simpa [Θ] using hdom.2.2.2.2.2
  rcases PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inr hp) with
    ⟨L, Cstar, c₀, η, hL, hC, hLs, hrest⟩
  rcases hrest with ⟨_hc, _hc1, _hη, _hη4, _hrec, hcriterion⟩
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, hdom.1, hdom.2.2.1, hfront, hL, hC, hLs⟩
  have hcrit := hcriterion Θ hdom.1 hdom.2.2.1 hfront
  have hsum : Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T 1 (by norm_num)) := by
    exact PParabolic.Examples.Internal.Examples.soda_can_irregular_series_converges hn p hp hpn Cstar hC
      l θ hl hlp hθ T (by rfl) (by rfl) 1 (by norm_num)
  have hωnonneg (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T 1 (by norm_num) j :=
    (Wiener.Examples.soda_can_omega_le_height hn p (Or.inr hp) T 1 (by norm_num) j).1
  have hnotdiv :
      ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T 1 (by norm_num)) := by
    intro hdiv
    unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at hdiv
    apply hdiv
    refine ⟨∑' j : ℕ, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T 1 (by norm_num) j, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact hsum.sum_le_tsum _ (fun j _ => hωnonneg j)
  intro hregular
  have hdivAll := hcrit.1.mp hregular
  exact hnotdiv (hdivAll 1 (by norm_num))

end Wiener.Examples
