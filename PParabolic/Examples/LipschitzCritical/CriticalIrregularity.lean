/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Equation.Scaling.IntrinsicGeometry
import PParabolic.Analysis.Series.SeriesDivergence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

open Set Filter Topology MeasureTheory Wiener Wiener.Sufficiency Wiener.Selection Wiener.PotentialTheory
open scoped BigOperators

namespace Wiener.Examples

/-- The graph domain from equation `g-lipschitz-critical-domain`.
The last coordinate is the coordinate with index `n - 1`.
-/
@[expose] def _root_.PParabolic.Examples.lipschitzCriticalDomain {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (M : ℝ) : Set (PParabolic.Space n × ℝ) :=
  {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 1 ∧
    -M * |z.2| ^ (1 / p.val) < z.1 ⟨n - 1, by omega⟩}

private theorem lipschitzCritical_spatialLength_smul_basisVec_aux {n : ℕ} (i : Fin n) (r : ℝ) :
    PParabolic.spatialLength (r • PParabolic.FunctionSpaces.Internal.basisVec i) = |r| := by
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  change ‖PParabolic.HilbertVec.ofVecL n (r • PParabolic.FunctionSpaces.Internal.basisVec i)‖ = |r|
  rw [map_smul, norm_smul]
  simp [PParabolic.FunctionSpaces.Internal.basisVec, PParabolic.HilbertVec.ofVecL_apply, PiLp.norm_single]

/-- The graph domain is open and bounded, with the origin on its boundary.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_basic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 1 < p.val) (M : ℝ) (_hM : 0 < M) :
    IsOpen (PParabolic.Examples.lipschitzCriticalDomain hn p M) ∧
      Bornology.IsBounded (PParabolic.Examples.lipschitzCriticalDomain hn p M) ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.lipschitzCriticalDomain hn p M) := by
  let i : Fin n := ⟨n - 1, by omega⟩
  let Θ := PParabolic.Examples.lipschitzCriticalDomain hn p M
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hball : IsOpen {z : PParabolic.Space n × ℝ | PParabolic.spatialLength z.1 < 1} :=
    isOpen_lt (hspatial.comp continuous_fst) continuous_const
  have htimeL : IsOpen {z : PParabolic.Space n × ℝ | -1 < z.2} :=
    isOpen_lt continuous_const continuous_snd
  have htimeU : IsOpen {z : PParabolic.Space n × ℝ | z.2 < 1} :=
    isOpen_lt continuous_snd continuous_const
  have hpow : Continuous (fun z : PParabolic.Space n × ℝ => |z.2| ^ (1 / p.val)) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p.val)).comp
      (continuous_abs.comp continuous_snd)
  have hcoord : Continuous (fun z : PParabolic.Space n × ℝ => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hgraph : IsOpen {z : PParabolic.Space n × ℝ | -M * |z.2| ^ (1 / p.val) < z.1 i} :=
    isOpen_lt (continuous_const.mul hpow) hcoord
  have hopen : IsOpen Θ := by
    simpa only [Θ, PParabolic.Examples.lipschitzCriticalDomain, Set.ofPred_and] using
      hball.inter (htimeL.inter (htimeU.inter hgraph))
  have hbounded : Bornology.IsBounded Θ := by
    apply ((PParabolic.Analysis.isBounded_euclideanBall (n := n) 1).prod
      (Metric.isBounded_Ioo (-1 : ℝ) 1)).subset
    intro z hz
    change PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 1 ∧ _ at hz
    exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
  have hnot : (0 : PParabolic.Space n × ℝ) ∉ Θ := by
    intro hz
    change PParabolic.spatialLength (0 : PParabolic.Space n) < 1 ∧ -1 < (0 : ℝ) ∧ (0 : ℝ) < 1 ∧
      -M * |(0 : ℝ)| ^ (1 / p.val) < (0 : PParabolic.Space n) i at hz
    rcases hz with ⟨_, _, _, hlast⟩
    have hpownz : (1 : ℝ) / p.val ≠ 0 := by positivity
    have hzero : |(0 : ℝ)| ^ (1 / p.val) = 0 := by rw [abs_zero, Real.zero_rpow hpownz]
    rw [hzero] at hlast
    simp at hlast
  have hclosure : (0 : PParabolic.Space n × ℝ) ∈ closure Θ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r := min (ε / 2) (1 / 2)
    have hr : 0 < r := by dsimp [r]; positivity
    have hrε : r < ε := by
      dsimp [r]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr1 : r < 1 := by
      dsimp [r]
      exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let z : PParabolic.Space n × ℝ := (r • PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    have hz : z ∈ Θ := by
      change PParabolic.spatialLength (r • PParabolic.FunctionSpaces.Internal.basisVec i) < 1 ∧ -1 < (0 : ℝ) ∧
        (0 : ℝ) < 1 ∧ -M * |(0 : ℝ)| ^ (1 / p.val) < (r • PParabolic.FunctionSpaces.Internal.basisVec i) i
      have hpownz : (1 : ℝ) / p.val ≠ 0 := by positivity
      have hzero : |(0 : ℝ)| ^ (1 / p.val) = 0 := by rw [abs_zero, Real.zero_rpow hpownz]
      constructor
      · rw [Wiener.Examples.lipschitzCritical_spatialLength_smul_basisVec_aux, abs_of_pos hr]
        exact hr1
      constructor
      · norm_num
      constructor
      · norm_num
      · rw [hzero]
        simpa [PParabolic.FunctionSpaces.Internal.basisVec, i] using hr
    have hdist : dist z (0 : PParabolic.Space n × ℝ) < ε := by
      dsimp [z]
      rw [dist_eq_norm]
      rw [sub_zero]
      change max ‖r • PParabolic.FunctionSpaces.Internal.basisVec i‖ ‖(0 : ℝ)‖ < ε
      have hnorm : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ = 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
      rw [norm_zero, max_eq_left (norm_nonneg (r • PParabolic.FunctionSpaces.Internal.basisVec i)), norm_smul, hnorm,
        mul_one, Real.norm_eq_abs,
        abs_of_pos hr]
      exact hrε
    exact ⟨z, hz, by simpa [dist_comm] using hdist⟩
  have hfront : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
    rw [hopen.frontier_eq]
    exact ⟨hclosure, hnot⟩
  exact ⟨hopen, hbounded, hfront⟩

private theorem lipschitzCriticalRadius_mono_aux (p : PParabolic.Exponent) (hp : 2 < p.val)
    (j : ℕ) {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (hqa : q ≤ a) :
    PParabolic.intrinsicRadius p j q hq ≤ PParabolic.intrinsicRadius p j a ha := by
  dsimp [PParabolic.intrinsicRadius]
  have ht : 0 < PParabolic.intrinsicTime j := intrinsicTime_pos j
  have hqbase : 0 < q ^ (p.val - 2) * PParabolic.intrinsicTime j := by positivity
  apply Real.rpow_le_rpow hqbase.le _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hq.le hqa (by linarith)) ht.le
where
  intrinsicTime_pos (j : ℕ) : 0 < PParabolic.intrinsicTime j := by
    dsimp [PParabolic.intrinsicTime]
    positivity

private theorem lipschitzCriticalRadius_formula_aux (p : PParabolic.Exponent) (j : ℕ)
    (a : ℝ) (ha : 0 < a) :
    PParabolic.intrinsicRadius p j a ha =
      a ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) := by
  dsimp [PParabolic.intrinsicRadius]
  have ht : 0 ≤ PParabolic.intrinsicTime j := by dsimp [PParabolic.intrinsicTime]; positivity
  rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) ht]
  rw [← Real.rpow_mul ha.le]
  congr 1
  field_simp [p.pos.ne']

private theorem lipschitzCriticalRadius_depth_lt_aux (p : PParabolic.Exponent) (hp : 2 < p.val)
    (M a : ℝ) (hM : 0 < M) (ha : 0 < a)
    (hsmall : a < (2 * M ^ p.val) ^ (1 / (p.val - 2))) (j : ℕ) :
    PParabolic.intrinsicRadius p j a ha < M * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val) := by
  have hs : 0 < PParabolic.intrinsicTime j := by
    dsimp [PParabolic.intrinsicTime]
    positivity
  have hexp : 0 < p.val - 2 := by linarith
  have hpower : a ^ (p.val - 2) < 2 * M ^ p.val := by
    have hh := Real.rpow_lt_rpow ha.le hsmall hexp
    have hmul : (1 / (p.val - 2)) * (p.val - 2) = 1 := by
      field_simp [ne_of_gt hexp]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * M ^ p.val), hmul,
      Real.rpow_one] at hh
    exact hh
  have hbase : a ^ (p.val - 2) * PParabolic.intrinsicTime j <
      M ^ p.val * (2 * PParabolic.intrinsicTime j) := by
    nlinarith [hpower, hs, Real.rpow_nonneg hM.le p.val]
  have hcmp := Real.rpow_lt_rpow (by positivity) hbase (by positivity : 0 < 1 / p.val)
  have hright : (M ^ p.val * (2 * PParabolic.intrinsicTime j)) ^ (1 / p.val) =
      M * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hM.le _) (by positivity)]
    rw [← Real.rpow_mul hM.le]
    congr 1
    field_simp [p.pos.ne']
    rw [Real.rpow_one]
  change (a ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val) <
    M * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val)
  rw [← hright]
  exact hcmp

/-- Small heights make every test radius smaller than the graph depth on the band.
-/
private theorem lipschitz_critical_small_radius_bound {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (_hpn : p.val < n)
    (M : ℝ) (hM : 0 < M) (a : ℝ) (ha : 0 < a)
    (hsmall : a < (2 * M ^ p.val) ^ (1 / (p.val - 2)))
    (j : ℕ) (_hj : 3 ≤ j) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (t : ℝ) (ht : t ∈ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) :
    PParabolic.intrinsicRadius p j q hq ≤ PParabolic.intrinsicRadius p j a ha ∧
      PParabolic.intrinsicRadius p j a ha =
        a ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) ∧
      PParabolic.intrinsicRadius p j a ha < M * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val) ∧
      M * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤ M * (-t) ^ (1 / p.val) := by
  have htime : 0 < PParabolic.intrinsicTime j := by
    dsimp [PParabolic.intrinsicTime]
    positivity
  have htneg : 0 < -t := by
    have := ht.2
    linarith
  refine ⟨lipschitzCriticalRadius_mono_aux p hp j hq ha hqa,
    lipschitzCriticalRadius_formula_aux p j a ha,
    lipschitzCriticalRadius_depth_lt_aux p hp M a hM ha hsmall j, ?_⟩
  apply mul_le_mul_of_nonneg_left _ hM.le
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  linarith [ht.2]

private theorem lipschitzCriticalTime_tendsto_zero_aux :
    Filter.Tendsto PParabolic.intrinsicTime Filter.atTop (𝓝 0) := by
  change Filter.Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) Filter.atTop (𝓝 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The closed intrinsic ball-band is eventually inside the graph domain.
-/
private theorem lipschitz_critical_empty_test_sets {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (_hpn : p.val < n)
    (M : ℝ) (hM : 0 < M) (a : ℝ) (ha : 0 < a)
    (hsmall : a < (2 * M ^ p.val) ^ (1 / (p.val - 2))) :
    ∃ j1 : ℕ, 3 ≤ j1 ∧ (∀ j ≥ j1, PParabolic.intrinsicRadius p j a ha < 1) ∧
      ∀ j ≥ j1, ∀ q : ℝ, ∀ hq : 0 < q, ∀ _hqa : q ≤ a,
        (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
            Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
          PParabolic.Examples.lipschitzCriticalDomain hn p M) ∧
        (PParabolic.Examples.lipschitzCriticalDomain hn p M)ᶜ ∩
            (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
              Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) = ∅ := by
  have htime : Filter.Tendsto PParabolic.intrinsicTime Filter.atTop (𝓝 0) :=
    lipschitzCriticalTime_tendsto_zero_aux
  have hconst : 0 < a ^ (p.val - 2) := by positivity
  have hprod : Tendsto (fun j : ℕ => a ^ (p.val - 2) * PParabolic.intrinsicTime j) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htime
  have hsmallTail : ∀ᶠ j : ℕ in atTop,
      a ^ (p.val - 2) * PParabolic.intrinsicTime j < 1 :=
    hprod.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨J, hJ⟩ := (eventually_atTop.1 hsmallTail)
  let j1 := max 3 J
  refine ⟨j1, le_max_left _ _, ?_, ?_⟩
  · intro j hj
    have hjJ : J ≤ j := le_trans (le_max_right _ _) hj
    have hbase := hJ j hjJ
    have htimePos : 0 < PParabolic.intrinsicTime j := by
      dsimp [PParabolic.intrinsicTime]
      positivity
    have hbasepos : 0 < a ^ (p.val - 2) * PParabolic.intrinsicTime j :=
      mul_pos (Real.rpow_pos_of_pos ha _) htimePos
    have hexp : 0 < 1 / p.val := by positivity
    have hr := Real.rpow_lt_rpow hbasepos.le hbase hexp
    simpa [PParabolic.intrinsicRadius] using hr
  · intro j hj q hq hqa
    have hj3 : 3 ≤ j := le_trans (le_max_left _ _) hj
    have hrmono := lipschitzCriticalRadius_mono_aux p hp j hq ha hqa
    have hrlt := lipschitzCriticalRadius_depth_lt_aux p hp M a hM ha hsmall j
    have htimePos : 0 < PParabolic.intrinsicTime j := by
      dsimp [PParabolic.intrinsicTime]
      positivity
    have htimeBound : PParabolic.intrinsicTime j ≤ 1 / 8 := by
      dsimp [PParabolic.intrinsicTime]
      have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hj3
      norm_num at hpow ⊢
      exact hpow
    have hband (t : ℝ) (ht : t ∈ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) :
        -1 < t ∧ t < 1 := by
      constructor
      · have := ht.1
        nlinarith [htimeBound]
      · have := ht.2
        have : t < 0 := by linarith [htimePos]
        linarith
    have hspatialContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hclosureBound :
        closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ⊆
          {x : PParabolic.Space n | PParabolic.spatialLength x ≤ PParabolic.intrinsicRadius p j q hq} := by
      apply closure_minimal
      · intro x hx
        exact (show PParabolic.spatialLength x < PParabolic.intrinsicRadius p j q hq from hx).le
      · exact isClosed_le hspatialContinuous continuous_const
    have hcoordLower (x : PParabolic.Space n)
        (hx : x ∈ closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq))) :
        -PParabolic.intrinsicRadius p j q hq ≤ x ⟨n - 1, by omega⟩ := by
      have hlen := hclosureBound hx
      have hcoord : |x ⟨n - 1, by omega⟩| ≤ PParabolic.spatialLength x := by
        have hsum : (x ⟨n - 1, by omega⟩) ^ 2 ≤ ∑ i : Fin n, x i ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ _)
        have hsq : PParabolic.spatialLength x ^ 2 = ∑ i : Fin n, x i ^ 2 := by
          simp [PParabolic.spatialLength, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg (x _)))]
        have hlenNonneg : 0 ≤ PParabolic.spatialLength x := by
          rw [PParabolic.spatialLength]
          positivity
        have hcoordSq : |x ⟨n - 1, by omega⟩| ^ 2 ≤ PParabolic.spatialLength x ^ 2 := by
          rw [sq_abs, hsq]
          exact hsum
        nlinarith [hcoordSq]
      have hlower : -PParabolic.spatialLength x ≤ x ⟨n - 1, by omega⟩ :=
        (neg_le_neg hcoord).trans (neg_abs_le _)
      exact (neg_le_neg hlen).trans hlower
    have hbandSubset (x : PParabolic.Space n) (t : ℝ)
        (hx : x ∈ closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)))
        (ht : t ∈ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) :
        (x, t) ∈ PParabolic.Examples.lipschitzCriticalDomain hn p M := by
      have hrad := lipschitzCriticalRadius_mono_aux p hp j hq ha hqa
      have hbaseA := hJ j (le_trans (le_max_right _ _) hj)
      have hbaseApos : 0 < a ^ (p.val - 2) * PParabolic.intrinsicTime j :=
        mul_pos (Real.rpow_pos_of_pos ha _) htimePos
      have hradA : PParabolic.intrinsicRadius p j a ha < 1 := by
        have hpowA := Real.rpow_lt_rpow hbaseApos.le hbaseA (by positivity : 0 < 1 / p.val)
        simpa [PParabolic.intrinsicRadius] using hpowA
      have hrad1 : PParabolic.intrinsicRadius p j q hq < 1 := lt_of_le_of_lt hrad hradA
      have hlen := hclosureBound hx
      have hdepth := (lipschitz_critical_small_radius_bound hn p hp _hpn M hM a ha
        hsmall j hj3 q hq hqa t ht).2.2.1
      have htimeLower := hband t ht
      have hcoord := hcoordLower x hx
      have hgraph : -M * |t| ^ (1 / p.val) < x ⟨n - 1, by omega⟩ := by
        have hpow : (2 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤ (-t) ^ (1 / p.val) :=
          Real.rpow_le_rpow (by positivity) (by linarith [ht.2]) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hpow hM.le
        have hradDepth : PParabolic.intrinsicRadius p j q hq < M * (2 * PParabolic.intrinsicTime j) ^ (1 / p.val) :=
          lt_of_le_of_lt hrad hdepth
        have htneg : t < 0 := by nlinarith [ht.2, htimePos]
        have habs : |t| = -t := abs_of_neg htneg
        rw [habs]
        linarith
      change PParabolic.spatialLength x < 1 ∧ -1 < t ∧ t < 1 ∧ _
      exact ⟨lt_of_le_of_lt hlen hrad1, htimeLower.1, htimeLower.2, hgraph⟩
    have hinside :
        closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
          PParabolic.Examples.lipschitzCriticalDomain hn p M := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact hbandSubset x t hx ht
    have hempty : (PParabolic.Examples.lipschitzCriticalDomain hn p M)ᶜ ∩
        (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) = ∅ := by
      ext z
      constructor
      · intro hz
        exact hz.1 (hinside hz.2)
      · intro hz
        cases hz
    exact ⟨hinside, hempty⟩

private theorem lipschitzCriticalOmega_bounds_aux {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤ a := by
  classical
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hcap⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  constructor
  · change 0 ≤ sSup (A ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  · change sSup (A ∪ {0}) ≤ a
    apply csSup_le (s := A ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hcap⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le

private theorem lipschitzCritical_not_diverges_of_summable_nonneg_aux (f : ℕ → ℝ)
    (hf : Summable f) (hnonneg : ∀ j, 0 ≤ f j) :
    ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries f := by
  intro hdiv
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at hdiv
  apply hdiv
  refine ⟨∑' j, f j, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact hf.sum_le_tsum (Finset.Icc 1 N) (fun j _ => hnonneg j)

/-- Every matching intrinsic data has a zero tail at each subcritical height.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_critical_zero_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (M : ℝ) (hM : 0 < M) (a : ℝ) (ha : 0 < a)
    (hsmall : a < (2 * M ^ p.val) ^ (1 / (p.val - 2))) :
    ∃ j0 : ℕ, ∀ T : PParabolic.IntrinsicData n p,
      T.theta = PParabolic.Examples.lipschitzCriticalDomain hn p M →
      ∀ j ≥ j0, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j = 0 := by
  obtain ⟨j1, hj1, hradius, hsets⟩ :=
    Wiener.Examples.lipschitz_critical_empty_test_sets hn p hp hpn M hM a ha hsmall
  refine ⟨j1, ?_⟩
  intro T hT j hj
  have hK (q : ℝ) (hq : 0 < q) (hqa : q ≤ a) :
      PParabolic.intrinsicTestSet T j q hq = ∅ := by
    dsimp [PParabolic.intrinsicTestSet]
    rw [hT]
    exact (hsets j hj q hq hqa).2
  have hA : PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j = ∅ := by
    ext q
    constructor
    · intro hqA
      rcases hqA with ⟨hjpos, hq, hqa, hcapacity⟩
      have hzero := hK q hq hqa
      have hcap : PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq = 0 := by
        let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
        let μ : Measure (PParabolic.Capacity.cylinder d) :=
          PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp) d
        have hd : d.compactSet = ∅ := by
          dsimp [d, PParabolic.Capacity.Sufficiency.intrinsicCapacityData]
          exact hzero
        have hpre : (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ) ⁻¹' d.compactSet = ∅ := by
          rw [hd]
          simp
        change (μ (Subtype.val ⁻¹' d.compactSet)).toReal = 0
        rw [hpre, measure_empty]
        rfl
      rw [hcap] at hcapacity
      have hradius : 0 < PParabolic.intrinsicRadius p j q hq :=
        (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
      have hpositive : 0 < T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n :=
        mul_pos (mul_pos T.threshold_pos hq) (pow_pos hradius n)
      have : T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n < 0 := by
        simpa using hcapacity
      linarith
    · intro hq
      cases hq
  change sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∪ {0}) = 0
  rw [hA]
  simp

/-- The intrinsic Wiener series converges at every subcritical height, for
all intrinsic constants and all data on the domain.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_critical_small_height_convergence {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (M : ℝ) (hM : 0 < M) (a : ℝ) (ha : 0 < a)
    (hsmall : a < (2 * M ^ p.val) ^ (1 / (p.val - 2)))
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.lipschitzCriticalDomain hn p M) :
    Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  obtain ⟨j0, hj0⟩ := PParabolic.Examples.Internal.Examples.lipschitz_critical_zero_tail hn p hp hpn M hM a ha hsmall
  have hj0 := hj0 T hT
  apply summable_of_ne_finset_zero (s := Finset.range j0)
  intro j hj
  apply hj0 j
  exact Nat.le_of_not_lt (fun hjlt => hj (Finset.mem_range.mpr hjlt))

/-- Convergence at one positive height implies irregularity by the intrinsic
Wiener criterion.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_critical_irregular_via_main {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (M : ℝ) (hM : 0 < M) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.lipschitzCriticalDomain hn p M)
      ⟨0, (PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_basic hn p (by linarith [p.pos]) M hM).2.2⟩ := by
  have hthreshold : 0 < (2 * M ^ p.val) ^ (1 / (p.val - 2)) := by positivity
  let a := (2 * M ^ p.val) ^ (1 / (p.val - 2)) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hsmall : a < (2 * M ^ p.val) ^ (1 / (p.val - 2)) := by
    dsimp [a]
    linarith
  obtain ⟨L, Cstar, c₀, η, hL, hC, hLs, hc, hc1, hη, hη4, hrec, hcriterion⟩ :=
    PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inr hp)
  let Θ := PParabolic.Examples.lipschitzCriticalDomain hn p M
  have htop := PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_basic hn p (by linarith [p.pos]) M hM
  let T : PParabolic.IntrinsicData n p := ⟨Θ, L, Cstar, htop.1, htop.2.1, htop.2.2,
    hL, hC, hLs⟩
  have hT : T.theta = PParabolic.Examples.lipschitzCriticalDomain hn p M := rfl
  have hsum : Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) :=
    PParabolic.Examples.Internal.Examples.lipschitz_critical_small_height_convergence hn p hp hpn M hM a ha hsmall T hT
  have hnotdiv : ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) :=
    Wiener.Examples.lipschitzCritical_not_diverges_of_summable_nonneg_aux _ hsum (fun j => (Wiener.Examples.lipschitzCriticalOmega_bounds_aux hn p hp T a ha j).1)
  intro hregular
  have hdiv := (hcriterion Θ htop.1 htop.2.1 htop.2.2).1.mp hregular
  exact hnotdiv (hdiv a ha)

end Wiener.Examples
