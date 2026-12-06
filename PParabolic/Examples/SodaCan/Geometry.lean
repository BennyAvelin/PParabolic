/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.SodaCan.Irregular

/-! Parameter-free geometric facts for the source soda-can domain. -/

public section

open Set
open Filter
open scoped Topology

noncomputable section

namespace PParabolic.Examples

private theorem sodaCan_spatialLength_continuous {n : ℕ} :
    Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  exact hlen.comp continuous_fst

/-- The soda-can domain is open, bounded and nonempty for every positive pair
of shape parameters. Its closure lies between the initial and curved faces,
with spatial radius at most one. -/
theorem sodaCan_geometry_all_parameters {n : ℕ} (hn : 2 ≤ n)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := PParabolic.Examples.cuspDomain (n := n) l θ
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ Θ.Nonempty ∧
      (∀ z ∈ closure Θ,
        0 ≤ -z.2 ∧ -z.2 ≤ θ * PParabolic.spatialLength z.1 ^ l ∧
          PParabolic.spatialLength z.1 ≤ 1) ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l θ
  have hlength : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) :=
    sodaCan_spatialLength_continuous
  have hpower : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1 ^ l) := hlength.rpow_const (fun _ => Or.inr hl.le)
  have hboundary : Continuous (fun z : PParabolic.Space n × ℝ =>
      θ * PParabolic.spatialLength z.1 ^ l) := continuous_const.mul hpower
  have htime : Continuous (fun z : PParabolic.Space n × ℝ => -z.2) :=
    continuous_neg.comp continuous_snd
  have hopen : IsOpen Θ := by
    change IsOpen {z : PParabolic.Space n × ℝ | 0 < -z.2 ∧
      -z.2 < θ * PParabolic.spatialLength z.1 ^ l ∧
      θ * PParabolic.spatialLength z.1 ^ l < θ}
    exact (isOpen_lt continuous_const htime).inter
      ((isOpen_lt htime hboundary).inter (isOpen_lt hboundary continuous_const))
  have hsubset : Θ ⊆
      PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (-θ) 0 := by
    intro z hz
    rcases hz with ⟨hz0, hzt, hzr⟩
    have hlt : PParabolic.spatialLength z.1 < 1 := by
      by_contra hnot
      have hone : 1 ≤ PParabolic.spatialLength z.1 := le_of_not_gt hnot
      have hpow : 1 ≤ PParabolic.spatialLength z.1 ^ l := Real.one_le_rpow hone hl.le
      have hθpow : θ ≤ θ * PParabolic.spatialLength z.1 ^ l := by nlinarith [hθ, hpow]
      linarith
    refine ⟨hlt, ?_⟩
    constructor <;> linarith
  have hbounded : Bornology.IsBounded Θ := by
    have htimeSubset : Set.Ioo (-θ) 0 ⊆ Set.Icc (-θ) 0 := by
      intro t ht
      exact ⟨ht.1.le, ht.2.le⟩
    have htimeBounded : Bornology.IsBounded (Set.Ioo (-θ) 0) :=
      (Metric.isBounded_Icc (-θ) 0).subset htimeSubset
    have hproductBounded : Bornology.IsBounded
        (PParabolic.euclideanBall (n := n) 1 ×ˢ Set.Ioo (-θ) 0) :=
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) 1).prod htimeBounded
    exact hproductBounded.subset hsubset
  let C : Set (PParabolic.Space n × ℝ) :=
    {z | 0 ≤ -z.2 ∧ -z.2 ≤ θ * PParabolic.spatialLength z.1 ^ l ∧
      θ * PParabolic.spatialLength z.1 ^ l ≤ θ}
  have hCclosed : IsClosed C := by
    dsimp only [C]
    exact (isClosed_le continuous_const htime).inter
      ((isClosed_le htime hboundary).inter (isClosed_le hboundary continuous_const))
  have hinsideC : Θ ⊆ C := by
    intro z hz
    rcases hz with ⟨hz0, hzt, hzr⟩
    refine ⟨hz0.le, hzt.le, hzr.le⟩
  have hclosureC : closure Θ ⊆ C := closure_minimal hinsideC hCclosed
  have hzeroNot : (0 : PParabolic.Space n × ℝ) ∉ Θ := by
    simp [Θ, PParabolic.Examples.cuspDomain]
  let i0 : Fin n := ⟨0, by omega⟩
  let e : PParabolic.Space n := Pi.single i0 (1 : ℝ)
  have heLength : PParabolic.spatialLength e = 1 := by
    simp [PParabolic.spatialLength, e, i0, Pi.single_apply]
  let γ : ℝ → PParabolic.Space n × ℝ := fun r =>
    (r • e, -(θ / 2) * PParabolic.spatialLength (r • e) ^ l)
  have hγContinuous : Continuous γ := by
    have hx : Continuous (fun r : ℝ => r • e) := continuous_id.smul continuous_const
    have hxpair : Continuous (fun r : ℝ => (r • e, (0 : ℝ))) := hx.prodMk continuous_const
    have hlenr : Continuous (fun r : ℝ => PParabolic.spatialLength (r • e)) :=
      hlength.comp hxpair
    have hpowr : Continuous (fun r : ℝ => PParabolic.spatialLength (r • e) ^ l) :=
      hlenr.rpow_const (fun _ => Or.inr hl.le)
    change Continuous (fun r : ℝ => (r • e,
      -(θ / 2) * PParabolic.spatialLength (r • e) ^ l))
    exact hx.prodMk (continuous_const.mul hpowr)
  have hγmember {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : γ r ∈ Θ := by
    have hspace : PParabolic.spatialLength (r • e) = r := by
      rw [PParabolic.Analysis.spatialLength_eq_norm,
        show PParabolic.HilbertVec.ofVec (r • e) = r • PParabolic.HilbertVec.ofVec e by simp,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        ← PParabolic.Analysis.spatialLength_eq_norm, heLength, mul_one]
    have hrpow : 0 < r ^ l := Real.rpow_pos_of_pos hr l
    have hrpowlt : r ^ l < 1 := by
      calc
        r ^ l < (1 : ℝ) ^ l := Real.rpow_lt_rpow (by linarith) hr1 hl
        _ = 1 := Real.one_rpow l
    change 0 < -(-(θ / 2) * PParabolic.spatialLength (r • e) ^ l) ∧
      -(-(θ / 2) * PParabolic.spatialLength (r • e) ^ l) <
        θ * PParabolic.spatialLength (r • e) ^ l ∧
      θ * PParabolic.spatialLength (r • e) ^ l < θ
    rw [hspace]
    constructor
    · nlinarith [hθ, hrpow]
    constructor
    · nlinarith [hθ, hrpow]
    · nlinarith [hθ, hrpowlt]
  have harg : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    convert hpow.comp (tendsto_add_atTop_nat 1) using 1 <;> rfl
  have hγtendsto : Tendsto (fun j : ℕ => γ ((1 / 2 : ℝ) ^ (j + 1)))
      atTop (𝓝 (0 : PParabolic.Space n × ℝ)) := by
    have hγzero : γ 0 = 0 := by
      dsimp [γ]
      ext <;> simp [PParabolic.spatialLength, hl.ne']
    rw [← hγzero]
    exact hγContinuous.continuousAt.tendsto.comp harg
  have hzeroClosure : (0 : PParabolic.Space n × ℝ) ∈ closure Θ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.mp hγtendsto ε hε)
    let j := N
    let r : ℝ := (1 / 2 : ℝ) ^ (j + 1)
    have hr : 0 < r := by positivity
    have hr1 : r < 1 := by
      dsimp [r]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j)
    refine ⟨γ r, hγmember hr hr1, ?_⟩
    simpa [r, j, γ, dist_comm] using hN N le_rfl
  have hzeroFrontier : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hzeroClosure, subset_closure hzeroNot⟩
  have hnonempty : Θ.Nonempty := by
    refine ⟨γ (1 / 2), hγmember (by norm_num) (by norm_num)⟩
  refine ⟨hopen, hbounded, hnonempty, ?_, hzeroFrontier⟩
  intro z hz
  have hweak := hclosureC hz
  have hpowerle : PParabolic.spatialLength z.1 ^ l ≤ 1 := by
    nlinarith [hθ, hweak.2.2]
  have hradius : PParabolic.spatialLength z.1 ≤ 1 := by
    by_contra hnot
    have hone : 1 < PParabolic.spatialLength z.1 := lt_of_not_ge hnot
    have hpow : 1 < PParabolic.spatialLength z.1 ^ l := Real.one_lt_rpow hone hl
    linarith
  exact ⟨hweak.1, hweak.2.1, hradius⟩

/-- The origin belongs to the frontier for every positive pair of shape
parameters, witnessed by the interior radial path. -/
theorem sodaCan_origin_mem_frontier_all_parameters {n : ℕ} (hn : 2 ≤ n)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    (0 : PParabolic.Space n × ℝ) ∈
      frontier (PParabolic.Examples.cuspDomain (n := n) l θ) := by
  exact (sodaCan_geometry_all_parameters hn l θ hl hθ).2.2.2.2

/-- Every frontier point lies on the initial, curved or lateral face. The
origin is the only frontier point with zero spatial radius. -/
theorem cuspDomain_frontier_faces_all_parameters {n : ℕ} (hn : 2 ≤ n)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ)
    (z : PParabolic.Space n × ℝ)
    (hz : z ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l θ)) :
    (-z.2 = 0 ∨
      -z.2 = θ * PParabolic.spatialLength z.1 ^ l ∨
      θ * PParabolic.spatialLength z.1 ^ l = θ) ∧
    (PParabolic.spatialLength z.1 = 0 → z = 0) := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l θ
  let hgeometry := sodaCan_geometry_all_parameters hn l θ hl hθ
  obtain ⟨hopen, _, _, hclosureBounds, _⟩ := hgeometry
  have hz' := hz
  rw [hopen.frontier_eq] at hz'
  have hzC := hclosureBounds z hz'.1
  have hnot : z ∉ Θ := hz'.2
  have hfaces : -z.2 = 0 ∨
      -z.2 = θ * PParabolic.spatialLength z.1 ^ l ∨
      θ * PParabolic.spatialLength z.1 ^ l = θ := by
    by_cases h0 : -z.2 = 0
    · exact Or.inl h0
    · by_cases htop : -z.2 = θ * PParabolic.spatialLength z.1 ^ l
      · exact Or.inr (Or.inl htop)
      · by_cases hlateral : θ * PParabolic.spatialLength z.1 ^ l = θ
        · exact Or.inr (Or.inr hlateral)
        · have h0' : 0 < -z.2 := lt_of_le_of_ne hzC.1 (Ne.symm h0)
          have htop' : -z.2 < θ * PParabolic.spatialLength z.1 ^ l :=
            lt_of_le_of_ne hzC.2.1 htop
          have hradiusNonneg : 0 ≤ PParabolic.spatialLength z.1 :=
            Real.sqrt_nonneg _
          have hpowerLe : PParabolic.spatialLength z.1 ^ l ≤ 1 :=
            Real.rpow_le_one hradiusNonneg hzC.2.2 hl.le
          have hboundaryLe : θ * PParabolic.spatialLength z.1 ^ l ≤ θ := by
            simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left hpowerLe hθ.le)
          have hlateral' : θ * PParabolic.spatialLength z.1 ^ l < θ :=
            lt_of_le_of_ne hboundaryLe hlateral
          exact False.elim (hnot ⟨h0', htop', hlateral'⟩)
  refine ⟨hfaces, ?_⟩
  intro hr
  have hrpow : PParabolic.spatialLength z.1 ^ l = 0 := by
    rw [hr]
    exact Real.zero_rpow (ne_of_gt hl)
  have htime : z.2 = 0 := by
    have h := hzC.2.1
    rw [hrpow] at h
    linarith [hzC.1]
  have hxnorm : ‖PParabolic.HilbertVec.ofVec z.1‖ = 0 := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hr
  have hxvec : PParabolic.HilbertVec.ofVec z.1 = 0 := norm_eq_zero.mp hxnorm
  have hx : z.1 = 0 := by
    funext i
    have hcoord := congrArg (fun v : PParabolic.HilbertVec n => v i) hxvec
    simpa [PParabolic.HilbertVec.ofVec] using hcoord
  exact Prod.ext hx htime

#print axioms PParabolic.Examples.sodaCan_spatialLength_continuous
#print axioms PParabolic.Examples.sodaCan_geometry_all_parameters
#print axioms PParabolic.Examples.sodaCan_origin_mem_frontier_all_parameters
#print axioms PParabolic.Examples.cuspDomain_frontier_faces_all_parameters

end PParabolic.Examples
