/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
import PParabolic.Capacity.DecreasingCompactCutoffs
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-! Smooth compact outer obstacles and nested box covers. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace PParabolic.GeneralReference

/-- including its strengthened prescribed-open neighborhood form, (manuscript,
`subsec:capacity-foundations`). One scaled family and one compact support bound serve all later
applications. -/
theorem exists_smooth_outer_obstacles_within {n : ℕ}
    (K V : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) (a : ℝ) (ha : 0 < a) :
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (N : Set (PParabolic.Space n × ℝ)),
      IsCompact N ∧ N ⊆ V ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ N ∧
        K ⊆ interior {z | ψ j z = a} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
      (∀ j, K ⊆ tsupport (ψ j)) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ j, tsupport (ψ (j + 1)) ⊆ tsupport (ψ j)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
        ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ z, Tendsto (fun j => ψ j z) atTop
        (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z))) := by
  classical
  obtain ⟨h, S, hScompact, hSV, hprops, hanti, hnear⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs
      V hV K hK hKV
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => a * h j z
  have hD (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (h j) := (hprops j).1
  have hC (j : ℕ) : HasCompactSupport (h j) := (hprops j).2.1
  have hS (j : ℕ) : tsupport (h j) ⊆ S := (hprops j).2.2.1
  have hplateau (j : ℕ) : K ⊆ interior {z | h j z = 1} :=
    (hprops j).2.2.2.1
  have hrange (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ h j z ∧ h j z ≤ 1 := (hprops j).2.2.2.2 z
  have hpsiSupport (j : ℕ) : tsupport (ψ j) ⊆ tsupport (h j) := by
    change tsupport (fun z => a * h j z) ⊆ tsupport (h j)
    exact tsupport_mul_subset_right
  have hpsiValue (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ ψ j z ∧ ψ j z ≤ a := by
    constructor
    · dsimp [ψ]
      exact mul_nonneg ha.le (hrange j z).1
    · dsimp [ψ]
      calc
        a * h j z ≤ a * 1 := mul_le_mul_of_nonneg_left (hrange j z).2 ha.le
        _ = a := mul_one a
  have hpsiPlateau (j : ℕ) : K ⊆ interior {z | ψ j z = a} := by
    apply (hplateau j).trans
    apply interior_mono
    intro z hz
    change h j z = 1 at hz
    change ψ j z = a
    simp [ψ, hz]
  have hpsiAntitone (z : PParabolic.Space n × ℝ) : Antitone (fun j => ψ j z) := by
    intro i j hij
    dsimp [ψ]
    exact mul_le_mul_of_nonneg_left (hanti z hij) ha.le
  have hpsiNested (j : ℕ) : tsupport (ψ (j + 1)) ⊆ tsupport (ψ j) := by
    change closure (Function.support (ψ (j + 1))) ⊆
      closure (Function.support (ψ j))
    apply closure_mono
    intro z hz
    have hne : ψ (j + 1) z ≠ 0 := by
      simpa only [Function.mem_support] using hz
    apply Function.mem_support.mpr
    intro hzero
    apply hne
    have hnextNonneg := (hpsiValue (j + 1) z).1
    have hle := hpsiAntitone z (Nat.le_succ j)
    change ψ (j + 1) z ≤ ψ j z at hle
    rw [hzero] at hle
    exact le_antisymm (by linarith) hnextNonneg
  have hpsiNear (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
      (hKO : K ⊆ O) : ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O := by
    filter_upwards [hnear O hO hKO] with j hj
    exact (hpsiSupport j).trans hj
  have hpsiKval (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) :
      ψ j z = a := by
    have hmem : z ∈ {y | ψ j y = a} := interior_subset (hpsiPlateau j hz)
    change ψ j z = a at hmem
    exact hmem
  have hpsiK (j : ℕ) : K ⊆ tsupport (ψ j) := by
    intro z hz
    change z ∈ closure (Function.support (ψ j))
    apply subset_closure
    apply Function.mem_support.mpr
    have hval : ψ j z = a := hpsiKval j z hz
    rw [hval]
    exact (ne_of_gt ha)
  have hlimit (z : PParabolic.Space n × ℝ) :
      Tendsto (fun j => ψ j z) atTop
        (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z)) := by
    by_cases hz : z ∈ K
    · have hconst : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
      have hlim : Tendsto (fun j => ψ j z) atTop (𝓝 a) := by
        apply hconst.congr'
        exact Filter.Eventually.of_forall fun j => (hpsiKval j z hz).symm
      simpa [hz] using hlim
    · let O : Set (PParabolic.Space n × ℝ) := {y | y ≠ z}
      have hO : IsOpen O := by
        change IsOpen ({z}ᶜ)
        exact isOpen_compl_iff.mpr isClosed_singleton
      have hKO : K ⊆ O := by
        intro y hy
        change y ≠ z
        intro hyz
        apply hz
        simpa [hyz] using hy
      have hevent : ∀ᶠ j in atTop, ψ j z = 0 := by
        filter_upwards [hpsiNear O hO hKO] with j hj
        have hznot : z ∉ tsupport (ψ j) := by
          intro hzs
          have : z ≠ z := by simpa [O] using hj hzs
          exact this rfl
        exact image_eq_zero_of_notMem_tsupport hznot
      have hlim : Tendsto (fun j => ψ j z) atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        exact hevent.mono fun j hj => hj.symm
      simpa [hz] using hlim
  refine ⟨ψ, S, hScompact, hSV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, hC j |>.mul_left, ?_, hpsiPlateau j, hpsiValue j⟩
    · simpa [ψ] using (contDiff_const.mul (hD j))
    · exact (hpsiSupport j).trans (hS j)
  · exact hpsiK
  · exact hpsiAntitone
  · exact hpsiNested
  · exact hpsiNear
  · exact hlimit

/-- (manuscript, `subsec:capacity-foundations`): the compact datum has one fixed smooth
outer-obstacle family, with supports decreasing to its compact set. -/
theorem exists_smooth_outer_obstacles {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (N : Set (PParabolic.Space n × ℝ)),
      IsCompact N ∧
      N ⊆ PParabolic.GeneralReference.continuation d.domain d.bottom ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ N ∧
        d.compactSet ⊆ interior {z | ψ j z = d.height} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height) ∧
      (∀ j, d.compactSet ⊆ tsupport (ψ j)) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ j, tsupport (ψ (j + 1)) ⊆ tsupport (ψ j)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ z, Tendsto (fun j => ψ j z) atTop
        (𝓝 (d.height * Set.indicator d.compactSet (fun _ => (1 : ℝ)) z))) := by
  have hV : IsOpen (PParabolic.GeneralReference.continuation d.domain d.bottom) := by
    change IsOpen (d.domain.carrier ×ˢ Set.Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hKV : d.compactSet ⊆ PParabolic.GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  obtain ⟨ψ, N, hN, hNV, hprops, hK, hanti, hnested, hnear, hlim⟩ :=
    PParabolic.GeneralReference.exists_smooth_outer_obstacles_within d.compactSet
      (PParabolic.GeneralReference.continuation d.domain d.bottom)
      d.isCompact hV hKV d.height d.height_pos
  exact ⟨ψ, N, hN, hNV, hprops, hK, hanti, hnested, hnear, hlim⟩


/-- A small closed-ball neighborhood of a compact set, with centers in that set. -/
private theorem compact_finite_cube_neighborhood {n : ℕ}
    (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℝ) (S : Set (PParabolic.Space n × ℝ)),
      0 < r ∧ r < ε ∧ S ⊆ K ∧ S.Finite ∧
      K ⊆ ⋃ z ∈ S, Metric.ball z r ∧
      (⋃ z ∈ S, Metric.closedBall z r) ⊆ U := by
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  let r := min δ ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r ≤ δ := by dsimp [r]; have := min_le_left δ ε; linarith
  have hrε : r < ε := by dsimp [r]; have := min_le_right δ ε; linarith
  obtain ⟨S,hSK,hSf,hcover⟩ := hK.elim_finite_subcover_image
    (c := fun z => Metric.ball z r) (fun _ _ => isOpen_ball)
    (fun z hz => mem_iUnion₂.mpr ⟨z,hz,mem_ball_self hr⟩)
  refine ⟨r,S,hr,hrε,hSK,hSf,hcover,?_⟩
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
  apply hδU
  exact mem_cthickening_of_dist_le x z δ K (hSK hz)
    ((Metric.mem_closedBall.mp hxz).trans hrδ)

/-- Nested finite closed-ball covers of a compact set, with radii tending to zero. -/
private theorem compact_nested_finite_cube_covers {n : ℕ}
    (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (r : ℕ → ℝ) (S : ℕ → Set (PParabolic.Space n × ℝ)),
      (∀ j, 0 < r j ∧ r j < 1 / ((j : ℝ) + 1) ∧ S j ⊆ K ∧ (S j).Finite) ∧
      (∀ j, K ⊆ ⋃ z ∈ S j, Metric.ball z (r j)) ∧
      (∀ j, (⋃ z ∈ S j, Metric.closedBall z (r j)) ⊆ U) ∧
      Antitone (fun j => ⋃ z ∈ S j, Metric.closedBall z (r j)) ∧
      (⋂ j, ⋃ z ∈ S j, Metric.closedBall z (r j)) = K := by
  classical
  let select (j : ℕ) (V : {V : Set (PParabolic.Space n × ℝ) // IsOpen V ∧ K ⊆ V}) :
      {rs : ℝ × Set (PParabolic.Space n × ℝ) // 0 < rs.1 ∧ rs.1 < 1 / ((j : ℝ) + 1) ∧
        rs.2 ⊆ K ∧ rs.2.Finite ∧ K ⊆ ⋃ z ∈ rs.2, Metric.ball z rs.1 ∧
        (⋃ z ∈ rs.2, Metric.closedBall z rs.1) ⊆ V.val} := by
    apply Classical.choice
    obtain ⟨r,S,hr,hrε,hSK,hSf,hcover,hsub⟩ :=
      compact_finite_cube_neighborhood K V.val hK V.property.1 V.property.2
        (1 / ((j : ℝ) + 1)) (by positivity)
    exact ⟨⟨⟨r,S⟩,hr,hrε,hSK,hSf,hcover,hsub⟩⟩
  let V : ℕ → {V : Set (PParabolic.Space n × ℝ) // IsOpen V ∧ K ⊆ V} :=
    Nat.rec ⟨U,hU,hKU⟩ (fun j V =>
      ⟨⋃ z ∈ (select j V).val.2, Metric.ball z (select j V).val.1,
        isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_ball,
        (select j V).property.2.2.2.2.1⟩)
  let r : ℕ → ℝ := fun j => (select j (V j)).val.1
  let S : ℕ → Set (PParabolic.Space n × ℝ) := fun j => (select j (V j)).val.2
  let F : ℕ → Set (PParabolic.Space n × ℝ) := fun j => ⋃ z ∈ S j, Metric.closedBall z (r j)
  have hprop (j : ℕ) := (select j (V j)).property
  have hFsub (j : ℕ) : F j ⊆ (V j).val := (hprop j).2.2.2.2.2
  have hstep (j : ℕ) : F (j+1) ⊆ F j := by
    apply (hFsub (j+1)).trans
    change (⋃ z ∈ S j, Metric.ball z (r j)) ⊆ F j
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨z,hz,ball_subset_closedBall hxz⟩
  have hanti : Antitone F := antitone_nat_of_succ_le hstep
  have hF0 : F 0 ⊆ U := hFsub 0
  have hKUj (j : ℕ) : K ⊆ F j := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp ((hprop j).2.2.2.2.1 hx)
    exact mem_iUnion₂.mpr ⟨z,hz,ball_subset_closedBall hxz⟩
  have hlim : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hInter : (⋂ j, F j) = K := by
    apply Subset.antisymm
    · intro x hx
      by_contra hxK
      have hO : IsOpen Kᶜ := hK.isClosed.isOpen_compl
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO x hxK
      obtain ⟨j,hj⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
      have hxF := (mem_iInter.mp hx) j
      obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hxF
      have hdist : dist z x < ε := by
        rw [dist_comm]
        exact (Metric.mem_closedBall.mp hxz).trans_lt ((hprop j).2.1.trans (hj j le_rfl))
      exact hball (Metric.mem_ball.mpr hdist) ((hprop j).2.2.1 hz)
    · intro x hx
      exact mem_iInter.mpr (fun j => hKUj j hx)
  refine ⟨r,S,?_,?_,?_,hanti,hInter⟩
  · intro j
    exact ⟨(hprop j).1,(hprop j).2.1,(hprop j).2.2.1,(hprop j).2.2.2.1⟩
  · intro j
    exact (hprop j).2.2.2.2.1
  · intro j
    exact (hanti (Nat.zero_le j)).trans hF0

/-- Every finite union of positive-radius closed product balls is a finite union of
nondegenerate closed coordinate cubes times positive-length closed intervals. -/
private theorem finite_closedBalls_are_cubes {n : ℕ} (S : Set (PParabolic.Space n × ℝ))
    (hS : S.Finite) (r : ℝ) (hr : 0 < r) :
    ∃ (N : ℕ) (x0 : Fin N → PParabolic.Space n) (ρ s T : Fin N → ℝ),
      (∀ j, 0 < ρ j) ∧ (∀ j, s j < T j) ∧
      (⋃ z ∈ S, Metric.closedBall z r) = ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i + ρ j)) ×ˢ Icc (s j) (T j)) := by
  classical
  let : Fintype S := hS.fintype
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let x0 : Fin (Fintype.card S) → PParabolic.Space n := fun j i => (e j).val.1 i - r
  let ρ : Fin (Fintype.card S) → ℝ := fun _ => 2*r
  let s : Fin (Fintype.card S) → ℝ := fun j => (e j).val.2 - r
  let T : Fin (Fintype.card S) → ℝ := fun j => (e j).val.2 + r
  have hball (z : PParabolic.Space n × ℝ) : Metric.closedBall z r =
      (Set.pi Set.univ (fun i : Fin n => Icc (z.1 i-r) (z.1 i-r+2*r)) ×ˢ Icc (z.2-r) (z.2+r)) := by
    rw [← closedBall_prod_same, closedBall_pi _ hr.le]
    simp only [Real.closedBall_eq_Icc]
    congr 2
    funext i
    congr 1
    ring
  refine ⟨Fintype.card S,x0,ρ,s,T,fun _ => by dsimp [ρ]; linarith,
    fun _ => by dsimp [s,T]; linarith,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨v,hv,hvz⟩ := mem_iUnion₂.mp hz
    let j := e.symm ⟨v,hv⟩
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    rw [hball v] at hvz
    simpa only [x0,ρ,s,T,j,Equiv.apply_symm_apply] using hvz
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    refine mem_iUnion₂.mpr ⟨(e j).val,(e j).property,?_⟩
    rw [hball (e j).val]
    simpa only [x0,ρ,s,T] using hj

/-- A smooth compactly supported plateau equal to one on a compact subset of an
open finite-dimensional real normed space. -/
private theorem compact_smooth_plateau {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K U : Set E) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x ∈ K, φ x = 1 := by
  classical
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  let rIn := δ / 4
  let rOut := δ / 2
  have hrIn : 0 < rIn := by dsimp [rIn]; positivity
  have hrOut : 0 < rOut := by dsimp [rOut]; positivity
  have hr : rIn < rOut := by dsimp [rIn,rOut]; linarith
  obtain ⟨S,hSK,hSf,hcover⟩ := hK.elim_finite_subcover_image
    (b := K) (c := fun x : E => Metric.ball x rIn) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_ball_self hrIn⟩)
  let : Fintype S := hSf.fintype
  let bump (x : E) : ContDiffBump x := ⟨rIn,rOut,hrIn,hr⟩
  let C : Set E := ⋃ x : S, Metric.closedBall x.val rOut
  let φ : E → ℝ := fun y => 1 - ∏ x : S, (1 - bump x.val y)
  have houter (x : E) (hx : x ∈ K) : Metric.closedBall x rOut ⊆ U := by
    intro y hy
    apply hδU
    apply mem_cthickening_of_dist_le y x δ K hx
    have hdist : dist y x ≤ rOut := Metric.mem_closedBall.mp hy
    have hrOutδ : rOut ≤ δ := by
      change δ / 2 ≤ δ
      linarith [hδ]
    exact hdist.trans hrOutδ
  have hCsub : C ⊆ U := by
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp hy
    exact houter x.val (hSK x.property) hx
  have hCcompact : IsCompact C := isCompact_iUnion fun x => isCompact_closedBall x.val rOut
  have hφsmooth : ContDiff ℝ ∞ φ := by
    dsimp [φ]
    apply contDiff_const.sub
    apply contDiff_prod (t := Finset.univ)
    intro x hx
    have hb : ContDiff ℝ ∞ (bump x.val) :=
      ContDiffBump.contDiff (f := bump x.val) (n := (⊤ : ℕ∞))
    exact contDiff_const.sub hb
  have hsupport : Function.support φ ⊆ C := by
    intro y hy
    by_contra hyC
    have hzero (x : S) : bump x.val y = 0 := by
      have hyball : y ∉ Metric.ball x.val rOut := by
        intro hball
        exact hyC (mem_iUnion.mpr ⟨x,ball_subset_closedBall hball⟩)
      have hnot : y ∉ Function.support (bump x.val) := by
        rw [(bump x.val).support_eq]
        exact hyball
      simpa only [Function.mem_support, not_not] using hnot
    have hφzero : φ y = 0 := by simp [φ,hzero]
    exact (Function.mem_support.mp hy) hφzero
  have htsupport : tsupport φ ⊆ C := by
    rw [tsupport]
    exact closure_minimal hsupport hCcompact.isClosed
  have hφcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hCcompact hsupport
  have hφK (y : E) (hy : y ∈ K) : φ y = 1 := by
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hcover hy)
    have hbumps : bump x y = 1 := by
      apply (bump x).one_of_mem_closedBall
      exact ball_subset_closedBall hxy
    have hprod : ∏ x' : S, (1 - bump x'.val y) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨x,hx⟩)
      simp [hbumps]
    simp [φ,hprod]
  exact ⟨φ,hφsmooth,hφcompact,htsupport.trans hCsub,hφK⟩

/-- `C.shared.compact_box_outer_cover`, from `HeightComparisonGeneralParagraph.lean:24-112`.
For a compact subset of an open finite space-time cylinder, this produces one nested sequence
of finite unions of nondegenerate closed coordinate boxes, one compact enclosure, and one
smooth plateau equal to one on that enclosure. Empty and lower-dimensional compact sets are
included. -/
theorem exists_nested_box_cover_with_smooth_plateau {n : ℕ}
    (D : Set (PParabolic.Space n)) (b top : ℝ) (hD : IsOpen D) (_hbt : b < top)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder D b top) :
    ∃ (L : Set (PParabolic.Space n × ℝ)) (_hL : IsCompact L)
      (_hLQ : L ⊆ PParabolic.spaceTimeCylinder D b top)
      (N : ℕ → ℕ) (x0 : ∀ j, Fin (N j) → PParabolic.Space n)
      (ρ s T : ∀ j, Fin (N j) → ℝ)
      (Kj : ℕ → Set (PParabolic.Space n × ℝ))
      (φ : PParabolic.Space n × ℝ → ℝ),
      (∀ j i, 0 < ρ j i) ∧ (∀ j i, s j i < T j i) ∧
      (∀ j, Kj j = ⋃ i : Fin (N j),
        (Set.pi Set.univ (fun k : Fin n => Icc (x0 j i k) (x0 j i k + ρ j i)) ×ˢ
          Icc (s j i) (T j i))) ∧
      (∀ j, IsCompact (Kj j)) ∧
      (∀ j, K ⊆ interior (Kj j)) ∧
      (∀ j, Kj j ⊆ PParabolic.spaceTimeCylinder D b top) ∧
      Antitone Kj ∧ (⋂ j, Kj j) = K ∧ (∀ j, Kj j ⊆ L) ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ PParabolic.spaceTimeCylinder D b top ∧ ∀ z ∈ L, φ z = 1 := by
  classical
  let Q := PParabolic.spaceTimeCylinder D b top
  have hQ : IsOpen Q := by
    dsimp [Q,PParabolic.spaceTimeCylinder]
    exact hD.prod isOpen_Ioo
  obtain ⟨r,S,hS,hcover,hFsub,hanti,hinter⟩ :=
    compact_nested_finite_cube_covers K Q hK hQ hKQ
  let F : ℕ → Set (PParabolic.Space n × ℝ) :=
    fun j => ⋃ z ∈ S j, Metric.closedBall z (r j)
  have hcompact (j : ℕ) : IsCompact (F j) := by
    let : Fintype (S j) := (hS j).2.2.2.fintype
    have he : F j = ⋃ z : S j, Metric.closedBall z.val (r j) := by
      ext x
      simp only [F,mem_iUnion]
      constructor
      · rintro ⟨z,hz,hx⟩
        exact ⟨⟨z,hz⟩,hx⟩
      · rintro ⟨z,hx⟩
        exact ⟨z.val,z.property,hx⟩
    rw [he]
    exact isCompact_iUnion (fun z : S j => isCompact_closedBall z.val (r j))
  have hboxes (j : ℕ) := finite_closedBalls_are_cubes (S j) (hS j).2.2.2 (r j) (hS j).1
  choose N x0 ρ s T hρ hs hbox using hboxes
  have hinterior (j : ℕ) : K ⊆ interior (F j) := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcover j hx)
    have hballsub : Metric.ball z (r j) ⊆ F j := by
      intro y hy
      exact mem_iUnion₂.mpr ⟨z,hz,ball_subset_closedBall hy⟩
    exact (interior_maximal hballsub isOpen_ball) (Metric.mem_ball.mpr hxz)
  let L := F 0
  have hLcompact : IsCompact L := hcompact 0
  have hLQ : L ⊆ Q := hFsub 0
  obtain ⟨φ,hφsmooth,hφcompact,hφQ,hφL⟩ :=
    compact_smooth_plateau L Q hLcompact hQ hLQ
  refine ⟨L,hLcompact,hLQ,N,x0,ρ,s,T,F,φ,?_⟩
  exact ⟨
    (fun j i => hρ j i),
    (fun j i => hs j i),
    (fun j => by simpa [F] using hbox j),
    (fun j => hcompact j),
    (fun j => hinterior j),
    (fun j => hFsub j),
    hanti,
    hinter,
    (fun j => hanti (Nat.zero_le j)),
    hφsmooth,
    hφcompact,
    hφQ,
    hφL⟩


end PParabolic.GeneralReference
