/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HeightGeneralElevenApplication
public import PParabolic.Analysis.HausdorffSphere.Isodiametric
import PParabolic.Capacity.Infrastructure.Necessity.BoxMassComparisonDisplay
import Mathlib.Tactic
public import PParabolic.Capacity.Infrastructure.Necessity.CompactContinuityMeasureParagraph
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Metric Filter Wiener
open scoped Topology

/-- A finite positive-radius cover of K whose closed cubes stay in the given neighborhood. -/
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
/-- Nested finite closed cube covers with shrinking radii. -/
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
  have hlim : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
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
/-- A finite union of positive product-metric closed balls is a finite union
of nondegenerate coordinate cubes times closed time intervals. -/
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

/-- Fixed-cylinder capacity continuity on a decreasing family. -/
private theorem compact_capacity_decreasing_fixed_cylinder {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hcompact : ∀ j, IsCompact (Kj j))
    (hsub : ∀ j, Kj j ⊆ PParabolic.Capacity.cylinder d)
    (hdec : Antitone Kj) (hK : (⋂ j, Kj j) = d.compactSet) :
    let ds : ℕ → PParabolic.CapacityDatum n := fun j =>
      {d with compactSet := Kj j, isCompact := hcompact j, subset := hsub j}
    Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (ds j)) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d)) := by
  let ds : ℕ → PParabolic.CapacityDatum n := fun j =>
    {d with compactSet := Kj j, isCompact := hcompact j, subset := hsub j}
  have hm := PParabolic.Capacity.Internal.Capacity.compact_potential_decreasing_mass_and_weak_tests hn p (Or.inr hp) ds d
    (fun _ => rfl) (fun _ => rfl) hdec hK
  dsimp only at hm
  obtain ⟨μ,ν,hμloc,hμreg,hμrep,_hμsupp,hνdata,_hνfin,_hμfin,_hνmass,_hμmass,hlim,_hweak,_htest⟩ := hm
  have hμcap : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d = μ (Subtype.val ⁻¹' d.compactSet) := by
    exact PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p (Or.inr hp) d μ hμloc hμreg
      (by simpa [PParabolic.Capacity.continuation, PParabolic.Capacity.obstacle] using hμrep)
  have hνcap (j : ℕ) : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (ds j) =
      (ν j) (Subtype.val ⁻¹' Kj j) := by
    exact PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p (Or.inr hp) (ds j) (ν j)
      (hνdata j).1 (hνdata j).2.1
      (by simpa [ds, PParabolic.Capacity.continuation, PParabolic.Capacity.obstacle] using (hνdata j).2.2.1)
  have hfun : (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (ds j)) =
      (fun j => (ν j) (Subtype.val ⁻¹' Kj j)) := funext hνcap
  change Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (ds j)) atTop _
  rw [hfun,hμcap]
  exact hlim

/-- Nested finite cube covers yield the Riesz mass identities used in the
general compact height comparison. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.height_general_compact_paragraph_conditional {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n) (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1),
      ∃ (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hc : ∀ j, IsCompact (Kj j))
        (hsub : ∀ j, Kj j ⊆ PParabolic.Capacity.cylinder d),
      (∀ j, ∃ (N : ℕ) (x0 : Fin N → PParabolic.Space n) (ρ s T : Fin N → ℝ),
        (∀ i, 0 < ρ i) ∧ (∀ i, s i < T i) ∧
        Kj j = ⋃ i : Fin N,
          (Set.pi Set.univ (fun k : Fin n => Icc (x0 i k) (x0 i k + ρ i)) ×ˢ Icc (s i) (T i))) ∧
      (∀ j, d.compactSet ⊆ Kj j) ∧ Antitone Kj ∧ (⋂ j, Kj j) = d.compactSet ∧
      (∀ j, Kj j ⊆ Kj 0) ∧
      let dl : PParabolic.CapacityDatum n := {d with height := l, height_pos := hl}
      let d₁ : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
      let dj : ℕ → PParabolic.CapacityDatum n := fun j => {d with compactSet := Kj j, isCompact := hc j, subset := hsub j}
      let djl : ℕ → PParabolic.CapacityDatum n := fun j => {(dj j) with height := l, height_pos := hl}
      let dj₁ : ℕ → PParabolic.CapacityDatum n := fun j => {(dj j) with height := 1, height_pos := by norm_num}
      (∀ j,
        (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (djl j))).support ⊆
          {z : PParabolic.Capacity.continuation (djl j) | z.val ∈ Kj 0} ∧
        (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (dj₁ j))).support ⊆
          {z : PParabolic.Capacity.continuation (dj₁ j) | z.val ∈ Kj 0}) ∧
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) dl)).support ⊆
        {z : PParabolic.Capacity.continuation dl | z.val ∈ d.compactSet} ∧
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) d₁)).support ⊆
        {z : PParabolic.Capacity.continuation d₁ | z.val ∈ d.compactSet} ∧
      (∀ j,
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (djl j) =
          (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (djl j))) Set.univ ∧
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj₁ j) =
          (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (dj₁ j))) Set.univ) ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dl =
        (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) dl)) Set.univ ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d₁ =
        (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) d₁)) Set.univ ∧
      Tendsto (fun j => (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (djl j))) Set.univ) atTop
        (𝓝 ((Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) dl)) Set.univ)) ∧
      Tendsto (fun j => (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (dj₁ j))) Set.univ) atTop
        (𝓝 ((Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) d₁)) Set.univ)) ∧
      Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (djl j)) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dl)) ∧
      Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj₁ j)) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d₁)) ∧
      (∀ j, (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (djl j)).toReal ≤
        C * (l ^ (p.val-1) + l ^ (1/(p.val-1))) *
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj₁ j)).toReal) ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dl).toReal ≤
        C * (l ^ (p.val-1) + l ^ (1/(p.val-1))) *
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d₁).toReal := by
  classical
  obtain ⟨C,hC,hbox⟩ := PParabolic.Capacity.Internal.Necessity.box_mass_comparison_display hn p hp
  refine ⟨C,hC,?_⟩
  intro d l hl hl1
  let Q := PParabolic.Capacity.cylinder d
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  obtain ⟨r,S,hS,hcover,hFsub,hanti,hinter⟩ :=
    Wiener.Necessity.compact_nested_finite_cube_covers d.compactSet Q d.isCompact hQ d.subset
  let Kj : ℕ → Set (PParabolic.Space n × ℝ) := fun j => ⋃ z ∈ S j, Metric.closedBall z (r j)
  have hc (j : ℕ) : IsCompact (Kj j) := by
    let : Fintype (S j) := (hS j).2.2.2.fintype
    have he : Kj j = ⋃ z : S j, Metric.closedBall z.val (r j) := by
      ext x
      simp only [Kj,mem_iUnion]
      constructor
      · rintro ⟨z,hz,hx⟩
        exact ⟨⟨z,hz⟩,hx⟩
      · rintro ⟨z,hx⟩
        exact ⟨z.val,z.property,hx⟩
    rw [he]
    exact isCompact_iUnion (fun z : S j => isCompact_closedBall z.val (r j))
  have hsub (j : ℕ) : Kj j ⊆ PParabolic.Capacity.cylinder d := hFsub j
  have hboxes (j : ℕ) := Wiener.Necessity.finite_closedBalls_are_cubes (S j) (hS j).2.2.2 (r j) (hS j).1
  have hcontains (j : ℕ) : d.compactSet ⊆ Kj j := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp (hcover j hz)
    exact mem_iUnion₂.mpr ⟨x,hx,ball_subset_closedBall hzx⟩
  let dl : PParabolic.CapacityDatum n := {d with height := l, height_pos := hl}
  let d₁ : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dj : ℕ → PParabolic.CapacityDatum n := fun j => {d with compactSet := Kj j, isCompact := hc j, subset := hsub j}
  let djl : ℕ → PParabolic.CapacityDatum n := fun j => {(dj j) with height := l, height_pos := hl}
  let dj₁ : ℕ → PParabolic.CapacityDatum n := fun j => {(dj j) with height := 1, height_pos := by norm_num}
  have hliml : Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (djl j)) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dl)) := by
    exact Wiener.Necessity.compact_capacity_decreasing_fixed_cylinder hn p hp dl Kj hc hsub hanti hinter
  have hlim1 : Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj₁ j)) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d₁)) := by
    exact Wiener.Necessity.compact_capacity_decreasing_fixed_cylinder hn p hp d₁ Kj hc hsub hanti hinter
  have hsource_support (e : PParabolic.CapacityDatum n) :
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) {e with height := l, height_pos := hl})).support ⊆
        {z : PParabolic.Capacity.continuation e | z.val ∈ e.compactSet} ∧
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) {e with height := 1, height_pos := by norm_num})).support ⊆
        {z : PParabolic.Capacity.continuation e | z.val ∈ e.compactSet} := by
    have he := PParabolic.Capacity.Internal.Necessity.height_general_eleven_application hn p hp e l hl hl1
    dsimp only at he
    obtain ⟨μl,μ₁,hμl,hμ₁,_hloc,_hlreg,_h₁loc,_h₁reg,_hlrep,_h₁rep,hls,h₁s,_hcl,_hc₁⟩ := he
    rw [hμl] at hls
    rw [hμ₁] at h₁s
    exact ⟨hls,h₁s⟩
  have hcommon (j : ℕ) :
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (djl j))).support ⊆
        {z : PParabolic.Capacity.continuation (djl j) | z.val ∈ Kj 0} ∧
      (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (dj₁ j))).support ⊆
        {z : PParabolic.Capacity.continuation (dj₁ j) | z.val ∈ Kj 0} := by
    have h := hsource_support (dj j)
    exact ⟨fun z hz => hanti (Nat.zero_le j) (h.1 hz),
      fun z hz => hanti (Nat.zero_le j) (h.2 hz)⟩
  have hsupportd := hsource_support d
  have hmass (e : PParabolic.CapacityDatum n) :
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) {e with height := l, height_pos := hl} =
        (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) {e with height := l, height_pos := hl})) Set.univ ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) {e with height := 1, height_pos := by norm_num} =
        (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) {e with height := 1, height_pos := by norm_num})) Set.univ := by
    have he := PParabolic.Capacity.Internal.Necessity.height_general_eleven_application hn p hp e l hl hl1
    dsimp only at he
    obtain ⟨μl,μ₁,hμl,hμ₁,_hloc,_hlreg,_h₁loc,_h₁reg,_hlrep,_h₁rep,_hls,_h₁s,hcl,hc₁⟩ := he
    rw [hμl] at hcl
    rw [hμ₁] at hc₁
    exact ⟨hcl,hc₁⟩
  have hmassj (j : ℕ) := hmass (dj j)
  have hmassd := hmass d
  have hml := hliml
  have hm1 := hlim1
  have hfunl : (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (djl j)) =
      (fun j => (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (djl j))) Set.univ) :=
    funext (fun j => (hmassj j).1)
  have hfun1 : (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj₁ j)) =
      (fun j => (Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) (dj₁ j))) Set.univ) :=
    funext (fun j => (hmassj j).2)
  rw [hfunl,hmassd.1] at hml
  rw [hfun1,hmassd.2] at hm1
  have hfinite (e : PParabolic.CapacityDatum n) : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) e < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p (Or.inr hp) e).2.2.2.2.1
  have hcomp (j : ℕ) : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (djl j)).toReal ≤
      C * (l ^ (p.val-1) + l ^ (1/(p.val-1))) *
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj₁ j)).toReal := by
    obtain ⟨N,x0,ρ,s,T,hρ,hst,hK⟩ := hboxes j
    have hb := (hbox (dj j) l ⟨hl, hl1⟩ N x0 ρ s T hρ hst hK).2.2
    have he := PParabolic.Capacity.Internal.Necessity.height_general_eleven_application hn p hp (dj j) l hl hl1
    dsimp only at hb he
    obtain ⟨μl,μ₁,hμl,hμ₁,_hloc,_hlreg,_h₁loc,_h₁reg,_hlrep,_h₁rep,_hls,_h₁s,hcl,hc₁⟩ := he
    rw [hμl] at hcl
    rw [hμ₁] at hc₁
    simpa only [djl,dj₁] using (by rw [hcl,hc₁]; exact hb)
  have hreal_l := (ENNReal.tendsto_toReal (ne_of_lt (hfinite dl))).comp hliml
  have hreal_1 := (ENNReal.tendsto_toReal (ne_of_lt (hfinite d₁))).comp hlim1
  have hlimit := le_of_tendsto_of_tendsto hreal_l
    (hreal_1.const_mul (C * (l ^ (p.val-1) + l ^ (1/(p.val-1)))))
    (Filter.Eventually.of_forall hcomp)
  exact ⟨Kj,hc,hsub,hboxes,hcontains,hanti,hinter,fun j => hanti (Nat.zero_le j),hcommon,hsupportd.1,hsupportd.2,hmassj,hmassd.1,hmassd.2,hml,hm1,hliml,hlim1,hcomp,hlimit⟩

end Wiener.Necessity
