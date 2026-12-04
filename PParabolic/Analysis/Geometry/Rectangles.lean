/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.GeneralReference.CapacityDatum

/-! Reusable coordinate rectangle and frontier facts. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped Topology

namespace PParabolic.Internal.TierC

/-- A nonempty interior of a closed coordinate rectangle forces every side
length to be positive. -/
theorem _root_.PParabolic.Analysis.side_lengths_pos_of_interior_nonempty {n : ℕ} (lo hi : Space n)
    (hInterior : (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)))).Nonempty) :
    ∀ i, lo i < hi i := by
  rcases hInterior with ⟨x, hxI⟩
  have hC : Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp hxI
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hC
  have hxC : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) := interior_subset hxI
  intro i
  let y : Space n := Function.update x i (x i - δ / 2)
  have hcoord (j : Fin n) : |x j - y j| ≤ δ / 2 := by
    by_cases hji : j = i
    · subst j
      have hyi : y i = x i - δ / 2 := by simp [y]
      rw [hyi, show x i - (x i - δ / 2) = δ / 2 by ring,
        abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
    · have hyj : y j = x j := by simp [y, hji]
      rw [hyj]
      simpa using (show (0 : ℝ) ≤ δ / 2 by positivity)
  have hnorm : ‖x-y‖ ≤ δ / 2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ / 2)).2
    intro j
    change ‖x j-y j‖ ≤ δ / 2
    rw [Real.norm_eq_abs]
    exact hcoord j
  have hdist : dist x y < δ := by
    rw [dist_eq_norm]
    exact hnorm.trans_lt (by linarith)
  have hyC := hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
  have hxIcc := hxC i (mem_univ i)
  have hyIcc := hyC i (mem_univ i)
  change lo i ≤ x i ∧ x i ≤ hi i at hxIcc
  change lo i ≤ y i ∧ y i ≤ hi i at hyIcc
  have hyi : y i = x i - δ / 2 := by simp [y]
  rw [hyi] at hyIcc
  linarith [hyIcc.1, hxIcc.2, hδ]

/-- A compact spacetime rectangle with nonempty spatial interior can be
enclosed by a larger spatial rectangle whose closure lies in the domain. -/
theorem _root_.PParabolic.Analysis.exists_larger_rectangle_subset {n : ℕ}
    (d : GeneralReference.CapacityDatum n) (s T : ℝ) (hsT : s < T)
    (lo hi : Space n)
    (hInterior : (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)))).Nonempty)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) ⊆ d.compactSet) :
    ∃ dlo dhi : Space n,
      (∀ i, dlo i < dhi i) ∧
      (∀ i, dlo i < lo i ∧ hi i < dhi i) ∧
      closure (Analysis.Comparison.spatialBox dlo dhi) ⊆ d.domain.carrier := by
  classical
  let C : Set (Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hCsubset : C ⊆ d.domain.carrier := by
    intro x hx
    have hxC : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) := by
      simpa [C] using hx
    have hsMem : s ∈ Icc s T := ⟨le_rfl, hsT.le⟩
    have hmem : (x, s) ∈
        (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) :=
      ⟨hxC, hsMem⟩
    exact (d.subset (hbox hmem)).1
  obtain ⟨δ, hδ, hthick⟩ :=
    hCcompact.exists_cthickening_subset_open d.domain.geometry.1 hCsubset
  have hside : ∀ i, lo i < hi i := PParabolic.Analysis.side_lengths_pos_of_interior_nonempty lo hi hInterior
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεδ : ε ≤ δ := by dsimp [ε]; linarith
  let dlo : Space n := fun i => lo i - ε
  let dhi : Space n := fun i => hi i + ε
  have houter : ∀ i, dlo i < dhi i := by
    intro i
    dsimp [dlo, dhi]
    linarith [hside i]
  have hcontain : ∀ i, dlo i < lo i ∧ hi i < dhi i := by
    intro i
    dsimp [dlo, dhi]
    exact ⟨by linarith, by linarith⟩
  have hclosure : closure (Analysis.Comparison.spatialBox dlo dhi) ⊆ Metric.cthickening δ C := by
    intro y hy
    let x : Space n := fun i => max (lo i) (min (hi i) (y i))
    have hxC : x ∈ C := by
      change ∀ i ∈ Set.univ, x i ∈ Icc (lo i) (hi i)
      intro i _
      dsimp [x]
      exact ⟨le_max_left _ _, max_le (hside i).le (min_le_left _ _)⟩
    have hyx (i : Fin n) : |y i-x i| ≤ ε := by
      have hcoord := Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox
        dlo dhi i hy
      have hlow := hcoord.1
      have hhigh := hcoord.2
      dsimp [dlo, dhi] at hlow hhigh
      dsimp [x]
      by_cases hleft : y i < lo i
      · rw [min_eq_right (le_of_lt (lt_of_lt_of_le hleft (hside i).le)),
          max_eq_left (le_of_lt hleft), abs_le]
        constructor <;> linarith
      · by_cases hright : hi i < y i
        · rw [min_eq_left (le_of_lt hright), max_eq_right (hside i).le, abs_le]
          constructor <;> linarith
        · have hinsideLo : lo i ≤ y i := le_of_not_gt hleft
          have hinsideHi : y i ≤ hi i := le_of_not_gt hright
          rw [min_eq_right hinsideHi, max_eq_right hinsideLo]
          simp
          positivity
    have hdist : dist y x ≤ ε := by
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg hε.le).2
      intro i
      change ‖y i-x i‖ ≤ ε
      rw [Real.norm_eq_abs]
      exact hyx i
    exact Metric.mem_cthickening_of_dist_le y x δ C hxC (hdist.trans hεδ)
  have hdomain : closure (Analysis.Comparison.spatialBox dlo dhi) ⊆ d.domain.carrier :=
    hclosure.trans hthick
  exact ⟨dlo, dhi, houter, hcontain, hdomain⟩

/-- Every point of a closed coordinate rectangle outside its interior lies on
the frontier of a larger open rectangle with the original rectangle removed. -/
theorem _root_.PParabolic.Analysis.mem_frontier_of_mem_rectangle_boundary {n : ℕ}
    (lo hi dlo dhi x : Space n)
    (_houter : ∀ i, dlo i < dhi i)
    (hcontain : ∀ i, dlo i < lo i ∧ hi i < dhi i)
    (hxC : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)))
    (hxnotInt : x ∉ interior (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)))) :
    x ∈ frontier (Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Icc (lo i) (hi i))) := by
  let D1 : Set (Space n) := Analysis.Comparison.spatialBox dlo dhi
  let C : Set (Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  let G : Set (Space n) := D1 \ C
  have hDopen : IsOpen D1 := by
    change IsOpen (Analysis.Comparison.spatialBox dlo dhi)
    rw [Analysis.Comparison.spatialBox_eq_pi]
    exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hDopen.inter hCclosed.isOpen_compl
  have hxD : x ∈ D1 := by
    change ∀ i, dlo i < x i ∧ x i < dhi i
    intro i
    have hxi := hxC i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hcontain i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hcontain i).2⟩
  have hxnotG : x ∉ G := by
    intro hx
    exact hx.2 hxC
  have hxclG : x ∈ closure G := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨r, hr, hballV⟩ := Metric.mem_nhds_iff.mp hV
    have hWopen : IsOpen (Metric.ball x r ∩ D1) := Metric.isOpen_ball.inter hDopen
    have hxW : x ∈ Metric.ball x r ∩ D1 := ⟨Metric.mem_ball_self hr, hxD⟩
    by_contra hnone
    have hsubset : Metric.ball x r ∩ D1 ⊆ C := by
      intro y hy
      by_contra hyC
      apply hnone
      exact ⟨y, hballV hy.1, ⟨hy.2, hyC⟩⟩
    have hWnhds : Metric.ball x r ∩ D1 ∈ 𝓝 x := hWopen.mem_nhds hxW
    have hxWInterior : x ∈ interior (Metric.ball x r ∩ D1) :=
      mem_interior_iff_mem_nhds.mpr hWnhds
    have hxInterior : x ∈ interior C := interior_mono hsubset hxWInterior
    exact hxnotInt hxInterior
  rw [hGopen.frontier_eq]
  exact ⟨hxclG, hxnotG⟩


end PParabolic.Internal.TierC
