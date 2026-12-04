/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.OpenDomain

import PParabolic.Obstacle.Resolutivity.Perron.ContinuousDirichletInterface
import PParabolic.Equation.Weak.RawCoherentAdapters
import Mathlib.Tactic

/-! Continuous Dirichlet data and the selected replacement on a coordinate box.-/

@[expose] public section
noncomputable section

open Set
open scoped Topology

namespace PParabolic.Dirichlet.Comparison

/-- The full closed cylinder over a coordinate box, including its terminal slice. -/
def closedComparisonBox {n : ℕ} (lo hi : PParabolic.Space n) (s T : ℝ) :
    Set (PParabolic.Space n × ℝ) :=
  closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s T

private theorem boxFaces_injective {n : ℕ}
    (lo hi : PParabolic.Space n) (hwidth : ∀ i, lo i < hi i) (i : Fin n) :
    Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then (fun _ : Fin 1 => hi) q.1 i
      else (fun _ : Fin 1 => lo) q.1 i) := by
  intro q r h
  rcases q with ⟨qj, qb⟩
  rcases r with ⟨rj, rb⟩
  have hj : qj = rj := Subsingleton.elim _ _
  subst rj
  cases qb <;> cases rb <;> simp_all <;> linarith [hwidth i]

/-- The continuous Dirichlet interface on one positive-width coordinate box. -/
theorem finOne_continuousDirichletInterface {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (lo hi : PParabolic.Space n)
    (hwidth : ∀ i, lo i < hi i) (s T : ℝ) (htime : s < T) :
    ∀ f : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn f (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T) →
      (∃ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (closedComparisonBox lo hi s T) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.comparisonBox lo hi s T) q ∧
        (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T, q y = f y) ∧
        (∀ v : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn v (closedComparisonBox lo hi s T) →
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.comparisonBox lo hi s T) v →
          (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T, v y = f y) →
          ∀ y ∈ closedComparisonBox lo hi s T, q y = v y)) ∧
      (∀ g : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn g (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T) →
        (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T, f y ≤ g y) →
        ∀ qf qg : PParabolic.Space n × ℝ → ℝ,
          (ContinuousOn qf (closedComparisonBox lo hi s T) ∧
            PParabolic.IsWeakSolution p
              (PParabolic.Analysis.Comparison.comparisonBox lo hi s T) qf ∧
            (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T, qf y = f y)) →
          (ContinuousOn qg (closedComparisonBox lo hi s T) ∧
            PParabolic.IsWeakSolution p
              (PParabolic.Analysis.Comparison.comparisonBox lo hi s T) qg ∧
            (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T, qg y = g y)) →
          ∀ y ∈ closedComparisonBox lo hi s T, qf y ≤ qg y) := by
  have h :=
    PParabolic.Obstacle.Internal.Resolutivity.Perron.dd6_continuous_dirichlet_interface
      hn p (fun _ : Fin 1 => lo) (fun _ : Fin 1 => hi)
      (fun _ i => hwidth i)
      (fun i => boxFaces_injective lo hi hwidth i) s T htime
  have hDomain :
      (⋃ j : Fin 1,
        PParabolic.Analysis.Comparison.spatialBox
          ((fun _ : Fin 1 => lo) j) ((fun _ : Fin 1 => hi) j)) =
        PParabolic.Analysis.Comparison.spatialBox lo hi := by
    ext x
    simp [PParabolic.Analysis.Comparison.spatialBox]
  have hOpen :
      PParabolic.Analysis.Comparison.comparisonBox lo hi s T =
        PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo s T := by
    ext ⟨x, t⟩
    simp [PParabolic.Analysis.Comparison.comparisonBox,
      PParabolic.Analysis.Comparison.spatialBox]
  simpa only [closedComparisonBox,
    PParabolic.Analysis.Comparison.comparisonBoundary,
    hDomain, hOpen] using h

/-- The selected continuous Dirichlet solution on a positive-width coordinate box.
Noncontinuous face data are assigned zero.-/
noncomputable def boxDirichletSolution {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (lo hi : PParabolic.Space n)
    (hwidth : ∀ i, lo i < hi i) (s T : ℝ) (htime : s < T)
    (f : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ := by
  classical
  exact if hf : ContinuousOn f
      (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T) then
    Classical.choose
      ((finOne_continuousDirichletInterface hn p lo hi hwidth s T htime f hf).1)
  else fun _ => 0

/-- The selected solution is continuous on the closed cylinder, solves the
homogeneous equation inside, agrees with the continuous face data, is unique,
and is monotone in ordered face data.-/
theorem boxDirichletSolution_spec {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hwidth : ∀ i, lo i < hi i)
    (s T : ℝ) (htime : s < T)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T)) :
    ContinuousOn (boxDirichletSolution hn p lo hi hwidth s T htime f)
        (closedComparisonBox lo hi s T) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi s T)
        (boxDirichletSolution hn p lo hi hwidth s T htime f) ∧
      (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T,
        boxDirichletSolution hn p lo hi hwidth s T htime f y = f y) ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closedComparisonBox lo hi s T) →
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.comparisonBox lo hi s T) v →
        (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T, v y = f y) →
        ∀ y ∈ closedComparisonBox lo hi s T,
          boxDirichletSolution hn p lo hi hwidth s T htime f y = v y) ∧
      (∀ g : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn g (PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T) →
        (∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T, f y ≤ g y) →
        ∀ y ∈ closedComparisonBox lo hi s T,
          boxDirichletSolution hn p lo hi hwidth s T htime f y ≤
            boxDirichletSolution hn p lo hi hwidth s T htime g y) := by
  classical
  let q := boxDirichletSolution hn p lo hi hwidth s T htime f
  have hInterface := finOne_continuousDirichletInterface hn p lo hi hwidth s T htime
  have hq : q = Classical.choose ((hInterface f hf).1) := by
    dsimp [q, boxDirichletSolution]
    rw [dif_pos hf]
  have hqSpec := Classical.choose_spec ((hInterface f hf).1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ContinuousOn q (closedComparisonBox lo hi s T)
    rw [hq]
    exact hqSpec.1
  · change PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.comparisonBox lo hi s T) q
    rw [hq]
    exact hqSpec.2.1
  · intro y hy
    change q y = f y
    rw [hq]
    exact hqSpec.2.2.1 y hy
  · intro v hvC hvW hvB y hy
    change q y = v y
    rw [hq]
    exact hqSpec.2.2.2 v hvC hvW hvB y hy
  · intro g hg hfg y hy
    let qg := boxDirichletSolution hn p lo hi hwidth s T htime g
    have hqg : qg = Classical.choose ((hInterface g hg).1) := by
      dsimp [qg, boxDirichletSolution]
      rw [dif_pos hg]
    have hqgSpec := Classical.choose_spec ((hInterface g hg).1)
    have hOrder := (hInterface f hf).2 g hg hfg q qg
      ⟨by rw [hq]; exact hqSpec.1,
        by rw [hq]; exact hqSpec.2.1,
        by rw [hq]; exact hqSpec.2.2.1⟩
      ⟨by rw [hqg]; exact hqgSpec.1,
        by rw [hqg]; exact hqgSpec.2.1,
        by rw [hqg]; exact hqgSpec.2.2.1⟩
    exact hOrder y hy

/-- (manuscript, “Superparabolic functions”): The parabolic face of a coordinate box is
contained in its full closed cylinder.
-/
theorem parabolicFace_subset_closedComparisonBox {n : ℕ}
    (lo hi : PParabolic.Space n) (s T : ℝ) (hst : s < T) :
    PParabolic.Analysis.Comparison.comparisonBoundary lo hi s T ⊆
      closedComparisonBox lo hi s T := by
  rintro ⟨x, t⟩ hy
  change (x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ∧ t ∈ {s}) ∨
      (x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ∧ t ∈ Icc s T) at hy
  change x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ∧ t ∈ Icc s T
  rcases hy with hy | hy
  · rcases hy with ⟨hx, ht⟩
    have hts : t = s := by simpa using ht
    subst t
    exact ⟨hx, le_rfl, hst.le⟩
  · rcases hy with ⟨hx, ht⟩
    exact ⟨frontier_subset_closure hx, ht⟩

/-- (manuscript, “Superparabolic functions”): A proper truncation of a comparison box
has closure in the full closed cylinder with the same bottom time.
-/
theorem closure_truncatedBox_subset_closedComparisonBox {n : ℕ}
    (lo hi : PParabolic.Space n) (s T τ : ℝ) (hsτ : s < τ) (hτT : τ < T) :
    closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s τ) ⊆
      closedComparisonBox lo hi s T := by
  have hbox : PParabolic.Analysis.Comparison.comparisonBox lo hi s τ ⊆
      PParabolic.Analysis.Comparison.comparisonBox lo hi s T := by
    rintro ⟨x, t⟩ ⟨hx, hst, ht⟩
    exact ⟨hx, hst, ht.trans hτT⟩
  have hcl := closure_mono hbox
  rw [closedComparisonBox,
    ← PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi
      (show s < T by linarith)]
  exact hcl

end PParabolic.Dirichlet.Comparison
