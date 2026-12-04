/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic

/-! Diagonal selection for the signed weak pairing used in obstacle energy.-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace PParabolic.Equation.LocalEnergy.Weak

/-- The literal signed weak pairing used by the diagonal selection. -/
def obstacleEnergyPairing {n : ℕ}
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  ∫ z, -f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
    inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)

/-- Diagonalize the radius limit, smooth-level limit, and terminal-window limit with
each test supported in `C` and pointwise between `0` and `a`.
-/
theorem obstacle_energy_diagonal
    {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (C : Set (PParabolic.Space n × ℝ)) (a E : ℝ)
    (φ : ℕ → ℕ → ℕ → PParabolic.Analysis.smoothTestSubmodule U)
    (V : ℕ → ℕ → ℝ) (W : ℕ → ℝ)
    (hSupport : ∀ j k l, tsupport (φ j k l).val ⊆ C)
    (hCap : ∀ j k l z,
      0 ≤ (φ j k l).val z ∧ (φ j k l).val z ≤ a)
    (hRadius : ∀ j k,
      Tendsto (fun l => obstacleEnergyPairing f F (φ j k l).val)
        atTop (𝓝 (V j k)))
    (hLevel : ∀ j, Tendsto (V j) atTop (𝓝 (W j)))
    (hTerminal : Tendsto W atTop (𝓝 E)) :
    ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
      (∀ j, tsupport (ψ j).val ⊆ C) ∧
      (∀ j z, 0 ≤ (ψ j).val z ∧ (ψ j).val z ≤ a) ∧
      Tendsto (fun j => obstacleEnergyPairing f F (ψ j).val)
        atTop (𝓝 E) := by
  classical
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδpos (j : ℕ) : 0 < δ j := by
    dsimp [δ]
    positivity
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0))
  let k : ℕ → ℕ := fun j =>
    Classical.choose ((Metric.tendsto_atTop.1 (hLevel j)) (δ j) (hδpos j))
  have hk (j : ℕ) (m : ℕ) (hm : k j ≤ m) :
      dist (V j m) (W j) < δ j := by
    exact Classical.choose_spec
      ((Metric.tendsto_atTop.1 (hLevel j)) (δ j) (hδpos j)) m hm
  let l : ℕ → ℕ := fun j =>
    Classical.choose
      ((Metric.tendsto_atTop.1 (hRadius j (k j))) (δ j) (hδpos j))
  have hl (j : ℕ) (m : ℕ) (hm : l j ≤ m) :
      dist (obstacleEnergyPairing f F (φ j (k j) m).val)
        (V j (k j)) < δ j := by
    exact Classical.choose_spec
      ((Metric.tendsto_atTop.1 (hRadius j (k j))) (δ j) (hδpos j)) m hm
  let ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U :=
    fun j => φ j (k j) (l j)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro j
    exact hSupport j (k j) (l j)
  · intro j z
    exact hCap j (k j) (l j) z
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨Nw, hNw⟩ := (Metric.tendsto_atTop.1 hTerminal) (ε / 3) hε3
  obtain ⟨Nδ, hNδ⟩ := (Metric.tendsto_atTop.1 hδ) (ε / 3) hε3
  refine ⟨max Nw Nδ, ?_⟩
  intro j hj
  have hjw : dist (W j) E < ε / 3 := hNw j (le_trans (le_max_left _ _) hj)
  have hjδdist : dist (δ j) 0 < ε / 3 := hNδ j (le_trans (le_max_right _ _) hj)
  have hjδ : δ j < ε / 3 := by
    simpa [Real.dist_eq, abs_of_pos (hδpos j)] using hjδdist
  have hjpair : dist (obstacleEnergyPairing f F (ψ j).val) E < ε := by
    calc
      dist (obstacleEnergyPairing f F (ψ j).val) E ≤
          dist (obstacleEnergyPairing f F (φ j (k j) (l j)).val)
              (V j (k j)) +
            dist (V j (k j)) (W j) + dist (W j) E := by
          exact dist_triangle4 _ _ _ _
      _ < δ j + δ j + ε / 3 := by
          exact add_lt_add (add_lt_add (hl j (l j) le_rfl)
            (hk j (k j) le_rfl)) hjw
      _ < ε := by linarith
  simpa only [ψ] using hjpair

end PParabolic.Equation.LocalEnergy.Weak
