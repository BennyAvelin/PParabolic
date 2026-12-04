/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Obstacle.Penalty.ClippedPaths
import PParabolic.Existence.CauchyDirichlet.Uniqueness
import PParabolic.Obstacle.Penalty.ClippedLiteralEquivalence

/-! Uniqueness of the literal penalty solution on a finite horizon. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory

namespace PParabolic.Obstacle.Penalty

/-- (manuscript, `lem:penalty`; `subsec:penalization`): on a reference domain, the fixed clipped
path is the unique solution of the literal penalty equation, for bounded measurable obstacles. -/
theorem existsUnique_penalty_solution_on_finite_horizon {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioi b) :
    ∃ hpE : PParabolic.IsEnergyExponent n p,
      ∀ (j : ℕ) (T : ℝ) (hT : b < T),
        ∃! u : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            D.geometry.1 D.geometry.2.2.1 hpE hT 0
            (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) u := by
  obtain ⟨hpE, hpaths⟩ := PParabolic.Obstacle.Penalty.clipped_penalty_paths_bounds hn p hpW D b a ha ψ hψm
    hψbounds hψcompact hψsupport
  refine ⟨hpE, ?_⟩
  intro j T hT
  obtain ⟨u, hdata, _huniqData⟩ := hpaths j T hT
  rcases hdata with ⟨hclip, ⟨z, d, U, G, _hw, _hrep, _henergy, hslice, _hraw⟩⟩
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  let ψT : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun x t => ψ (x, (t : ℝ))
  let gclip : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => N * max (ψT x t - max s 0) 0
  let gactual : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => N * max (ψT x t - s) 0
  have hψTmeas : Measurable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1, (y.2 : ℝ))) := by
    apply hψm.comp
    exact measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hψTbounds : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      D.carrier b T, 0 ≤ ψT y.1 y.2 ∧ ψT y.1 y.2 ≤ a :=
    Filter.Eventually.of_forall fun y => hψbounds (y.1, (y.2 : ℝ))
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hgclip : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      D.carrier b T (N * a) gclip := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro s
        exact (measurable_const.mul
          ((hψTmeas.sub measurable_const).max measurable_const)).nullMeasurable
      · exact Filter.Eventually.of_forall fun y =>
          continuous_const.mul
            ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const)
    · filter_upwards [hψTbounds] with y hy
      constructor
      · intro s
        have hnonneg : 0 ≤ max (ψT y.1 y.2 - max s 0) 0 := le_max_right _ _
        have hupper : max (ψT y.1 y.2 - max s 0) 0 ≤ a :=
          max_le ((sub_le_self _ (le_max_right s 0)).trans hy.2) ha
        rw [abs_of_nonneg (mul_nonneg hN hnonneg)]
        exact mul_le_mul_of_nonneg_left hupper hN
      · intro s t hst
        exact mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl) hN
  have hclip' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 hpE hT 0 gclip u := by
    simpa only [gclip, ψT, N] using hclip
  have huniqClip : ∀ v : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpE hT 0 gclip v → v = u := by
    intro v hv
    exact (PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq
      hpE hT hgclip hv hclip')
  have hactual : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 hpE hT 0 gactual u := by
    rcases hclip' with ⟨hinit, z₀, d₀, hw⟩
    rcases hw with ⟨hz, hd, hvalue, hderiv, hequation⟩
    refine ⟨hinit, z₀, d₀, hz, hd, hvalue, hderiv, ?_⟩
    filter_upwards [hequation] with t ht
    intro v
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hslice (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)]
      with x hx
    have hxnonneg : 0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior u t x := by
      exact hx.1
    simp [gclip, gactual, ψT, N, max_eq_left hxnonneg]
  have huniqActual : ∀ v : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpE hT 0 gactual v → v = u := by
    intro v hv
    have huniqA : ∀ w : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          D.geometry.1 D.geometry.2.2.1 hpE hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) w →
          w = u := by
      intro w hw
      apply huniqClip w
      change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpE hT 0 gclip w at hw
      exact hw
    have hresult := PParabolic.Obstacle.Internal.Evolution.Penalty.clipped_solution_and_eq_of_literal
      hn p D.geometry.1 D.geometry.2.2.1 hpE hT (j + 1) ψ u huniqA v hv
    exact hresult.2.2
  exact ⟨u, hactual, huniqActual⟩

end PParabolic.Obstacle.Penalty
