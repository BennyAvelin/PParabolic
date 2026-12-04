/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
import PParabolic.Existence.Reaction.IntervalPreservation
import PParabolic.Obstacle.Penalty.ClippedExistence

/-! Construction and range bounds for the zero-initial clipped penalty paths. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory

namespace PParabolic.Obstacle.Penalty

/-- (manuscript, `subsec:penalization`): on a reference domain, every bounded measurable nonnegative
compactly supported obstacle yields the unique zero-initial clipped penalty path on each finite
horizon, with its actual evolution witness and energy identity. -/
theorem exists_clipped_penalty_paths {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (_hψcompact : HasCompactSupport ψ)
    (_hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioi b) :
    ∃ hpE : PParabolic.IsEnergyExponent n p,
      ∀ (j : ℕ) (T : ℝ) (hT : b < T),
        ∃! u : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            D.geometry.1 D.geometry.2.2.1 hpE hT 0
            (fun x t s => ((j + 1 : ℕ) : ℝ) *
              max (ψ (x, (t : ℝ)) - max s 0) 0) u ∧
          ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T →
                PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
            (d : PParabolic.FunctionSpaces.Evolution.Time b T →
                PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
                  D.geometry.1 D.geometry.2.2.1)
            (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
            (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
              PParabolic.HilbertVec n),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
              D.geometry.1 D.geometry.2.2.1 hpE
              (fun x t s => ((j + 1 : ℕ) : ℝ) *
                max (ψ (x, (t : ℝ)) - max s 0) 0) u z d ∧
            PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
              D.geometry.1 D.geometry.2.2.1 u z U G ∧
            PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
              (fun x t s => ((j + 1 : ℕ) : ℝ) *
                max (ψ (x, (t : ℝ)) - max s 0) 0) u U G := by
  obtain ⟨hpLower, hpE⟩ :=
    PParabolic.IsWienerExponent.singular_threshold_and_energy hn p hpW
  refine ⟨hpE, ?_⟩
  intro j T hT
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  let ψT : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun x t => ψ (x, (t : ℝ))
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => N * max (ψT x t - max s 0) 0
  have hψTmeas : Measurable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1, (y.2 : ℝ))) := by
    apply hψm.comp
    exact measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hψTnull : NullMeasurable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1, (y.2 : ℝ)))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) :=
    hψTmeas.nullMeasurable
  have hψTbounds : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      D.carrier b T, 0 ≤ ψ (y.1, (y.2 : ℝ)) ∧ ψ (y.1, (y.2 : ℝ)) ≤ a :=
    Filter.Eventually.of_forall fun y => hψbounds (y.1, (y.2 : ℝ))
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hclipped :=
    PParabolic.Obstacle.Internal.Evolution.exists_unique_clipped_penalty
      n hn p hpLower D.carrier D.geometry.1 D.geometry.2.2.1 D.geometry.2.2.2
      b T hT N a hN ha ψT hψTnull hψTbounds
  have hreaction :
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D.carrier b T
        (N * a) g := by
    simpa only [g, ψT, N] using hclipped.1
  obtain ⟨u, hu, hedge, huniq⟩ :=
    PParabolic.existsUnique_reaction_solution n hn p hpE D.carrier
      D.geometry.1 D.geometry.2.2.1 D.geometry.2.2.2 b T hT (N * a) g
      hreaction 0
  rcases hedge with ⟨z, d, U, G, hw, hrep, henergy, _hclip⟩
  refine ⟨u, ⟨hu, ⟨z, d, U, G, ?_, ?_, ?_⟩⟩, ?_⟩
  · simpa only [g, ψT, N] using hw
  · exact hrep
  · simpa only [g, ψT, N] using henergy
  · intro v hv
    exact huniq v hv.1

/-- (manuscript, `subsec:penalization`): the fixed clipped paths preserve `[0,a]` on every finite
horizon, and their common raw representatives satisfy the corresponding unclipped reaction
identity. -/
theorem clipped_penalty_paths_bounds {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
            (fun x t s => ((j + 1 : ℕ) : ℝ) *
              max (ψ (x, (t : ℝ)) - max s 0) 0) u ∧
          ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T →
                PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
            (d : PParabolic.FunctionSpaces.Evolution.Time b T →
                PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
                  D.geometry.1 D.geometry.2.2.1)
            (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
            (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
              PParabolic.HilbertVec n),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
              D.geometry.1 D.geometry.2.2.1 hpE
              (fun x t s => ((j + 1 : ℕ) : ℝ) *
                max (ψ (x, (t : ℝ)) - max s 0) 0) u z d ∧
            PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
              D.geometry.1 D.geometry.2.2.1 u z U G ∧
            PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
              (fun x t s => ((j + 1 : ℕ) : ℝ) *
                max (ψ (x, (t : ℝ)) - max s 0) 0) u U G ∧
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
              ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
                0 ≤ u t x ∧ u t x ≤ a) ∧
            (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                D.carrier b T,
              0 ≤ U y ∧ U y ≤ a ∧
                ((j + 1 : ℕ) : ℝ) *
                    max (ψ (y.1, (y.2 : ℝ)) - max (U y) 0) 0 =
                  ((j + 1 : ℕ) : ℝ) * max (ψ (y.1, (y.2 : ℝ)) - U y) 0) := by
  obtain ⟨hpE, hpaths⟩ := exists_clipped_penalty_paths hn p hpW D b a ha ψ hψm
    hψbounds hψcompact hψsupport
  refine ⟨hpE, ?_⟩
  intro j T hT
  obtain ⟨u, hdata, huniq⟩ := hpaths j T hT
  rcases hdata with ⟨hsol, ⟨z, d, U, G, hw, hrep, henergy⟩⟩
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  let ψT : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun x t => ψ (x, (t : ℝ))
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => N * max (ψT x t - max s 0) 0
  change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
    D.geometry.1 D.geometry.2.2.1 hpE hT 0 g u at hsol
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hψTmeas : Measurable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1, (y.2 : ℝ))) := by
    apply hψm.comp
    exact measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hψTbounds : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      D.carrier b T, 0 ≤ ψ (y.1, (y.2 : ℝ)) ∧ ψ (y.1, (y.2 : ℝ)) ≤ a :=
    Filter.Eventually.of_forall fun y => hψbounds (y.1, (y.2 : ℝ))
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      D.carrier b T (N * a) g := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro s
        have hm : Measurable (fun y : PParabolic.Space n ×
            PParabolic.FunctionSpaces.Evolution.Time b T =>
              N * max (ψT y.1 y.2 - max s 0) 0) :=
          measurable_const.mul ((hψTmeas.sub measurable_const).max measurable_const)
        exact hm.nullMeasurable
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
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D.carrier) x ∧
        (0 : PParabolic.FunctionSpaces.ValueLp D.carrier) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D.carrier)]
      with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D.carrier) x = 0 at hx
    rw [hx]
    exact ⟨le_rfl, ha⟩
  have hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      D.carrier b T, 0 ≤ g y.1 y.2 0 := by
    filter_upwards [hψTbounds] with y _
    dsimp [g]
    exact mul_nonneg hN (le_max_right _ _)
  have hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      D.carrier b T, g y.1 y.2 a ≤ 0 := by
    filter_upwards [hψTbounds] with y hy
    dsimp [g]
    rw [max_eq_left ha, max_eq_right (sub_nonpos.mpr hy.2), mul_zero]
  have hslice := hsol.interval_invariant hpE hT hreaction hi hg0 hga
  have hjoint := hsol.interval_invariant_joint hpE hT hreaction hi hg0 hga hrep
  have hjointEq : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      D.carrier b T,
      0 ≤ U y ∧ U y ≤ a ∧
        N * max (ψ (y.1, (y.2 : ℝ)) - max (U y) 0) 0 =
          N * max (ψ (y.1, (y.2 : ℝ)) - U y) 0 := by
    filter_upwards [hjoint] with y hy
    rcases hy with ⟨hlo, hhi⟩
    exact ⟨hlo, hhi, by rw [max_eq_left hlo]⟩
  refine ⟨u, ⟨hsol, ⟨z, d, U, G, hw, hrep, henergy, hslice, ?_⟩⟩, ?_⟩
  · simpa only [N] using hjointEq
  · intro v hv
    rcases hv with ⟨hvsol, ⟨z, d, U, G, hvw, hvrep, hvenergy, _, _⟩⟩
    exact huniq v ⟨hvsol, ⟨z, d, U, G, hvw, hvrep, hvenergy⟩⟩

end PParabolic.Obstacle.Penalty
