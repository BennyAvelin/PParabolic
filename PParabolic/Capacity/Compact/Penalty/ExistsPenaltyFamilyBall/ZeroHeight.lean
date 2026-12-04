/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation

import PParabolic.Capacity.Necessity.ContinuousPenalization
import PParabolic.Obstacle.Penalty.ClippedLiteralEquivalence

/-! The degenerate branch of the selected penalty-family construction. -/

public section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace PParabolic.Internal.TierA.ExistsPenaltyFamilyBall

private theorem zero_height_balayage {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (R : ℝ) (hR : 0 < R)
    (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a) (ha0 : a = 0)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hLip : p.val < 2 → ∃ L : NNReal, ∀ t : ℝ, LipschitzWith L (fun x => ψ (x, t)))
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    PParabolic.balayage p R b ψ z = 0 := by
  have hψzero (y : PParabolic.Space n × ℝ) : ψ y = 0 := by
    have hlow := (hψbounds y).1
    have hupp := (hψbounds y).2
    rw [ha0] at hupp
    exact le_antisymm hupp hlow
  let c' := max c z.2 + 1
  have hcc' : c < c' := by
    dsimp [c']
    linarith [le_max_left c z.2]
  have hbc' : b < c' := lt_trans hbc hcc'
  have hzTop : z.2 < c' + 1 := by
    dsimp [c']
    linarith [le_max_right c z.2]
  have hsψ' : tsupport ψ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c' := by
    intro y hy
    rcases hsψ hy with ⟨hyD, hby, hyc⟩
    refine ⟨hyD, hby, ?_⟩
    dsimp [c']
    linarith [le_max_left c z.2]
  have hpRange := (PParabolic.isWienerExponent_iff n p).1 hp
  obtain ⟨_hpE, _paths, _u, _f, U, _G, _H, _μ, _ν, _B, _C, hprops⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete
      hn p hpRange R hR b c' a hbc' ha ψ hψ hcψ hsψ' hψbounds hLip
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨hU, hprops⟩
  rcases hprops with ⟨hBal, _hprops⟩
  have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := hz
  have hzU : U z = 0 := by
    have hrange := hU z hzΩ
    rcases hrange with ⟨_hfu, _hnonneg, hle, _hpsi, _hregular⟩
    rw [ha0] at hle
    linarith
  have hzQ : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c' + 1) := by
    rcases hz with ⟨hzD, hzb⟩
    exact ⟨hzD, hzb, hzTop⟩
  simpa [hzU] using hBal z hzQ
/-- When the obstacle height is zero,
the all-positive-integer penalty family has zero paths, value functions,
gradients and source measures. The actual-reaction uniqueness clause follows in this zero-height case, and the balayage vanishes on the full continuation
cylinder. No positive-height capacity datum is introduced. -/
theorem exists_zero_height_penalty_family {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (R : ℝ) (hR : 0 < R)
    (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a) (ha0 : a = 0)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hLip : p.val < 2 → ∃ L : NNReal, ∀ t : ℝ, LipschitzWith L (fun x => ψ (x, t))) :
    ψ = 0 ∧
    ∃ hpE : PParabolic.IsEnergyExponent n p,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ ν : ℕ → Measure
      {z : PParabolic.Space n × ℝ //
        z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b},
    ∃ μ : Measure
      {z : PParabolic.Space n × ℝ //
        z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b},
      (∀ j T (hT : b < T),
        PParabolic.IsCauchyDirichletSolution hn p
          (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, t.val) - s) 0)
          (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath
          (PParabolic.euclideanBall R) b T),
        PParabolic.IsCauchyDirichletSolution hn p
          (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, t.val) - s) 0) w →
        w = paths j T hT) ∧
      (∀ j T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        paths j T hT t = 0) ∧
      (∀ j z, u j z = 0) ∧ (∀ j z, G j z = 0) ∧
      (∀ j, ν j = (0 : Measure
        {z : PParabolic.Space n × ℝ //
          z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b})) ∧
      μ = (0 : Measure
        {z : PParabolic.Space n × ℝ //
          z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b}) ∧
      (∀ j, ν j = Measure.comap
        (Subtype.val : {z : PParabolic.Space n × ℝ //
          z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b} →
            PParabolic.Space n × ℝ)
        (volume.withDensity (fun z => ENNReal.ofReal
          (((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0)))) ∧
      Tendsto (fun j => ν j Set.univ) atTop (𝓝 (μ Set.univ)) ∧
      (∀ φ : {z : PParabolic.Space n × ℝ //
          z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b} → ℝ,
        Continuous φ → HasCompactSupport φ →
        Tendsto (fun j => ∫ z, φ z ∂ν j) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Analysis.Comparison.continuationCylinder R b) (u j) (G j) ∧
        MemLp (u j) p.q (volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
        MemLp (G j) p.q (volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b))) ∧
      (∀ j T (_hT : b < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          (PParabolic.euclideanBall R) b T (u j) (G j)) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        PParabolic.balayage p R b ψ z = 0) ∧
      (∀ _ha' : 0 < a, False) := by
  have hψzero (z : PParabolic.Space n × ℝ) : ψ z = 0 := by
    have hlow := (hψbounds z).1
    have hupp := (hψbounds z).2
    rw [ha0] at hupp
    exact le_antisymm hupp hlow
  have hψeq : ψ = 0 := funext hψzero
  have hpRange := (PParabolic.isWienerExponent_iff n p).1 hp
  obtain ⟨hpE, paths, _uSource, _f, _USource, _GSource, _HSource, _μSource,
      _νSource, _B, _C, hprops⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete
      hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hLip
  rcases hprops with ⟨hclip, hprops⟩
  rcases hprops with ⟨hclipUnique, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨_, hprops⟩
  rcases hprops with ⟨hpathsZero, _hprops⟩
  let u : ℕ → PParabolic.Space n × ℝ → ℝ := fun _ _ => 0
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun _ _ => 0
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  let ν : ℕ → Measure Ω := fun _ => 0
  let μ : Measure Ω := 0
  have hpathZero (j : ℕ) (T : ℝ) (hT : b < T)
      (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : paths j T hT t = 0 := by
    apply hpathsZero j T hT t
    intro x s _hs
    exact hψzero (x, s)
  have hsolution (j : ℕ) (T : ℝ) (hT : b < T) :
      PParabolic.IsCauchyDirichletSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, t.val) - s) 0)
        (paths j T hT) := by
    have hactual := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_solution_of_clipped_solution
      hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT a ha
      (j + 1) ψ hψ hψbounds (paths j T hT) (hclip j T hT)
    simpa only [Nat.cast_add, Nat.cast_one] using hactual.2
  have hunique (j : ℕ) (T : ℝ) (hT : b < T)
      (w : PParabolic.FunctionSpaces.Evolution.HPath
        (PParabolic.euclideanBall R) b T)
      (hw : PParabolic.IsCauchyDirichletSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, t.val) - s) 0) w) :
      w = paths j T hT := by
    obtain ⟨_, _, heq⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.clipped_solution_and_eq_of_literal
      hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT (j + 1) ψ
      (paths j T hT) (hclipUnique j T hT) w hw
    exact heq
  have hcoherent (j : ℕ) :
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (u j) (G j) := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    intro D hD s T hsT hc hs
    simpa [u, G] using PParabolic.Equation.Internal.Comparison.constant_energy p
      (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hsT hc)
      s T 0
  have henergy (j : ℕ) (T : ℝ) (hT : b < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        (PParabolic.euclideanBall R) b T (u j) (G j) := by
    simpa [u, G] using PParabolic.Equation.Internal.Comparison.constant_energy p
      (PParabolic.Analysis.isBounded_euclideanBall R) b T 0
  have hbal (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
      PParabolic.balayage p R b ψ z = 0 :=
    zero_height_balayage hn p hp R hR b c a hbc ha ha0 ψ hψ hcψ hsψ
      hψbounds hLip hz
  refine ⟨hψeq, hpE, paths, u, G, ν, μ, ?_⟩
  constructor
  · exact hsolution
  constructor
  · exact hunique
  constructor
  · exact hpathZero
  constructor
  · intro j z
    rfl
  constructor
  · intro j z
    rfl
  constructor
  · intro j
    rfl
  constructor
  · rfl
  constructor
  · intro j
    simp [ν, u, hψzero]
  constructor
  · simp [ν, μ]
  constructor
  · intro φ _hφ _hcompact
    simp [ν, μ]
  constructor
  · intro j
    exact ⟨hcoherent j, MemLp.zero, MemLp.zero⟩
  constructor
  · exact henergy
  constructor
  · intro z hz
    exact hbal z hz
  · rw [ha0]
    norm_num


end PParabolic.Internal.TierA.ExistsPenaltyFamilyBall
