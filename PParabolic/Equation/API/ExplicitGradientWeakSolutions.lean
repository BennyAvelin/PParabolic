/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.SignAndConstants
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
public import PParabolic.Analysis.TestFunctions.NonnegDecomposition

/-! Explicit-gradient weak subsolutions and solutions, with the sign and existential
bridges. On open sets, a solution with gradient `G` is exactly a subsolution and a
supersolution with the same `G`. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PParabolic

/-- Local energy with the subsolution inequality for every nonnegative smooth test. -/
def IsWeakSubsolutionWith {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ (φ : Space n × ℝ → ℝ) y) →
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume.restrict U) ≤ 0

/-- Local energy with the weak equation for every smooth test. -/
def IsWeakSolutionWith {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume.restrict U) = 0

/-- Literal expansion of the fixed-gradient subsolution predicate. -/
theorem sub_with_bridge {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) : IsWeakSubsolutionWith p U u G ↔
    (Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
      ∀ φ : Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ (φ : Space n × ℝ → ℝ) y) →
        (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume.restrict U) ≤ 0) := Iff.rfl

/-- Literal expansion of the fixed-gradient solution predicate. -/
theorem sol_with_bridge {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) : IsWeakSolutionWith p U u G ↔
    (Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume.restrict U) = 0) := Iff.rfl

/-- Simultaneous negation preserves local energy by the existing cylinder lemma. -/
private theorem rawHasEnergyOnOpen_neg {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun y => -u y) (fun y => -G y) := by
  rcases h with ⟨hu, hG, hE⟩
  refine ⟨hu.neg, hG.neg, ?_⟩
  intro D hD hDc a b hab hDU
  exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient
    (h := hE D hD hDc a b hab hDU)

namespace IsWeakSubsolutionWith

/-- A fixed-gradient subsolution is a supersolution after negating value and gradient. -/
theorem iff_neg_raw {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    IsWeakSubsolutionWith p U u G ↔
      PParabolic.IsWeakSupersolutionWith p U (fun y => -u y) (fun y => -G y) := by
  constructor
  · rintro ⟨hE, hsub⟩
    refine ⟨rawHasEnergyOnOpen_neg hE, ?_⟩
    intro φ hφ
    have hfun :
        (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y) (fun y => -G y) φ z) =
          (fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) := by
      funext z
      exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p u G φ z
    change 0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y)
      (fun y => -G y) φ z ∂volume.restrict U
    rw [hfun, integral_neg]
    exact neg_nonneg.mpr (hsub φ hφ)
  · rintro ⟨hE, hsuper⟩
    have hE' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
      simpa only [Pi.neg_apply, neg_neg] using rawHasEnergyOnOpen_neg hE
    refine ⟨hE', ?_⟩
    intro φ hφ
    have hfun :
        (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y) (fun y => -G y) φ z) =
          (fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) := by
      funext z
      exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p u G φ z
    have hpos := hsuper φ hφ
    rw [hfun, integral_neg] at hpos
    exact neg_nonneg.mp hpos

end IsWeakSubsolutionWith

/-- The all-tests weak equation implies both nonnegative-test signs with the same gradient. -/
theorem IsWeakSolutionWith.to_sub_and_raw_super {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) :
    IsWeakSolutionWith p U u G →
      IsWeakSubsolutionWith p U u G ∧
        PParabolic.IsWeakSupersolutionWith p U u G := by
  rintro ⟨hE, heq⟩
  constructor
  · exact ⟨hE, fun φ _hφ => le_of_eq (heq φ)⟩
  · exact ⟨hE, fun φ _hφ => le_of_eq (heq φ).symm⟩

/-- The weak integrand is additive in smooth test functions. -/
private theorem weakIntegrand_add_test {n : ℕ} (p : Exponent)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    {φ ψ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Equation.LocalEnergy.Weak.weakIntegrand p u G (φ + ψ) =
      Equation.LocalEnergy.Weak.weakIntegrand p u G φ +
        Equation.LocalEnergy.Weak.weakIntegrand p u G ψ := by
  funext y
  have hd := fderiv_add (hφ.differentiable (by simp)).differentiableAt
    (hψ.differentiable (by simp)).differentiableAt (x := y)
  have ht : Equation.LocalEnergy.Weak.testTimeDerivative (φ + ψ) y =
      Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        Equation.LocalEnergy.Weak.testTimeDerivative ψ y := by
    unfold Equation.LocalEnergy.Weak.testTimeDerivative
    rw [hd]
    rfl
  have hg : Equation.LocalEnergy.Weak.testSpatialGradient (φ + ψ) y =
      Equation.LocalEnergy.Weak.testSpatialGradient φ y +
        Equation.LocalEnergy.Weak.testSpatialGradient ψ y := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (φ + ψ) y (FunctionSpaces.Internal.basisVec i, 0) = _
    rw [hd]
    rfl
  simp only [Equation.LocalEnergy.Weak.weakIntegrand, ht, hg, inner_add_right, Pi.add_apply,
    mul_add]
  ring

/-- On an open set, a subsolution and a supersolution with the same gradient is a solution
with that gradient: both signs give a vanishing integral on nonnegative tests, and every
smooth test is a difference of two nonnegative tests. -/
theorem IsWeakSolutionWith.of_sub_and_raw_super {n : ℕ} (p : Exponent)
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hsub : IsWeakSubsolutionWith p U u G)
    (hsuper : PParabolic.IsWeakSupersolutionWith p U u G) :
    IsWeakSolutionWith p U u G := by
  refine ⟨hsub.1, fun φ => ?_⟩
  have hzero : ∀ ψ : Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ (ψ : Space n × ℝ → ℝ) y) →
      (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G ψ y ∂volume.restrict U) = 0 :=
    fun ψ hψ => le_antisymm (hsub.2 ψ hψ) (hsuper.2 ψ hψ)
  obtain ⟨ζ, hζ, hsum⟩ := Analysis.exists_nonneg_smoothTest_add_nonneg hU φ
  have hi := hzero (φ + ζ) hsum
  change (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G
    ((φ : Space n × ℝ → ℝ) + ζ) y ∂volume.restrict U) = 0 at hi
  rw [weakIntegrand_add_test p u G φ.property.1 ζ.property.1] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add (hsub.1.integrable_weakIntegrand hU φ) (hsub.1.integrable_weakIntegrand hU ζ),
    hzero ζ hζ, add_zero] at hi
  exact hi

/-- On an open set, a solution with gradient `G` is exactly a subsolution and a
supersolution with the same `G`. -/
theorem isWeakSolutionWith_iff_sub_and_raw_super {n : ℕ} (p : Exponent)
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) :
    IsWeakSolutionWith p U u G ↔
      IsWeakSubsolutionWith p U u G ∧ PParabolic.IsWeakSupersolutionWith p U u G :=
  ⟨IsWeakSolutionWith.to_sub_and_raw_super p U u G,
    fun h => IsWeakSolutionWith.of_sub_and_raw_super p hU h.1 h.2⟩

/-- On an open set, a weak subsolution has a gradient satisfying the literal inequality. -/
theorem isWeakSubsolution_iff_existsWith {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : Space n × ℝ → ℝ) :
    (∃ G : Space n × ℝ → HilbertVec n, IsWeakSubsolutionWith p U u G) ↔
      PParabolic.IsWeakSubsolution p U u := by
  constructor
  · rintro ⟨G, hG⟩
    have hraw := IsWeakSubsolutionWith.iff_neg_raw p U u G |>.mp hG
    have hex : ∃ H : Space n × ℝ → HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U (fun y => -u y) H :=
      ⟨fun y => -G y, hraw⟩
    have hs : PParabolic.IsWeakSupersolution p U (fun y => -u y) :=
      (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU
        (fun y => -u y)).mpr hex
    have hsub := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U
      (fun y => -u y)).mp hs
    simpa only [Pi.neg_apply, neg_neg] using hsub
  · intro hsub
    have hs : PParabolic.IsWeakSupersolution p U (fun y => -u y) := by
      apply (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U (fun y => -u y)).mpr
      simpa only [Pi.neg_apply, neg_neg] using hsub
    obtain ⟨H, hraw⟩ :=
      (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU
        (fun y => -u y)).mp hs
    refine ⟨fun y => -H y, ?_⟩
    apply IsWeakSubsolutionWith.iff_neg_raw p U u (fun y => -H y) |>.mpr
    simpa only [Pi.neg_apply, neg_neg] using hraw

/-- A weak solution has a gradient satisfying the literal all-tests equation. -/
theorem isWeakSolution_iff_existsWith {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) :
    (∃ G : Space n × ℝ → HilbertVec n, IsWeakSolutionWith p U u G) ↔
      PParabolic.IsWeakSolution p U u := by
  change (∃ G : Space n × ℝ → HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume.restrict U) = 0) ↔
      PParabolic.IsWeakSolution p U u
  exact (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.weakSolution_iff_exists_raw_equation p U u).symm

end PParabolic
