/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.API.ExplicitGradientWeakSolutions
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Singular.GoodBottomComparisonSource

/-! Adding a constant preserves raw energy and fixed-gradient weak signs. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal ContDiff

/-- Adding a constant preserves raw energy on an arbitrary open space-time
set while keeping the same spatial gradient. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.raw_energy_add_const_open
    {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (c : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U
      (fun y => u y + c) G := by
  refine ⟨h.1.add aestronglyMeasurable_const, h.2.1, ?_⟩
  intro D hD hc a b hab hDU
  exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded
    (h := h.2.2 D hD hc a b hab hDU) (hc.isBounded.subset subset_closure) c

/-- On a space-time cylinder, adding a constant preserves the weak
supersolution property with the same fixed spatial gradient. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D a b) u G)
    (c : ℝ) :
    PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D a b)
      (fun y => u y + c) G := by
  refine ⟨PParabolic.Equation.LocalEnergy.Weak.raw_energy_add_const_open h.1 c, ?_⟩
  intro φ hφ
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const
    (p := p) u G φ c
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
    ← Measure.volume_eq_prod] at hi
  change (∫ y in PParabolic.spaceTimeCylinder D a b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => u y + c) G φ y) =
    ∫ y in PParabolic.spaceTimeCylinder D a b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y at hi
  rw [hi]
  exact h.2 φ hφ

/-- On a space-time cylinder, adding a constant preserves the weak subsolution
property with the same fixed spatial gradient. -/
theorem _root_.PParabolic.IsWeakSubsolutionWith.add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSubsolutionWith p (PParabolic.spaceTimeCylinder D a b) u G)
    (c : ℝ) :
    PParabolic.IsWeakSubsolutionWith p (PParabolic.spaceTimeCylinder D a b)
      (fun y => u y + c) G := by
  refine ⟨PParabolic.Equation.LocalEnergy.Weak.raw_energy_add_const_open h.1 c, ?_⟩
  intro φ hφ
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const
    (p := p) u G φ c
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
    ← Measure.volume_eq_prod] at hi
  change (∫ y in PParabolic.spaceTimeCylinder D a b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => u y + c) G φ y) =
    ∫ y in PParabolic.spaceTimeCylinder D a b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y at hi
  rw [hi]
  exact h.2 φ hφ

/-- On a space-time cylinder, adding a constant preserves the weak solution
property with the same fixed spatial gradient. -/
theorem _root_.PParabolic.IsWeakSolutionWith.add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSolutionWith p (PParabolic.spaceTimeCylinder D a b) u G)
    (c : ℝ) :
    PParabolic.IsWeakSolutionWith p (PParabolic.spaceTimeCylinder D a b)
      (fun y => u y + c) G := by
  refine ⟨PParabolic.Equation.LocalEnergy.Weak.raw_energy_add_const_open h.1 c, ?_⟩
  intro φ
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const
    (p := p) u G φ c
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
    ← Measure.volume_eq_prod] at hi
  change (∫ y in PParabolic.spaceTimeCylinder D a b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => u y + c) G φ y) =
    ∫ y in PParabolic.spaceTimeCylinder D a b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y at hi
  exact hi.trans (h.2 φ)
