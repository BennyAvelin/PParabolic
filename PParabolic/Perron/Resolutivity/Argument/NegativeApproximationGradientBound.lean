/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Argument

private theorem norm_le_one_add_rpow_of_one_lt (x α : ℝ) (hx : 0 ≤ x)
    (hα : 1 < α) : x ≤ 1 + x ^ α := by
  by_cases hx1 : x ≤ 1
  · have hpow : 0 ≤ x ^ α := Real.rpow_nonneg hx _
    linarith
  · have hxgt : 1 < x := lt_of_not_ge hx1
    have hrpow : x ≤ x ^ α := by
      calc
        x = x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ x ^ α := Real.rpow_le_rpow_of_exponent_le hxgt.le hα.le
    linarith

/-- Assuming `h30` gives the physical energy estimates, `hW` identifies the obstacle family,
`h6a` gives the positive-limit gradient bounds, `h6d` gives the positive-background bounds, and
`_hc` gives the initial correction choices, all finite negative corrections have a common
gradient bound. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12e_uniform_gradient_bound
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (_hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j m,
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ ≤ B ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2‖ ≤ B := by
  have hlimit : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H :=
    h6a
  have hbackground : PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH
      (fun i => c.ψ (ns i)) D.gradient H :=
    h6d.2
  let hLimitGrad := hlimit.2.2.2.2
  let BH := Classical.choose hLimitGrad
  have hBHparts : 0 ≤ BH ∧ ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H‖ ≤ BH ∧
      ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j‖ ≤ BH :=
    Classical.choose_spec hLimitGrad
  have hBH : 0 ≤ BH := hBHparts.1
  have hHgrad : ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H‖ ≤ BH := hBHparts.2.1
  let hBackgroundBound := hbackground.2
  let BA := Classical.choose hBackgroundBound
  have hBAparts : 0 ≤ BA ∧ ∀ j,
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W c.minusH (fun i => c.ψ (ns i)) D.gradient j‖ ≤ BA :=
    Classical.choose_spec hBackgroundBound
  have hBA : 0 ≤ BA := hBAparts.1
  have hBAj : ∀ j,
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W c.minusH (fun i => c.ψ (ns i)) D.gradient j‖ ≤ BA :=
    hBAparts.2
  let Bbase := BA + ‖D.gradient‖ + BH
  let K := Bbase ^ p.val + d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q ^ (2 : ℕ) *
    (volume d.Q).toReal
  let B := 1 + |Cen| * K
  have hBA0 : 0 ≤ BA := hBA
  have hBH0 : 0 ≤ BH := hBH
  have hBbase0 : 0 ≤ Bbase := by
    dsimp [Bbase]
    exact add_nonneg (add_nonneg hBA0 (norm_nonneg _)) hBH0
  have hBbaseH : ‖D.gradient‖ + BH ≤ Bbase := by
    dsimp [Bbase]
    linarith [hBA0]
  have hBbaseA : ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j‖ ≤ Bbase := by
    intro j
    have h := hBAj j
    change ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W c.minusH (fun i => c.ψ (ns i))
      D.gradient j‖ ≤ BA at h
    calc
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j‖ =
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence W c.minusH (fun i => c.ψ (ns i)) D.gradient j‖ := rfl
      _ ≤ BA := h
      _ ≤ Bbase := by dsimp [Bbase]; linarith [norm_nonneg D.gradient, hBH0]
  have hBbaseLimit : ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H‖ ≤ Bbase := by
    calc
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H‖ ≤ ‖D.gradient‖ + ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H‖ := by
        exact norm_add_le _ _
      _ ≤ ‖D.gradient‖ + BH := by linarith [hHgrad]
      _ ≤ Bbase := hBbaseH
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (Real.rpow_nonneg hBbase0 _) <| mul_nonneg
      (mul_nonneg d.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (by norm_num) (mul_nonneg (abs_nonneg Cen) hK0)
  refine ⟨B, hB0, ?_⟩
  intro j m
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ (ns m))
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  let a₁ := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j
  let a₂ := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
  have hgeom' : g.T = d.T ∧ g.Q = d.Q := by
    change d.T = d.T ∧ d.Q = d.Q
    exact ⟨rfl, rfl⟩
  have hq' : ‖data.q‖ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q := by
    change ‖c.q.val‖ = ‖c.q.val‖
    rfl
  have energy_to_bound (a : Lp (PParabolic.HilbertVec n) p.q g.μ)
      (ha : ‖a‖ ≤ Bbase) :
      ‖(F.limit g data a).G (F.limit g data a).u‖ ≤ B := by
    let u := F.limit g data a
    have hclaims := h30.1.1 g data a
    have henergy := hclaims.2.2.2.2.2.1
    have hsup : 0 ≤ ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖u.U t‖ ^ (2 : ℕ) := by
      let e := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T => ‖u.U t‖ ^ (2 : ℕ)
      have hecont : Continuous e := by
        dsimp [e]
        exact (continuous_norm.comp u.U.continuous).pow 2
      have hebdd : BddAbove (Set.range e) := (isCompact_range hecont).isBounded.bddAbove
      have hinit : u.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 := hclaims.2.2.1
      have hzero : 0 ∈ Set.range e := ⟨PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos, by simp [e, hinit]⟩
      change 0 ≤ sSup (Set.range e)
      exact le_csSup hebdd hzero
    have henergy' : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖u.U t‖ ^ (2 : ℕ)) +
        ‖u.G u.u‖ ^ p.val ≤
        Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
      exact henergy
    have hpow : ‖u.G u.u‖ ^ p.val ≤
        Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal) := by
      have hstep : 0 + ‖u.G u.u‖ ^ p.val ≤
          (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖u.U t‖ ^ (2 : ℕ)) +
            ‖u.G u.u‖ ^ p.val := by
        linarith [hsup]
      have hstep' : ‖u.G u.u‖ ^ p.val ≤
          (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖u.U t‖ ^ (2 : ℕ)) +
            ‖u.G u.u‖ ^ p.val := by
        simpa only [zero_add] using hstep
      exact le_trans hstep' henergy'
    have haPow : ‖a‖ ^ p.val ≤ Bbase ^ p.val :=
      Real.rpow_le_rpow (norm_nonneg _) ha (by linarith [p.one_lt])
    have hEin : 0 ≤ ‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) *
        (volume g.Q).toReal := add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg (mul_nonneg g.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg)
    have hEinLe : ‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) *
        (volume g.Q).toReal ≤ K := by
      rw [hq', hgeom'.1, hgeom'.2]
      dsimp [K]
      exact add_le_add haPow (by rfl)
    have hpowBound : ‖u.G u.u‖ ^ p.val ≤ |Cen| * K := by
      by_cases hCen : 0 ≤ Cen
      · have hmul : Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) *
            (volume g.Q).toReal) ≤ |Cen| * K := by
          rw [abs_of_nonneg hCen]
          exact mul_le_mul_of_nonneg_left hEinLe hCen
        exact le_trans hpow hmul
      · have hCen' : Cen ≤ 0 := le_of_not_ge hCen
        have hprod : Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) *
            (volume g.Q).toReal) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hCen' hEin
        have hpow' : ‖u.G u.u‖ ^ p.val ≤ 0 := le_trans hpow hprod
        have hpow0 : 0 ≤ ‖u.G u.u‖ ^ p.val := by positivity
        have hzero : ‖u.G u.u‖ ^ p.val = 0 := le_antisymm hpow' hpow0
        rw [hzero]
        exact mul_nonneg (abs_nonneg Cen) hK0
    have hnorm0 : 0 ≤ ‖u.G u.u‖ := norm_nonneg _
    calc
      ‖u.G u.u‖ ≤ 1 + ‖u.G u.u‖ ^ p.val :=
        Wiener.Resolutivity.Argument.norm_le_one_add_rpow_of_one_lt _ _ hnorm0 p.one_lt
      _ ≤ B := by dsimp [B]; linarith [hpowBound]
  have hbound₁ := energy_to_bound a₁ (hBbaseA j)
  have hbound₂ := energy_to_bound a₂ hBbaseLimit
  have ha₁ : a₁ = PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ns j := by
    simp only [a₁, hW]
  have hgrad₁ : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 =
      (F.limit g data a₁).G (F.limit g data a₁).u := by
    rw [hW, ha₁]
    dsimp only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt, PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient, PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData, PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData, PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce]
    rfl
  have hgrad₂ : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 =
      (F.limit g data a₂).G (F.limit g data a₂).u := by
    rw [hW]
    dsimp only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt, PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient, PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData, PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData, PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce, a₂]
    rfl
  constructor
  · rw [hgrad₁]
    exact hbound₁
  · rw [hgrad₂]
    exact hbound₂

end Wiener.Resolutivity.Argument
end
