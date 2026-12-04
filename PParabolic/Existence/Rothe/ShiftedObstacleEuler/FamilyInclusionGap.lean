/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyCanonical
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.KnotBound
public import PParabolic.Existence.Rothe.RotheExtractionTimeBridge
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Variational.EulerGapConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
noncomputable section
namespace Wiener.Existence.Rothe
open MeasureTheory Filter
open scoped Topology Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclVModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.V := (PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclVSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.rotheC6InclXSpace d).toModule

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rxBarInclusion_eq_uniformStep {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (by omega)
        (fun k : Fin N => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)) t := by
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN ⟨t.val, t.property⟩
  have hcell :
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos (by omega) k.castSucc).val < t.val ∧
        t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos (by omega) k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.Existence.Internal.Existence.Rothe.eulerCell,
      Set.mem_Ioc] using hk
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos (by omega)
    (fun k : Fin N => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)) k t hcell]
  have hsource := PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u k
    ⟨t.val, t.property.1, t.property.2.le⟩ hk
  simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource] using congrArg
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) hsource

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_inclusion_gap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (hC : 0 ≤ C) (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (bar hat : ℕ → d.X) (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (_hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hfamily : ∀ j : ℕ, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0) := by
  let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let Hknots : (i : ℕ) → Fin ((i + 1) + 1) → d.H := fun i k => J (u i k)
  have hbudget (i : ℕ) :
      (∀ k, ‖Hknots i k‖ ^ 2 ≤ C) ∧
        (∑ k : Fin (i + 1),
          ‖Hknots i k.succ - Hknots i k.castSucc‖ ^ 2) ≤ C := by
    have henergy := (hfamily i).2.2.2.2.2.2.2.1
    have hknots : ∀ k : Fin ((i + 1) + 1), ‖J (u i k)‖ ≤ Real.sqrt C :=
      PParabolic.Existence.Internal.Existence.Rothe.c6_source_knot_bound d (i + 1) (by omega) (u i) (bar i) (hat i) C
        (hfamily i).1.1 henergy
    have hsquares : ∀ k : Fin ((i + 1) + 1), ‖J (u i k)‖ ^ 2 ≤ C := by
      intro k
      have hsqrt := Real.sq_sqrt hC
      have hnorm := hknots k
      have hn0 := norm_nonneg (J (u i k))
      nlinarith
    have hincr :
        (∑ k : Fin (i + 1), ‖J (u i k.succ - u i k.castSucc)‖ ^ 2) ≤ C := by
      have hsum0 :
          0 ≤ ∑ k : Fin (i + 1), ‖J (u i k.succ - u i k.castSucc)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hbar0 : 0 ≤ Real.rpow ‖bar i‖ p.val :=
        Real.rpow_nonneg (norm_nonneg _) _
      have hhat0 : 0 ≤ Real.rpow ‖hat i‖ p.val :=
        Real.rpow_nonneg (norm_nonneg _) _
      have hsup0 : 0 ≤ Finset.univ.sup'
          ⟨⟨0, Nat.zero_lt_succ i⟩, Finset.mem_univ _⟩
          (fun k : Fin (i + 1) => ‖J (u i k.succ)‖ ^ 2) := by
        have hle := Finset.le_sup'
          (fun k : Fin (i + 1) => ‖J (u i k.succ)‖ ^ 2)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin (i + 1)))
        exact (sq_nonneg _).trans hle
      change (Finset.univ.sup'
          ⟨⟨0, Nat.zero_lt_succ i⟩, Finset.mem_univ _⟩
          (fun k : Fin (i + 1) => ‖J (u i k.succ)‖ ^ 2) +
        (∑ k : Fin (i + 1), ‖J (u i k.succ - u i k.castSucc)‖ ^ 2)) +
        Real.rpow ‖bar i‖ p.val + Real.rpow ‖hat i‖ p.val ≤ C at henergy
      linarith
    constructor
    · exact hsquares
    · simpa only [Hknots, map_sub] using hincr
  have hprofile := PParabolic.Existence.Internal.Evolution.tendsto_eLpNorm_affineProfile_sub_step_zero
    (b := 0) (T := d.T) d.T_pos Hknots C C
    (fun i k => (hbudget i).1 k) (fun i => (hbudget i).2) p.val p.one_lt.le
  have hbarEq (i : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
      J (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (i + 1) (by omega) (u i) t.val) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (Nat.succ_pos i)
          (fun k : Fin (i + 1) => Hknots i k.succ) t := by
    exact PParabolic.Existence.Internal.Existence.Rothe.rxBarInclusion_eq_uniformStep d (i + 1) (by omega) (u i) t
  have hhatEq (i : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (i + 1) (by omega) (u i) t.val =
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (Nat.succ_pos i)
          (Hknots i) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    calc
      _ = J (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (Nat.succ_pos i)
          (u i) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d (i + 1) (by omega) (u i) t
      _ = _ := PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile J d.T_pos (Nat.succ_pos i)
        (u i) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hnorm (i : ℕ) :
      ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat i - bar i)‖ =
      (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (Nat.succ_pos i)
            (Hknots i) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (Nat.succ_pos i)
            (fun k : Fin (i + 1) => Hknots i k.succ) t)
        (ENNReal.ofReal p.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)).toReal := by
    let z := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat i - bar i)
    let R : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) →L[ℝ]
        Lp d.H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp p.q d.T
    have hz : (z : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (i + 1) (by omega) (u i) t -
          J (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (i + 1) (by omega) (u i) t)) := by
      have hmap := J.coeFn_compLpL (hat i - bar i)
      filter_upwards [hmap, Lp.coeFn_sub (hat i) (bar i),
        (hfamily i).2.1, (hfamily i).2.2.1] with t hm hs hb hh
      have hm' : z t = J ((hat i - bar i) t) := hm
      calc
        z t = J ((hat i - bar i) t) := hm'
        _ = J ((hat i) t) - J ((bar i) t) :=
          (congrArg J hs).trans (J.map_sub _ _)
        _ = _ := congrArg₂ (fun x y : d.H => x - y) hh (congrArg J hb)
    have hR : (R z : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.H) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (Nat.succ_pos i)
          (Hknots i) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile
          d.T_pos (Nat.succ_pos i) (fun k : Fin (i + 1) => Hknots i k.succ) t) := by
      have hr := Lp.coeFn_compMeasurePreserving z (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T)
      have hp := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hz
      filter_upwards [hr, hp] with t hr hp
      have hr' : R z t = z t.val := hr
      calc
        R z t = z t.val := hr'
        _ = _ := hp
        _ = _ := by rw [hhatEq i t, hbarEq i t]
    calc
      _ = ‖R z‖ := (PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_restriction_norm p.q d.T z).symm
      _ = _ := by
        rw [Lp.norm_def, eLpNorm_congr_ae hR]
        rfl
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprofile
  simpa only [hnorm, Function.comp_def, ENNReal.toReal_zero] using hreal

end Wiener.Existence.Rothe
end
