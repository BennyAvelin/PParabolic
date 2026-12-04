/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftData
import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology BigOperators
namespace Wiener.Resolutivity.Dirichlet

section LiftForce
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsLocalInstance1 : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsLocalInstance2 : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance


/-- The graph-dual slope of the affine interpolant on each source cell. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile {a b : ℝ} (hab : a < b)
    (m : ℕ) (u : Fin ((m + 1) + 1) → PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k =>
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
      ((u k.succ).val.snd - (u k.castSucc).val.snd))

/-- The cell average of the shifted operator on the right-step source path. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile {a b : ℝ} (hab : a < b)
    (m : ℕ) (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (u : Fin ((m + 1) + 1) → PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
    a b hab (m + 1) (Nat.succ_pos m)
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u k.succ) t))

/-- The same averaged Euler equations identify the affine slopes with the
forcing average minus the averaged shifted operator. -/
private theorem sourceEulerDualProfile_identity (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (m : ℕ)
    (u : Fin ((m + 1) + 1) → PParabolic.MixedGraph p hD)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (heq : ∀ (k : Fin (m + 1)) (z : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1))⁻¹ * inner ℝ
        ((u k.succ).val.snd - (u k.castSucc).val.snd) z.val.snd +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u k.succ)) k) z =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) z) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m u t =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t))) t -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g u t := by
  have hAdj := (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb).2.2.2.2
  have hdual (k : Fin (m + 1)) :
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        ((u k.succ).val.snd - (u k.castSucc).val.snd) +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u k.succ)) k) =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) := by
    ext z
    simp only [add_apply, smul_apply, smul_eq_mul, hAdj]
    exact heq k z
  have hi := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.euler_dual_profile_identity (PParabolic.FunctionSpaces.ValueLp D) (PParabolic.MixedGraph p hD)
    inferInstance inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) a b hab (m+1) (Nat.succ_pos m) (fun j => (u j).val.snd)
    (fun t k => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u k.succ))
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) hdual
  intro t
  have havg := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.average_operator_of_step_profile (PParabolic.MixedGraph p hD) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) inferInstance a b hab (m+1) (Nat.succ_pos m)
    (fun k => u k.succ) (fun t v => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v)
  change PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m u t = _
  change _ = _ - (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
    a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u k.succ) t))) t
  rw [havg]
  exact hi t

/-- Uniform graph and Hilbert power bounds for the same zero-initial knot
family, derived from the source energy budget. -/
private theorem graph_paths_of_uniform_energy (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (u : (m : ℕ) → Fin ((m + 1) + 1) → PParabolic.MixedGraph p hD)
    (u0 : ∀ m, u m 0 = 0) (C : ℝ) (hC : 0 ≤ C)
    (hH : ∀ m j, ‖(u m j).val.snd‖ ^ 2 ≤ C)
    (hgrad : ∀ m, (∑ k : Fin (m + 1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) *
      ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A := by
  obtain ⟨R,hR,hpaths⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_path_gradient_hilbert_powers hn p hD hDb
  let P : ℝ := (2 : ℝ) ^ (p.val - 1)
  let A0 : ℝ := Real.sqrt C
  let X : ℝ := R * C + (b-a) * A0 ^ p.val
  let A : ℝ := max (P * X) (max (P * (2 * (P * X))) ((b-a) * A0 ^ p.val))
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  have hA0 : 0 ≤ A0 := Real.sqrt_nonneg _
  have hX : 0 ≤ X := add_nonneg (mul_nonneg hR hC)
    (mul_nonneg (sub_pos.mpr hab).le (Real.rpow_nonneg hA0 _))
  have hA : 0 ≤ A := (mul_nonneg hP hX).trans (le_max_left _ _)
  refine ⟨A,hA,fun m => ?_⟩
  have huH (j : Fin ((m+1)+1)) : ‖(u m j).val.snd‖ ≤ A0 :=
    (Real.le_sqrt (norm_nonneg _) hC).mpr (hH m j)
  have hp := hpaths a b hab (m+1) (Nat.succ_pos m) (u m) (u0 m) A0 huH
  have hh := PParabolic.Existence.Internal.Resolutivity.Dirichlet.discrete_path_power_bounds_of_knot_max p a b hab (Nat.succ_pos m)
    (fun j => (u m j).val.snd) A0 huH
  have hstep := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos m)
  have hcount : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (m+1 : ℕ) = b-a := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count (Nat.succ_pos m)
  have hweighted : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) *
      (∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ C := by
    rw [Finset.mul_sum]
    exact hgrad m
  have hrw := mul_le_mul_of_nonneg_left hweighted hR
  have hAp := Real.rpow_nonneg hA0 p.val
  have hmain : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) *
      (R * ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val + (m+1 : ℕ) * A0 ^ p.val) ≤ X := by
    dsimp only [X]
    have hcA := congrArg (fun x : ℝ => x * A0 ^ p.val) hcount
    nlinarith only [hrw,hcA]
  have hs := mul_le_mul_of_nonneg_left hmain hP
  have hpa : 0 ≤ P * 2 := mul_nonneg hP (by norm_num)
  have ha := mul_le_mul_of_nonneg_left hs hpa
  have hfirst : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ P * X := by
    dsimp only [P] at hs
    nlinarith only [hp.1,hs]
  have hsecond : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ P * (2 * (P * X)) := by
    dsimp only [P] at ha
    nlinarith only [hp.2,ha]
  exact ⟨hfirst.trans (le_max_left _ _),
    hsecond.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hh.1.trans ((le_max_right _ _).trans (le_max_right _ _)),
    hh.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Uniform conjugate-power budgets for the same averaged source flux and
Euler slope profiles. -/
private theorem sourceEulerDualProfiles_of_energy (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (G : ℝ) (hG : 0 ≤ G) (hg : ∀ t, ‖g t‖ ≤ G)
    (hqmem : MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (u : (m : ℕ) → Fin ((m + 1) + 1) → PParabolic.MixedGraph p hD)
    (heq : ∀ (m : ℕ) (k : Fin (m+1)) (z : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ * inner ℝ ((u m k.succ).val.snd - (u m k.castSucc).val.snd) z.val.snd +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u m k.succ)) k) z =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hgrad : ∀ m, (∑ k : Fin (m+1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) *
      ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A := by
  let q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)
  let J : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖q t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b
  let W : ℝ := (2 : ℝ) ^ p.conjugate * (2 : ℝ) ^ (p.val - 1)
  let T : ℝ := W * ((b-a) * G ^ p.val + C)
  let P : ℝ := (2 : ℝ) ^ (p.conjugate - 1)
  let A : ℝ := max T (P * (J + T))
  have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
  have hT : 0 ≤ T := mul_nonneg hW (add_nonneg (mul_nonneg (sub_pos.mpr hab).le (Real.rpow_nonneg hG _)) hC)
  have hJ : 0 ≤ J := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  refine ⟨A,hT.trans (le_max_left _ _),fun m => ?_⟩
  have hB := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux_average_power p hD a b hab (Nat.succ_pos m)
    (fun k => u m k.succ) (fun t => g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) G hG (fun t => hg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hweighted : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) *
      (∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ C := by
    rw [Finset.mul_sum]
    exact hgrad m
  have hcount : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (m+1 : ℕ) = b-a := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count (Nat.succ_pos m)
  have hmain : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) *
      ((m+1 : ℕ) * G ^ p.val + ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤
      (b-a) * G ^ p.val + C := by
    have hc := congrArg (fun x : ℝ => x * G ^ p.val) hcount
    nlinarith only [hweighted,hc]
  have hbT : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ T := by
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m+1) (Nat.succ_pos m)
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ T
    calc
      _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (W * ((m+1 : ℕ) * G ^ p.val +
          ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val)) := hB
      _ = W * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * ((m+1 : ℕ) * G ^ p.val +
          ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val)) := by ring
      _ ≤ T := mul_le_mul_of_nonneg_left hmain hW
  have hid := sourceEulerDualProfile_identity p hD hDb hab m (u m) g e (heq m)
  let f : Fin (m+1) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
      a b hab (m+1) (Nat.succ_pos m) q
  let bcell : Fin (m+1) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun k =>
    @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
      a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u m k.succ)) k
  have havg := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.average_operator_of_step_profile (PParabolic.MixedGraph p hD) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) inferInstance a b hab (m+1) (Nat.succ_pos m)
    (fun k => u m k.succ) (fun t v => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v)
  have hd := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.step_profile_difference_power (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) p.dual a b hab (m+1) (Nat.succ_pos m) f bcell
  simp only [PParabolic.Exponent.dual_val] at hd
  have hq := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.uniform_average_profile_power_contraction (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) inferInstance p.dual a b hab (m+1) (Nat.succ_pos m) q hqmem
  simp only [PParabolic.Exponent.dual_val, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile] at hq
  have hEqD : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) bcell t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [] with t
    have htB : PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) bcell t := congrFun havg t
    have ht : PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) bcell t :=
      (hid t).trans (congrArg (fun x => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) f t - x) htB)
    exact congrArg (fun x : StrongDual ℝ (PParabolic.MixedGraph p hD) => ‖x‖ ^ p.conjugate) ht
  have hEqB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) bcell t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact congrArg (fun h : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) => ‖h t‖ ^ p.conjugate) havg.symm
  have hdT : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ P * (J + T) := by
    have hbcell := hEqB.le.trans hbT
    exact (hEqD.le.trans hd).trans (mul_le_mul_of_nonneg_left (add_le_add hq hbcell) hP)
  exact ⟨hbT.trans (le_max_left _ _), hdT.trans (le_max_right _ _)⟩

private theorem norm_of_power_budget {a b : ℝ} {X : Type*} [NormedAddCommGroup X]
    (r : PParabolic.Exponent) {f : PParabolic.FunctionSpaces.Evolution.Time a b → X} (hf : MemLp f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (B : ℝ)
    (hbudget : (∫ t, ‖f t‖ ^ r.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ B) :
    ‖hf.toLp f‖ ≤ B ^ r.val⁻¹ := by
  have hpower : ‖hf.toLp f‖ ^ r.val = ∫ t, ‖f t‖ ^ r.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral r]
    exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x => ‖x‖ ^ r.val))
  have hB : 0 ≤ B := (Real.rpow_nonneg (norm_nonneg _) _).trans (hpower.trans_le hbudget)
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg hB _) r.pos).mp
  rw [Real.rpow_inv_rpow hB r.pos.ne', hpower]
  exact hbudget

private theorem dual_profiles_norm_of_power {a b : ℝ} (hab : a < b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (u : (m : ℕ) → Fin ((m+1)+1) → PParabolic.MixedGraph p hD)
    (Adual : ℝ) (hAdual : 0 ≤ Adual)
    (hdualA : ∀ m : ℕ,
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ Adual ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ Adual) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
      ∃ (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
        (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      ‖hb.toLp _‖ ≤ K ∧ ‖hd.toLp _‖ ≤ K := by
  refine ⟨Adual ^ p.dual.val⁻¹, Real.rpow_nonneg hAdual _, fun m => ?_⟩
  let bcell : Fin (m+1) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun k =>
    @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
      a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u m k.succ)) k
  have havg := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.average_operator_of_step_profile (PParabolic.MixedGraph p hD) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) inferInstance a b hab (m+1) (Nat.succ_pos m)
    (fun k => u m k.succ) (fun t v => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v)
  have hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have heq : PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) bcell := havg
    have hm : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) bcell) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) bcell _
    exact MemLp.ae_eq (Filter.Eventually.of_forall (fun t => (congrFun heq t).symm)) hm
  have hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) _ _
  refine ⟨hb,hd,?_,?_⟩
  · exact @norm_of_power_budget a b _ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) p.dual _ hb Adual (hdualA m).1
  · exact @norm_of_power_budget a b _ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) p.dual _ hd Adual (hdualA m).2

private theorem graph_path_gradient_bounds (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (u : (m : ℕ) → Fin ((m+1)+1) → PParabolic.MixedGraph p hD) (hu0 : ∀ m, u m 0 = 0) :
    ∀ (_hp : 2 < p.val), ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (2 * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) := by
  intro hp
  obtain ⟨R,hR,hpath⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_path_gradient_powers_gt_two hn p hD hDb hp
  exact ⟨R,hR,fun m => hpath a b hab (m+1) (Nat.succ_pos m) (u m) (hu0 m)⟩

private theorem hilbert_path_gradient_bounds (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (u : (m : ℕ) → Fin ((m+1)+1) → PParabolic.MixedGraph p hD) (hu0 : ∀ m, u m 0 = 0)
    (hp : 2 < p.val) : ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ,
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * R *
          ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (2 * R *
          ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) := by
  obtain ⟨C,hC,hCbound⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_finite_volume_and_poincare hn p hD hDb hp
  refine ⟨C ^ p.val, Real.rpow_nonneg hC _, fun m => ?_⟩
  have hs : (∑ k : Fin (m+1), ‖(u m k.succ).val.snd‖ ^ p.val) ≤
      C ^ p.val * ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hv := hCbound (u m k.succ)
    have h := Real.rpow_le_rpow (norm_nonneg (u m k.succ).val.snd) (hv.1.trans hv.2) p.pos.le
    rw [Real.mul_rpow hC (norm_nonneg _)] at h
    exact h
  have ht := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos m)
  have hsum := mul_le_mul_of_nonneg_left hs ht.le
  have hstep := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab (Nat.succ_pos m) (fun k : Fin (m+1) => (u m k.succ).val.snd) p.val
  have ha := PParabolic.FunctionSpaces.Internal.Evolution.integral_rpow_affineProfile_le_initial p hab (Nat.succ_pos m) (fun k => (u m k).val.snd)
  have hz : (u m 0).val.snd = 0 := by rw [hu0 m]; rfl
  simp only [hz, norm_zero, Real.zero_rpow p.pos.ne', zero_add] at ha
  constructor
  · rw [hstep]
    nlinarith only [hsum]
  · have hfac : 0 ≤ (2 : ℝ) ^ (p.val-1) := Real.rpow_nonneg (by norm_num) _
    have hm := mul_le_mul_of_nonneg_left hsum hfac
    nlinarith only [ha,hm]

private theorem averaged_source_coercivity (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) (hg : Continuous g)
    (c C G : ℝ) (hC : 0 ≤ C) (hG : ∀ t, ‖g t‖ ≤ G)
    (hco : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
      c * ‖v.val.fst.val.snd‖ ^ p.val - C * ‖g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v v)
    {K : ℕ} (hK : 0 < K) (k : Fin K) (v : PParabolic.MixedGraph p hD) :
    c * ‖v.val.fst.val.snd‖ ^ p.val - C * G ^ p.val ≤
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab K hK (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v) k) v := by
  have hbi := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceShiftedFlux_memLp n p D hD hn a b g hg (v)
  have hbi' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (v)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hbi
  apply PParabolic.Existence.Internal.Resolutivity.Dirichlet.uniformTimeAverage_dual_action_lower a b hab (hK) _
    (hbi'.integrable (Fact.out : 1 ≤ p.dual.q)) (v) _ _ k
  intro t
  have hgp := Real.rpow_le_rpow (norm_nonneg _) (hG (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.pos.le
  have hm := mul_le_mul_of_nonneg_left hgp hC
  have ht := hco t v
  linarith only [hm,ht]

private theorem slope_identity {a b : ℝ} (hab : a < b) (m : ℕ)
    (u : Fin ((m+1)+1) → PParabolic.MixedGraph p hD) (v : PParabolic.MixedGraph p hD)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : tsupport φ ⊆ Set.Ioo a b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
      (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v.val.snd * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k =>
       (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          ((u k.succ).val.snd - (u k.castSucc).val.snd)) t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.integral_affineProfile_mul_deriv hab (Nat.succ_pos m)
    (fun k => inner ℝ (u k).val.snd v.val.snd) φ hφ hsupp
  have hinc : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v = v.val.snd := rfl
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply, smul_apply, smul_eq_mul,
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, hinc, inner_sub_left] at *
  simpa only [← PParabolic.FunctionSpaces.Internal.Evolution.inner_affinePath, PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply] using h

/-- The averaged source Euler equations deliver a single family of energy
bounds and its exact affine/step gap. -/
private theorem dd12_euler_scalar_of_dual {a b : ℝ} (hab : a < b) (m : ℕ)
    (k : Fin (m+1)) (prev next : PParabolic.MixedGraph p hD)
    (B : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hnext : (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD next) +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => B t next) k) =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD prev) +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) q k)) : ∀ z : PParabolic.MixedGraph p hD,
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ * inner ℝ (next.val.snd - prev.val.snd) z.val.snd +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) (fun t => B t next) k) z =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
        a b hab (m+1) (Nat.succ_pos m) q k) z := by
  intro z
  have h := congrArg (fun L : StrongDual ℝ (PParabolic.MixedGraph p hD) => L z) hnext
  have hj (v : PParabolic.MixedGraph p hD) : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v = v.val.snd := rfl
  simp only [add_apply, smul_apply, smul_eq_mul, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint,
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, hj] at h
  simp only [inner_sub_left, mul_sub]
  linarith only [h]

private theorem dd12_euler_step_scalar (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (m : ℕ) (k : Fin (m+1)) (prev : PParabolic.MixedGraph p hD) :
    ∃ next : PParabolic.MixedGraph p hD, ∀ z : PParabolic.MixedGraph p hD,
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ * inner ℝ (next.val.snd - prev.val.snd) z.val.snd +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m+1) (Nat.succ_pos m)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t next) k) z =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m+1) (Nat.succ_pos m)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) k) z := by
  let hex := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_steps hn p
  let hc := Classical.choose_spec hex
  let hs := Classical.choose_spec hc
  let hsite := hs.2.2 D hD hDb a b hab F
  let htail := hsite.2.2.2.2.2.2.2.2
  let hSteps := Classical.choose_spec htail
  have hStep := (hSteps.2 (m+1) (Nat.succ_pos m) k).2.2.2.2.2 prev
  let next := Classical.choose hStep
  have hnext := Classical.choose_spec hStep
  refine ⟨next, ?_⟩
  apply dd12_euler_scalar_of_dual p hD hab m k prev next
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)
  exact hnext


private def sourceEulerEnergyPathsConclusions {a b : ℝ} (hab : a < b)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) : Prop :=
    ∃ (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
      (u : (m : ℕ) → Fin ((m + 1) + 1) → PParabolic.MixedGraph p hD) (C Q G : ℝ),
      0 ≤ C ∧ 0 ≤ Q ∧ 0 ≤ G ∧ Continuous g ∧
      (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t) ∧
      (∀ t, ‖g t‖ ≤ G) ∧
      MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t v, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v =
        -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v - ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
            (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ t v, |PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v| ≤ Q * ‖v.val.fst.val.snd‖) ∧
      (∀ m, u m 0 = 0) ∧
      (∀ (m : ℕ) (k : Fin (m + 1)),
        2 * inner ℝ ((u m k.succ).val.snd - (u m k.castSucc).val.snd) (u m k.succ).val.snd =
        ‖(u m k.succ).val.snd‖ ^ 2 - ‖(u m k.castSucc).val.snd‖ ^ 2 +
          ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) ∧
      (∀ (m : ℕ) (k : Fin (m + 1)) (z : PParabolic.MixedGraph p hD), (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1))⁻¹ *
        inner ℝ ((u m k.succ).val.snd - (u m k.castSucc).val.snd) z.val.snd +
          (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m + 1) (Nat.succ_pos m)
            (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u m k.succ)) k) z =
          (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m + 1) (Nat.succ_pos m)
            (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) z) ∧
      (∀ m j, ‖(u m j).val.snd‖ ^ 2 +
        (∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) +
        (∑ k : Fin (m + 1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ C) ∧
      (∀ m, (Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin ((m+1)+1))).Nonempty)
          (fun j => ‖(u m j).val.snd‖ ^ 2)) +
        (∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) +
        (∑ k : Fin (m + 1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ C) ∧
      (∀ m, (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) / 3 *
          ∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) ∧
      Tendsto (fun m => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        atTop (𝓝 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
        ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ))‖ ≤ A ∧
        ‖(PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ≤ A) ∧
      (∀ (_hp : 2 < p.val), ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (2 * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val)) ∧
      (∀ (_hp : 2 < p.val), ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (2 * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val)) ∧
      (∀ (_hp : p.val ≤ 2) (m : ℕ),
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (b-a) * (Real.sqrt C) ^ p.val ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (b-a) * (Real.sqrt C) ^ p.val) ∧
      (∀ (m : ℕ) (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v.val.snd *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ (m : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time a b), PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t =
        (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
          a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t))) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
        ∃ (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
          (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        ‖hb.toLp _‖ ≤ K ∧ ‖hd.toLp _‖ ≤ K) ∧
      (∀ (_hp : 2 < p.val), ∃ R : ℝ, 0 ≤ R ∧ ∀ v : PParabolic.MixedGraph p hD,
        ‖v.val.snd‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ^ (1 / 2 - 1 / p.val) * ‖v.val.fst.val.fst‖ ∧
        (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ^ (1 / 2 - 1 / p.val) * ‖v.val.fst.val.fst‖ ≤ R * ‖v.val.fst.val.snd‖) ∧
      (∀ m, (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t)
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2 = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) / 3 *
          ∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) ∧
      Tendsto (fun m => (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t)
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2) atTop (𝓝 0)

private theorem source_euler_energy_paths_folded (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
 :
    sourceEulerEnergyPathsConclusions p hD hab F := by
  obtain ⟨g,e,Q,hQ,hg,hgrad,hgb,hqmem,hqeq,hqbound⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_lift_forcing_profile hn p hD hDb F
  obtain ⟨cOp, COp, hcOp, hCOp, hco⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_coercive_of_source_gradient p hD hn hDb F g hgrad
  let G := Classical.choose hgb
  have hG := Classical.choose_spec hgb
  have hB (v : PParabolic.MixedGraph p hD) :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) =
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v) := by
    funext t
    ext z
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_eq_source hn p hD hDb F t (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hgrad _) v z
  have hq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) =
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) := by
    funext t
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_forcing_eq_source hn p hD hDb F t _ _ (hqeq t)
  let hu (m : ℕ) (k : Fin (m+1)) (prev : PParabolic.MixedGraph p hD) :=
    dd12_euler_step_scalar p hD hn hDb hab F m k prev
  let v (m : ℕ) : ℕ → PParabolic.MixedGraph p hD := Nat.rec 0 (fun j prev =>
    Classical.choose (hu m ⟨j % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩ prev))
  let u : (m : ℕ) → Fin ((m+1)+1) → PParabolic.MixedGraph p hD := fun m k => v m k.val
  have hu0 (m : ℕ) : u m 0 = 0 := rfl
  have heq (m : ℕ) (k : Fin (m+1)) (z : PParabolic.MixedGraph p hD) :
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ * inner ℝ
        ((u m k.succ).val.snd - (u m k.castSucc).val.snd) z.val.snd +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m+1) (Nat.succ_pos m)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u m k.succ)) k) z =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m+1) (Nat.succ_pos m)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) z := by
    have h := (Classical.choose_spec (hu m k (v m k.val))) z
    simpa only [u, v, Fin.val_succ, Fin.val_castSucc, Nat.mod_eq_of_lt k.isLt, hB, hq] using h
  let c := cOp
  let C := COp
  have hc : 0 < c := hcOp
  have hC : 0 < C := hCOp
  let M := C * G ^ p.val
  have hM : 0 ≤ M := mul_nonneg hC.le (Real.rpow_nonneg hG.1 _)
  let B (m : ℕ) (k : Fin (m + 1)) : StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m + 1) (Nat.succ_pos m)
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u m k.succ)) k
  let q (m : ℕ) (k : Fin (m + 1)) : StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m + 1) (Nat.succ_pos m)
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k
  have hqint := hqmem.integrable (Fact.out : 1 ≤ p.dual.q)
  have hforce (m : ℕ) (k : Fin (m + 1)) : q m k (u m k.succ) ≤
      Q * ‖(u m k.succ).val.fst.val.snd‖ := by
    have h := PParabolic.Existence.Internal.Resolutivity.Dirichlet.uniformTimeAverage_dual_action_abs_le a b hab (Nat.succ_pos m)
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) hqint
      (u m k.succ) (Q * ‖(u m k.succ).val.fst.val.snd‖)
      (fun t => hqbound t _) k
    change |q m k (u m k.succ)| ≤ _ at h
    exact (le_abs_self _).trans h
  have hcoerc (m : ℕ) (k : Fin (m + 1)) :
      c * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val - M ≤ B m k (u m k.succ) :=
    averaged_source_coercivity p hD hn hab g hg c C G hC.le hG.2 hco (Nat.succ_pos m) k (u m k.succ)
  have heq' (m : ℕ) (k : Fin (m + 1)) :
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1))⁻¹ *
        inner ℝ ((u m k.succ).val.snd - (u m k.castSucc).val.snd) (u m k.succ).val.snd +
          B m k (u m k.succ) = q m k (u m k.succ) := heq m k (u m k.succ)
  let L := M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate
  have hmesh := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_mesh_energy_and_gap p hD a b hab c M Q hc hM hQ u hu0 B q heq' hcoerc hforce
  let Cfinal := max 0 (4 * (b-a) * L + (2 / c) * (b-a) * L)
  have hbudget (m : ℕ) (j : Fin ((m+1)+1)) : ‖(u m j).val.snd‖ ^ 2 +
      (∑ k : Fin (m+1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) +
      (∑ k : Fin (m+1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ Cfinal := by
    have h1 := hmesh.1 m j
    have h2 := hmesh.2.1 m
    have h3 := hmesh.2.2.1 m
    have hC := le_max_right (0 : ℝ) (4 * (b-a) * L + (2 / c) * (b-a) * L)
    dsimp only [L] at hC
    linarith only [h1,h2,h3,hC]
  have hmax (m : ℕ) : (Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin ((m+1)+1))).Nonempty)
        (fun j => ‖(u m j).val.snd‖ ^ 2)) +
      (∑ k : Fin (m+1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) +
      (∑ k : Fin (m+1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ Cfinal := by
    have hm : (Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin ((m+1)+1))).Nonempty)
        (fun j => ‖(u m j).val.snd‖ ^ 2)) ≤ Cfinal -
        (∑ k : Fin (m+1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) -
        (∑ k : Fin (m+1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) := by
      apply Finset.sup'_le
      intro j _
      linarith only [hbudget m j]
    linarith only [hm]
  have hH (m : ℕ) (j : Fin ((m+1)+1)) : ‖(u m j).val.snd‖ ^ 2 ≤ Cfinal := by
    have hJ : 0 ≤ ∑ k : Fin (m+1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hV : 0 ≤ ∑ k : Fin (m+1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos m)).le (Real.rpow_nonneg (norm_nonneg _) _)
    linarith only [hbudget m j,hJ,hV]
  have hV (m : ℕ) : (∑ k : Fin (m+1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) *
      ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ Cfinal := by
    have hJ : 0 ≤ ∑ k : Fin (m+1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h0 := sq_nonneg ‖(u m 0).val.snd‖
    linarith only [hbudget m 0,hJ,h0]
  have hsmall (_hp : p.val ≤ 2) (m : ℕ) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.discrete_path_power_bounds_of_knot_max p a b hab (Nat.succ_pos m)
    (fun j => (u m j).val.snd) (Real.sqrt Cfinal)
    (fun j => (Real.le_sqrt (norm_nonneg _) (le_max_left _ _)).mpr (hH m j))
  have hpaths := graph_paths_of_uniform_energy p hD hn hDb hab u hu0 Cfinal (le_max_left _ _) hH hV
  obtain ⟨A,hA,hpathsA⟩ := hpaths
  have hpathnorm : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
        ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ))‖ ≤ K ∧
        ‖(PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ≤ K := by
    refine ⟨A ^ p.val⁻¹, Real.rpow_nonneg hA _, fun m => ⟨?_, ?_⟩⟩
    · exact norm_of_power_budget p _ A (hpathsA m).1
    · exact norm_of_power_budget p _ A (hpathsA m).2.1
  have hdual := sourceEulerDualProfiles_of_energy p hD hDb hab g e G hG.1 hG.2 hqmem u heq Cfinal (le_max_left _ _) hV
  obtain ⟨Adual,hAdual,hdualA⟩ := hdual
  have hdualnorm := dual_profiles_norm_of_power p hD hab g u Adual hAdual hdualA
  have hl2id (m : ℕ) := PParabolic.Existence.Internal.Evolution.affine_step_L2_norm_squared a b hab (m+1) (Nat.succ_pos m) (fun k => (u m k).val.snd)
  have hsame (m : ℕ) : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2 :=
    (hmesh.2.2.2.1 m).trans (hl2id m).symm
  have hl2lim := Filter.Tendsto.congr hsame hmesh.2.2.2.2
  refine ⟨g,e,u,Cfinal,Q,G,le_max_left _ _,hQ,hG.1,hg,hgrad,hG.2,hqmem,hqeq,hqbound,hu0,?_,heq,hbudget,hmax,hmesh.2.2.2.1,hmesh.2.2.2.2,⟨A,hA,hpathsA⟩,hpathnorm,?_,?_,hsmall,fun m v φ hφ hs => slope_identity p hD hab m (u m) v φ hφ hs,fun m => sourceEulerDualProfile_identity p hD hDb hab m (u m) g e (heq m),⟨Adual,hAdual,hdualA⟩,hdualnorm,fun hp => PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_finite_volume_and_poincare hn p hD hDb hp,hl2id,hl2lim⟩
  · intro m k
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.discrete_hilbert_increment_identity (u m k.succ).val.snd (u m k.castSucc).val.snd
  · exact graph_path_gradient_bounds p hD hn hDb hab u hu0
  · exact fun hp => hilbert_path_gradient_bounds p hD hn hDb hab u hu0 hp



/-- The energy estimates and interpolant bounds for the actual Euler family. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_euler_energy_paths (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
      (u : (m : ℕ) → Fin ((m + 1) + 1) → PParabolic.MixedGraph p hD) (C Q G : ℝ),
      0 ≤ C ∧ 0 ≤ Q ∧ 0 ≤ G ∧ Continuous g ∧
      (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t) ∧
      (∀ t, ‖g t‖ ≤ G) ∧
      MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t v, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v =
        -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v - ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
            (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ t v, |PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) v| ≤ Q * ‖v.val.fst.val.snd‖) ∧
      (∀ m, u m 0 = 0) ∧
      (∀ (m : ℕ) (k : Fin (m + 1)),
        2 * inner ℝ ((u m k.succ).val.snd - (u m k.castSucc).val.snd) (u m k.succ).val.snd =
        ‖(u m k.succ).val.snd‖ ^ 2 - ‖(u m k.castSucc).val.snd‖ ^ 2 +
          ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) ∧
      (∀ (m : ℕ) (k : Fin (m + 1)) (z : PParabolic.MixedGraph p hD), (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1))⁻¹ *
        inner ℝ ((u m k.succ).val.snd - (u m k.castSucc).val.snd) z.val.snd +
          (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m + 1) (Nat.succ_pos m)
            (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u m k.succ)) k) z =
          (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD) a b hab (m + 1) (Nat.succ_pos m)
            (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) z) ∧
      (∀ m j, ‖(u m j).val.snd‖ ^ 2 +
        (∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) +
        (∑ k : Fin (m + 1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ C) ∧
      (∀ m, (Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin ((m+1)+1))).Nonempty)
          (fun j => ‖(u m j).val.snd‖ ^ 2)) +
        (∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) +
        (∑ k : Fin (m + 1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ C) ∧
      (∀ m, (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) / 3 *
          ∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) ∧
      Tendsto (fun m => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        atTop (𝓝 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
        ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ))‖ ≤ A ∧
        ‖(PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ≤ A) ∧
      (∀ (_hp : 2 < p.val), ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (2 * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val)) ∧
      (∀ (_hp : 2 < p.val), ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1) * (2 * R *
            ∑ k : Fin (m+1), ‖(u m k.succ).val.fst.val.snd‖ ^ p.val)) ∧
      (∀ (_hp : p.val ≤ 2) (m : ℕ),
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (b-a) * (Real.sqrt C) ^ p.val ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (b-a) * (Real.sqrt C) ^ p.val) ∧
      (∀ (m : ℕ) (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v.val.snd *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ (m : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time a b), PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t =
        (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12PathsDualNormedSpace p hD)
          a b hab (m+1) (Nat.succ_pos m) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t))) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ A) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
        ∃ (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
          (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        ‖hb.toLp _‖ ≤ K ∧ ‖hd.toLp _‖ ≤ K) ∧
      (∀ (_hp : 2 < p.val), ∃ R : ℝ, 0 ≤ R ∧ ∀ v : PParabolic.MixedGraph p hD,
        ‖v.val.snd‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ^ (1 / 2 - 1 / p.val) * ‖v.val.fst.val.fst‖ ∧
        (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ^ (1 / 2 - 1 / p.val) * ‖v.val.fst.val.fst‖ ≤ R * ‖v.val.fst.val.snd‖) ∧
      (∀ m, (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t)
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2 = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) / 3 *
          ∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) ∧
      Tendsto (fun m => (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t)
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2) atTop (𝓝 0) := by
  exact Wiener.Resolutivity.Dirichlet.source_euler_energy_paths_folded p hD hn hDb hab F

end LiftForce
end Wiener.Resolutivity.Dirichlet
end
