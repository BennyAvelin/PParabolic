/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellPairing
public import PParabolic.Existence.Rothe.EulerCellSteps
public import PParabolic.Existence.Rothe.EulerDualBudget
public import PParabolic.Existence.Rothe.EulerUniformGeometry
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.FiniteBounds
public import PParabolic.Analysis.EpsilonYoung
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Energy identities and coercivity estimates for the abstract Euler evolution. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.instEulerEnergyCoreddf39c1d (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

/-- The Hilbert energy identity for one implicit Euler step. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerHilbertEnergyIdentity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) :
    inner ℝ (u - v) u = (‖u‖ ^ 2 - ‖v‖ ^ 2 + ‖u - v‖ ^ 2) / 2 := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hs := norm_sub_sq_real u v
  have hc := real_inner_comm v u
  linarith only [hs, hc]

/-- The pivot term on one generic Euler cell is the difference of the two knot
energies plus the squared jump. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellEnergyIdentity {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (tau : ℝ) (j : V →L[ℝ] H) (pivot : H →L[ℝ] StrongDual ℝ V)
    (hpivot : ∀ z v, pivot z v = inner ℝ z (j v))
    (x y : V) (Bavg Qavg : StrongDual ℝ V) (IB IQ : ℝ)
    (heq : tau⁻¹ • pivot (j (x - y)) + Bavg = Qavg)
    (hB : Bavg x = tau⁻¹ * IB) (hQ : Qavg x = tau⁻¹ * IQ)
    (htau : tau ≠ 0) :
    (‖j x‖ ^ 2 - ‖j y‖ ^ 2 + ‖j x - j y‖ ^ 2) / 2 + IB = IQ := by
  have htest := congrArg (fun F : StrongDual ℝ V => F x) heq
  simp only [add_apply] at htest
  have hd : (tau⁻¹ • pivot (j (x - y))) x =
      tau⁻¹ * inner ℝ (j (x - y)) (j x) := by
    calc
      _ = tau⁻¹ • pivot (j (x - y)) x := rfl
      _ = tau⁻¹ • inner ℝ (j (x - y)) (j x) :=
        congrArg (fun z : ℝ => tau⁻¹ • z) (hpivot _ _)
      _ = _ := by rw [smul_eq_mul]
  rw [hd, hB, hQ] at htest
  have hscaled := congrArg (fun z : ℝ => tau * z) htest
  field_simp [htau] at hscaled
  have hj : j (x - y) = j x - j y := map_sub j _ _
  rw [hj] at hscaled
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerHilbertEnergyIdentity (j x) (j y)] at hscaled
  exact hscaled

/-- Evaluating an integrable graph-dual-valued Euler cell average is the
corresponding scalar cell average. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverageApply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) (hf : Integrable f (PParabolic.FunctionSpaces.timeMeasure d.T))
    (k : Fin N) (v : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN f k v =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        ∫ t, f t v ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_apply d N hN f k
    (hf.mono_measure Measure.restrict_le_self) v

/-- The discrete pivot term pairs with the right knot as the Hilbert-space
increment pairing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDCellPairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k (u k.succ) =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.succ) -
           PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.castSucc))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.succ)) := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hpiv := PParabolic.Existence.Internal.Existence.Rothe.eulerPivot_pairing d (j (u k.succ - u k.castSucc)) (u k.succ)
  have hj : j (u k.succ - u k.castSucc) = j (u k.succ) - j (u k.castSucc) :=
    map_sub j _ _
  change ((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
      (j (u k.succ - u k.castSucc))) (u k.succ) = _
  calc
    _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
        PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (j (u k.succ - u k.castSucc)) (u k.succ) := rfl
    _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
        inner ℝ (j (u k.succ - u k.castSucc)) (j (u k.succ)) :=
      congrArg (fun z : ℝ => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • z) hpiv
    _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        inner ℝ (j (u k.succ - u k.castSucc)) (j (u k.succ)) := by
      rw [smul_eq_mul]
    _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        inner ℝ (j (u k.succ) - j (u k.castSucc)) (j (u k.succ)) :=
      congrArg (fun z : d.H =>
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * inner ℝ z (j (u k.succ))) hj

/-- Pairing a generic averaged Euler equation with its right knot gives the
Hilbert-space energy pairing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.abstractEulerCellPairing {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (tau : ℝ) (j : V →L[ℝ] H) (pivot : H →L[ℝ] StrongDual ℝ V)
    (hpivot : ∀ z v, pivot z v = inner ℝ z (j v))
    (x y : V) (Bavg Qavg : StrongDual ℝ V) (IB IQ : ℝ)
    (heq : tau⁻¹ • pivot (j (x - y)) + Bavg = Qavg)
    (hB : Bavg x = tau⁻¹ * IB) (hQ : Qavg x = tau⁻¹ * IQ)
    (htau : tau ≠ 0) :
    inner ℝ (j x - j y) (j x) + IB = IQ := by
  have htest := congrArg (fun F : StrongDual ℝ V => F x) heq
  simp only [add_apply] at htest
  have hd : (tau⁻¹ • pivot (j (x - y))) x =
      tau⁻¹ * inner ℝ (j (x - y)) (j x) := by
    calc
      _ = tau⁻¹ • pivot (j (x - y)) x := rfl
      _ = tau⁻¹ • inner ℝ (j (x - y)) (j x) :=
        congrArg (fun z : ℝ => tau⁻¹ • z) (hpivot _ _)
      _ = _ := by rw [smul_eq_mul]
  rw [hd, hB, hQ] at htest
  have hj : j (x - y) = j x - j y := map_sub j _ _
  rw [hj] at htest
  have hscaled := congrArg (fun z : ℝ => tau * z) htest
  field_simp [htau] at hscaled
  nlinarith only [hscaled]

set_option maxHeartbeats 500000 in
/-- Pairing the averaged Euler equation on one evolution cell yields the
source-time energy pairing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellEquationPairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (Bavg Qavg : StrongDual ℝ d.V)
    (hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + Bavg = Qavg)
    (hBavg : Bavg (u k.succ) = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hQavg : Qavg (u k.succ) = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) : ℝ → StrongDual ℝ d.V) t) (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) -
         PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ)) +
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T =
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) : ℝ → StrongDual ℝ d.V) t) (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  have htau : PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ≠ 0 := by
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact ne_of_gt (div_pos d.T_pos hNp)
  have htest := congrArg (fun F : StrongDual ℝ d.V => F (u k.succ)) hstep
  simp only [add_apply] at htest
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerDCellPairing d N hN u k, hBavg, hQavg] at htest
  have hscaled := congrArg (fun z : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * z) htest
  field_simp [htau] at hscaled
  nlinarith only [hscaled]

set_option maxHeartbeats 2000000 in
/-- The source Euler cell equation implies the corresponding squared-norm
energy identity. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellEquationPairingSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) :
    (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ)‖ ^ 2 -
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.castSucc)‖ ^ 2 +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.castSucc)‖ ^ 2) / 2 +
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T =
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) : ℝ → StrongDual ℝ d.V) t) (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hqint : Integrable
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    have hm : MemLp
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := Lp.memLp _
    exact hm.integrable p.dual.q_one_lt.le
  have hbint : Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ))
      (PParabolic.FunctionSpaces.timeMeasure d.T) := PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he (u k.succ)
  have hqavg := PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverageApply d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) hqint k (u k.succ)
  have hbavg := PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverageApply d N hN
    (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ)) hbint k (u k.succ)
  have hstep' : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k +
      PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k := hstep
  have hBavg : PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k (u k.succ) =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ)
            ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage] using hbavg
  have hQavg : PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k (u k.succ) =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) : ℝ → StrongDual ℝ d.V) t) (u k.succ)
            ∂PParabolic.FunctionSpaces.timeMeasure d.T := hqavg
  have hpair := PParabolic.Existence.Internal.Existence.Rothe.eulerCellEquationPairing d epsilon he N hN u k
    (PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    hstep' hBavg hQavg
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerHilbertEnergyIdentity
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ))
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc))]
    at hpair
  exact hpair

/-- The source Euler knot energy at one generic time step. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) : ℝ :=
  (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ 2 -
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2 +
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2) / 2

/-- The source and penalty contribution to the generic physical cell load. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) : ℝ :=
  ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
    ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T

/-- Half of the square of the source value at a knot. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (j : Fin (N + 1)) : ℝ :=
  ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖ ^ 2 / 2

/-- Half of the squared source jump on one generic Euler cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) : ℝ :=
  ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2 / 2

/-- The coercive gradient contribution on one generic Euler cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp : ℝ) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) : ℝ :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val)

/-- The cell knot energy is the new knot energy minus the old one, plus half
of the squared jump. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy_eq_halves {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u k.succ - PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u k.castSucc +
        PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k := by
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf
  ring

/-- A sequence of one-cell energy inequalities yields every finite energy
prefix estimate. The constant `K` is the per-unit-time budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyPrefixes {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp K : ℝ) (hK : 0 ≤ K)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hbudget : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K) :
    ∀ j : Fin (N + 1),
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 + d.T * K := by
  let A : Fin (N + 1) → ℝ := PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u
  let J : Fin N → ℝ := PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u
  let V : Fin N → ℝ := PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u
  let L : Fin N → ℝ := fun _ => PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K
  have hstep : ∀ k : Fin N, A k.succ + J k + V k ≤ A k.castSucc + L k := by
    intro k
    have h := hbudget k
    rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy_eq_halves] at h
    dsimp [A, J, V, L]
    linarith
  have hpref := PParabolic.Existence.Internal.Replacement.finite_energy_prefix A J V L hstep
  have hτ : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hsum (j : Fin (N + 1)) :
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, L k) ≤
        (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K := by
    calc
      _ ≤ ∑ _k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K :=
        Finset.sum_le_sum (fun _ _ => le_rfl)
      _ ≤ ∑ _k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => mul_nonneg hτ hK)
      _ = (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K := by simp [mul_assoc]
  have hmul : (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp [PParabolic.Existence.Internal.Existence.Rothe.eulerTau]
    field_simp
  intro j
  have h := hpref j
  calc
    _ ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 +
        ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, L k := by
      simpa [A, J, V] using h
    _ ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 + (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K :=
      add_le_add le_rfl (hsum j)
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 + d.T * K := by rw [hmul]

/-- Nonnegative cell terms under a prefix bound are each bounded by that
same total budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBoundsOfPrefixes {N : ℕ} (A : Fin (N + 1) → ℝ)
    (J V : Fin N → ℝ) (W : ℝ) (hA : ∀ j, 0 ≤ A j) (hJ : ∀ k, 0 ≤ J k)
    (hV : ∀ k, 0 ≤ V k)
    (hpref : ∀ j, A j + (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, J k) +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, V k) ≤ W) :
    (∀ j, A j ≤ W) ∧ (∑ k : Fin N, J k) ≤ W ∧ (∑ k : Fin N, V k) ≤ W := by
  have hJs (j : Fin (N+1)) : 0 ≤ ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, J k :=
    Finset.sum_nonneg (fun k _ => hJ k)
  have hVs (j : Fin (N+1)) : 0 ≤ ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, V k :=
    Finset.sum_nonneg (fun k _ => hV k)
  constructor
  · intro j
    have h := hpref j
    have hj := hJs j
    have hv := hVs j
    linarith only [h, hj, hv]
  · have h := hpref (Fin.last N)
    have ha := hA (Fin.last N)
    have hj := hJs (Fin.last N)
    have hv := hVs (Fin.last N)
    rw [PParabolic.Existence.Internal.Replacement.precedingCells_last] at h hj hv
    constructor <;> linarith only [h, ha, hj, hv]

/-- Extend the common-time Euler operator by zero on the exceptional time set,
so it can be integrated over a full time cell. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTimeExtend {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (v : d.V) (t : ℝ) : StrongDual ℝ d.V := by
  classical
  exact if ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d then PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v else 0

set_option maxHeartbeats 500000 in
/-- Spatial coercivity of the field and the nonnegative capped penalty.  The
coercivity defect is the record constant `C * B`, integrated as a constant. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialCoercivity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (v : d.V) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    (∫ x, d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val - d.C * d.B -
        d.coefficient (x,t) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v v := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let P := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  have hgrad : Integrable (fun x => ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have ht' := ht
  rcases ht' with ⟨_, hcoef, _, _, _, _, _, _⟩
  have hcoef' : MemLp (fun x => d.coefficient (x,t)) p.dual.q μ :=
    hcoef.mono_exponent le_top
  have hP : MemLp P p.q μ := Lp.memLp P
  have hpen : Integrable (fun x => d.coefficient (x,t) * |P x|) μ := by
    have h := hcoef'.norm.integrable_mul hP.norm
    have h' : Integrable (fun x => |d.coefficient (x,t)| * |P x|) μ := by
      apply h.congr
      filter_upwards [] with x
      rfl
    simpa only [abs_of_nonneg (d.coefficient_nonneg _)] using h'
  have hconst : Integrable (fun _ : PParabolic.Space n => d.C * d.B) μ := integrable_const _
  have hleft : Integrable (fun x => d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val -
      d.C * d.B - d.coefficient (x,t) * |P x|) μ :=
    ((hgrad.const_mul d.c).sub hconst).sub hpen
  obtain ⟨hright, hpair⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_apply d epsilon he t ht v v
  have hpoint := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_pointwise_lower d epsilon he t ht
  rw [hpair]
  apply integral_mono_ae hleft hright
  filter_upwards [hpoint] with x hx
  have hx' := hx (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x) (P x - d.psiExtension (x,t)) (P x)
  change d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val - d.C * d.B -
      d.coefficient (x,t) * |P x| ≤
    inner ℝ (d.fullF (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x)) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun y => d.coefficient y) (x,t)
        (P x - d.psiExtension (x,t)) * P x at hx'
  exact hx'

/-- Integrating the fixed-time coercivity estimate over an Euler cell keeps
the abstract defect as the constant `C * B` from the data record. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellSpatialCoercivity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (hleft : Integrable (fun t =>
      ∫ x, d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val - d.C * d.B -
        d.coefficient (x,t) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)))
    (hright : Integrable (fun t =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTimeExtend d epsilon he v t v)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))) :
    (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val - d.C * d.B -
        d.coefficient (x,t) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTimeExtend d epsilon he v t v ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  have htime := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d
  have hcell : ∀ᵐ t ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)),
      t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d := ae_restrict_of_ae htime
  apply integral_mono_ae hleft hright
  filter_upwards [hcell] with t ht
  have hsp := PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialCoercivity d epsilon he v t ht
  simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTimeExtend, dif_pos ht] using hsp

/-- Convert a staged cell equation for every knot into its energy identity. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellEnergyIdentity_of_stagedCellOperator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N)
    (hcell : ∃ u : Fin (N + 1) → d.V,
      u 0 = PParabolic.Existence.Internal.Existence.Rothe.eulerU0 d ∧
      ∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) :
    ∃ u : Fin (N + 1) → d.V,
      u 0 = PParabolic.Existence.Internal.Existence.Rothe.eulerU0 d ∧
      ∀ k : Fin N,
        (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ)‖ ^ 2 -
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.castSucc)‖ ^ 2 +
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ) -
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                (u k.castSucc)‖ ^ 2) / 2 +
          ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
            PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ)
              ∂PParabolic.FunctionSpaces.timeMeasure d.T =
          ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨u, hu0, hsteps⟩ := hcell
  refine ⟨u, hu0, ?_⟩
  intro k
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellEquationPairingSource d epsilon he N hN u k (hsteps k)

/-- Replace an operator contribution by a smaller coercive lower bound in an
energy identity. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyCombine (energy lower operator load : ℝ)
    (hbound : lower ≤ operator) (heq : energy + operator = load) :
    energy + lower ≤ load := by
  linarith only [hbound, heq]

/-- An almost-everywhere product statement can be read by time sections and
then by spatial sections. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAEProductSections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) {P : PParabolic.Space n × ℝ → Prop}
    (hP : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P (x,t) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae hP)

/-- The source time-dual representative of `q` agrees almost everywhere with
the spatial integral of the source density. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerForcingSourcePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) :
          ℝ → StrongDual ℝ d.V) t) v =
      ∫ x, d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  have hq : (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      (d.q : PParabolic.Space n × ℝ → ℝ) := by
    change (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] (d.q : PParabolic.Space n × ℝ → ℝ)
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_ae d
  have hs := PParabolic.Existence.Internal.Existence.Rothe.eulerAEProductSections d hq
  have hp := PParabolic.Existence.Internal.Existence.Rothe.eulerQSection_source d
  change PParabolic.Existence.Internal.sourceA6ResidualPairing p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) at hp
  filter_upwards [hs, hp] with t hqtime hpair
  rw [hpair v]
  apply integral_congr_ae
  filter_upwards [hqtime, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v] with x hqx hv
  rw [hqx, hv]

/-- Poincare's inequality for the zero-trace source graph, expressed through
its value and gradient projections. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPoincare {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
        C * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ := by
  let _ : NeZero n := ⟨Nat.ne_of_gt d.dimension_pos⟩
  obtain ⟨C, hC, hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
  refine ⟨C, hC, ?_⟩
  intro v
  change ‖v.val.fst.val.fst‖ ≤ C * PParabolic.FunctionSpaces.vNorm v.val.fst
  simpa [PParabolic.FunctionSpaces.vNorm, PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply] using hP v.val.fst

/-- Young's inequality absorbs a scalar multiple of the graph value into the
gradient energy, with a geometric Poincare constant. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPoincareYoung {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : d.V) (B : ℝ), 0 ≤ B →
      B * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
      ((p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
        (C * B) ^ p.conjugate := by
  obtain ⟨C, hC, hP⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPoincare d
  refine ⟨C, hC, ?_⟩
  intro v B hB
  have hpq : p.val.HolderConjugate p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  have hbase := mul_le_mul_of_nonneg_left (hP v) hB
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate (cp / 2)
    ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ (C * B) hpq (by linarith)
    (norm_nonneg _) (mul_nonneg hC hB)
  have he : B * (C * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖) =
      ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ * (C * B) := by ring
  rw [he] at hbase
  exact hbase.trans hy

/-- Convert an `Lᵖ` norm into the integral of the corresponding power. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerNormLpEqIntegralRpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (.ofReal p) μ).toReal =
      (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by simp [hp.not_ge]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, one_div]

/-- Holder's inequality for the source dual and primal Lebesgue classes. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLpHolder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : PParabolic.Exponent) (f : Lp ℝ p.dual.q μ) (g : Lp ℝ p.q μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have hpq : p.conjugate.HolderConjugate p.val := p.real_holder_conjugate.symm
  have hf : MemLp (fun x => f x) (ENNReal.ofReal p.conjugate) μ := by
    simpa only [PParabolic.Exponent.dual_q] using Lp.memLp f
  have hg : MemLp (fun x => g x) (ENNReal.ofReal p.val) μ := Lp.memLp g
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf hg
  rw [← PParabolic.Existence.Internal.Existence.Rothe.eulerNormLpEqIntegralRpow hpq.pos hf.aestronglyMeasurable,
    ← PParabolic.Existence.Internal.Existence.Rothe.eulerNormLpEqIntegralRpow hpq.symm.pos hg.aestronglyMeasurable] at h
  have hfn : (eLpNorm (fun x => f x)
      (ENNReal.ofReal p.conjugate) μ).toReal = ‖f‖ := by
    simpa only [PParabolic.Exponent.dual_q] using (Lp.norm_def f).symm
  have hgn : (eLpNorm (fun x => g x)
      (ENNReal.ofReal p.val) μ).toReal = ‖g‖ := by
    simpa only [PParabolic.Exponent.q] using (Lp.norm_def g).symm
  rw [hfn, hgn] at h
  simpa only [Real.norm_eq_abs] using h

/-- Spatial Holder and Poincare-Young estimates absorb a dual load into the
gradient energy. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialAbsorption {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : d.V)
      (f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)),
      (∫ x, |f x| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
      ((p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
        (C * ‖f‖) ^ p.conjugate := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerPoincareYoung d cp hcp
  refine ⟨C, hC, ?_⟩
  intro v f
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerLpHolder (PParabolic.FunctionSpaces.spatialMeasure d.D) p f
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).trans
    (hY v ‖f‖ (norm_nonneg _))

end Wiener.Existence.Rothe
end
