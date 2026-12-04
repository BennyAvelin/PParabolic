/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheTracesData
import PParabolic.Existence.Rothe.Variational.AffineStepGap
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

/-- Apply the complete source energy estimates to the actual Euler family. -/
private theorem rothe_c6_source_knot_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    letI : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) ⟨p.dual.q_one_lt.le⟩
    ∀ (family : (epsilon : ℝ) → 0 < epsilon → (N : ℕ) → 1 ≤ N → Fin (N+1) → d.V),
      (∃ C : ℝ, ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        let u := family epsilon he N hN
        u 0 = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 d ∧
        (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerKnotMaximum d N hN u + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerJumpEnergy d N hN u +
          ‖@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) (fun k => u k.succ)‖ ^ p.val +
          ‖@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p d.T d.T_pos N
            (by omega) u‖ ^ p.val ≤ C ∧
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN u‖ + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN u‖ +
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxLp d N hN u‖ ≤ C ∧
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerGapEnergy d N hN u ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerJumpEnergy d N hN u ∧
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerJumpEnergy d N hN u ≤ C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) →
      ∃ B : ℝ, ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        family epsilon he N hN 0 = 0 ∧
        ∀ k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (family epsilon he N hN k)‖ ≤ B := by
  intro family hC6
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
  obtain ⟨C, hC⟩ := hC6
  refine ⟨Real.sqrt C, ?_⟩
  intro epsilon he N hN
  obtain ⟨hz, _, henergy, _, _, _⟩ := hC epsilon he N hN
  have hj : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerJumpEnergy d N hN (family epsilon he N hN) := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerJumpEnergy
    exact Finset.sum_nonneg (by intro k _; positivity)
  have hb : 0 ≤ ‖@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) (fun k => family epsilon he N hN k.succ)‖ ^ p.val := Real.rpow_nonneg (norm_nonneg _) _
  have ha : 0 ≤ ‖@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p d.T d.T_pos N (by omega)
    (family epsilon he N hN)‖ ^ p.val := Real.rpow_nonneg (norm_nonneg _) _
  have hm : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerKnotMaximum d N hN (family epsilon he N hN) ≤ C := by linarith
  refine ⟨?_, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerKnot_bound d N hN (family epsilon he N hN) C hm⟩
  simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0] using hz

/-- The actual affine/step mismatch belongs to the source Hilbert time space. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerGap_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (show 0 < N by omega) (fun k => J (u k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (show 0 < N by omega) (fun k => J (u k.succ)) t)
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step d.T_pos (show 0 < N by omega) (fun k => J (u k)) 2
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (show 0 < N by omega) (fun k => J (u k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (show 0 < N by omega) (fun k => J (u k.succ)) t) =
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val - J (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)) := by
    funext t
    have hpath := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_euler_affine_source_eq d N hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex d.T_pos (show 0 < N by omega) t
    have hk : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos (show 0 < N by omega) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos (show 0 < N by omega) k.succ) :=
      PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem d.T_pos (show 0 < N by omega) t
    have hc : t.val ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
      simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep] using hk
    have hs := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos (show 0 < N by omega)
      (fun k => J (u k.succ)) k t hk
    have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨t.val, t.property.1, t.property.2.le⟩ hc
    change PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (show 0 < N by omega) (fun k => J (u k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (show 0 < N by omega) (fun k => J (u k.succ)) t = _
    change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val = u k.succ at hb
    rw [hpath, hs]
    exact congrArg (fun z => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val - J z) hb.symm

  rw [← he]
  exact hm

/-- The integral in the source gap is its squared L² norm. -/
private theorem sourceEulerGapEnergy_eq_lpNorm_sq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerGapEnergy d N hN u = lpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ^ 2 := by
  let f := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)
  let hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerGap_memLp d N hN u
  change (∫ t, ‖f t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = lpNorm f 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ^ 2
  calc
    _ = ∫ t, ‖hf.toLp f t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := integral_congr_ae
      (hf.coeFn_toLp.fun_comp (fun x => ‖x‖ ^ 2)).symm
    _ = ‖hf.toLp f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    _ = _ := by rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]

/-- The time restriction of the original forcing's time-dual representative. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ↥(@Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))

end Wiener.Resolutivity.Obstacle
end
