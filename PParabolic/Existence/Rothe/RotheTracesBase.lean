/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import PParabolic.FunctionSpaces.TimeDependent.AffinePrimitive
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.Existence.Rothe.Variational.EulerApproximationBounds
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import PParabolic.FunctionSpaces.TimeDependent.UniformPartition
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
public import PParabolic.Equation.Weak.Basic.Adapters
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Trace identities for generic Euler interpolants and source time averages. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology Wiener.Existence.Rothe
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.traceGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.traceGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.traceDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.traceDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The uniform partition of a source time interval. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt := by
  exact {
    Cell := Fin K
    left := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
    right := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
    positive := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK
    disjoint := by
      intro k l hkl
      apply Set.disjoint_left.mpr
      intro t hk hl
      exact hkl (((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).mpr hk).symm.trans
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t l).mpr hl))
    cover := by
      filter_upwards with t
      exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t, PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t⟩
  }

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition_length {b T : ℝ} (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (k : (PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition hbt hK).Cell) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition hbt hK) k =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := by
  change (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val -
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val = _
  exact PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition_mesh {b T : ℝ} (hbt : b < T)
    {K : ℕ} (hK : 0 < K) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition hbt hK) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := by
  let P := PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition hbt hK
  have hne : (Set.range (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length
      (PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition hbt hK))).Nonempty :=
    ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K,
      ⟨⟨0, hK⟩, PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition_length hbt hK ⟨0, hK⟩⟩⟩
  have hbdd : BddAbove (Set.range (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length
      (PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition hbt hK))) :=
    ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K, by
      rintro x ⟨k, rfl⟩
      exact (PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition_length hbt hK k).le
    ⟩
  apply le_antisymm
  · exact csSup_le hne (by
      rintro x ⟨k, rfl⟩
      exact (PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition_length hbt hK k).le)
  · exact le_csSup hbdd ⟨⟨0, hK⟩, PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition_length hbt hK ⟨0, hK⟩⟩

/-- The Lp class of a literal uniform source-cell average. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {b T : ℝ} (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (f : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let hf : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
      (fun t => f t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile] using
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK (fun t => f t)) q
  have _ := hq
  exact hf.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun t => f t))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {b T : ℝ} (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (f : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq hbt hK f : PParabolic.FunctionSpaces.Evolution.Time b T → E) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun t => f t) := by
  let hf : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
      (fun t => f t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile] using
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK (fun t => f t)) q
  exact hf.coeFn_toLp

/-- Strong convergence of the literal uniform source-cell means in every finite
Bochner exponent. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_uniformTimeAverageProfile_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {b T : ℝ} (hbt : b < T)
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (K j)) atTop (𝓝 0))
    (f : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∀ j, ‖PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq hbt (hK j) f‖ ≤ ‖f‖) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq hbt (hK j) f) atTop (𝓝 f) := by
  let P : ℕ → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt :=
    fun j => PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition hbt (hK j)
  have hmeshP : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j))
      atTop (𝓝 0) := by
    simpa only [P, PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition_mesh hbt] using hmesh
  obtain ⟨E, hE, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
    (X := E) hbt q hq
  have hprofile (j : ℕ) :
      E (P j) f = PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq hbt (hK j) f := by
    apply Lp.ext
    have hall : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ k : Fin (K j),
          t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell (P j) k →
            E (P j) f t =
              (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j) k)⁻¹ •
                ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell (P j) k, f s
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      ae_all_iff.mpr fun k => (hE.2.1 (P j) f k).2.1
    have hcover := (P j).cover
    filter_upwards [hcover, hall,
      PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp_ae hq hbt (hK j) f] with t hcover' hall' htoLp
    obtain ⟨k, hk⟩ := hcover'
    rw [htoLp]
    have hcell : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell (P j) k =
        PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (hK j) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (hK j) k.succ) := by
      rfl
    have hmean := hall' k hk
    rw [hcell, PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition_length hbt (hK j) k] at hmean
    have hprof := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt (hK j)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (hK j) (fun t => f t)) k t hk
    calc
      (E (P j) f) t =
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (K j))⁻¹ •
            ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
              (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (hK j) k.castSucc)
              (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (hK j) k.succ), f s
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hmean
      _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (hK j) (fun t => f t) k := rfl
      _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (hK j)
          (fun t => f t) t := by
        unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile
        rw [hprof]
  have hlim := hE.2.2.2.2 ℕ atTop P hmeshP f
  have hcontract (j : ℕ) :
      ‖PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq hbt (hK j) f‖ ≤ ‖f‖ := by
    rw [← hprofile j]
    calc
      ‖E (P j) f‖ ≤ ‖E (P j)‖ * ‖f‖ := (E (P j)).le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (hE.1 (P j)) (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  refine ⟨hcontract, ?_⟩
  simpa only [hprofile] using hlim

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataHat_eq_affine {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos
        (by omega : 0 < N)
        (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)) t := by
  classical
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hK : 0 < N := by omega
  let H : Fin (N + 1) → d.H := fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u j)
  change PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val =
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hK H t
  by_cases ht0 : t.val = 0
  · have hzero : PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u 0) := by
      simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerTau] using PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_atKnot d N hN u 0
    rw [show t = PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos from Subtype.ext ht0]
    change PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0 =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hK H
        (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
    calc
      _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u 0) := hzero
      _ = _ := by rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_initial]
  · by_cases htT : t.val = d.T
    · have hmul : (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T :=
        PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N d N hN
      have hlast : PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u d.T =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (Fin.last N)) := by
        have h := PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_atKnot d N hN u (Fin.last N)
        have htlast : ((Fin.last N).val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T := by
          simpa only [Fin.val_last] using hmul
        rw [htlast] at h
        exact h
      rw [show t = PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos from Subtype.ext htT]
      change PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u d.T =
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hK H
          (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)
      calc
        _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (Fin.last N)) := hlast
        _ = _ := by rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_terminal]
    · have h0t : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      have htT' : t.val < d.T := lt_of_le_of_ne t.property.2 htT
      obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN ⟨t.val, h0t, htT'⟩
      have hsrc := PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt_cell d N hN u k t.val hk htT'
      rw [hsrc]
      change PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment d N hN u k t.val = _
      have htleft :
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hK k.castSucc).val ≤ t.val := by
        simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime,
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStep] using hk.1.le
      have htright : t.val ≤
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hK k.succ).val := by
        simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime,
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStep] using hk.2
      rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_left_add d.T_pos
        (hK := hK) H k t htleft htright]
      let θsrc := (t.val - (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) /
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN
      let θaff := (t.val -
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hK k.castSucc).val) /
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N
      have hθ : θsrc = θaff := by
        simp [θsrc, θaff, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime,
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStep]
      change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc) +
          θsrc • (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) -
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)) =
        H k.castSucc + θaff • (H k.succ - H k.castSucc)
      exact congrArg (fun θ : ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc) +
        θ • (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc))) hθ

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDualStepProfile {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (by omega) (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDPath_eq_dualStep_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDualStepProfile d N hN u := by
  have hder := PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_eq_deriv_ae d N hN u
  have hderReal : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) d.T)),
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t := by
    filter_upwards [hder] with t ht
    change PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t =
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t)
    exact ht
  have hder' : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t.val = PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hderReal
  filter_upwards [hder'] with t hstep
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN t
  have hprof := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos (by omega)
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k) k t
    (by simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep] using hk)
  rw [PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDualStepProfile, ← hstep,
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_cell d N hN u k t.val hk, hprof]

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (v : d.V) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (by omega) (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k v)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDPath_pairing_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (v : d.V) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val v) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile d N hN u v := by
  have hD := PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDPath_eq_dualStep_ae d N hN u
  have hprofile (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
      (PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDualStepProfile d N hN u t) v =
        PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile d N hN u v t := by
    simp [PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDualStepProfile, PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  filter_upwards [hD] with t ht
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val v =
        (PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDualStepProfile d N hN u t) v :=
          congrArg (fun z : StrongDual ℝ d.V => z v) ht
    _ = PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile d N hN u v t := hprofile t

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDCell_pairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (v : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k v =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N)⁻¹ *
        (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)) := by
  have hpivot := PParabolic.Existence.Internal.Existence.Rothe.eulerPivot_pairing d
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc)) v
  have hmap := (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_sub (u k.succ) (u k.castSucc)
  have hinner :
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.castSucc))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) := by
    calc
      _ = inner ℝ ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.castSucc)))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) :=
        congrArg (fun z : d.H => inner ℝ z
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)) hmap
      _ = _ := by rw [inner_sub_left]
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k v =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ - u k.castSucc)) v := by
      change (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
          (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ - u k.castSucc))) v =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
          (PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ - u k.castSucc))) v
      rfl
    _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ - u k.castSucc))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) :=
        congrArg (fun z : ℝ => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * z) hpivot
    _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)) :=
        congrArg (fun z : ℝ => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * z) hinner
    _ = _ := by simp [PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep]

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144EulerPairingKnots {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (u : Fin (N + 1) → d.V) (v : d.V) :
    Fin (N + 1) → ℝ := fun j =>
  inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j))
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataHatPairing_affine {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) (v : d.V) :
    inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (by omega)
        (PParabolic.Existence.Internal.Existence.Rothe.rot144EulerPairingKnots d N u v) t := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataHat_eq_affine d N hN u t]
  have hpair := PParabolic.FunctionSpaces.Internal.Evolution.inner_affinePath d.T_pos (by omega)
    (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j))
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) t
  change inner ℝ
      (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (by omega)
        (fun j => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)) t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (by omega)
      (fun j => inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)) t at hpair
  have hknots :
      (fun j => inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)) =
        PParabolic.Existence.Internal.Existence.Rothe.rot144EulerPairingKnots d N u v := by
    funext j
    rfl
  exact hpair.trans (congrArg (fun f : Fin (N + 1) → ℝ =>
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (by omega) f t) hknots)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDPath_pairing_primitive {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) (v : d.V) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos (by omega) (PParabolic.Existence.Internal.Existence.Rothe.rot144EulerPairingKnots d N u v) t -
        PParabolic.Existence.Internal.Existence.Rothe.rot144EulerPairingKnots d N u v 0 =
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive d.T_pos
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v) t := by
  let q := PParabolic.Existence.Internal.Existence.Rothe.rot144EulerPairingKnots d N u v
  have hslope :
      (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N)⁻¹ • (q k.succ - q k.castSucc)) =
        (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k v) := by
    funext k
    simpa only [smul_eq_mul, q, PParabolic.Existence.Internal.Existence.Rothe.rot144EulerPairingKnots] using
      (PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDCell_pairing d N hN u k v).symm
  have hD := PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDPath_pairing_ae d N hN u v
  have hDslice :
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t]
        PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile d N hN u v :=
    hD.filter_mono (ae_mono Measure.restrict_le_self)
  have hprofileEq :
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (show 0 < N by omega)
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N)⁻¹ • (q k.succ - q k.castSucc)) =
        PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile d N hN u v := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile, smul_apply] using congrArg (fun f : Fin N → ℝ =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (show 0 < N by omega) f) hslope
  have hprofileSlice :
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (show 0 < N by omega)
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N)⁻¹ • (q k.succ - q k.castSucc)) τ) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t]
        (fun τ => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v) := by
    filter_upwards [hDslice] with τ hτ
    calc
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (show 0 < N by omega)
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N)⁻¹ • (q k.succ - q k.castSucc)) τ =
          PParabolic.Existence.Internal.Existence.Rothe.rot144EulerDPairingProfile d N hN u v τ := congrFun hprofileEq τ
      _ = PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v := hτ.symm
  have hprimitive := PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_sub_initial_eq_bochnerPrimitive
    d.T_pos (show 0 < N by omega) q t
  calc
    _ = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive d.T_pos
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos (show 0 < N by omega)
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N)⁻¹ • (q k.succ - q k.castSucc))) t :=
      hprimitive
    _ = _ := by
      unfold PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive
      exact integral_congr_ae hprofileSlice

/-- The exact affine-path identity for the source Euler interpolation. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_affine_path_primitive_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      ∀ v : d.V,
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
          inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
          ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  intro t v
  have hprimitive := PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDPath_pairing_primitive d N hN u t v
  have hresult := sub_eq_iff_eq_add.mp hprimitive
  have hleft := PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataHatPairing_affine d N hN u t v
  have hzero := PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataHatPairing_affine d N hN u
    (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) v
  have hzero' :
      inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
        PParabolic.Existence.Internal.Existence.Rothe.rot144EulerPairingKnots d N u v 0 := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_initial] using hzero
  rw [hleft, hzero']
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive, add_comm] using hresult

/-- The source affine path takes its first and last knot at the endpoints. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_affine_path_endpoints {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u 0) ∧
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u d.T =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u (Fin.last N)) := by
  constructor
  · have h := PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataHat_eq_affine d N hN u (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_initial] using h
  · have h := PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataHat_eq_affine d N hN u (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_terminal] using h

/-- A uniformly bounded Hilbert sequence converging on a dense family of inner
observations converges on every Hilbert-space observation. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_tendsto_inner_of_dense_range
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : F → E) (hJ : DenseRange J) (x : ℕ → E) (y : E) (C : ℝ)
    (hC : ∀ j, ‖x j‖ ≤ C)
    (h : ∀ v, Tendsto (fun j => inner ℝ (x j) (J v)) atTop (𝓝 (inner ℝ y (J v))))
    (w : E) : Tendsto (fun j => inner ℝ (x j) w) atTop (𝓝 (inner ℝ y w)) := by
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := C + ‖y‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨v, hv⟩ := hJ.exists_dist_lt w (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hB))
  rw [dist_eq_norm] at hv
  have he := (Metric.tendsto_nhds.mp (h v)) (ε / 2) (half_pos hε)
  filter_upwards [he] with j hj
  rw [Real.dist_eq] at hj ⊢
  have hx := norm_inner_le_norm (𝕜 := ℝ) (x j) (w - J v)
  have hy := norm_inner_le_norm (𝕜 := ℝ) y (w - J v)
  rw [Real.norm_eq_abs] at hx hy
  have hc : |inner ℝ (x j) (w - J v)| ≤ C * ‖w - J v‖ :=
    hx.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _))
  have heq : inner ℝ (x j) w - inner ℝ y w =
      inner ℝ (x j) (w - J v) + (inner ℝ (x j) (J v) - inner ℝ y (J v)) -
        inner ℝ y (w - J v) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  have hsmall : (C + ‖y‖) * ‖w - J v‖ < ε / 2 := by
    have hb := (mul_lt_mul_of_pos_left hv hB)
    have hid : B * (ε / (2 * B)) = ε / 2 := by field_simp
    rw [hid] at hb
    have hle : (C + ‖y‖) * ‖w - J v‖ ≤ B * ‖w - J v‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith only []) (norm_nonneg _)
    exact hle.trans_lt hb
  rw [heq]
  have hab : |inner ℝ (x j) (w - J v) +
      (inner ℝ (x j) (J v) - inner ℝ y (J v)) - inner ℝ y (w - J v)| ≤
      |inner ℝ (x j) (w - J v)| + |inner ℝ (x j) (J v) - inner ℝ y (J v)| +
        |inner ℝ y (w - J v)| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [add_mul] at hsmall
  linarith only [hab, hc, hy, hj, hsmall]

/-- The Hilbert squared norm is lower semicontinuous along inner-test
convergence, in the eventual epsilon form used by discrete energy. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_eventually_norm_sq_le_of_inner_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (y : E)
    (h : ∀ w, Tendsto (fun j => inner ℝ (x j) w) atTop (𝓝 (inner ℝ y w)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ‖y‖ ^ 2 ≤ ‖x j‖ ^ 2 + ε := by
  have he := (h y).eventually (lt_mem_nhds (show inner ℝ y y - ε / 2 < inner ℝ y y by
    linarith only [hε]))
  filter_upwards [he] with j hj
  rw [real_inner_self_eq_norm_sq] at hj
  have hn := sq_nonneg ‖x j - y‖
  rw [norm_sub_sq_real] at hn
  linarith only [hj, hn]

/-- Integration of a continuous linear observation over a closed time slice. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144SliceObservation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : PParabolic.Exponent) {b T : ℝ} (L : X →L[ℝ] ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    Lp X r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ := by
  let : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  exact (((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) r.q r.dual.q).flip
    (indicatorConstLp r.dual.q (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)
      (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)) (1 : ℝ))).comp
        (L.compLpL r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rot144SliceObservation_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : PParabolic.Exponent) {b T : ℝ} (L : X →L[ℝ] ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (g : Lp X r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.Existence.Internal.Existence.Rothe.rot144SliceObservation r L s t g = ∫ τ, L (g τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  rw [PParabolic.Existence.Internal.Existence.Rothe.rot144SliceObservation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  have he : (fun τ => (L.compLpL r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) g) τ *
      indicatorConstLp r.dual.q (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)
        (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)) (1 : ℝ) τ)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun τ => L (g τ)) := by
    filter_upwards [L.coeFn_compLpL g,
      (indicatorConstLp_coeFn (p := r.dual.q) (hs := PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)
        (hμs := measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)) (c := (1 : ℝ)))] with τ hL hi
    rw [hL, hi]
    by_cases hτ : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t
    · rw [indicator_of_mem hτ, indicator_of_mem hτ, mul_one]
    · rw [indicator_of_notMem hτ, indicator_of_notMem hτ, mul_zero]
  change (∫ τ, (L.compLpL r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) g) τ *
    indicatorConstLp r.dual.q (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)
      (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)) (1 : ℝ) τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  rw [integral_congr_ae he, integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving (T : ℝ) :
    MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)
      (PParabolic.FunctionSpaces.timeMeasure T) := by
  refine ⟨continuous_subtype_val.measurable, ?_⟩
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure 0 T

/-- Restriction from source real-time classes to the open-time subtype. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) :
    Lp E q (PParabolic.FunctionSpaces.timeMeasure T) →L[ℝ] Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T)).toContinuousLinearMap

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp_toLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)] {T : ℝ} {f : ℝ → E}
    (hf : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T)) :
    PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T (hf.toLp f) =
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hf).toLp
        (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) := by
  apply Lp.ext
  have hmap := Lp.coeFn_compMeasurePreserving (hf.toLp f) (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T)
  have hrep := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T).quasiMeasurePreserving.ae hf.coeFn_toLp
  filter_upwards [hmap, hrep,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hf).coeFn_toLp] with t hm hr ht
  change (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T) (hf.toLp f)) t = _ at hm
  change (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T) (hf.toLp f)) t = _
  have hm' : (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T) (hf.toLp f)) t = (hf.toLp f) t.val := hm
  exact hm'.trans (hr.trans ht.symm)

/-- Dominated convergence and a weak integral limit determine the additive
constant in a primitive representation. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_primitive_initial_constant_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ)
    (a : ℕ → α → ℝ) (w g : α → ℝ) (c B : ℝ)
    (ha : ∀ j, AEStronglyMeasurable (a j) μ)
    (hB : ∀ j, ∀ᵐ x ∂μ, ‖a j x‖ ≤ B)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (g x)))
    (hg : Integrable g μ)
    (hform : w =ᵐ[μ] fun x => c + g x)
    (hweak : Tendsto (fun j => ∫ x, a j x ∂μ) atTop (𝓝 (∫ x, w x ∂μ))) :
    c = 0 := by
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : α => B)
    ha (integrable_const B) hB hpoint
  have heq : (∫ x, w x ∂μ) = ∫ x, g x ∂μ := tendsto_nhds_unique hweak hlim
  have hwform : (∫ x, w x ∂μ) = (∫ x, c + g x ∂μ) := integral_congr_ae hform
  rw [hwform, integral_add (integrable_const c) hg, integral_const] at heq
  have hc : c * μ.real Set.univ = 0 := by
    simp only [smul_eq_mul, mul_comm] at heq
    linarith only [heq]
  exact (mul_eq_zero.mp hc).resolve_right (ne_of_gt hμ)

/-- Strong convergence in source time is equivalent to strong convergence
after restriction to the open-time subtype. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_sourceTime_restriction_tendsto_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ)
    (f : ℕ → Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) (g : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    Tendsto f atTop (𝓝 g) ↔
      Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T (f j)) atTop
        (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T g)) := by
  let R : Lp E q (PParabolic.FunctionSpaces.timeMeasure T) →ₗᵢ[ℝ] Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T)
  change Tendsto f atTop (𝓝 g) ↔ Tendsto (fun j => R (f j)) atTop (𝓝 (R g))
  exact R.isometry.isEmbedding.tendsto_nhds_iff

/-- Transfer source averaging convergence from open-time profiles to the
original real-time Bochner classes. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_sourceTime_average_of_profile {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {T : ℝ} (hT : 0 < T)
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T (K j)) atTop (𝓝 0))
    (f : ℝ → E) (hf : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T))
    (a : ℕ → ℝ → E) (ha : ∀ j, MemLp (a j) q (PParabolic.FunctionSpaces.timeMeasure T))
    (hprofile : ∀ j, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => a j t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT (hK j) (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)) :
    (∀ j, ‖(ha j).toLp (a j)‖ ≤ ‖hf.toLp f‖) ∧
      Tendsto (fun j => (ha j).toLp (a j)) atTop (𝓝 (hf.toLp f)) := by
  let fsub : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T (hf.toLp f)
  have hfsub : fsub = (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hf).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) := PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp_toLp hf
  have havg (j : ℕ) : PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T ((ha j).toLp (a j)) =
      PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq hT (hK j) fsub := by
    apply Lp.ext
    have he := PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp_ae hq hT (hK j) fsub
    have hfrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => fsub t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => f t.val) := by
      rw [hfsub]
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hf).coeFn_toLp
    have hprof : PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT (hK j) (fun t => fsub t) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT (hK j) (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) := by
      unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
      congr 1
      funext k
      congr 1
      apply integral_congr_ae
      exact hfrep.filter_mono (ae_mono Measure.restrict_le_self)
    rw [PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp_toLp]
    filter_upwards [(PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr (ha j)).coeFn_toLp,
      hprofile j, he] with t ht hp heq
    rw [ht, heq, hprof]
    exact hp
  have hh := PParabolic.Existence.Internal.Existence.Rothe.rothe_uniformTimeAverageProfile_tendsto hq hT K hK hmesh fsub
  have hnorm (z : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
      ‖PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T z‖ = ‖z‖ := by
    exact Lp.norm_compMeasurePreserving z (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T)
  constructor
  · intro j
    have h := hh.1 j
    rw [← havg j, hnorm] at h
    simpa only [fsub, hnorm] using h
  · apply (PParabolic.Existence.Internal.Existence.Rothe.rothe_sourceTime_restriction_tendsto_iff q T _ _).mpr
    simpa only [havg, fsub] using hh.2

/-- The literal piecewise-constant real-time cell-average profile. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : ℝ → E) (t : ℝ) : E :=
  ∑ k : Fin N, (Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val).indicator
    (fun _ => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ •
      ∫ x in Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val, f x ∂PParabolic.FunctionSpaces.timeMeasure T) t

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_restrict {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (f : ℝ → E) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
    PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN f t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun x : PParabolic.FunctionSpaces.Evolution.Time 0 T => f x.val) t := by
  classical
  let P := PParabolic.Existence.Internal.Existence.Rothe.rot144UniformPartition hT hN
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t
  have hc : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ) := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hT hN t
  have hs := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hT hN
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN (fun x : PParabolic.FunctionSpaces.Evolution.Time 0 T => f x.val)) k t hc
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, hs]
  unfold PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile
  rw [Finset.sum_eq_single k]
  · have hcreal : t.val ∈ Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val := hc
    rw [indicator_of_mem hcreal]
    unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
    congr 1
    symm
    change (∫ x, f x.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)) = _
    change (∫ x in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ), f x.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = _
    rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)]
    have hi : (fun x : PParabolic.FunctionSpaces.Evolution.Time 0 T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)).indicator (fun x => f x.val) x) =
        fun x => (Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val).indicator f x.val := by
      funext x
      exact Set.indicator_comp_right
        (s := Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val)
        (g := f) (x := x) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    rw [hi, PParabolic.FunctionSpaces.Evolution.timeMeasure, integral_subtype_comap measurableSet_Ioo,
      setIntegral_indicator measurableSet_Ioc]
    rw [PParabolic.FunctionSpaces.timeMeasure, Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_comm]
  · intro l _ hne
    have hd := P.disjoint (Ne.symm hne)
    have hnot : t ∉ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P l :=
      fun hl => Set.disjoint_left.mp hd hc hl
    have hnot' : t.val ∉ Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN l.castSucc).val
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN l.succ).val := hnot
    rw [indicator_of_notMem hnot']
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_memLp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (f : ℝ → E) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN f) q (PParabolic.FunctionSpaces.timeMeasure T) := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp
  have hm : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)) q
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN f t.val) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) :=
    funext (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_restrict hT hN f)
  rw [he]
  exact hm

/-- The Bochner class of the literal real-time uniform cell average. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) : Lp E q (PParabolic.FunctionSpaces.timeMeasure T) := by
  let hm : MemLp (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN (fun x => f x)) q
      (PParabolic.FunctionSpaces.timeMeasure T) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp
    have hh : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val))
        q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)) q
    have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN
        (fun x => f x) t.val) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) :=
      funext (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_restrict hT hN (fun x => f x))
    rw [he]
    exact hh
  exact hm.toLp (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN (fun x => f x))

/-- Jensen contraction and strong convergence for the literal source
real-time cell averages in every finite Bochner exponent. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_sourceUniformTimeAverageLp_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {T : ℝ} (hT : 0 < T)
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T (K j)) atTop (𝓝 0))
    (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (∀ j, ‖PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp hT (hK j) f‖ ≤ ‖f‖) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp hT (hK j) f) atTop (𝓝 f) := by
  let a := fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT (hK j) (fun x => f x)
  let ha (j : ℕ) : MemLp (a j) q (PParabolic.FunctionSpaces.timeMeasure T) :=
    PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_memLp hT (hK j) (fun x => f x)
  have h := PParabolic.Existence.Internal.Existence.Rothe.rothe_sourceTime_average_of_profile hq hT K hK hmesh
    (fun x => f x) (Lp.memLp f) a ha (fun j =>
      Filter.Eventually.of_forall fun t =>
        PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_restrict hT (hK j) (fun x => f x) t)
  have he (j : ℕ) : (ha j).toLp (a j) = PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp hT (hK j) f := by
    apply Lp.ext
    filter_upwards [(ha j).coeFn_toLp,
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_memLp hT (hK j) (fun x => f x)).coeFn_toLp] with x hx hy
    rw [hx]
    exact hy.symm
  simpa only [he, Lp.toLp_coeFn] using h

/-- Weak limits of affine paths and their derivatives identify both endpoint
traces in a dense Gelfand triple. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_abstract_trace_limits
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (hJ : DenseRange J) (p : PParabolic.Exponent) {T : ℝ} (hT : 0 < T)
    (u : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (f : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (us : ℕ → Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (fs : ℕ → Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H)) (B : ℝ)
    (hbound : ∀ j t, ‖A j t‖ ≤ B)
    (hA : ∀ j, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => J (us j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hformula : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (v : V),
      inner ℝ (A j t) (J v) =
        ∫ τ, fs j τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)
    (huweak : ∀ L : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ] ℝ,
      Tendsto (fun j => L (us j)) atTop (𝓝 (L u)))
    (hfweak : ∀ L : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ] ℝ,
      Tendsto (fun j => L (fs j)) atTop (𝓝 (L f)))
    (hderiv : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 ∧
      (∀ (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), inner ℝ (U t) (J v) =
        ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) ∧
      (∀ (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T),
        Tendsto (fun j => inner ℝ (A j t) (J v)) atTop
          (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t))) ∧
      (∀ (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T),
        Tendsto (fun j => inner ℝ (A j t) (J v)) atTop (𝓝 (inner ℝ (U t) (J v)))) ∧
      (∀ w : H, Tendsto (fun j => inner ℝ (A j (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) w) atTop
        (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) w))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 ≤ ‖A j (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 + ε) ∧
      ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 : ℝ) : EReal) ≤
        Filter.liminf (fun j => ((‖A j (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 : ℝ) : EReal)) atTop := by
  obtain ⟨U, hU, _⟩ := PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent J hT (Lp.memLp u) (Lp.memLp f) hderiv
  have hfi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    (Lp.memLp f).integrable p.dual.q_one_lt.le
  have hpoint (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
      Tendsto (fun j => inner ℝ (A j t) (J v)) atTop
        (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)) := by
    have h := hfweak (PParabolic.Existence.Internal.Existence.Rothe.rot144SliceObservation p.dual (ContinuousLinearMap.apply ℝ ℝ v)
      (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)
    simp only [PParabolic.Existence.Internal.Existence.Rothe.rot144SliceObservation_apply] at h
    change Tendsto (fun j => ∫ τ, fs j τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)
      atTop (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)) at h
    simpa only [hformula] using h
  have hrepr (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
      inner ℝ (U t) (J v) = inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hT)) (J v) +
        ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
    have h := congrArg (fun z : StrongDual ℝ V => z v)
      (hU.2.1 (PParabolic.FunctionSpaces.Evolution.initialTime hT) t t.property.1)
    rw [sub_apply, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
      ContinuousLinearMap.integral_apply (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)
        (hfi.mono_measure Measure.restrict_le_self)] at h
    linarith only [h]
  have hU0pair (v : V) : inner ℝ (U (PParabolic.FunctionSpaces.Evolution.initialTime hT)) (J v) = 0 := by
    let L : V →L[ℝ] ℝ := ((innerSL ℝ).flip (J v)).comp J
    let F := PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := 0) (T := T) p L (fun _ => (1 : ℝ)) continuous_const
    have hi (j : ℕ) : F (us j) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
      apply integral_congr_ae
      filter_upwards [hA j] with t ht
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        mul_one, L, ht]
      rfl
    have hu : F u = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
      apply integral_congr_ae
      filter_upwards [hU.1] with t ht
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        mul_one, L, ht]
      rfl
    have hint := huweak F
    simp only [hi, hu] at hint
    let g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => ∫ τ, f τ v
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
      have hv := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hfi
      have hc := PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hT hv
      exact PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _ hc
    have hμ : 0 < (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T).real Set.univ := by
      rw [Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le]
      exact hT
    apply PParabolic.Existence.Internal.Existence.Rothe.rothe_primitive_initial_constant_zero (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) hμ
      (fun j t => inner ℝ (A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v))
      (fun t => inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v)) g _ (B * ‖J v‖)
    · intro j
      exact (((innerSL ℝ).flip (J v)).continuous.comp
        ((A j).continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed 0 T))).aestronglyMeasurable
    · intro j
      exact Filter.Eventually.of_forall fun t =>
        (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
          (mul_le_mul_of_nonneg_right (hbound j _) (norm_nonneg _))
    · exact Filter.Eventually.of_forall fun t => hpoint v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    · exact hg
    · exact Filter.Eventually.of_forall fun t => hrepr v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    · exact hint
  have hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 := by
    apply (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_injective J hJ)
    ext v
    simp only [map_zero, zero_apply, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply]
    exact hU0pair v
  have hpointU (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
      Tendsto (fun j => inner ℝ (A j t) (J v)) atTop (𝓝 (inner ℝ (U t) (J v))) := by
    have h := hpoint v t
    have hh := hrepr v t
    rw [hU0, inner_zero_left, zero_add] at hh
    rw [hh]
    exact h
  have hterminal (w : H) : Tendsto (fun j => inner ℝ (A j (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) w)
      atTop (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) w)) :=
    PParabolic.Existence.Internal.Existence.Rothe.rothe_tendsto_inner_of_dense_range J hJ _ _ B (fun j => hbound j _)
      (fun v => hpointU v (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) w
  have hevent (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop,
      ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 ≤ ‖A j (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 + ε :=
    PParabolic.Existence.Internal.Existence.Rothe.rothe_eventually_norm_sq_le_of_inner_tendsto _ _ hterminal hε
  have hrepr0 (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) : inner ℝ (U t) (J v) =
      ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
    have h := hrepr v t
    rw [hU0, inner_zero_left, zero_add] at h
    exact h
  refine ⟨U, hU.1, hU0, hrepr0, hpoint, hpointU, hterminal, hevent, ?_⟩
  apply (Filter.le_liminf_iff).2
  intro z hz
  obtain ⟨s, hzs, hsu⟩ := EReal.exists_between_coe_real hz
  have hs : s < ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 := EReal.coe_lt_coe_iff.mp hsu
  filter_upwards [hevent (‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 - s) (sub_pos.mpr hs)] with j hj
  apply hzs.trans_le
  apply EReal.coe_le_coe_iff.mpr
  linarith only [hj]

/-- The graph-valued affine interpolation as a time Bochner class. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : PParabolic.Exponent) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (u : Fin (N + 1) → V) : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  (show MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hT hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) from by
    have hm := ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hT hN u).comp
      (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed 0 T)).aestronglyMeasurable (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)
    apply MemLp.of_bound hm (∑ k, ‖u k‖)
    exact Eventually.of_forall fun t => PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hT hN u
      (fun j => Finset.single_le_sum (fun k _ => norm_nonneg (u k))
        (Finset.mem_univ j)) _).toLp
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hT hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))

/-- The graph interpolation maps to the same affine Hilbert path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp_inclusion {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : V →L[ℝ] H) (p : PParabolic.Exponent) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → V) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => J (PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp p hT hN u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hT hN (fun k => J (u k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  filter_upwards [(PParabolic.Existence.Internal.Evolution.memLp_affineProfile hT hN u p.q).coeFn_toLp] with t ht
  change J ((PParabolic.Existence.Internal.Evolution.memLp_affineProfile hT hN u p.q).toLp _ t) = _
  rw [ht, PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply, PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile]

/-- The source piecewise-constant step profile as a Bochner class. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (a : Fin N → E) :
    Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN a q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN a)

/-- Zero initial source knots give a zero affine source path at time zero. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_initial_zero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hzero : u 0 = 0) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0 = 0 := by
  have he := (PParabolic.Existence.Internal.Existence.Rothe.rothe_affine_path_endpoints d N hN u).1
  have hz := (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_zero
  rw [hzero] at he
  exact he.trans hz

/-- The Hilbert-valued affine knot path is the source Euler interpolation. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_source_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (show 0 < N by omega)
      (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)) t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply]
  exact (PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataHat_eq_affine d N hN u t).symm

/-- The initial scalar pairing of the Euler path is zero. -/
private theorem rothe_euler_pairing_initial_zero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hzero : u 0 = 0) (v : d.V) :
    inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) = 0 := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_initial_zero d N hN u hzero]
  exact inner_zero_left _

/-- The zero-initial Euler path pairs with the source derivative primitive. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_primitive_zero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hzero : u 0 = 0) (v : d.V)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
    ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.rothe_affine_path_primitive_identity d N hN u t v
  rw [Wiener.Existence.Rothe.rothe_euler_pairing_initial_zero d N hN u hzero v, zero_add] at h
  exact h

/-- The Euler affine pairing identity for any scalar representative of the source derivative. -/
private theorem rothe_euler_formula_of_scalar_derivative {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hzero : u 0 = 0) (v : d.V)
    (g : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
    (hg : g =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val v))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (show 0 < N by omega)
      (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)) t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
    ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_source_eq d N hN u t]
  exact (PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_primitive_zero d N hN u hzero v t).trans
    (integral_congr_ae (ae_restrict_of_ae hg.symm))

/-- The Euler finite pairing identity for an Lp class with the source derivative representative. -/
private theorem rothe_euler_formula_of_derivative_class {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hzero : u 0 = 0)
    (f : ↥(@Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)))
    (hf : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val))
    (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (show 0 < N by omega)
      (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)) t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
    ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  have hg : (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f τ v) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun τ => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v) :=
    hf.fun_comp (fun z : StrongDual ℝ d.V => z v)
  exact rothe_euler_formula_of_scalar_derivative d N hN u hzero v
    (fun τ => f τ v) hg t

/-- The literal Euler dual step derivative as a time Bochner class. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ↥(@Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega)
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k)

/-- The Euler step-derivative class is the source affine derivative a.e. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN u t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val) := by
  have hstep := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos (show 0 < N by omega)
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k) p.dual.q).coeFn_toLp
  exact hstep.trans (PParabolic.Existence.Internal.Existence.Rothe.rot144_cDataDPath_eq_dualStep_ae d N hN u).symm

/-- The affine Euler pairing has the primitive of its actual dual step class. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_source_primitive {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hzero : u 0 = 0) (v : d.V)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (show 0 < N by omega)
      (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)) t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
    ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN u τ v
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t :=
  Wiener.Existence.Rothe.rothe_euler_formula_of_derivative_class d N hN u hzero
    (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN u) (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp_ae d N hN u) v t

end Wiener.Existence.Rothe
end
