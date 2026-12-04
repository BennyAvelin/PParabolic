/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.TimeDependent.AffineBoundaryIdentity
import PParabolic.Existence.Rothe.Variational.EulerGapConvergence
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Obstacle

/-- The graph-valued affine interpolation through the source Euler knots. -/
private def cDataEulerGraphHatPathExtraction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) : ℝ → d.V := by
  classical
  exact fun t =>
    if ht0 : t ≤ 0 then u 0 else
    if htT : d.T ≤ t then u (Fin.last N) else
    ∑ k : Fin N,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
        (fun s : ℝ =>
          u k.castSucc +
            ((s - (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) /
                PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) • (u k.succ - u k.castSucc)) t

/-- The shifted flux along the piecewise constant source Euler path. -/
private def cDataEulerFluxBarProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
  ∑ k : Fin N,
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
      (fun t : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d (u k.succ) (y.1, t)) y.2

private theorem continuousLinearMap_map_affine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x y : E) (r : ℝ) :
    L (x + r • (y - x)) = L x + r • (L y - L x) := by
  simp

private theorem cDataEulerGraphHatPath_inclusion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (t : Set.Icc (0 : ℝ) d.T) :
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (cDataEulerGraphHatPathExtraction d N hN u t.1) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.1 := by
  by_cases h0 : t.1 ≤ 0
  · have ht0 : t.1 = 0 := le_antisymm h0 t.2.1
    rw [ht0]
    have hpath := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_atKnot d N hN u ⟨0, by omega⟩
    simpa [cDataEulerGraphHatPathExtraction, PParabolic.ShiftedObstacleData.H, PParabolic.ShiftedObstacleData.D] using hpath.symm
  · by_cases hT : d.T ≤ t.1
    · have htT : t.1 = d.T := le_antisymm t.2.2 hT
      rw [htT]
      have hpath := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_atKnot d N hN u (Fin.last N)
      have hNreal : (N : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by omega : 0 < 1) hN))
      have hgrid : (Fin.last N).val * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = d.T := by
        dsimp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]
        field_simp [hNreal]
      have hpath' : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u
          ((Fin.last N).val * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u (Fin.last N)) := by
        simpa [PParabolic.ShiftedObstacleData.V, PParabolic.ShiftedObstacleData.D] using hpath
      have hpathT : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u d.T =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u (Fin.last N)) := by
        rw [← hgrid]
        exact hpath'
      simpa [cDataEulerGraphHatPathExtraction, PParabolic.ShiftedObstacleData.H, PParabolic.ShiftedObstacleData.D,
        not_le_of_gt d.T_pos] using hpathT.symm
    · have ht0 : 0 < t.1 := lt_of_not_ge h0
      have htT : t.1 < d.T := lt_of_not_ge hT
      classical
      simp only [cDataEulerGraphHatPathExtraction, dif_neg (not_le_of_gt ht0),
        dif_neg (not_le_of_gt htT), PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt]
      change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (∑ k : Fin N,
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
              (fun s : ℝ => u k.castSucc +
                ((s - (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) /
                  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) • (u k.succ - u k.castSucc)) t.1) =
        ∑ k : Fin N,
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k) t.1
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k
      · change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (if t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k then
            u k.castSucc +
              ((t.1 - (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) /
                PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) • (u k.succ - u k.castSucc)
            else 0) =
          if t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k then
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t.1 else 0
        simp_all [PParabolic.ShiftedObstacleData.V, PParabolic.ShiftedObstacleData.D, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment]
        exact continuousLinearMap_map_affine
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (u k.castSucc) (u k.succ)
          ((t.1 - (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) /
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
      · change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (if t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k then
            u k.castSucc +
              ((t.1 - (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) /
                PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) • (u k.succ - u k.castSucc)
            else 0) =
          if t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k then
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t.1 else 0
        simp_all
        rfl

private theorem norm_affine_interpolation_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (theta K : ℝ) (hθ0 : 0 ≤ theta) (hθ1 : theta ≤ 1)
    (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) :
    ‖x + theta • (y - x)‖ ≤ K := by
  have heq : x + theta • (y - x) = (1 - theta) • x + theta • y := by
    module
  rw [heq]
  calc
    ‖(1 - theta) • x + theta • y‖ ≤ ‖(1 - theta) • x‖ + ‖theta • y‖ := norm_add_le _ _
    _ = (1 - theta) * ‖x‖ + theta * ‖y‖ := by
      rw [norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hθ1), Real.norm_of_nonneg hθ0]
    _ ≤ (1 - theta) * K + theta * K :=
      add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left hy hθ0)
    _ = K := by ring

private theorem cDataEulerHatPathExt_norm_le_of_knots {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (K : ℝ)
    (hknots : ∀ i : Fin (N + 1),
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)‖ ≤ K)
    {t : ℝ} (ht0 : 0 < t) (htT : t < d.T) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t‖ ≤ K := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  obtain ⟨k, hcell⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN ⟨t, ht0, htT⟩
  have hseg := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_cell d N hN u k t hcell htT
  rw [hseg]
  let τ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN
  let θ := (t - (k.val : ℝ) * τ) / τ
  have hτ : 0 < τ := div_pos d.T_pos (by exact_mod_cast hN)
  change (k.val : ℝ) * τ < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * τ at hcell
  have hstep : ((k.val + 1 : ℕ) : ℝ) * τ = (k.val : ℝ) * τ + τ := by
    push_cast
    ring
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    exact div_nonneg (by linarith [hcell.1]) hτ.le
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [hstep] at hcell
    exact (div_le_one_of_le₀ (by linarith [hcell.2]) hτ.le)
  have hleft := hknots k.castSucc
  have hright := hknots k.succ
  change ‖j (u k.castSucc)‖ ≤ K at hleft
  change ‖j (u k.succ)‖ ≤ K at hright
  change ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k θ‖ ≤ K
  change ‖j (u k.castSucc) + θ • (j (u k.succ) - j (u k.castSucc))‖ ≤ K
  exact norm_affine_interpolation_le (j (u k.castSucc)) (j (u k.succ)) θ K
    hθ0 hθ1 hleft hright

private theorem cDataEuler_error_ae_bound_of_knots {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V)
    (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)) (K : ℝ) (hK : 0 ≤ K)
    (hinit : u 0 = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 d)
    (hknots : ∀ k : Fin N,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ)‖ ≤ K)
    (herrEq : (err : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (cDataEulerGraphHatPathExtraction d N hN u t -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ‖(err : ℝ → d.H) t‖ ≤ 2 * K := by
  have hall : ∀ i : Fin (N + 1),
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)‖ ≤ K := by
    intro i
    refine Fin.cases ?_ (fun k => hknots k) i
    have hzero : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u 0) = 0 := by
      rw [hinit, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0]
      exact map_zero _
    rw [hzero, norm_zero]
    exact hK
  filter_upwards [herrEq, ae_restrict_mem measurableSet_Ioo] with t herr ht
  obtain ⟨k, hcell⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN ⟨t, ht.1, ht.2⟩
  let tIcc : Set.Icc (0 : ℝ) d.T := ⟨t, ht.1.le, ht.2.le⟩
  let tIoc : Set.Ioc (0 : ℝ) d.T := ⟨t, ht.1, ht.2.le⟩
  have hhat := cDataEulerGraphHatPath_inclusion d N hN u tIcc
  have hhat' : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (cDataEulerGraphHatPathExtraction d N hN u t) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t := by
    convert hhat using 1
    rfl
  have hbar := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k tIoc hcell
  have hbarPath : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t = u k.succ := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource] using hbar
  have hhatBound := cDataEulerHatPathExt_norm_le_of_knots d N hN u K
    hall ht.1 ht.2
  have hkBound : ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ≤ K := by
    exact hknots k
  have herrJ : (err : ℝ → d.H) t =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (cDataEulerGraphHatPathExtraction d N hN u t -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t) := by
    exact herr
  rw [herrJ]
  change ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (cDataEulerGraphHatPathExtraction d N hN u t -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)‖ ≤ 2 * K
  have hmapSub : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (cDataEulerGraphHatPathExtraction d N hN u t -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t) =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (cDataEulerGraphHatPathExtraction d N hN u t) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t) := by
    exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_sub _ _
  rw [hmapSub]
  rw [hhat', hbarPath]
  calc
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ≤
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t‖ +
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ :=
      norm_sub_le _ _
    _ ≤ K + K := add_le_add hhatBound hkBound
    _ = 2 * K := by ring


end Wiener.Resolutivity.Obstacle
end
