/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.EnergyEstimate
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Tactic
import Mathlib.Order.Filter.Defs
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
open scoped BigOperators
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  exact inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualAdd p hD
  exact inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualExponent (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar := by
  letI : NormedAddCommGroup (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  exact @Lp.instNormedAddCommGroup ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar := by
  letI : NormedAddCommGroup (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  exact @Lp.instNormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bXStarAdd d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20SupportRN188bXStarSpace d)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : ℝ :=
  sSup (Set.range (fun s : {s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T // s.val ≤ t.val} =>
    ‖U s.val‖ ^ 2))

private def c20EnergyRhs {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (C t : ℝ) : ℝ :=
  if p.val ≤ 2 then
    C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t +
      C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t +
      t * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t
  else
    t * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t

private def c20SourceRhs {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) : ℝ :=
  if p.val ≤ 2 then
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t +
      (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t +
      t * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t
  else
    t * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t

private theorem c20_sliceIntegral_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (hfn : ∀ y, 0 ≤ f y) : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d t f := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral
  apply integral_nonneg_of_ae
  filter_upwards [] with y
  by_cases hy : y.2 ∈ Set.Ioc (0 : ℝ) t
  · simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hy] using hfn y
  · simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hy]

private theorem c20_background_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t := by
  apply c20_sliceIntegral_nonneg
  intro y
  exact Real.rpow_nonneg (norm_nonneg _) _

private theorem c20_gradient_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (t : ℝ) : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d G t := by
  apply c20_sliceIntegral_nonneg
  intro y
  exact Real.rpow_nonneg (norm_nonneg _) _

private theorem c20_volume_nonneg {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t := by
  apply c20_sliceIntegral_nonneg
  intro y
  norm_num

private theorem c20_volume_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Integrable (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  exact integrable_const _

private theorem c20_background_mono {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {s t : ℝ} (hst : s ≤ t) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t := by
  apply PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_sliceIntegral_mono d hst _ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_background_integrable d)
  intro y
  exact Real.rpow_nonneg (norm_nonneg _) _

private theorem c20_gradient_mono {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    {s t : ℝ} (hst : s ≤ t) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d G s ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d G t := by
  have hgrad : Integrable (fun y => ‖G y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [PParabolic.Exponent.q_toReal] using (Lp.memLp G).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  apply PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_sliceIntegral_mono d hst _ hgrad
  intro y
  exact Real.rpow_nonneg (norm_nonneg _) _

private theorem c20_volume_mono {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {s t : ℝ} (hst : s ≤ t) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t := by
  apply PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_sliceIntegral_mono d hst _ (c20_volume_integrable d)
  intro y
  norm_num

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_sup_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (w : d.X)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)) (c C : ℝ)
    (hc : 0 < c) (hC : 0 < C) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (htime : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      if p.val ≤ 2 then
        (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
            C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
            s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val
      else
        (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
          s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d U t + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) t.val ≤
      ((2 + 1 / c) * max C 1) *
        (if p.val ≤ 2 then
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t.val +
            (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val +
            t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val
        else
          t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val) := by
  let M : ℝ := max C 1
  have hM : 1 ≤ M := by
    dsimp [M]
    exact le_max_right C 1
  have hCM : C ≤ M := by
    dsimp [M]
    exact le_max_left C 1
  have hA : 0 < (2 + 1 / c) := by
    positivity
  have hq : 0 ≤ ‖d.q‖ ^ 2 := sq_nonneg _
  have hdelta : 0 ≤ (d.delta : ℝ) ^ p.val :=
    Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hRmono : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, s.val ≤ t.val →
      Wiener.Resolutivity.Obstacle.c20EnergyRhs d C s.val ≤ Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val := by
    intro s hst
    have hB := Wiener.Resolutivity.Obstacle.c20_background_mono d hst
    have hV := Wiener.Resolutivity.Obstacle.c20_volume_mono d hst
    have hB0 := Wiener.Resolutivity.Obstacle.c20_background_nonneg d s.val
    have hV0 := Wiener.Resolutivity.Obstacle.c20_volume_nonneg d s.val
    have hTime : s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val ≤
        t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val := by
      calc
        _ ≤ t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hst hq) hV0
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left hV
            (mul_nonneg t.property.1 hq)
    by_cases hp : p.val ≤ 2
    · simp [Wiener.Resolutivity.Obstacle.c20EnergyRhs, hp]
      have h1 : C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val ≤
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t.val :=
        mul_le_mul_of_nonneg_left hB (le_of_lt hC)
      have h2 : C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val ≤
          C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val :=
        mul_le_mul_of_nonneg_left hV (mul_nonneg (le_of_lt hC) hdelta)
      nlinarith [h1, h2, hTime]
    · simpa [Wiener.Resolutivity.Obstacle.c20EnergyRhs, hp] using hTime
  have hTimeT := htime t
  have hterminal : c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) t.val ≤
      Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val := by
    have hper : (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
        c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) t.val ≤ Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val := by
      by_cases hp : p.val ≤ 2
      · simpa [Wiener.Resolutivity.Obstacle.c20EnergyRhs, hp] using hTimeT
      · simpa [Wiener.Resolutivity.Obstacle.c20EnergyRhs, hp] using hTimeT
    have hnorm : 0 ≤ (1 / 2 : ℝ) * ‖U t‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  have hGradDiv : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) t.val ≤
      Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val / c :=
    (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hterminal)
  have hsup : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d U t ≤ 2 * Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared
    apply csSup_le (show (Set.range (fun s :
        {s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T // s.val ≤ t.val} => ‖U s.val‖ ^ 2)).Nonempty from
      ⟨‖U t‖ ^ 2, ⟨⟨t, le_rfl⟩, rfl⟩⟩)
    rintro _ ⟨s, rfl⟩
    have hs : s.val.val ≤ t.val := s.property
    have hTimeS := htime s.val
    have hper : (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
        c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val.val ≤
          Wiener.Resolutivity.Obstacle.c20EnergyRhs d C s.val.val := by
      by_cases hp : p.val ≤ 2
      · simpa [Wiener.Resolutivity.Obstacle.c20EnergyRhs, hp] using hTimeS
      · simpa [Wiener.Resolutivity.Obstacle.c20EnergyRhs, hp] using hTimeS
    have hgrad0 := Wiener.Resolutivity.Obstacle.c20_gradient_nonneg d (Gm w) s.val.val
    have hhalf : (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 ≤ Wiener.Resolutivity.Obstacle.c20EnergyRhs d C s.val.val := by
      have := mul_nonneg (le_of_lt hc) hgrad0
      linarith
    have hR := hRmono s.val hs
    have hnorm : ‖U s.val‖ ^ 2 ≤ 2 * Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val := by
      linarith
    exact hnorm
  have hsourceCmp : Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val ≤
      max C 1 * Wiener.Resolutivity.Obstacle.c20SourceRhs d t.val := by
    have hB := Wiener.Resolutivity.Obstacle.c20_background_nonneg d t.val
    have hV := Wiener.Resolutivity.Obstacle.c20_volume_nonneg d t.val
    have hF : 0 ≤ t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val :=
      mul_nonneg (mul_nonneg t.property.1 hq) hV
    have hBD := mul_nonneg hdelta hV
    have hCB : C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t.val ≤
        max C 1 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t.val :=
      mul_le_mul_of_nonneg_right hCM hB
    have hCDV : C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val ≤
        max C 1 * ((d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val) := by
      calc
        C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val =
            C * ((d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCM hBD
    have hFmul : t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val ≤
        max C 1 * (t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hF
    by_cases hp : p.val ≤ 2
    · simp [Wiener.Resolutivity.Obstacle.c20EnergyRhs, Wiener.Resolutivity.Obstacle.c20SourceRhs, hp]
      nlinarith [hCB, hCDV, hFmul]
    · simpa [Wiener.Resolutivity.Obstacle.c20EnergyRhs, Wiener.Resolutivity.Obstacle.c20SourceRhs, hp] using hFmul
  have hsum : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d U t +
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) t.val ≤
      (2 + 1 / c) * Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val := by
    calc
      _ ≤ 2 * Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val +
          Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val / c := add_le_add hsup hGradDiv
      _ = (2 + 1 / c) * Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val := by ring
  calc
    _ ≤ (2 + 1 / c) * Wiener.Resolutivity.Obstacle.c20EnergyRhs d C t.val := hsum
    _ ≤ (2 + 1 / c) * (max C 1 * Wiener.Resolutivity.Obstacle.c20SourceRhs d t.val) :=
      mul_le_mul_of_nonneg_left hsourceCmp hA.le
    _ = ((2 + 1 / c) * max C 1) * Wiener.Resolutivity.Obstacle.c20SourceRhs d t.val := by ring


end Wiener.Resolutivity.Obstacle
end
