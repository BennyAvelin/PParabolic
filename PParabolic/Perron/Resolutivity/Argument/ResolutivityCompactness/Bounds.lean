/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Analysis.Exponent
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.PathBound
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import Mathlib.Tactic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Argument

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4VGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4VSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
private instance rfub4XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule

private theorem rfub4_norm_sum_lp {α E F H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure α} (p : PParabolic.Exponent) (u : Lp E p.q μ) (g : Lp F p.q μ)
    (h : Lp H p.q μ) (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ᵐ t ∂μ, ‖u t‖ ≤ A * ‖g t‖ + ‖h t‖) :
    ‖u‖ ≤ A * ‖g‖ + ‖h‖ := by
  let gn : Lp ℝ p.q μ := (Lp.memLp g).norm.toLp (fun t => ‖g t‖)
  let hn : Lp ℝ p.q μ := (Lp.memLp h).norm.toLp (fun t => ‖h t‖)
  let w : Lp ℝ p.q μ := A • gn + hn
  have hw : ∀ᵐ t ∂μ, ‖u t‖ ≤ ‖w t‖ := by
    filter_upwards [hpoint, Lp.coeFn_add (A • gn) hn, Lp.coeFn_smul A gn,
      (Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp] with t ht hwadd hwsm hg hh
    have hwval : w t = A * ‖g t‖ + ‖h t‖ := by
      change (A • gn + hn) t = _
      rw [hwadd, Pi.add_apply, hwsm, Pi.smul_apply, hg, hh]
      rfl
    have hnonneg : 0 ≤ A * ‖g t‖ + ‖h t‖ :=
      add_nonneg (mul_nonneg hA (norm_nonneg _)) (norm_nonneg _)
    calc
      ‖u t‖ ≤ A * ‖g t‖ + ‖h t‖ := ht
      _ = ‖w t‖ := by rw [hwval, Real.norm_of_nonneg hnonneg]
  have hgn : ‖gn‖ = ‖g‖ := by
    change ‖(Lp.memLp g).norm.toLp (fun t => ‖g t‖)‖ = ‖g‖
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hhn : ‖hn‖ = ‖h‖ := by
    change ‖(Lp.memLp h).norm.toLp (fun t => ‖h t‖)‖ = ‖h‖
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable h), ← Lp.norm_def]
  calc
    ‖u‖ ≤ ‖w‖ := Lp.norm_le_norm_of_ae_le hw
    _ ≤ ‖A • gn‖ + ‖hn‖ := norm_add_le _ _
    _ = A * ‖g‖ + ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hA, hgn, hhn]

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_source_xnorm_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (S : ℝ), 0 ≤ S →
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u → PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t‖ ≤ S) →
      ‖u.value‖ ≤ A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ +
        S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := by
  have hsel : ∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
      ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ :=
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound n p d
  rcases hsel with ⟨A, hA, hpoint⟩
  refine ⟨A, hA, ?_⟩
  intro u S hS hsections hpath hsup
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let Gtime : Lp (Lp (PParabolic.HilbertVec n) p.q μ) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u.value
  let Vtime : Lp (PParabolic.FunctionSpaces.ValueLp d.D) p.q ν := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u.value
  have hsections' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d u.maps := hsections.some
  have hGmap : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      Gtime t x = PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u (x,t) := by
    filter_upwards [ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).coeFn_compLpL u.value,
      hsections'.gradient_sections.holds u.value] with t hcomp hsec
    filter_upwards [hsec] with x hx
    have hcomp' : Gtime t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.value.1 t) := by
      change ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u.value) t = _
      exact hcomp
    have hcompx : (Gtime t) x = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.value.1 t) x :=
      congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q μ => g x) hcomp'
    exact hcompx.trans hx.symm
  have hGnorm : ‖Gtime‖ = ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ :=
    PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) Gtime hGmap
  have hVcomp : ∀ᵐ t ∂ν, Vtime t = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.value.1 t) := by
    change ∀ᵐ t ∂ν,
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u.value) t =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.value.1 t)
    exact PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u.value
  have hGcomp : ∀ᵐ t ∂ν, Gtime t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.value.1 t) := by
    change ∀ᵐ t ∂ν,
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u.value) t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.value.1 t)
    exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).coeFn_compLpL u.value
  have htimepoint : ∀ᵐ t ∂ν,
      ‖u.value.1 t‖ ≤ A * ‖Gtime t‖ + ‖Vtime t‖ := by
    filter_upwards [hGcomp, hVcomp] with t hg hv
    calc
      ‖u.value.1 t‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.value.1 t)‖ +
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u.value.1 t)‖ := hpoint (u.value.1 t)
      _ = A * ‖Gtime t‖ + ‖Vtime t‖ :=
        congrArg₂ (fun x y : ℝ => A * x + y)
          (congrArg norm hg).symm (congrArg norm hv).symm
  have hsum : ‖u.value‖ ≤ A * ‖Gtime‖ + ‖Vtime‖ :=
    Wiener.Resolutivity.Argument.rfub4_norm_sum_lp p u.value Gtime Vtime A hA.le htimepoint
  have hU : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u.value u.path := hpath.1.some
  have hVnorm : ‖Vtime‖ ≤ S * ν.real Set.univ ^ (1 / p.val) :=
    PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_path_bound d u S hS hU hsup
  have hsum' : ‖u.value‖ ≤ A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ + ‖Vtime‖ := by
    calc
      ‖u.value‖ ≤ A * ‖Gtime‖ + ‖Vtime‖ := hsum
      _ = A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ + ‖Vtime‖ :=
        congrArg (fun x : ℝ => A * x + ‖Vtime‖) hGnorm
  calc
    ‖u.value‖ ≤ A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ + ‖Vtime‖ := hsum'
    _ ≤ A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ + S * ν.real Set.univ ^ (1 / p.val) := add_le_add le_rfl hVnorm


theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_path_from_energy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (T : ℝ) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 T) (Gnorm Cen E : ℝ)
    (hGnorm : 0 ≤ Gnorm)
    (hE : 0 ≤ E)
    (henergy : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ‖U t‖ ^ (2 : ℕ)) +
      Gnorm ^ p.val ≤ Cen * E) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ‖U t‖ ≤ Real.sqrt (|Cen| * E) := by
  have hR : Cen * E ≤ |Cen| * E := mul_le_mul_of_nonneg_right (le_abs_self Cen) hE
  have hsup : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ‖U t‖ ^ (2 : ℕ)) ≤ |Cen| * E := by
    have hg : 0 ≤ Gnorm ^ p.val := by positivity
    linarith only [henergy, hR, hg]
  have hcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => ‖U t‖ ^ (2 : ℕ)) :=
    (continuous_norm.comp U.continuous).pow 2
  have hbounded : BddAbove (Set.range fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
      ‖U t‖ ^ (2 : ℕ)) := (isCompact_range hcont).isBounded.bddAbove
  intro t
  have hpoint : ‖U t‖ ^ (2 : ℕ) ≤ |Cen| * E := by
    exact (le_csSup hbounded ⟨t, rfl⟩).trans hsup
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 hpoint


end Wiener.Resolutivity.Argument
end
