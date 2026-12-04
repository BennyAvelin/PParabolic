/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FixedSourceBody
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyCanonical
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyErrorGap
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyInclusionGap
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyBounds
public import PParabolic.Existence.Rothe.RotheExtractionGapLimit
public import PParabolic.Existence.Rothe.RotheUniqueEuler
public import PParabolic.Existence.Rothe.EulerProductFields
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
open scoped Topology ENNReal Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceFamilyDualSpace d) ⟨p.dual.q_one_lt.le⟩

/-- A complete source Euler family whose knots are the canonical unique sequence. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6EpsilonFamily {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ)
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)) : Prop :=
  ∃ (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
    (∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
      (b j) (der j) (flux j) (err j) Gmap) ∧
    (∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he
      (j + 1) (Nat.le_add_left 1 j))

/-- The source family body with one constant and common maps fixed in advance. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6SourceFamilyBody {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
      (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)),
      PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap →
      ∀ (epsilon : ℝ) (he : 0 < epsilon),
        PParabolic.Existence.Internal.Existence.Rothe.rotheC6EpsilonFamily hn d epsilon he C Gmap

private theorem rotheC6_flux_joint_representation_prod {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (bar : d.X)
    (hbar : (bar : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u)
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, Gmap w (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (w.val t) x)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (hflux : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u) :
    (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.RotheData.fullF d y (Gmap bar y) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let gradMem := PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_memLp d N hN u
  let gradLp : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d) :=
    gradMem.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u)
  have hgradRepr : (gradLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Rothe.productMeasure d] (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u) := gradMem.coeFn_toLp
  have hgradPath : (gradLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Rothe.productMeasure d] (fun y =>
        PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1) :=
    hgradRepr.trans (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_source d N hN u)
  have hgradSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (gradLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) =
        PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t) x := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hgradPath)
  have hbarSections : ∀ᵐ t ∂ν,
      bar.val t = PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t := hbar
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      Gmap bar (x,t) = (gradLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) := by
    filter_upwards [hG bar, hbarSections, hgradSections] with t hGt hbt hgradt
    have hgradL2 : PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (bar.val t) =
        PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t) := congrArg (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) hbt
    have hgradx := Lp.ext_iff.mp hgradL2
    filter_upwards [hGt, hgradx, hgradt] with x hGx hgradx hgradLp
    exact hGx.trans (hgradx.trans hgradLp.symm)
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
      Gmap bar y = (gradLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (Gmap bar)).measurable
      (Lp.stronglyMeasurable gradLp).measurable
  have hproduct : (Gmap bar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      (gradLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :=
    (Measure.ae_prod_iff_ae_ae hset).mpr ((Measure.ae_ae_comm hset).mpr hsections)
  have hgradient : (Gmap bar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      (fun y => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1) :=
    hproduct.trans hgradPath
  filter_upwards [hflux, hgradient] with y hf hg
  calc
    (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y = PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u y := hf
    _ = PParabolic.RotheData.fullF d y
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1) := rfl
    _ = PParabolic.RotheData.fullF d y (Gmap bar y) :=
      congrArg (PParabolic.RotheData.fullF d y) hg.symm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointFixedSource_of_evolution {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : PParabolic.Existence.Internal.Existence.Rothe.c6JointFixedSource d := by
  obtain ⟨C, hC, hrows⟩ := PParabolic.Existence.Internal.Existence.Rothe.c6EulerExistenceAndBounds d
  refine ⟨C, hC, fun Pmap Gmap hmaps epsilon he N hN => ?_⟩
  obtain ⟨u, bar, hat, b, der, flux, err, hEuler, hbar, hhat, hb, hder,
      hflux, herr, henergy, hdual, herror, htail⟩ :=
    (hrows epsilon he N hN).source_at
  have hfluxJoint := Wiener.Existence.Rothe.rotheC6_flux_joint_representation_prod d N hN u bar hbar.holds
    Gmap hmaps.2 flux hflux
  exact ⟨u, bar, hat, b, der, flux, err,
    ⟨hEuler.initial_eq, hEuler.cell_eq⟩, hbar.holds, hhat.holds, hb, hder,
    hfluxJoint, herr, henergy, hdual, herror, htail⟩

def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6DatumSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : Prop :=
  PParabolic.Existence.Internal.Existence.Rothe.c6JointFixedSource d

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_error_norm_limit {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (herr : ∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (Nat.le_add_left 1 j)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
            (Nat.le_add_left 1 j)) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1)
          (Nat.le_add_left 1 j)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
            (Nat.le_add_left 1 j)) t)))
    (hbound : ∀ j, ‖err j‖ ^ 2 ≤
      C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j)) :
    Tendsto (fun j => ‖err j‖) atTop (𝓝 0) := by
  have hlimit := PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_gap_limit hn d epsilon he id strictMono_id
    err herr C hbound
  have hnorm (j : ℕ) := PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_gap_norm d (j + 1)
    (Nat.le_add_left 1 j)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j))
    (err j) (herr j)
  exact hlimit.2.congr' (Filter.Eventually.of_forall hnorm)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_datum_source {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) : PParabolic.Existence.Internal.Existence.Rothe.rotheC6DatumSource d := by
  exact PParabolic.Existence.Internal.Existence.Rothe.c6JointFixedSource_of_evolution d

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_epsilon_family {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (_hC : 0 ≤ C)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hrows : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointOutput d Gmap epsilon he (j + 1)
      (Nat.le_add_left 1 j) C) :
    PParabolic.Existence.Internal.Existence.Rothe.rotheC6EpsilonFamily hn d epsilon he C Gmap := by
  have h := hrows
  unfold PParabolic.Existence.Internal.Existence.Rothe.c6JointOutput at h
  choose u bar hat b der flux err hfamily using h
  have hfamily' : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap := fun j => hfamily j
  exact ⟨u, bar, hat, b, der, flux, err, hfamily',
    PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_canonical d epsilon he C u bar hat b der flux err hn
      Pmap Gmap hmaps hfamily'⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_source_family_core {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) : PParabolic.Existence.Internal.Existence.Rothe.rotheC6SourceFamilyBody hn d := by
  obtain ⟨C, hC, hrows⟩ := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_datum_source hn d
  exact ⟨C, hC, fun Pmap Gmap hmaps epsilon he =>
    PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_epsilon_family hn d epsilon he C hC Pmap Gmap hmaps
      (fun j => hrows Pmap Gmap hmaps epsilon he (j + 1)
        (Nat.le_add_left 1 j))⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_source_family {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
      (Gmap : d.X →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)),
      PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap → ∀ (epsilon : ℝ) (he : 0 < epsilon),
      ∃ (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
        (b der : ℕ → d.XStar)
        (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
        (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
        (∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
          (b j) (der j) (flux j) (err j) Gmap) ∧
        (∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
          (Nat.le_add_left 1 j)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_source_family_core hn d

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_source_family_properties {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (bar hat : ℕ → d.X) (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)) (hC : 0 ≤ C)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hfamily : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    (∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
      (b j) (der j) (flux j) (err j) Gmap) ∧
    (∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (Nat.le_add_left 1 j)) ∧
    (∀ j, (bar j : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) (u j)) ∧
    (∀ j, (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat j : ℝ → d.V) t)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) (u j)) ∧
    (∀ j, (b j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d (j + 1) (Nat.le_add_left 1 j)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he (j + 1) (Nat.le_add_left 1 j) (u j))) ∧
    (∀ j, (der j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d (j + 1) (Nat.le_add_left 1 j) (u j)) ∧
    (∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) (u j) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) (u j) t))) ∧
    (∀ j, ‖bar j‖ ≤ max C (Real.rpow C (1 / p.val))) ∧
    (∀ j, ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val))) ∧
    (∀ j, ‖der j‖ ≤ max C (Real.rpow C (1 / p.val))) ∧
    (∀ j, ‖b j‖ ≤ max C (Real.rpow C (1 / p.val))) ∧
    Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0) ∧
    Tendsto (fun j => ‖err j‖) atTop (𝓝 0) := by
  have hcanonical := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_canonical d epsilon he C u bar hat b der flux err
    hn Pmap Gmap hmaps hfamily
  have hbounds := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_bounds d epsilon he C hC u bar hat b der flux err
    Pmap Gmap hmaps hfamily
  have hgap := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_inclusion_gap d epsilon he C hC u bar hat b der flux err
    Pmap Gmap hmaps hfamily
  have herror := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_error_gap d epsilon he C u bar hat b der flux err
    Pmap Gmap hmaps hfamily
  have herrCanonical (j : ℕ) : (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (Nat.le_add_left 1 j)
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1) (Nat.le_add_left 1 j)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) t)) := by
    simpa only [hcanonical j] using herror.1 j
  have hbound (j : ℕ) : ‖err j‖ ^ 2 ≤
      C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j) := (herror.2 j).2.2
  have herrLimit := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_error_norm_limit hn d epsilon he C err herrCanonical hbound
  exact ⟨hfamily, hcanonical, (fun j => (hfamily j).2.1),
    (fun j => (hfamily j).2.2.1), (fun j => (hfamily j).2.2.2.1),
    (fun j => (hfamily j).2.2.2.2.1), herror.1,
    (fun j => (hbounds j).1), (fun j => (hbounds j).2.1),
    (fun j => (hbounds j).2.2.1), (fun j => (hbounds j).2.2.2), hgap, herrLimit⟩

end Wiener.Existence.Rothe
end
