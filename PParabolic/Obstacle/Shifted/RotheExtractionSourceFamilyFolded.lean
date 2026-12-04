/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FamilyBounds
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FixedSource
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FamilyInclusionGap
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FamilyErrorGap
import PParabolic.Obstacle.Shifted.RotheExtractionGapLimit
import PParabolic.Obstacle.Shifted.RotheExtractionTimeBridge
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceStarNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceDualNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2SourceStarSpace d).toModule

private def rotheC6EpsilonFamily {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∃ (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
    (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
      (b j) (der j) (flux j) (err j) G) ∧
    (∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j))

private def rotheC6SourceFamilyBody {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d P G → ∀ (epsilon : ℝ) (he : 0 < epsilon),
      rotheC6EpsilonFamily hn d epsilon he C G

private theorem rothe_c6_error_norm_limit {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (herr : ∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (Nat.le_add_left 1 j)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) t -
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (Nat.le_add_left 1 j)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) t)))
    (hbound : ∀ j, ‖err j‖ ^ 2 ≤ C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (by omega)) :
    Tendsto (fun j => ‖err j‖) atTop (𝓝 0) := by
  have hlimit := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_gap_limit hn d epsilon he id strictMono_id err herr C hbound
  have hnorm (j : ℕ) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_gap_norm d (j + 1) (Nat.le_add_left 1 j)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) (err j) (herr j)
  exact hlimit.2.congr' (Filter.Eventually.of_forall hnorm)

private def rotheC6DatumSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d P G → ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointOutput d G epsilon he N hN C

private theorem rothe_c6_datum_source {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) : rotheC6DatumSource d := by
  obtain ⟨C, hC, hrows⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_fixed_source p hn d.center d.radius d.T d.T_pos
    (fun y => d.aExtension y.val) d.delta ‖d.q‖
    ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖
  have hmatch : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6DataMatch p d.center d.radius d.T
      (fun y => d.aExtension y.val) d.delta ‖d.q‖
      ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ d :=
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  exact ⟨C, hC, fun P G hmaps epsilon he N hN =>
    hrows d hmatch P G hmaps.1 hmaps.2 epsilon he N hN⟩

private theorem rothe_c6_epsilon_family {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (_hC : 0 ≤ C)
    (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmaps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d P G)
    (hrows : ∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointOutput d G epsilon he (j + 1) (Nat.le_add_left 1 j) C) :
    rotheC6EpsilonFamily hn d epsilon he C G := by
  have h := hrows
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointOutput at h
  choose u bar hat b der flux err hfamily using h
  have hfamily' : ∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
      (b j) (der j) (flux j) (err j) G := fun j => hfamily j
  exact ⟨u, bar, hat, b, der, flux, err, hfamily',
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_family_canonical d epsilon he C u bar hat b der flux err hn P G hmaps hfamily'⟩


private theorem rothe_c6_source_family_core {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) : rotheC6SourceFamilyBody hn d := by
  obtain ⟨C, hC, hrows⟩ := rothe_c6_datum_source hn d
  exact ⟨C, hC, fun P G hmaps epsilon he =>
    rothe_c6_epsilon_family hn d epsilon he C hC P G hmaps
      (fun j => hrows P G hmaps epsilon he (j + 1) (Nat.le_add_left 1 j))⟩


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_source_family {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d P G → ∀ (epsilon : ℝ) (he : 0 < epsilon),
      ∃ (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
        (b der : ℕ → d.XStar)
        (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
        (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
        (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
          (b j) (der j) (flux j) (err j) G) ∧
        (∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) := by
  exact Wiener.Resolutivity.Obstacle.rothe_c6_source_family_core hn d

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_source_family_properties {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC : 0 ≤ C)
    (P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmaps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d P G)
    (hfamily : ∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
      (b j) (der j) (flux j) (err j) G):
  (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
    (b j) (der j) (flux j) (err j) G) ∧
  (∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) ∧
  (∀ j, (bar j : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) (u j)) ∧
  (∀ j, (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((hat j : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) (u j)) ∧
  (∀ j, (b j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d (j + 1) (Nat.le_add_left 1 j)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he (j + 1) (Nat.le_add_left 1 j) (u j))) ∧
  (∀ j, (der j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d (j + 1) (Nat.le_add_left 1 j) (u j)) ∧
  (∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) (u j) t -
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) (u j) t))) ∧
  (∀ j, ‖bar j‖ ≤ max C (Real.rpow C (1 / p.val))) ∧
  (∀ j, ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val))) ∧
  (∀ j, ‖der j‖ ≤ max C (Real.rpow C (1 / p.val))) ∧
  (∀ j, ‖b j‖ ≤ max C (Real.rpow C (1 / p.val))) ∧
  Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0) ∧
  Tendsto (fun j => ‖err j‖) atTop (𝓝 0) := by
  have hcanonical := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_family_canonical d epsilon he C u bar hat b der flux err
    hn P G hmaps hfamily
  have hbounds := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_family_bounds d epsilon he C hC u bar hat b der flux err
    P G hmaps hfamily
  have hgap := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_family_inclusion_gap d epsilon he C hC u bar hat b der flux err
    P G hmaps hfamily
  have herror := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_family_error_gap d epsilon he C u bar hat b der flux err
    P G hmaps hfamily
  have herrCanonical (j : ℕ) : (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (Nat.le_add_left 1 j)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) t -
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (Nat.le_add_left 1 j)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j)) t)) := by
    simpa only [hcanonical j] using herror.1 j
  have hbound (j : ℕ) : ‖err j‖ ^ 2 ≤ C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (by omega) :=
    (herror.2 j).2.2
  have herrLimit := Wiener.Resolutivity.Obstacle.rothe_c6_error_norm_limit hn d epsilon he C err herrCanonical hbound
  exact ⟨hfamily, hcanonical,
    (fun j => (hfamily j).2.1), (fun j => (hfamily j).2.2.1),
    (fun j => (hfamily j).2.2.2.1), (fun j => (hfamily j).2.2.2.2.1),
    herror.1, (fun j => (hbounds j).1), (fun j => (hbounds j).2.1),
    (fun j => (hbounds j).2.2.1), (fun j => (hbounds j).2.2.2), hgap, herrLimit⟩

end Wiener.Resolutivity.Obstacle
end
