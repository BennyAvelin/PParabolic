/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFiniteEnergy
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationGradientBound
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationValueLimits
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.PathBound
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import Mathlib.Tactic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.Bounds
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

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4exVGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4exVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
private instance rfub4exXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule


theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_extract_limit {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hVuniq : ∀ W : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x) → W = Vmap)
    (hGuniq : ∀ W : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) → W = Gmap)
    (hVsections : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Vmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hGsections : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (seq : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (hsections : ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (seq m))
    (hpath : ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (seq m))
    (S B : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hsup : ∀ m t, ‖(seq m).path t‖ ≤ S)
    (hgrad : ∀ m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq m)‖ ≤ B)
    (limit : PParabolic.Space n × ℝ → ℝ)
    (hmem : MemLp limit p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hconv : Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - limit z) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      atTop (𝓝 0)) :
    ∃ w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w = hmem.toLp limit ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections w := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  obtain ⟨A, hA, hbound⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_source_xnorm_bound d
  have hXbound : ∃ C : ℝ, ∀ m, ‖(seq m).value‖ ≤ C := by
    let C := A * B + S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val)
    refine ⟨C, ?_⟩
    intro m
    have hx := hbound (seq m) S hS (hsections m) (hpath m) (hsup m)
    calc
      ‖(seq m).value‖ ≤ A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq m)‖ +
          S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := hx
      _ ≤ C := by dsimp [C]; gcongr; exact hgrad m
  have hXref := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11SourceTimeLpReflexive p hD d.T d.T_pos
  obtain ⟨v, σ, hσ, hweak, _⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence hXref
      (fun m => (seq m).value) hXbound
  let target : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hmem.toLp limit
  have hPmap (m : ℕ) : (seq m).maps.P = Vmap := by
    obtain ⟨s⟩ := hsections m
    exact hVuniq (seq m).maps.P s.value_sections.holds
  have hGmap (m : ℕ) : (seq m).maps.G = Gmap := by
    obtain ⟨s⟩ := hsections m
    exact hGuniq (seq m).maps.G s.gradient_sections.holds
  have hPvalue (m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) = Vmap (seq m).value := by
    change (seq m).maps.P (seq m).value = Vmap (seq m).value
    exact congrArg (fun f : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      f (seq m).value) (hPmap m)
  have hGvalue (m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq m) = Gmap (seq m).value := by
    change (seq m).maps.G (seq m).value = Gmap (seq m).value
    exact congrArg (fun f : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      f (seq m).value) (hGmap m)
  have hnormEq (m : ℕ) :
      ‖Vmap (seq m).value - target‖ =
        (eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - limit z)
          p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal := by
    rw [Lp.norm_def]
    congr 1
    have hae : (fun z => (Vmap (seq m).value - target) z) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - limit z) := by
      filter_upwards [Lp.coeFn_sub (Vmap (seq m).value) target,
        (Lp.ext_iff.mp (hPvalue m)).symm, hmem.coeFn_toLp] with z hsub hvalue hlimit
      calc
        (Vmap (seq m).value - target) z =
            Vmap (seq m).value z - target z := hsub
        _ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - limit z :=
          congrArg₂ (fun x y : ℝ => x - y) hvalue hlimit
    exact eLpNorm_congr_ae hae
  have hreal : Tendsto (fun m =>
      (eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - limit z)
        p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal) atTop (𝓝 0) := by
    have ht : Tendsto (fun m => ENNReal.toReal
        (eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - limit z)
          p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) atTop (𝓝 (ENNReal.toReal 0)) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    simpa only [ENNReal.toReal_zero] using ht
  have hnormT : Tendsto (fun m => ‖Vmap (seq m).value - target‖) atTop (𝓝 0) :=
    hreal.congr' (Filter.Eventually.of_forall fun m => (hnormEq m).symm)
  have hVseq : Tendsto (fun m => Vmap (seq m).value) atTop (𝓝 target) :=
    (tendsto_iff_norm_sub_tendsto_zero).2 hnormT
  have hVseqSub : Tendsto (fun k => Vmap (seq (σ k)).value) atTop (𝓝 target) :=
    hVseq.comp hσ.tendsto_atTop
  have hVdual : ∀ L : StrongDual ℝ (Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      L (Vmap v) = L target := by
    intro L
    have hweakL : Tendsto (fun k => L (Vmap (seq (σ k)).value)) atTop
        (𝓝 (L (Vmap v))) := by
      convert hweak (L.comp Vmap) using 1 <;> rfl
    have hstrongL : Tendsto (fun k => L (Vmap (seq (σ k)).value)) atTop
        (𝓝 (L target)) := (L.continuous.tendsto target).comp hVseqSub
    exact tendsto_nhds_unique hweakL hstrongL
  have hvalue : Vmap v = target := by
    have hdualzero : ∀ L : StrongDual ℝ (Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        L (Vmap v - target) = 0 := by
      intro L
      rw [map_sub, hVdual L]
      exact sub_self _
    have hnorm : ‖Vmap v - target‖ ≤ 0 := by
      apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) (Vmap v - target) (by norm_num)
      intro L
      rw [hdualzero L]
      simp
    have hzero : ‖Vmap v - target‖ = 0 := le_antisymm hnorm (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hGdual (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) :
      ‖L (Gmap v)‖ ≤ ‖L‖ * B := by
    have hweakL : Tendsto (fun k => L (Gmap (seq (σ k)).value)) atTop
        (𝓝 (L (Gmap v))) := by
      convert hweak (L.comp Gmap) using 1 <;> rfl
    apply le_of_tendsto hweakL.norm
    filter_upwards [] with k
    calc
      ‖L (Gmap (seq (σ k)).value)‖ ≤ ‖L‖ * ‖Gmap (seq (σ k)).value‖ := L.le_opNorm _
      _ ≤ ‖L‖ * B := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [← hGvalue (σ k)]
        exact hgrad (σ k)
  have hGnorm : ‖Gmap v‖ ≤ B := by
    apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) (Gmap v) hB
    intro L
    calc
      ‖L (Gmap v)‖ ≤ ‖L‖ * B := hGdual L
      _ = B * ‖L‖ := mul_comm _ _
  refine ⟨⟨⟨Vmap, Gmap⟩, v⟩, hvalue, ?_, ?_⟩
  · change ‖Gmap v‖ ≤ B
    exact hGnorm
  · exact ⟨⟨⟨hVsections⟩, ⟨hGsections⟩⟩⟩


end Wiener.Resolutivity.Argument
end
