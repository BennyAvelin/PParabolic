/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle
namespace Wiener.Resolutivity.Obstacle.CDataRegSolC7SourceData
end Wiener.Resolutivity.Obstacle.CDataRegSolC7SourceData
namespace Wiener.Resolutivity.Obstacle.CDataRegSolSelectedLimits
end Wiener.Resolutivity.Obstacle.CDataRegSolSelectedLimits


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
private instance selectedGraphDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD
private instance selectedGraphDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD
private instance selectedTimeDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedAddCommGroup (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedAddCommGroup p hD T
private instance selectedTimeDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T
private instance selectedTimeDualModule {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    Module ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.selectedCDataDualModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedSpace d)

/-- The source equation and path data on the original sequences. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC7Spec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ) : Prop :=
  ∀ j,
  ContinuousOn (lim.USource j) (Set.Icc 0 d.T) ∧ lim.USource j 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        lim.USource j t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (lim.uSource j) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, lim.duSource j t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (lim.uSource j) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, lim.duSource j t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G (lim.uSource j) y))
              (maps.G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (maps.P (lim.uSource j) y - d.psiExtension y) * maps.P w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, d.q y * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

/-- The complete selected source equation data, packaged as a dependent sigma so all source
witnesses stay fixed at the sequences in `lim`. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) : Type :=
  PSigma (fun epsilon : ℕ → ℝ =>
    (∀ j, 0 < epsilon j) ∧
    Tendsto epsilon atTop (𝓝 0) ∧
    (∀ j, lim.xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G (lim.uSource j) y))) ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC7Spec d maps lim epsilon ∧
    (∀ j, lim.muSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (maps.P (lim.uSource j) y - d.psiExtension y)) ))

namespace CDataRegSolC7SourceData

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData.epsilon {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d}
    (source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim) : ℕ → ℝ := source.1

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData.epsilon_pos {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d}
    (source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim) : ∀ j, 0 < source.epsilon j :=
  source.2.1

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData.epsilon_tendsto_zero {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d}
    (source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim) : Tendsto source.epsilon atTop (𝓝 0) :=
  source.2.2.1

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData.source_flux {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d}
    (source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim) :
    ∀ j, lim.xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G (lim.uSource j) y)) :=
  source.2.2.2.1

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData.source_c7 {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d}
    (source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC7Spec d maps lim source.epsilon :=
  source.2.2.2.2.1

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData.source_reaction {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d}
    (source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim) :
    ∀ j, lim.muSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (source.epsilon j)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (maps.P (lim.uSource j) y - d.psiExtension y)) :=
  source.2.2.2.2.2

end CDataRegSolC7SourceData

/-- The complete selected-limit conclusions at the actual sequence and ULimit fixed by the source. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H) : Prop :=
  StrictMono lim.subseq ∧
  (∀ L : StrongDual ℝ d.X,
    Tendsto (fun k => L (lim.uSource (lim.subseq k))) atTop (𝓝 (L lim.u))) ∧
  (∀ L : StrongDual ℝ d.XStar,
    Tendsto (fun k => L (lim.duSource (lim.subseq k))) atTop (𝓝 (L lim.du))) ∧
  (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    Tendsto (fun k => L (lim.xiSource (lim.subseq k))) atTop (𝓝 (L lim.xi))) ∧
  (∀ g : PParabolic.Space n × ℝ → ℝ, MemLp g 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
    Tendsto (fun k => ∫ y, lim.muSource (lim.subseq k) y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 (∫ y, lim.mu y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
  ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u t) ∧
    (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
      Tendsto (fun k => L (lim.USource (lim.subseq k) t)) atTop (𝓝 (L (ULimit t)))) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, lim.du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T lim.u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, maps.P lim.u y ≥ d.psiExtension y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ lim.mu y ∧ lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
    (∀ w : d.X,
      (∫ t, lim.du t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ ((lim.xi : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y) (maps.G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (d.q y + (lim.mu : PParabolic.Space n × ℝ → ℝ) y) * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

/-- The selected-limit carrier packages the source equation data and selected-limit
conclusions for the same sequences, maps, sections, and path. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H) : Type :=
  PSigma (fun (_source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim) =>
    PSigma (fun (_hC11 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d maps lim ULimit) =>
      { base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d //
        base.c11Limits = lim ∧ base.maps = maps ∧
        HEq base.map_sections sections ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, base.objects.U t = ULimit t.val) }))

namespace CDataRegSolSelectedLimits

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits.source {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps}
    {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d} {ULimit : ℝ → d.H}
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim := selected.1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits.c11_body {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps}
    {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d} {ULimit : ℝ → d.H}
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d maps lim ULimit := selected.2.1

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits.base {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps}
    {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d} {ULimit : ℝ → d.H}
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d := selected.2.2.1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits.base_c11Limits {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps}
    {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d} {ULimit : ℝ → d.H}
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    selected.base.c11Limits = lim := selected.2.2.2.1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits.base_maps {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps}
    {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d} {ULimit : ℝ → d.H}
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    selected.base.maps = maps := selected.2.2.2.2.1

private theorem base_map_sections {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps}
    {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d} {ULimit : ℝ → d.H}
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    HEq selected.base.map_sections sections := selected.2.2.2.2.2.1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits.base_path {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    {maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d} {sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps}
    {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d} {ULimit : ℝ → d.H}
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, selected.base.objects.U t = ULimit t.val :=
  selected.2.2.2.2.2.2

end CDataRegSolSelectedLimits

/-- Assemble selected source objects from their complete source equation and selected-limit data. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolSelectedLimits_of_C11_body {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H)
    (source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim)
    (hLimPath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, lim.U t = ULimit t.val)
    (hC11all : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d maps lim ULimit) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit := by
  have hUae := hC11all.2.2.2.2.2.2.2.1
  have hDerivative := hC11all.2.2.2.2.2.2.2.2.2.1
  have hPathAgreement :
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d lim.u : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolTimeValueType d) :
        ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo 0 d.T then
          lim.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) := by
    filter_upwards [hUae, ae_restrict_mem measurableSet_Ioo] with t hU ht
    rw [dif_pos ht]
    have hPin := hLimPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩)
    have hPin' : lim.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) = ULimit t := by
      simpa using hPin
    exact hU.symm.trans hPin'.symm
  let objects : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d := ⟨lim.u, lim.du, lim.U⟩
  let base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d := {
    maps := maps
    map_sections := sections
    c11Limits := lim
    objects := objects
    objects_are_c11_limits := rfl
    path_agrees := ⟨hPathAgreement⟩
    derivative_spec := ⟨hDerivative⟩
  }
  exact ⟨source, ⟨hC11all, ⟨base, rfl, rfl, HEq.rfl, hLimPath⟩⟩⟩


end Wiener.Resolutivity.Obstacle
end
