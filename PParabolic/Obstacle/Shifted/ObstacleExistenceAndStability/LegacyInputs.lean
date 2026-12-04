/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolSelected
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.LegacyWeak
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyXMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyStarTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology d
private def C30LegacyPacket {p : PParabolic.Exponent} {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) : Prop :=

      (∀ L : StrongDual ℝ d.X, Tendsto (fun k => L ((fun k => lim.uSource (lim.subseq k)) k)) atTop (𝓝 (L lim.u))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun k => L ((fun k => lim.duSource (lim.subseq k)) k)) atTop (𝓝 (L lim.du))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L ((fun k => lim.xiSource (lim.subseq k)) k)) atTop (𝓝 (L lim.xi))) ∧
      (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, (fun k => lim.muSource (lim.subseq k)) k y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
          (𝓝 (∫ y, lim.mu y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) d.T, ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L ((fun k => lim.USource (lim.subseq k)) k t)) atTop (𝓝 (L (ULimit t)))) ∧
      ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, lim.du.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ maps.P lim.u y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ lim.mu y ∧ lim.mu y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ w : d.X,
        (∫ t, lim.du.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (lim.xi y) (maps.G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, (d.q y + lim.mu y) * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private theorem c30_legacy_packet_of_body {p : PParabolic.Exponent} {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H)
    (hBody : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d maps lim ULimit) :
    C30LegacyPacket d maps lim ULimit := by
  have hValue := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_legacy_value_from_body d maps lim ULimit hBody
  have hDerivative := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_legacy_derivative_from_body d maps lim ULimit hBody
  obtain ⟨_hs, _hu, _hd, hx, hm, hc, hz, ha, ht, hder, ho, hb, heq⟩ := hBody
  exact ⟨hValue, hDerivative,
    hx, (fun z => hm z (Lp.memLp z)), (fun t ht' L => ht t ht'.1 ht'.2 L),
    hc, hz, ha, hder, ho, hb, heq⟩

/-- Express the source estimates for the selected source objects. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_source_legacy_conditions {p : PParabolic.Exponent} {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :


      (∀ L : StrongDual ℝ d.X, Tendsto (fun k => L ((fun k => lim.uSource (lim.subseq k)) k)) atTop (𝓝 (L lim.u))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun k => L ((fun k => lim.duSource (lim.subseq k)) k)) atTop (𝓝 (L lim.du))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L ((fun k => lim.xiSource (lim.subseq k)) k)) atTop (𝓝 (L lim.xi))) ∧
      (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, (fun k => lim.muSource (lim.subseq k)) k y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
          (𝓝 (∫ y, lim.mu y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) d.T, ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L ((fun k => lim.USource (lim.subseq k)) k t)) atTop (𝓝 (L (ULimit t)))) ∧
      ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, lim.du.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ maps.P lim.u y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ lim.mu y ∧ lim.mu y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ w : d.X,
        (∫ t, lim.du.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (lim.xi y) (maps.G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, (d.q y + lim.mu y) * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  exact Wiener.Resolutivity.Obstacle.c30_legacy_packet_of_body d maps lim ULimit selected.c11_body
end Wiener.Resolutivity.Obstacle
end
