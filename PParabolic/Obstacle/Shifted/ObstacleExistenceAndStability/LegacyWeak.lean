/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolSelected
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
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
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyWeakXMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyWeakXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyWeakStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyWeakStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyWeakStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule d
local instance (priority := 10000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30LegacyWeakStarTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology d
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_legacy_derivative_from_body {p : PParabolic.Exponent} {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (hBody : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d maps lim ULimit) :
    ∀ L : StrongDual ℝ d.XStar,
      Tendsto (fun k => L (lim.duSource (lim.subseq k))) atTop (𝓝 (L lim.du)) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_weak_derivative d (fun k => lim.duSource (lim.subseq k)) lim.du
    hBody.2.2.1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_legacy_value_from_body {p : PParabolic.Exponent} {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (hBody : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d maps lim ULimit) :
    ∀ L : StrongDual ℝ d.X,
      Tendsto (fun k => L (lim.uSource (lim.subseq k))) atTop (𝓝 (L lim.u)) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_weak_value d (fun k => lim.uSource (lim.subseq k)) lim.u hBody.2.1
end Wiener.Resolutivity.Obstacle
end
