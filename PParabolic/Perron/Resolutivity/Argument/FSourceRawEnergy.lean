/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveEnergy
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory
open scoped ENNReal Topology
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_maps_raw_energy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (u : d.X) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q (maps.P u) (maps.G u) := by
  exact PParabolic.Perron.Internal.Resolutivity.Argument.source_bochner_hasEnergyOnOpen d ⟨maps,u⟩ ⟨sections⟩

/-- The finite source correction has raw local energy with its joint product
gradient. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_energy_raw {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (hu : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u) (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) := by
  obtain ⟨sections⟩ := hu
  exact PParabolic.Perron.Internal.Resolutivity.Argument.source_maps_raw_energy d u.maps sections u.value

/-- The limit has raw local energy with its joint product gradient. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_bochner_raw {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (hu : PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections u) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u) := by
  obtain ⟨sections⟩ := hu
  exact PParabolic.Perron.Internal.Resolutivity.Argument.source_maps_raw_energy d u.maps sections u.value
end Wiener.Resolutivity.Argument
end
