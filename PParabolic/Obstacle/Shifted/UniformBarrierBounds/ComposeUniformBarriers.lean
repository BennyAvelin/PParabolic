/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Inherited bounds for the original source family. -/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.PinBarrierOrder
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.TransportBarrierBoundsToLimits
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

/-- The inherited bounds for the given source families. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_parent (p : PParabolic.Exponent) (n : ℕ) :
    ∃ Cen : ℝ, 0 < Cen ∧
      ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C28PhysicalClaims p n Cen F := by
  let Cen : ℝ := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_step2 p n)
  have hC := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_step2 p n)
  refine ⟨Cen, hC.1, ?_⟩
  intro F R hId
  have hstep1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_step1 F R hId
  have hbarriers := hstep1.2.2.2.2.2.2.2.2.2.1
  have horder := hstep1.2.2.2.2.2.2.2.2.2.2
  have henergy := hC.2.2.2.1 F R hId
  have htrace := (hC.2.2.2.2 F R hId).1
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C28PhysicalClaims
  constructor
  · intro g data a
    have ht := htrace g data a
    have he := henergy g data a
    exact ⟨ht.1, ht.2.1, ht.2.2, hbarriers g data a, he.1, he.2⟩
  · exact horder

end Wiener.Resolutivity.Obstacle
end
