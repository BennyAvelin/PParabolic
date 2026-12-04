/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open Filter
open scoped Topology
namespace Wiener.Resolutivity.Obstacle

/-- A continuous linear image of a weakly convergent sequence converges weakly,
including when its image is written using an identified sequence. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_weak_tendsto_image_of_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (seq : ℕ → E) (limit : E) (image : ℕ → F)
    (hweak : ∀ L : E →L[ℝ] ℝ,
      Tendsto (fun j => L (seq j)) atTop (𝓝 (L limit)))
    (himage : ∀ j, T (seq j) = image j)
    (L : F →L[ℝ] ℝ) : Tendsto (fun j => L (image j)) atTop (𝓝 (L (T limit))) := by
  have h := hweak (L.comp T)
  simpa only [ContinuousLinearMap.comp_apply, himage] using h

end Wiener.Resolutivity.Obstacle
end
