/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.Existence.Rothe.Legacy.RotheVaryingAverage
import PParabolic.Existence.Rothe.Legacy.RotheMintyVariational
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
open MeasureTheory Wiener.Evolution Filter
open scoped ENNReal Topology

/-- Minty identification using the literal uniform time means as comparisons. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_minty_from_time_averages
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hq : q ≠ ∞) (hr : r ≠ ∞)
    {T : ℝ} (hT : 0 < T)
    (P : Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ] Lp W r (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ] ℝ)
    (hinj : ∀ a b : Lp W r (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T),
      (∀ x : Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T), P x a = P x b) → a = b)
    (F : Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) → Lp W r (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) (hcF : Continuous F)
    (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T (N j)) atTop (𝓝 0))
    (un : ℕ → Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) (bn : ℕ → Lp W r (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (u : Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) (b : Lp W r (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hu : ∀ L : StrongDual ℝ (Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)),
      Tendsto (fun j => L (un j)) atTop (𝓝 (L u)))
    (hb : ∀ L : StrongDual ℝ (Lp W r (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)),
      Tendsto (fun j => L (bn j)) atTop (𝓝 (L b))) :
    let vN : Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) → ℕ → Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
      fun v j => PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT (hN j) v;
    let cN : Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) → ℕ → Lp W r (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
      fun v j => PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hr hT (hN j) (F (vN v j));
    (∀ v j, 0 ≤ P (un j-vN v j) (bn j-cN v j)) →
    limsup (fun j => ((P (un j) (bn j) : ℝ) : EReal)) atTop ≤
      ((P u b : ℝ) : EReal) → b = F u := by
  intro vN cN hm hlim
  have hv (v : Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) : Tendsto (vN v) atTop (𝓝 v) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_uniformTimeAverageProfile_tendsto hq hT N hN hmesh v).2
  have hcv (v : Lp V q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) : Tendsto (cN v) atTop (𝓝 (F v)) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averageLp_tendsto_varying hr hT N hN hmesh
      (fun j => F (vN v j)) (F v) ((hcF.tendsto v).comp (hv v))
  have hdiag (eps : ℝ) (heps : 0 < eps) :
      ∀ᶠ j in atTop, P (un j) (bn j) ≤ P u b+eps := by
    have hlt : ((P u b : ℝ) : EReal) < ((P u b+eps : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ heps)
    filter_upwards [Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hlt)] with j hj
    exact (EReal.coe_lt_coe_iff.mp hj).le
  have hvi := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averaged_minty_variational P F un bn u b vN cN hu hb hv hcv hm hdiag
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_minty_of_variational P hinj F hcF u b hvi).2.2

end Wiener.Resolutivity.Obstacle
end
