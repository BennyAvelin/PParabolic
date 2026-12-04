/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2GradientXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2GradientXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2GradientXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2GradientXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_gradient_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hGmap : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        Gmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (u : d.X) : Gmap u = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u := by
  let e := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d
  have he : ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (e f t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        fun x => f (x,t) := by
    dsimp [e, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv]
    exact Classical.choose_spec ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv_existsUnique d).exists)
  have hGSection : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (e (Gmap u) t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        fun x => (u.val t).val.fst.val.snd x := by
    filter_upwards [he (Gmap u), hGmap u] with t heGt hGt
    filter_upwards [heGt, hGt] with x hxG hxMap
    calc
      (e (Gmap u) t : PParabolic.Space n → PParabolic.HilbertVec n) x = Gmap u (x,t) := hxG
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x := hxMap
      _ = (u.val t).val.fst.val.snd x := by
        exact congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (u.val t))
  have hProductSection := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct_spec d u).1
  apply e.injective
  apply Lp.ext
  filter_upwards [hGSection, hProductSection] with t hGt hPt
  apply Lp.ext
  exact hGt.trans hPt.symm

end Wiener.Resolutivity.Obstacle
end
