/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

public import PParabolic.Analysis.Brouwer.SmoothNoRetraction
public import PParabolic.Analysis.Brouwer.BoundaryCorrection
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.Brouwer
end Wiener.Analysis.Brouwer


public section

open scoped ContDiff

open Set Metric MeasureTheory

namespace Wiener.Analysis.Brouwer

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.not_continuous_retraction (n : ℕ) (hn : 0 < n)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hr : ContinuousOn r (closedBall 0 1))
    (hs : Set.MapsTo r (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (sphere 0 1))
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) : False := by
  obtain ⟨q, U, hU, hBU, hq, hqs, hqfix⟩ :=
    PParabolic.Analysis.Internal.Analysis.Brouwer.exists_smooth_retraction_of_continuous_retraction n r hr hs hfix
  exact PParabolic.Analysis.Internal.Analysis.Brouwer.not_smooth_retraction n hn q U hU hBU hq hqs hqfix

end Wiener.Analysis.Brouwer
