/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PathQuotient
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropyGraph_NAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropyGraph_NS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropyGraph_CS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

/-- Both graph endpoint pairings are integrable for each positive time step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_endpoint_pairings_integrable {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (p : PParabolic.Exponent) (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hs : h < ρ)
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (R : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD)
    (hR : MemLp R p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) :
    Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
      Z hρ hh hs t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
    Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
      Z hρ hh hs t (R t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
  have hq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_path_quotient_memLp p (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z hρ hh hs
  exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hq (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hρ hw),
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hq hR⟩

end Wiener.Resolutivity.Dirichlet
end
