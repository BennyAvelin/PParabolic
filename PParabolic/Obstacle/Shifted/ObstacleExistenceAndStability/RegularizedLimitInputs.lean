/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.LegacyInputs
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LandedParent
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
/-- Apply the regularized-solution result to the selected source objects. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c14_source_input {p : PParabolic.Exponent} {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input d maps lim := by
  have hLegacy := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_source_legacy_conditions d maps sections lim ULimit selected
  have hs := selected.c11_body.1
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_bounded_contact_reaction d maps.P maps.G
    sections.value_sections.holds sections.gradient_sections.holds
    (fun k => selected.source.epsilon (lim.subseq k))
    (fun k => selected.source.epsilon_pos (lim.subseq k))
    (selected.source.epsilon_tendsto_zero.comp hs.tendsto_atTop)
    (fun k => lim.uSource (lim.subseq k)) (fun k => lim.duSource (lim.subseq k))
    (fun k => lim.USource (lim.subseq k)) (fun k => lim.xiSource (lim.subseq k))
    (fun k => lim.muSource (lim.subseq k)) lim.u lim.du ULimit lim.xi lim.mu
    (fun k => selected.source.source_flux (lim.subseq k))
    (fun k => selected.source.source_reaction (lim.subseq k))
    (fun k => selected.source.source_c7 (lim.subseq k)) hLegacy
  obtain ⟨hc, hz, ha, hd, ho, hb, heq, hcon⟩ := h
  exact ⟨⟨ULimit, hc, hz, ha, hd⟩, ho, hb, heq, hcon⟩
end Wiener.Resolutivity.Obstacle
end
