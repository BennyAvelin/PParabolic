module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolSelected
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.LegacyInputs
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LandedFlux
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LandedTime
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
open PParabolic.Obstacle.Internal.Resolutivity.Obstacle
open PParabolic.Existence.Internal.Resolutivity.Obstacle
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_facts {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ULimit t = c14RegSolTimeInclusion d lim.u t) ∧
    (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      c14RegSolTimePairing d lim.du v φ = -c14RegSolStatePairing d lim.u v φ) ∧
    (∀ᵐ y ∂cDataProductMeasure d, d.psiExtension y ≤ maps.P lim.u y) ∧
    (∀ᵐ y ∂cDataProductMeasure d, 0 ≤ lim.mu y ∧ lim.mu y ≤ cDataEulerCoefficient d y) := by
  have h := selected.c11_body
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_equation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    (lim.xi =ᵐ[cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))) ∧
    c14RegSolEquationLhs d maps.G lim.u lim.du = c14RegSolEquationRhs d maps.P lim.mu := by
  have h := c14_source_flux_equation d maps.P maps.G
    sections.value_sections.holds sections.gradient_sections.holds
    (fun k => selected.source.epsilon (lim.subseq k))
    (fun k => selected.source.epsilon_pos (lim.subseq k))
    (selected.source.epsilon_tendsto_zero.comp selected.c11_body.1.tendsto_atTop)
    (fun k => lim.uSource (lim.subseq k)) (fun k => lim.duSource (lim.subseq k))
    (fun k => lim.USource (lim.subseq k)) (fun k => lim.xiSource (lim.subseq k))
    (fun k => lim.muSource (lim.subseq k)) lim.u lim.du ULimit lim.xi lim.mu
    (fun k => selected.source.source_flux (lim.subseq k))
    (fun k => selected.source.source_reaction (lim.subseq k))
    (fun k => selected.source.source_c7 (lim.subseq k))
    (c30_source_legacy_conditions d maps sections lim ULimit selected)
  exact ⟨h.1, funext h.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_terminal_pairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    ∀ k : ℕ,
      (∫ t, lim.duSource (lim.subseq k) t ((lim.uSource (lim.subseq k) - lim.u).1 t)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖lim.USource (lim.subseq k) d.T - ULimit d.T‖ ^ 2 +
        ∫ t, lim.du t ((lim.uSource (lim.subseq k) - lim.u).1 t)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  exact c14_landed_time_identity d maps.P maps.G
    sections.value_sections.holds sections.gradient_sections.holds
    (fun k => selected.source.epsilon (lim.subseq k))
    (fun k => selected.source.epsilon_pos (lim.subseq k))
    (selected.source.epsilon_tendsto_zero.comp selected.c11_body.1.tendsto_atTop)
    (fun k => lim.uSource (lim.subseq k)) (fun k => lim.duSource (lim.subseq k))
    (fun k => lim.USource (lim.subseq k)) (fun k => lim.xiSource (lim.subseq k))
    (fun k => lim.muSource (lim.subseq k)) lim.u lim.du ULimit lim.xi lim.mu
    (fun k => selected.source.source_flux (lim.subseq k))
    (fun k => selected.source.source_reaction (lim.subseq k))
    (fun k => selected.source.source_c7 (lim.subseq k))
    (c30_source_legacy_conditions d maps sections lim ULimit selected)

end Wiener.Resolutivity.Obstacle
end
