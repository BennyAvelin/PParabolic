/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactCrossStart
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
import PParabolic.Capacity.IntrinsicScaling
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Capacity

/-- Moving the zero-data start before the compact source preserves the
actual finite-cylinder capacitary Riesz mass. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_capacity_cross_start {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (b₀ : ℝ) (hbb : b₀ ≤ d.bottom) :
    let d₀ : PParabolic.CapacityDatum n := { d with
      bottom := b₀
      bottom_lt_top := hbb.trans_lt d.bottom_lt_top
      subset := by
        intro z hz
        have h := d.subset hz
        exact ⟨h.1,hbb.trans_lt h.2.1,h.2.2⟩ }
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₀)
        (Subtype.val ⁻¹' d₀.compactSet) =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) := by
  classical
  dsimp only
  let d₀ : PParabolic.CapacityDatum n := { d with
    bottom := b₀
    bottom_lt_top := hbb.trans_lt d.bottom_lt_top
    subset := by
      intro z hz
      have h := d.subset hz
      exact ⟨h.1,hbb.trans_lt h.2.1,h.2.2⟩ }
  let U := PParabolic.Capacity.continuation d₀
  let V := PParabolic.Capacity.continuation d
  let P₀ : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d₀.radius d₀.bottom (PParabolic.Capacity.obstacle d₀) z).toReal
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hV : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hVU : V ⊆ U := by
    intro z hz
    exact ⟨hz.1,hbb.trans_lt hz.2⟩
  have hKV : d.compactSet ⊆ V := by
    intro z hz
    have h := d.subset hz
    exact ⟨h.1,h.2.1⟩
  have hEq : EqOn P P₀ V := by
    intro z hz
    have h := PParabolic.Capacity.Internal.Capacity.compact_potential_cross_start hn p hp d b₀ hbb z hz
    exact (congrArg EReal.toReal h).symm
  have hAE : P =ᵐ[volume.restrict V] P₀ := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hEq hz
  obtain ⟨hP₀weak,_hP₀bounds,⟨μ₀,hμ₀loc,hμ₀reg,⟨G₀,hG₀,hμ₀rep⟩,_hμ₀supp⟩,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d₀
  obtain ⟨_hPweak,_hPbounds,⟨μ,hμloc,hμreg,⟨G,hG,hμrep⟩,_hμsupp⟩,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d
  let : IsLocallyFiniteMeasure μ₀ := hμ₀loc
  have hG₀V : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V P₀ G := by
    refine ⟨hG.1, ?_⟩
    intro D hD a c hac hc hsub
    have hC : PParabolic.spaceTimeCylinder D a c ⊆ V := fun z hz => hsub (subset_closure hz)
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict V := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono hC le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hc hsub)) (ae_mono hmeasure hAE) EventuallyEq.rfl)
  have hrep₀ (φ : PParabolic.Analysis.smoothTestSubmodule V) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₀ G φ) (volume.restrict V) ∧
      (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₀ G φ z) = ∫ z : V, φ.val z.val ∂μ := by
    have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ =ᵐ[volume.restrict V] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₀ G φ := by
      filter_upwards [hAE] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    exact ⟨(hμrep φ).1.congr he, (integral_congr_ae he.symm).trans (hμrep φ).2⟩
  have hlink := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U V hU hV hVU P₀ hP₀weak
    G₀ hG₀ μ₀ (fun φ => (hμ₀rep φ).2) μ hμloc hμreg G hG₀V hrep₀ d.compactSet hKV
  have hcap₀ := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp d₀ μ₀ hμ₀loc hμ₀reg ⟨G₀,hG₀,hμ₀rep⟩
  have hcap := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp d μ hμloc hμreg ⟨G,hG,hμrep⟩
  exact hcap₀.trans (hlink.symm.trans hcap.symm)

end Wiener.Capacity
