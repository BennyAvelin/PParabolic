/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
public import PParabolic.Capacity.IntrinsicScaling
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

/-- Equal compact potentials on an open neighborhood of the source have equal
source masses in their respective reference cylinders. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_locality {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d₁ d₂ : PParabolic.CapacityDatum n) (hK : d₁.compactSet = d₂.compactSet)
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (hO₁ : O ⊆ PParabolic.Capacity.continuation d₁) (hO₂ : O ⊆ PParabolic.Capacity.continuation d₂)
    (hKO : d₁.compactSet ⊆ O)
    (hEq : (fun z => (PParabolic.balayage p d₁.radius d₁.bottom (PParabolic.Capacity.obstacle d₁) z).toReal) =ᵐ[volume.restrict O]
      (fun z => (PParabolic.balayage p d₂.radius d₂.bottom (PParabolic.Capacity.obstacle d₂) z).toReal)) :
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
        (Subtype.val ⁻¹' d₁.compactSet) =
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₂)
        (Subtype.val ⁻¹' d₂.compactSet) := by
  classical
  let U₁ := PParabolic.Capacity.continuation d₁
  let U₂ := PParabolic.Capacity.continuation d₂
  let P₁ : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d₁.radius d₁.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
  let P₂ : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d₂.radius d₂.bottom (PParabolic.Capacity.obstacle d₂) z).toReal
  have hU₁ : IsOpen U₁ := (PParabolic.Analysis.isOpen_euclideanBall d₁.radius).prod isOpen_Ioi
  have hU₂ : IsOpen U₂ := (PParabolic.Analysis.isOpen_euclideanBall d₂.radius).prod isOpen_Ioi
  obtain ⟨hP₁,_hb₁,⟨μ₁,hμ₁loc,hμ₁reg,⟨G₁,hG₁,hμ₁rep⟩,_hs₁⟩,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d₁
  obtain ⟨hP₂,_hb₂,⟨μ₂,hμ₂loc,hμ₂reg,⟨G₂,hG₂,hμ₂rep⟩,_hs₂⟩,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d₂
  let : IsLocallyFiniteMeasure μ₁ := hμ₁loc
  let : IsLocallyFiniteMeasure μ₂ := hμ₂loc
  have hP₁O := PParabolic.IsWeakSupersolution.restrict_open p U₁ O hU₁ hO hO₁ P₁ hP₁
  obtain ⟨μO,hμO,_huniq⟩ := PParabolic.existsUnique_rieszMeasure p O hO P₁ hP₁O
  obtain ⟨hμOloc,hμOreg,GO,hGO,hμOrep⟩ := hμO
  have hGO₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p O P₂ GO := by
    refine ⟨hGO.1, ?_⟩
    intro D hD a c hac hc hsub
    have hC : PParabolic.spaceTimeCylinder D a c ⊆ O := fun z hz => hsub (subset_closure hz)
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict O := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono hC le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hGO.2 D hD a c hac hc hsub)) (ae_mono hmeasure hEq) EventuallyEq.rfl)
  have hμOrep₂ (φ : PParabolic.Analysis.smoothTestSubmodule O) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₂ GO φ) (volume.restrict O) ∧
      (∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₂ GO φ z) = ∫ z : O, φ.val z.val ∂μO := by
    have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₁ GO φ =ᵐ[volume.restrict O] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₂ GO φ := by
      filter_upwards [hEq] with z hz
      change P₁ z = P₂ z at hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    exact ⟨(hμOrep φ).1.congr he, (integral_congr_ae he.symm).trans (hμOrep φ).2⟩
  have hlink₁ := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U₁ O hU₁ hO hO₁ P₁ hP₁
    G₁ hG₁ μ₁ (fun φ => (hμ₁rep φ).2) μO hμOloc hμOreg GO hGO hμOrep d₁.compactSet hKO
  have hlink₂ := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U₂ O hU₂ hO hO₂ P₂ hP₂
    G₂ hG₂ μ₂ (fun φ => (hμ₂rep φ).2) μO hμOloc hμOreg GO hGO₂ hμOrep₂ d₁.compactSet hKO
  have hcap₁ := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp d₁ μ₁ hμ₁loc hμ₁reg ⟨G₁,hG₁,hμ₁rep⟩
  have hcap₂ := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp d₂ μ₂ hμ₂loc hμ₂reg ⟨G₂,hG₂,hμ₂rep⟩
  calc
    _ = μ₁ (Subtype.val ⁻¹' d₁.compactSet) := hcap₁
    _ = μO (Subtype.val ⁻¹' d₁.compactSet) := hlink₁.symm
    _ = μ₂ (Subtype.val ⁻¹' d₁.compactSet) := hlink₂
    _ = μ₂ (Subtype.val ⁻¹' d₂.compactSet) := by rw [hK]
    _ = _ := hcap₂.symm

end Wiener.Capacity
