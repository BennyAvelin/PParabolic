/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.LocalSourceBounds
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Spatial translation preserves the restricted product integrals and their
spatial-slice essential suprema, while translating the actual cutoff derivatives
and truncation gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translation_energy_identities {n : ℕ}
    (x₀ : PParabolic.Space n) (D : Set (PParabolic.Space n)) (hD : MeasurableSet D) (a b : ℝ)
    (ζ u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (k : ℝ) :
    MeasurePreserving (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x => x₀+x) ⁻¹' D) a b) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
      (∫⁻ z, f (x₀ + z.1, z.2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x => x₀+x) ⁻¹' D) a b) =
      ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
      essSup (fun t => ∫⁻ x in ((fun x => x₀+x) ⁻¹' D), f (x₀+x,t))
        (volume.restrict (Ioo a b)) =
      essSup (fun t => ∫⁻ x in D, f (x,t)) (volume.restrict (Ioo a b))) ∧
    (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => ζ (x₀+y.1,y.2)) z =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x₀+z.1,z.2) ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => ζ (x₀+y.1,y.2)) z =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (x₀+z.1,z.2) ∧
      ((fun y => if (fun w => u (x₀+w.1,w.2)) y < k then
        -(fun w => G (x₀+w.1,w.2)) y else 0) z) =
      (fun y => if u y < k then -G y else 0) (x₀+z.1,z.2)) := by
  have hspace : MeasurePreserving (fun x : PParabolic.Space n => x₀+x)
      (volume.restrict ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D)) (volume.restrict D) :=
    (measurePreserving_add_left (volume : Measure (PParabolic.Space n)) x₀).restrict_preimage hD
  have hemb : MeasurableEmbedding (fun x : PParabolic.Space n => x₀+x) :=
    (Homeomorph.addLeft x₀).measurableEmbedding
  have hprod := hspace.prod (MeasurePreserving.id (volume.restrict (Ioo a b)))
  have hpemb : MeasurableEmbedding (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) :=
    hemb.prodMap (MeasurableEquiv.refl ℝ).measurableEmbedding
  refine ⟨hprod, ?_, ?_, ?_⟩
  · intro f
    exact hprod.lintegral_comp_emb hpemb f
  · intro f
    apply essSup_congr_ae
    filter_upwards [] with t
    exact hspace.lintegral_comp_emb hemb (fun x => f (x,t))
  · intro z
    have hadd : (fun y : PParabolic.Space n × ℝ => ζ (x₀+y.1,y.2)) =
        (fun y => ζ (y+(x₀,0))) := by
      funext y
      congr 1
      apply Prod.ext <;> simp [add_comm]
    rw [hadd]
    have hz : z+(x₀,0) = (x₀+z.1,z.2) := by
      apply Prod.ext <;> simp [add_comm]
    constructor
    · change fderiv ℝ (fun y => ζ (y+(x₀,0))) z (0,1) = _
      rw [fderiv_comp_add_right]
      simp [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hz]
    · constructor
      · apply PiLp.ext
        intro i
        change fderiv ℝ (fun y => ζ (y+(x₀,0))) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
        rw [fderiv_comp_add_right]
        simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hz]
      · rfl
end Wiener.LocalEnergy.Weak
