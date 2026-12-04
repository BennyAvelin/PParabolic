/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.TranslatedLowerTruncationEnergy
namespace Wiener
end Wiener


public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Wiener

/-- Assuming `hu` is a raw weak supersolution and the cutoff satisfies the
stated bounds and support conditions, the centered energy estimate holds for
the translated pair. -/
private theorem dr1_step1_claim1 (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (hu : PParabolic.IsWeakSupersolutionWith p U u G) →
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
      {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
      LipschitzWith L ζ →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x, t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R}) →
      (∀ x, ζ (x, a) = 0) →
      let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀ + z.1, z.2)
      let u' : PParabolic.Space n × ℝ → ℝ := fun z => u (τ z)
      let G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (τ z)
      let ζ' : PParabolic.Space n × ℝ → ℝ := fun z => ζ (τ z)
      PParabolic.IsWeakSupersolutionWith p (τ ⁻¹' U) u' G' ∧
        (essSup (fun t => ∫⁻ x in D₀,
            ENNReal.ofReal (ζ' (x, t)^q * (max (k - u' (x, t)) 0)^2))
            (volume.restrict (Ioo a b)) +
          ∫⁻ z, ENNReal.ofReal
            (ζ' z^q * ‖if u' z < k then -G' z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b ≤
          ENNReal.ofReal C *
            ∫⁻ z, ENNReal.ofReal
              ((max (k - u' z) 0)^p.val * ζ' z^(q - p.val) *
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z‖^p.val +
                (max (k - u' z) 0)^2 * ζ' z^(q - 1) *
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) := by
  obtain ⟨C, hC, hmain⟩ := PParabolic.Regularity.Internal.dr1_1_translated_energy_composition p q hq
  refine ⟨C, hC, ?_⟩
  intro n hn U hU u G hraw x₀ R a b k hR hab hQ ζ L hζ hζ01 hζsupp hζbottom
  have h := hmain n hn U hU u G hraw x₀ R a b k hR hab hQ
    ζ L hζ hζ01 hζsupp hζbottom
  exact ⟨h.1, h.2.2.2.1⟩

/-- The derivative, conditional-gradient, and extended-integral transport
identities move the centered estimate back to the original cube. -/
private theorem dr1_step1_claim2 {n : ℕ} (x₀ : PParabolic.Space n) (D : Set (PParabolic.Space n))
    (hD : MeasurableSet D) (a b : ℝ) (ζ u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (k : ℝ) (L : ℝ≥0)
    (hζ : LipschitzWith L ζ) :
    (MeasurePreserving (fun z : PParabolic.Space n × ℝ => (x₀ + z.1, z.2))
      (volume : Measure (PParabolic.Space n × ℝ)) volume ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), DifferentiableAt ℝ ζ z) ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        DifferentiableAt ℝ (fun y => ζ (x₀ + y.1, y.2)) z) ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun y => ζ (x₀ + y.1, y.2)) z =
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x₀ + z.1, z.2) ∧
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (fun y => ζ (x₀ + y.1, y.2)) z =
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (x₀ + z.1, z.2) ∧
        (fun y => if (fun w => u (x₀ + w.1, w.2)) y < k then
          -(fun w => G (x₀ + w.1, w.2)) y else 0) z =
          (fun y => if u y < k then -G y else 0) (x₀ + z.1, z.2))) ∧
    (MeasurePreserving (fun z : PParabolic.Space n × ℝ => (x₀ + z.1, z.2))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        ((fun x : PParabolic.Space n => x₀ + x) ⁻¹' D) a b)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∀ (f : PParabolic.Space n × ℝ → ℝ≥0∞) (t : ℝ), t ∈ Ioo a b →
        (∫⁻ x in ((fun x : PParabolic.Space n => x₀ + x) ⁻¹' D),
          f (x₀ + x, t) ∂volume) = ∫⁻ x in D, f (x, t) ∂volume) ∧
      (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
        (∫⁻ z, f (x₀ + z.1, z.2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            ((fun x : PParabolic.Space n => x₀ + x) ⁻¹' D) a b) =
        ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
        essSup (fun t => ∫⁻ x in ((fun x : PParabolic.Space n => x₀ + x) ⁻¹' D),
          f (x₀ + x, t)) (volume.restrict (Ioo a b)) =
        essSup (fun t => ∫⁻ x in D, f (x, t))
          (volume.restrict (Ioo a b)))) := by
  exact ⟨
    PParabolic.Regularity.Internal.dr1_1_derivative_and_truncation_translation_identities
      x₀ D hD a b ζ u G k L hζ,
    PParabolic.Regularity.Internal.dr1_1_integral_translation_identities x₀ D hD a b ζ u G k⟩

/-- For a raw weak supersolution and an admissible cutoff, the lower-truncation
energy estimate holds with a constant fixed before the dimension and source
data; the gradient clause gives the local weak gradient from the
almost-everywhere truncation identity. -/
theorem _root_.PParabolic.Regularity.Internal.dr1_lower_truncation_energy (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
      {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
      LipschitzWith L ζ →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x, t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R}) →
      (∀ x, ζ (x, a) = 0) →
      (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
        ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ U →
          ∀ᵐ t ∂volume.restrict (Ioo c d),
            PParabolic.FunctionSpaces.HasWeakGradientOn D
              (fun x => max (k - u (x, t)) 0)
              (fun x i => if u (x, t) < k then -G (x, t) i else 0)) ∧
      (let D : Set (PParabolic.Space n) :=
        {x | ∀ i, |x i - x₀ i| < R};
       (essSup (fun t => ∫⁻ x in D,
          ENNReal.ofReal (ζ (x, t)^q * (max (k - u (x, t)) 0)^2))
          (volume.restrict (Ioo a b)) +
        ∫⁻ z, ENNReal.ofReal
          (ζ z^q * ‖if u z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
        ENNReal.ofReal C *
          ∫⁻ z, ENNReal.ofReal
            ((max (k - u z) 0)^p.val * ζ z^(q - p.val) *
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
              (max (k - u z) 0)^2 * ζ z^(q - 1) *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  obtain ⟨C, hC, hsource⟩ := PParabolic.Regularity.Internal.dr1_1_translated_energy_composition p q hq
  refine ⟨C, hC, ?_⟩
  intro n hn U hU u G hraw x₀ R a b k hR hab hQ ζ L hζ hζ01 hζsupp hζbottom
  have h := hsource n hn U hU u G hraw x₀ R a b k hR hab hQ
    ζ L hζ hζ01 hζsupp hζbottom
  exact ⟨h.2.1, h.2.2.2.2.2.2⟩

/-- Compose the centered estimate, derivative identifications, and transports on the
original source data, retaining one fixed constant throughout. -/
private theorem dr1_step1 (p : PParabolic.Exponent) (q : ℝ) (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (hu : PParabolic.IsWeakSupersolutionWith p U u G) →
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
      {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
      (hζ : LipschitzWith L ζ) →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x, t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R}) →
      (∀ x, ζ (x, a) = 0) →
      let D₁ : Set (PParabolic.Space n) := {x | ∀ i, |x i - x₀ i| < R}
      let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀ + z.1, z.2)
      let u' : PParabolic.Space n × ℝ → ℝ := fun z => u (τ z)
      let G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (τ z)
      let ζ' : PParabolic.Space n × ℝ → ℝ := fun z => ζ (τ z)
      (PParabolic.IsWeakSupersolutionWith p (τ ⁻¹' U) u' G' ∧
       (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
         ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ U →
           ∀ᵐ t ∂volume.restrict (Ioo c d),
             PParabolic.FunctionSpaces.HasWeakGradientOn D
               (fun x => max (k - u (x, t)) 0)
               (fun x i => if u (x, t) < k then -G (x, t) i else 0)) ∧
       (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
         ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ τ ⁻¹' U →
           ∀ᵐ t ∂volume.restrict (Ioo c d),
             PParabolic.FunctionSpaces.HasWeakGradientOn D
               (fun x => max (k - u' (x, t)) 0)
               (fun x i => if u' (x, t) < k then -G' (x, t) i else 0)) ∧
       ((essSup (fun t => ∫⁻ x in D₀,
           ENNReal.ofReal (ζ' (x, t)^q * (max (k - u' (x, t)) 0)^2))
           (volume.restrict (Ioo a b)) +
         (∫⁻ z, ENNReal.ofReal
           (ζ' z^q * ‖if u' z < k then -G' z else 0‖^p.val)
           ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) ≤
         ENNReal.ofReal C *
           (∫⁻ z, ENNReal.ofReal
             ((max (k - u' z) 0)^p.val * ζ' z^(q - p.val) *
                 ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z‖^p.val +
               (max (k - u' z) 0)^2 * ζ' z^(q - 1) *
                 |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z|)
             ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) ∧
        ((essSup (fun t => ∫⁻ x in D₀,
            ENNReal.ofReal (ζ' (x, t)^q * (max (k - u' (x, t)) 0)^2))
            (volume.restrict (Ioo a b)) +
          (∫⁻ z, ENNReal.ofReal
            (ζ' z^q * ‖if u' z < k then -G' z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
          (essSup (fun t => ∫⁻ x in D₁,
            ENNReal.ofReal (ζ (x, t)^q * (max (k - u (x, t)) 0)^2))
            (volume.restrict (Ioo a b)) +
          (∫⁻ z, ENNReal.ofReal
            (ζ z^q * ‖if u z < k then -G z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) ∧
         (ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k - u' z) 0)^p.val * ζ' z^(q - p.val) *
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z‖^p.val +
                (max (k - u' z) 0)^2 * ζ' z^(q - 1) *
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
          ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k - u z) 0)^p.val * ζ z^(q - p.val) *
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                (max (k - u z) 0)^2 * ζ z^(q - 1) *
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ∧
          ((essSup (fun t => ∫⁻ x in D₁,
              ENNReal.ofReal (ζ (x, t)^q * (max (k - u (x, t)) 0)^2))
              (volume.restrict (Ioo a b)) +
            (∫⁻ z, ENNReal.ofReal
              (ζ z^q * ‖if u z < k then -G z else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ≤
            ENNReal.ofReal C *
              (∫⁻ z, ENNReal.ofReal
                ((max (k - u z) 0)^p.val * ζ z^(q - p.val) *
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                  (max (k - u z) 0)^2 * ζ z^(q - 1) *
                    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b))))))))) ∧
      (MeasurePreserving τ (volume : Measure (PParabolic.Space n × ℝ)) volume ∧
       (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), DifferentiableAt ℝ ζ z) ∧
       (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
         DifferentiableAt ℝ (fun y => ζ (x₀ + y.1, y.2)) z) ∧
       (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
           (fun y => ζ (x₀ + y.1, y.2)) z =
           PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x₀ + z.1, z.2) ∧
         PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
           (fun y => ζ (x₀ + y.1, y.2)) z =
           PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (x₀ + z.1, z.2) ∧
         (fun y => if (fun w => u (x₀ + w.1, w.2)) y < k then
           -(fun w => G (x₀ + w.1, w.2)) y else 0) z =
           (fun y => if u y < k then -G y else 0) (x₀ + z.1, z.2))) ∧
       (MeasurePreserving τ
         (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
           ((fun x : PParabolic.Space n => x₀ + x) ⁻¹' D₁) a b)
         (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ∧
        (∀ (f : PParabolic.Space n × ℝ → ℝ≥0∞) (t : ℝ), t ∈ Ioo a b →
          (∫⁻ x in ((fun x : PParabolic.Space n => x₀ + x) ⁻¹' D₁),
            f (x₀ + x, t) ∂volume) = ∫⁻ x in D₁, f (x, t) ∂volume) ∧
        (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
          (∫⁻ z, f (x₀ + z.1, z.2)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
              ((fun x : PParabolic.Space n => x₀ + x) ⁻¹' D₁) a b) =
          ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ∧
        (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
          essSup (fun t => ∫⁻ x in ((fun x : PParabolic.Space n => x₀ + x) ⁻¹' D₁),
            f (x₀ + x, t)) (volume.restrict (Ioo a b)) =
          essSup (fun t => ∫⁻ x in D₁, f (x, t))
            (volume.restrict (Ioo a b)))) := by
  obtain ⟨C, hC, hmain⟩ := PParabolic.Regularity.Internal.dr1_1_translated_energy_composition p q hq
  refine ⟨C, hC, ?_⟩
  intro n _hn U hU u G hu x₀ R a b k hR hab hQ ζ L hζ hζ01 hζsupp hζbottom
  let D₁ : Set (PParabolic.Space n) := {x | ∀ i, |x i - x₀ i| < R}
  let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀ + z.1, z.2)
  let u' : PParabolic.Space n × ℝ → ℝ := fun z => u (τ z)
  let G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (τ z)
  let ζ' : PParabolic.Space n × ℝ → ℝ := fun z => ζ (τ z)
  have hfirst := hmain n _hn U hU u G hu x₀ R a b k hR hab hQ ζ L hζ hζ01 hζsupp hζbottom
  have hD₁open : IsOpen D₁ := by
    have heq : D₁ = ⋂ i : Fin n, {x : PParabolic.Space n | |x i - x₀ i| < R} := by
      ext x
      simp [D₁]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hD₁meas : MeasurableSet D₁ := hD₁open.measurableSet
  have hsecond := dr1_step1_claim2 x₀ D₁ hD₁meas a b ζ u G k L hζ
  exact ⟨hfirst, hsecond⟩

end Wiener
