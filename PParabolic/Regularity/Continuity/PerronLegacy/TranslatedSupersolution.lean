/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PerronLegacy.TranslationIntegrals
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section
namespace Wiener.Resolutivity.Perron
open Set MeasureTheory Wiener LocalEnergy.Weak
open scoped ENNReal NNReal

/-- The lower-truncation estimate for raw pairs.

It is independent of the exponent of the cutoff
and of the cylinder and cutoff conditions for the energy estimate.
-/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Perron.perron_dr11_translation (p : PParabolic.Exponent) :
    (∀ {n : ℕ}, (_hn : 1 ≤ n) →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p U u G →
        ∀ (x₀ : PParabolic.Space n),
        let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀,0)+z
        IsOpen (T ⁻¹' U) ∧
          PParabolic.IsWeakSupersolutionWith p (T ⁻¹' U) (u ∘ T) (G ∘ T)) ∧
    (∀ (q : ℝ), max p.val 2 ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, (_hn : 1 ≤ n) →
        ∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
          (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p U u G →
          ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
          ({x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U) →
          ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L ζ →
          (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) →
          (∀ t ∈ Icc a b,
            tsupport (fun x => ζ (x,t)) ⊆
              closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R}) →
          (∀ x, ζ (x,a) = 0) →
          let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
          let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀,0)+z
          let ζ' := ζ ∘ T
          MeasurePreserving (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2))
            (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x => x₀+x) ⁻¹' D) a b) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
          (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
            (∫⁻ z, f (x₀+z.1,z.2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x => x₀+x) ⁻¹' D) a b) =
              ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
          (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
            essSup (fun t => ∫⁻ x in ((fun x => x₀+x) ⁻¹' D), f (x₀+x,t))
              (volume.restrict (Ioo a b)) =
            essSup (fun t => ∫⁻ x in D, f (x,t)) (volume.restrict (Ioo a b))) ∧
          (∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (T z) ∧
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (T z) ∧
            (if (u ∘ T) z < k then -(G ∘ T) z else 0) =
              (fun y => if u y < k then -G y else 0) (T z)) ∧
          let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
            ((max (k-u y) 0)^p.val*ζ y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val +
              (max (k-u y) 0)^2*ζ y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
          essSup (fun t => ∫⁻ x in D,
            ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
              (volume.restrict (Ioo a b)) +
            (∫⁻ y, ENNReal.ofReal
              (ζ y^q*‖if u y < k then -G y else 0‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ ENNReal.ofReal C*rhs) := by
  constructor
  · intro n _hn U hU u G hu x₀
    let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀,0)+z
    have hT : Continuous T := by
      dsimp [T]
      fun_prop
    refine ⟨hU.preimage hT, ?_⟩
    exact (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hu) (x₀,0))
  · intro q hq
    obtain ⟨C, hC, htranslated⟩ := PParabolic.Regularity.Internal.Resolutivity.Perron.perron_translation_integrals p q hq
    refine ⟨C, hC, ?_⟩
    intro n _hn U hU u G hu x₀ R a b k hR hab hQ ζ L hζ hζ01 hs hbottom
    rcases htranslated (n := n) U hU u G hu x₀ R a b k hR hab hQ ζ L hζ hζ01 hs hbottom with
      ⟨_hopen, _hraw, hmp, hlintegral, hesssup, hderiv, henergy⟩
    exact ⟨hmp, hlintegral, hesssup, hderiv, henergy⟩

end Wiener.Resolutivity.Perron
end
