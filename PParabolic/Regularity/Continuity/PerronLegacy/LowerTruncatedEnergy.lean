/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PerronLegacy.TranslatedSupersolution
public import PParabolic.Equation.Weak.TruncatedEnergySteps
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

/-- For `max p.val 2 ≤ q` (`hq`), a weak supersolution (`hu`) on an open set has
the strict-mask weak gradient for each lower truncation. For every source
cylinder and cutoff satisfying the stated support and boundary conditions,
the lower truncation energy estimate holds. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Perron.perron_d61_lower_truncated_energy (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p U u G →
        ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
          ({x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U) →
          ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L ζ →
            (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) →
            (∀ t ∈ Icc a b,
              tsupport (fun x => ζ (x,t)) ⊆
                closure {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R}) →
            (∀ x, ζ (x,a) = 0) →
            let D : Set (PParabolic.Space n) := {x | ∀ i, |x i - x₀ i| < R}
            let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
              ((max (k-u y) 0)^p.val*ζ y^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val +
                (max (k-u y) 0)^2*ζ y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
            PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U
              (fun y => max (k-u y) 0)
              (fun y => if u y < k then -G y else 0) ∧
            essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
                (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
                (volume.restrict (Ioo a b)) +
              (∫⁻ y, ENNReal.ofReal
                (ζ y^q*‖if u y < k then -G y else 0‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ ENNReal.ofReal C*rhs := by
  obtain ⟨C, hC, htranslated⟩ := (PParabolic.Regularity.Internal.Resolutivity.Perron.perron_dr11_translation p).2 q hq
  refine ⟨C, hC, ?_⟩
  intro n hn U hU u G hu x₀ R a b k hR hab hQ ζ L hζ hζ01 hs hb
  have hgradient : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U
      (fun y => max (k-u y) 0)
      (fun y => if u y < k then -G y else 0) :=
    hu.1.lower_positivePart k
  have htranslatedEstimate := htranslated (n := n) hn U hU u G hu
    x₀ R a b k hR hab hQ ζ L hζ hζ01 hs hb
  rcases htranslatedEstimate with ⟨_, _, _, _, henergy⟩
  exact ⟨hgradient, henergy⟩

end Wiener.Resolutivity.Perron
end
