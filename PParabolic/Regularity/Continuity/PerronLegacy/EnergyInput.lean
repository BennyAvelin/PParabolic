/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory Wiener
open scoped ENNReal NNReal
/-- The source lower-truncation estimate on a centered cube. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_centered_lower_truncated_energy (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u g →
      ∀ (R a b k : ℝ), 0 < R → a < b →
      (let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
       D ×ˢ Ioo a b ⊆ U →
       ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
       (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
       (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆ closure D) →
       (∀ x, zeta (x,a) = 0) →
       let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
         ((max (k-u y) 0)^p.val*zeta y^(q-p.val)*
           ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val +
          (max (k-u y) 0)^2*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)
             ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
       (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
          (zeta (x,t)^q*(max (k-u (x,t)) 0)^2))
         (volume.restrict (Ioo a b))) +
         (∫⁻ y, ENNReal.ofReal
           (zeta y^q*‖if u y < k then -g y else 0‖^p.val)
             ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ ENNReal.ofReal C*rhs) :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_truncated_energy_constant_extended_open_source p q hq
end Wiener.LocalEnergy.Weak
