/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- AKP Definition 2.6, infinite-time clause, with the smooth-test formula
for the dual norm from Section 2.3. No finite-time intrinsic normalization.
Competitors may extend before b; dual tests are supported strictly after b. -/
def variationalCapacity {n : ℕ} (p : Exponent) (_hp : 2 < p.val)
    (D : ReferenceDomain n) (b : ℝ) (K : Set (Space n × ℝ))
    (_hK : IsCompact K) (_hKU : K ⊆ continuation D b) : ℝ≥0∞ :=
  ⨅ φ : {f : Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ D.carrier ×ˢ (univ : Set ℝ) ∧
      ∀ z ∈ continuation D b, K.indicator (fun _ => (1 : ℝ)) z ≤ f z},
    (∫⁻ z in continuation D b,
      ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
    (⨆ ψ : {f : Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ continuation D b ∧
        (∫⁻ z in continuation D b,
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in continuation D b,
        φ.val z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^ p.dual.val

end PParabolic.GeneralReference
