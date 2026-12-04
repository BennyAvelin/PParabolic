-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.Necessity.ForcedDifference
public import PParabolic.Regularity.Degenerate.ForcedFlux.Decomposition
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicFlux
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Equation.Weak.Energy.ExistsForcedDifferenceGradientBound.Proof

public section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section

/-- Full difference flux; the constant precedes the domain and all data. -/
theorem PParabolic.exists_forcedDifference_gradient_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D)
      (hDomain : Bornology.IsBounded D ∨ D = Set.univ)
      (b c : ℝ) (hbc : b < c)
      (u v : PParabolic.Space n × ℝ → ℝ)
      (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c v Gv →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c,
        |u y| ≤ B ∧ |v y| ≤ B) →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b c),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ B) →
      (Bornology.IsBounded D → ∀ᵐ t ∂volume.restrict (Ioo b c),
        PParabolic.MemSobolevZero p D (fun x => u (x,t)-v (x,t))
          (fun x => Gu (x,t)-Gv (x,t))) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ u y-v y) →
      ∀ (f : PParabolic.Space n × ℝ → ℝ),
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ f y) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c),
        (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
        ∫ y, f y*φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) →
      Tendsto (fun t : ℝ =>
        eLpNorm (fun x => u (x,t)-v (x,t)) 2 (volume.restrict D))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 (0:ℝ≥0∞)) →
      let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c
      let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
      let lam := (n:ℝ)*(p.val-2)+p.val
      (∫⁻ y, ENNReal.ofReal (‖Gu y-Gv y‖^(p.val-1)) ∂μ) ≤
        ENNReal.ofReal (C*(c-b)^(1/lam)) * M^(1+(p.val-2)/lam) ∧
      (M ≠ ⊤ →
        Integrable f μ ∧ M.toReal = (∫ y, f y ∂μ) ∧
        Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1)) μ ∧
        (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂μ) ≤
          C*(c-b)^(1/lam)*M.toReal^(1+(p.val-2)/lam)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.exists_forcedDifference_gradient_bound (hp := hp) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
