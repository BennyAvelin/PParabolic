-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Regularity.Moser.Singular.Exponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import PParabolic.Regularity.Singular.Smoothing.SingularInitialSmoothing.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set Filter MeasureTheory
open scoped Topology

/-- Singular smoothing from initial mass on a ball centred at the origin. -/
theorem PParabolic.singular_initial_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (u₀ : PParabolic.Space n → ℝ),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D 0 T u g →
        (∀ y ∈ D ×ˢ Ioc (0 : ℝ) T, 0 ≤ u y) →
        ContinuousOn u (D ×ˢ Ioc (0 : ℝ) T) →
        Integrable u₀ (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => u (x,t) - u₀ x) 1 (volume.restrict D))
          (𝓝[Ioo (0 : ℝ) T] 0) (𝓝 0) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (θ * R),
          u (x,T) ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ z in D, u₀ z) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierD.singular_initial_smoothing (hθ1 := hθ1) (hθ0 := hθ0) (hpHigh := hpHigh) (hpLow := hpLow) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
-- FROZEN_ANCHOR_SUFFIX_END
