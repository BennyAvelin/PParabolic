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
public import PParabolic.Regularity.Upper.Continuous.Singular.InitialTrace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Proof module for `PParabolic.IsPParabolic.singular_smoothing_of_initial_trace`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

/-- `singular_smoothing_of_initial_trace`, (manuscript, `s:BIV-upper`): specialize the
arbitrary-centre left-limit estimate at the origin. -/
theorem PParabolic.Internal.TierD.singular_smoothing_of_initial_trace
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (z : PParabolic.Space n × ℝ → ℝ) (z₀ zT : PParabolic.Space n → ℝ),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D t₀ (t₀ + T)) z →
        (∀ y ∈ PParabolic.spaceTimeCylinder D t₀ (t₀ + T), 0 ≤ z y) →
        Integrable z₀ (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => z (x,t) - z₀ x) 1 (volume.restrict D))
          (𝓝[Ioo t₀ (t₀ + T)] t₀) (𝓝 0) →
        (∀ x ∈ D, Tendsto (fun t => z (x,t)) (𝓝[Ioo t₀ (t₀ + T)] (t₀ + T)) (𝓝 (zT x))) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (θ * R),
          zT x ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ y in D, z₀ y) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  obtain ⟨C, hC, hsmooth⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.exists_smoothing_constant_of_terminal_left_limit
      n hn p hpLow hpHigh θ hθ0 hθ1
  refine ⟨C, hC, ?_⟩
  intro t₀ R T hR hT z z₀ zT
  dsimp only
  intro hsol hnonneg hi ht htop x hx
  exact hsmooth (0 : PParabolic.Space n) t₀ R T hR hT z z₀ zT
    hsol hnonneg hi ht htop x hx

end
