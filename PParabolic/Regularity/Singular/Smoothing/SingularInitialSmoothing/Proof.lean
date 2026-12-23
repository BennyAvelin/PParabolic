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

/-! Proof module for the fixed-origin singular initial smoothing estimate. The proof specializes the
common assembly estimate and transports the pointwise sign and ordinary initial trace into its
essential-time interface. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- In dimension at least two and the singular Wiener range, a nonnegative local weak solution
continuous on the ball cylinder through its top and attaining an integrable L¹ initial datum has
the pointwise terminal upper bound on the smaller ball in terms of initial mass and the
time-to-radius ratio (`s:BIV-upper`). -/
theorem PParabolic.Internal.TierD.singular_initial_smoothing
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
            (∫ z in D, u₀ z) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  obtain ⟨C, hC, hsmooth⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.exists_smoothing_constant_of_continuousOn_Ioc
      n hn p hpLow hpHigh θ hθ0 hθ1
  refine ⟨C, hC, ?_⟩
  intro R T hR hT u g u₀
  dsimp only
  intro hsol hnonneg hcont hi ht x hx
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R
  have hnonneg_ae :
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 T, 0 ≤ u y := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall
        (0 : PParabolic.Space n) R).measurableSet.prod measurableSet_Ioo)] with y hy
    exact hnonneg y ⟨hy.1, hy.2.1, hy.2.2.le⟩
  have he := hsmooth 0 0 R T hR hT u g u₀
    (by simpa only [zero_add] using hsol)
    (by rw [zero_add]; exact hnonneg_ae)
    hi
    (by
      rw [zero_add]
      exact ht.mono_left
        (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 T))
    (by simpa only [zero_add] using hcont) x hx
  simpa only [zero_add] using he

end
