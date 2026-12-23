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
import PParabolic.Regularity.Upper.Continuous.Singular.InitialTrace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierD

/-- In dimension at least two and the singular Wiener range, a nonnegative local weak solution
continuous on the closed time cylinder over a ball, with integrable initial slice attained in
L¹, obeys the local smoothing bound on the smaller ball at the top. -/
theorem singular_local_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : PParabolic.Space n) (t₀ R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (z : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ R
        let lam := PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D t₀ (t₀ + T) z g →
        (∀ y ∈ D ×ˢ Icc t₀ (t₀ + T), 0 ≤ z y) →
        ContinuousOn z (D ×ˢ Icc t₀ (t₀ + T)) →
        Integrable (fun x => z (x,t₀)) (volume.restrict D) →
        Tendsto (fun t => eLpNorm (fun x => z (x,t) - z (x,t₀)) 1 (volume.restrict D))
          (𝓝[Ioo t₀ (t₀ + T)] t₀) (𝓝 0) →
        ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ (θ * R),
          z (x,t₀ + T) ≤ C * (T ^ (-(n : ℝ) / lam) *
            (∫ y in D, z (y,t₀)) ^ (p.val / lam) + (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  obtain ⟨C, hC, hsmooth⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.exists_smoothing_constant_of_continuousOn_Ioc
      n hn p hpLow hpHigh θ hθ0 hθ1
  refine ⟨C, hC, ?_⟩
  intro x₀ t₀ R T hR hT z g
  dsimp only
  intro hsol hnonneg hcont hi ht
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ R
  have hnonneg_ae : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t₀ (t₀ + T),
      0 ≤ z y := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R).measurableSet.prod
        measurableSet_Ioo)] with y hy
    exact hnonneg y ⟨hy.1, hy.2.1.le, hy.2.2.le⟩
  exact hsmooth x₀ t₀ R T hR hT z g (fun x => z (x,t₀)) hsol hnonneg_ae hi
    (ht.mono_left
      (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin t₀ (t₀ + T)))
    (hcont.mono (prod_mono (Subset.refl D) Ioc_subset_Icc_self))

end PParabolic.Internal.TierD
