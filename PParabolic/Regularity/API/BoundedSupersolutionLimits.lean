/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit

/-! Bounded almost-everywhere limits of weak supersolutions in positive dimension. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- A bounded almost-everywhere supersolution limit has a gradient, local convergence,
and Riesz measures with convergence on tests and on common compact supports. -/
theorem PParabolic.IsWeakSupersolutionWith.of_tendsto_ae_bounded {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (M : ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (_hv : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (_hb : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ v j z ∧ v j z ≤ M)
    (_hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    PParabolic.IsWeakSupersolutionWith p U u H ∧
    (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      MemLp H p.q (volume.restrict K) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ L δ : ℝ, 0 < L → 0 < δ →
        ∃ c : ℝ, 0 < c ∧
        (∀ ξ η : PParabolic.HilbertVec n, ‖ξ‖ ≤ L → ‖η‖ ≤ L → δ ≤ ‖ξ-η‖ →
          c ≤ inner ℝ (PParabolic.Equation.pFlux p ξ-PParabolic.Equation.pFlux p η) (ξ-η)) ∧
        ∀ i j : ℕ, ∀ ε : ℝ, ε ∈ Ioo 0 1 →
          volume (K ∩ {z | δ ≤ ‖G i z-G j z‖}) ≤ ENNReal.ofReal (C/L^p.val) +
            volume (K ∩ {z | ε ≤ |v i z-v j z|}) + ENNReal.ofReal (C*ε/c)) ∧
      TendstoInMeasure (volume.restrict K) G atTop H ∧
      TendstoInMeasure (volume.restrict K) (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
        (fun z => PParabolic.Equation.pFlux p (H z)) ∧
      Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
        (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j, eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      MemLp (fun z => PParabolic.Equation.pFlux p (H z)) (ENNReal.ofReal (p.val/(p.val-1)))
        (volume.restrict K) ∧
      (∀ j, MemLp (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K)) ∧
      ∀ V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, MemLp V p.q (volume.restrict K) →
        (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) (volume.restrict K)) ∧
        Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)) (volume.restrict K) ∧
        Tendsto (fun j => ∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) atTop
          (𝓝 (∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)))) ∧
    ∃ (μ : Measure U) (ν : ℕ → Measure U),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z ∂volume.restrict U) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ) (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict U) =
          ∫ z : U, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂ν j) atTop (𝓝 (∫ z : U, φ.val z.val ∂μ))) ∧
      (∀ K : Set U, IsCompact K →
        (∀ j, ν j (Kᶜ) = 0) → μ (Kᶜ) = 0 ∧
        Tendsto (fun j => ν j Set.univ) atTop (𝓝 (μ Set.univ))) :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general
    hn p U _hU M v G u _hv _hb _hlim
