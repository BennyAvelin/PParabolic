/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Equation.Weak.Testing.SpatialFluxTransport
public import PParabolic.Equation.Weak.Testing.GradientProductDuality
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! Smooth compactly supported flux approximation with a bounded scalar spatial divergence. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Existence.Internal.Replacement

private theorem spatialTrace_continuous {n : ℕ} :
    Continuous (@PParabolic.Equation.Internal.spatialTrace n) := by
  apply continuous_finsetSum
  intro i hi
  exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).comp
    ((ContinuousLinearMap.apply ℝ (E' := PParabolic.Space n × ℝ)
      (Fₗ' := PParabolic.HilbertVec n))
      (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ)))).continuous

private theorem jointSpatialDivergence_eq_trace {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hF : ContDiff ℝ 1 F) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F z = PParabolic.Equation.Internal.spatialTrace (fderiv ℝ F z) := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun w : PParabolic.Space n × ℝ => F w i) z =
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).comp (fderiv ℝ F z) := by
    change fderiv ℝ ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i) ∘ F) z = _
    rw [fderiv_comp z (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).differentiableAt
      ((hF.differentiable (by norm_num)) z)]
    simp
  simp only [PParabolic.Equation.Internal.spaceTimeSpatialDivergence, PParabolic.Equation.Internal.spatialTrace]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcomp i]
  rfl

private theorem spacetimeSpatialDivergence_continuous {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hF : ContDiff ℝ 1 F) : Continuous (PParabolic.Equation.Internal.spaceTimeSpatialDivergence F) := by
  rw [show PParabolic.Equation.Internal.spaceTimeSpatialDivergence F =
      PParabolic.Equation.Internal.spatialTrace ∘ fderiv ℝ F from by
        funext z
        exact jointSpatialDivergence_eq_trace hF z]
  exact spatialTrace_continuous.comp (hF.continuous_fderiv (by norm_num))

private theorem spacetimeSpatialDivergence_hasCompactSupport {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hF : ContDiff ℝ 1 F) (hcF : HasCompactSupport F) :
    HasCompactSupport (PParabolic.Equation.Internal.spaceTimeSpatialDivergence F) := by
  rw [show PParabolic.Equation.Internal.spaceTimeSpatialDivergence F =
      PParabolic.Equation.Internal.spatialTrace ∘ fderiv ℝ F from by
        funext z
        exact jointSpatialDivergence_eq_trace hF z]
  exact (hcF.fderiv ℝ).comp_left (by simp [PParabolic.Equation.Internal.spatialTrace])

/-- Ambient smooth compact flux approximation. The same sequence carries its spatial divergences and
finite global bounds. -/
theorem exists_smooth_flux_approximation_with_bounded_divergence {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b τ : ℝ} (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ)) :
    ∃ Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D ×ˢ Set.Ioo b τ)),
    ∃ Rseq : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ Mseq : ℕ → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (Fseq j) ∧ HasCompactSupport (Fseq j)) ∧
      (∀ j, Fclass j =ᵐ[volume.restrict (D ×ˢ Set.Ioo b τ)] Fseq j) ∧
      (∀ j, ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv (D := D) hbt p.dual.q
          (Fclass j) - F‖ ≤ (2 : ℝ) ^ (-(j : ℤ))) ∧
      (∀ j z, Rseq j z =
        -(∑ i : Fin n, fderiv ℝ (fun w : PParabolic.Space n × ℝ => Fseq j w i) z
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0))) ∧
      (∀ j z, ‖Rseq j z‖ ≤ Mseq j) ∧
      (∀ j, 0 ≤ Mseq j) := by
  classical
  let μC : Measure (PParabolic.Space n × ℝ) := volume.restrict (D ×ˢ Set.Ioo b τ)
  let e : Lp (PParabolic.HilbertVec n) p.dual.q μC ≃ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) :=
    PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv (D := D) hbt p.dual.q
  let G : Lp (PParabolic.HilbertVec n) p.dual.q μC := e.symm F
  let S : Set (Lp (PParabolic.HilbertVec n) p.dual.q μC) :=
    {g | ∃ f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      g =ᵐ[μC] f ∧ HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f}
  have hμ : IsFiniteMeasureOnCompacts μC := by
    dsimp [μC]
    infer_instance
  have hDense : Dense S := by
    dsimp [S]
    exact @Lp.dense_hasCompactSupport_contDiff
      (PParabolic.Space n × ℝ) (PParabolic.HilbertVec n)
      _ _ _ _ _ _ _ μC hμ p.dual.q p.dual.q_lt_top.ne
      ⟨p.dual.q_one_lt.le⟩
  have happrox (j : ℕ) :
      ∃ g ∈ S, g ∈ Metric.ball G ((2 : ℝ) ^ (-(j : ℤ))) :=
    hDense.exists_mem_open Metric.isOpen_ball
      ⟨G, Metric.mem_ball_self (by positivity)⟩
  let chosen (j : ℕ) := Classical.choose (happrox j)
  have hchosen (j : ℕ) :
      chosen j ∈ S ∧ chosen j ∈ Metric.ball G ((2 : ℝ) ^ (-(j : ℤ))) :=
    Classical.choose_spec (happrox j)
  let Fseq (j : ℕ) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    Classical.choose (hchosen j).1
  have hFseq (j : ℕ) :
      chosen j =ᵐ[μC] Fseq j ∧ HasCompactSupport (Fseq j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (Fseq j) :=
    Classical.choose_spec (hchosen j).1
  have hFmem (j : ℕ) : MemLp (Fseq j) p.dual.q μC :=
    (hFseq j).2.2.continuous.memLp_of_hasCompactSupport (hFseq j).2.1
  let Fclass (j : ℕ) : Lp (PParabolic.HilbertVec n) p.dual.q μC :=
    (hFmem j).toLp (Fseq j)
  have hFclass_ae (j : ℕ) : Fclass j =ᵐ[μC] Fseq j :=
    (hFmem j).coeFn_toLp
  have hclass_eq (j : ℕ) : chosen j = Fclass j := by
    apply Lp.ext
    filter_upwards [hFseq j |>.1, hFclass_ae j] with z hzChosen hzClass
    exact hzChosen.trans hzClass.symm
  have hdist (j : ℕ) : dist (chosen j) G < (2 : ℝ) ^ (-(j : ℤ)) := by
    simpa only [Metric.mem_ball] using (hchosen j).2
  have happroxClass (j : ℕ) :
      ‖e (Fclass j) - F‖ ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
    have he : e G = F := e.apply_symm_apply F
    have hball : dist (e (Fclass j)) F < (2 : ℝ) ^ (-(j : ℤ)) := by
      calc
        dist (e (Fclass j)) F = dist (e (Fclass j)) (e G) := by rw [he]
        _ = dist (Fclass j) G := e.isometry.dist_eq _ _
        _ = dist (chosen j) G := by rw [← hclass_eq j]
        _ < (2 : ℝ) ^ (-(j : ℤ)) := hdist j
    have hnorm : ‖e (Fclass j) - F‖ = dist (e (Fclass j)) F :=
      (dist_eq_norm _ _).symm
    rw [hnorm]
    exact hball.le
  let Rseq (j : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
    -PParabolic.Equation.Internal.spaceTimeSpatialDivergence (Fseq j) z
  have hRcont (j : ℕ) : Continuous (Rseq j) := by
    change Continuous (-PParabolic.Equation.Internal.spaceTimeSpatialDivergence (Fseq j))
    exact (spacetimeSpatialDivergence_continuous
      ((hFseq j).2.2.of_le (by norm_num))).neg
  have hRcompact (j : ℕ) : HasCompactSupport (Rseq j) := by
    change HasCompactSupport (-PParabolic.Equation.Internal.spaceTimeSpatialDivergence (Fseq j))
    exact (spacetimeSpatialDivergence_hasCompactSupport
      ((hFseq j).2.2.of_le (by norm_num)) (hFseq j).2.1).neg
  let Mseq (j : ℕ) : ℝ :=
    ‖ofCompactSupport (Rseq j) (hRcont j) (hRcompact j)‖
  refine ⟨Fseq, Fclass, Rseq, Mseq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hFseq j).2.2, (hFseq j).2.1⟩
  · intro j
    exact hFclass_ae j
  · intro j
    exact happroxClass j
  · intro j z
    rfl
  · intro j z
    change ‖Rseq j z‖ ≤
      ‖ofCompactSupport (Rseq j) (hRcont j) (hRcompact j)‖
    exact (ofCompactSupport (Rseq j) (hRcont j) (hRcompact j)).norm_coe_le_norm z
  · intro j
    exact norm_nonneg _

end PParabolic.Existence.Internal.Replacement
