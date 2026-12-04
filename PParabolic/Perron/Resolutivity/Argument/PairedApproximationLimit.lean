/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Paired convergence in the source index for a supplied family. -/
module
import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationSuppliedLimit
public import PParabolic.Perron.Resolutivity.Argument.PairedApproximationBasicHelpers
import PParabolic.Regularity.Continuity.Argument.FluxErrorInLiftGradient
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section

namespace Wiener.Resolutivity.Argument
open MeasureTheory Filter Wiener
open Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.pairedSuppliedF9QFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (volume.restrict d.Q) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_bounded d).measure_lt_top.ne

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.paired_supplied_F9 (p : PParabolic.Exponent) (n : ℕ) (Cst T : ℝ)
    (hCst : 0 < Cst) (hT : 0 < T) :
    ∃ Cdeg : ℝ, 0 < Cdeg ∧
    ∀ (_hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (_hTeq : d.T = T)
      (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ) (_hΘb : Bornology.IsBounded Θ)
      (_hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
      (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
      (_hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (Cen : ℝ)
      (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
      (_h30 : PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput p n Cen Cst F R)
      (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (_hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
      (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
      (_hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
      (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
      (_hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms),
      (Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
          2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) ∧
       Tendsto (fun j => ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖)
          atTop (𝓝 0)) := by
  rcases PParabolic.Perron.Internal.Resolutivity.Argument.paired_supplied_limit p n Cst T hCst hT with
    ⟨Cdeg, hCdeg, hlimitAll⟩
  refine ⟨Cdeg, hCdeg, ?_⟩
  intro hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30 W hW H ns ν hpositive
    wt w ms hnegative
  rcases hlimitAll hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30 W hW H ns ν
      hpositive wt w ms hnegative with ⟨Csing, _hCsing, hpairedJ⟩
  let hval : ∀ j, MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := fun j => Classical.choose (hpairedJ j)
  let herr : ∀ j, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
      (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    fun j => Classical.choose (Classical.choose_spec (hpairedJ j))
  have hpairspec (j : ℕ) := Classical.choose_spec (Classical.choose_spec (hpairedJ j))
  rcases hpositive with ⟨_, _, _, _, _, _, _, _, _, _, hbackground, _, _⟩
  rcases hbackground with ⟨hbackgroundAE, ⟨Bpos, hBpos, hBposNorm⟩⟩
  rcases hnegative with
    ⟨_, _, _, _, _, _, _, _, hgradientBounds, _, _, _, _, _, _, _, hgradientAE⟩
  obtain ⟨Bgrad, hBgrad, hBfinite, _hBwt, hBw⟩ := hgradientBounds
  have hμ : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d = volume.restrict d.Q :=
    (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm
  have hqdual : p.dual.q = ENNReal.ofReal p.conjugate := by
    calc
      p.dual.q = ENNReal.ofReal p.dual.q.toReal :=
        (ENNReal.ofReal_toReal p.dual.q_lt_top.ne).symm
      _ = ENNReal.ofReal p.conjugate := by rw [p.dual.q_toReal, PParabolic.Exponent.dual_val]
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z
  let aj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun j z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z
  let ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z
  let ξm : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun _ => ξ
  have haj : ∀ j, MemLp (aj j) p.q (volume.restrict d.Q) := by
    intro j
    simpa only [hμ, aj] using (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j))
  have hajBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      eLpNorm (aj j) p.q (volume.restrict d.Q) ≤ ENNReal.ofReal B := by
    refine ⟨Bpos, hBpos, ?_⟩
    intro j
    have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.eLpNorm_le_of_Lp_norm_le (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.q
      p.q_lt_top.ne (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) Bpos (hBposNorm j)
    simpa only [hμ, aj] using hbound
  have hajae : ∀ᵐ z ∂(volume.restrict d.Q),
      Tendsto (fun j => aj j z) atTop (𝓝 (a z)) := by
    simpa only [hμ, aj, a, PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt, PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence] using hbackgroundAE
  have hξ : MemLp ξ p.q (volume.restrict d.Q) := by
    simpa only [hμ, ξ] using (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w))
  have hξm : ∀ m, MemLp (ξm m) p.q (volume.restrict d.Q) := fun _ => hξ
  have hξmBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
      eLpNorm (ξm m) p.q (volume.restrict d.Q) ≤ ENNReal.ofReal B := by
    refine ⟨Bgrad, hBgrad, ?_⟩
    intro m
    have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.eLpNorm_le_of_Lp_norm_le (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.q
      p.q_lt_top.ne (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w) Bgrad hBw
    simpa only [hμ, ξm, ξ] using hbound
  have hξconv : ∀ᵐ z ∂(volume.restrict d.Q),
      Tendsto (fun m => ξm m z) atTop (𝓝 (ξ z)) := by
    filter_upwards [] with z
    exact tendsto_const_nhds
  have hF4 := PParabolic.Regularity.Internal.Resolutivity.source_flux_error_second_limit p hn d.Q
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet a aj ξm ξ haj hajBound hajae hξm hξmBound hξconv
  have hfluxEq (j : ℕ) :
      eLpNorm (fun z => PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z)
        p.dual.q (volume.restrict d.Q) =
      eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    calc
      eLpNorm (fun z => PParabolic.Regularity.Internal.Resolutivity.secondFluxError p a (aj j) ξ z)
          p.dual.q (volume.restrict d.Q) =
        eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
          (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w z) p.dual.q (volume.restrict d.Q) := by
            apply eLpNorm_congr_ae
            filter_upwards [] with z
            simp only [PParabolic.Regularity.Internal.Resolutivity.secondFluxError, PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError, a, aj, ξ]
            abel
      _ = eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
          (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
            rw [← hμ]
  have hflux : Tendsto
      (fun j => eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      atTop (𝓝 0) := by
    exact hF4.2.congr' (Filter.Eventually.of_forall fun j => hfluxEq j)
  have hfluxReal : Tendsto
      (fun j => (eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hflux
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h
  let vnorm : ℕ → ℝ := fun j => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerPairValueL2 (wt j) w (hval j)
  let gnorm : ℕ → ℝ := fun j => ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖
  let enorm : ℕ → ℝ := fun j => PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm
    (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w (herr j)
  have henorm : Tendsto enorm atTop (𝓝 0) := by
    simpa only [enorm, PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm] using hfluxReal
  have hvnonneg (j : ℕ) : 0 ≤ vnorm j := ENNReal.toReal_nonneg
  have hgnonneg (j : ℕ) : 0 ≤ gnorm j := norm_nonneg _
  have hvalL2 : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
    have hreal : Tendsto vnorm atTop (𝓝 0) := by
      by_cases hpLow : p.val ≤ 2
      · let upper : ℕ → ℝ := fun j => Csing * enorm j ^ 2
        have hupper : Tendsto upper atTop (𝓝 0) := by
          simpa [upper] using (henorm.pow 2).const_mul Csing
        have hsqrt : Tendsto (fun j => Real.sqrt (upper j)) atTop (𝓝 0) := by
          change Tendsto (Real.sqrt ∘ upper) atTop (𝓝 0)
          simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hupper
        have hvSq (j : ℕ) : vnorm j ^ 2 ≤ upper j := by
          have h := (hpairspec j).1 hpLow
          change vnorm j ^ 2 + gnorm j ^ 2 ≤ upper j at h
          nlinarith [sq_nonneg (gnorm j)]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
          hvnonneg (fun j => Real.le_sqrt_of_sq_le (hvSq j))
      · have hpHigh : 2 < p.val := lt_of_not_ge hpLow
        let upper : ℕ → ℝ := fun j => Cdeg * Real.rpow (enorm j) p.conjugate
        have hpow : Tendsto (fun j => Real.rpow (enorm j) p.conjugate)
            atTop (𝓝 0) := by
          have hpconj : 0 < p.conjugate := by
            simpa only [PParabolic.Exponent.dual_val] using p.dual.pos
          have h := (Real.continuous_rpow_const p.dual.pos.le).continuousAt.tendsto.comp henorm
          have hzero : Tendsto (fun j => enorm j ^ p.conjugate) atTop (𝓝 0) := by
            simpa only [Function.comp_def, PParabolic.Exponent.dual_val,
              Real.zero_rpow (ne_of_gt hpconj)] using h
          exact hzero.congr' (Filter.Eventually.of_forall fun j => rfl)
        have hupper : Tendsto upper atTop (𝓝 0) := by
          simpa [upper] using hpow.const_mul Cdeg
        have hvSq (j : ℕ) : vnorm j ^ 2 ≤ upper j := by
          have h := (hpairspec j).2 hpHigh
          change vnorm j ^ 2 + Real.rpow (gnorm j) p.val ≤ upper j at h
          have hnonneg : 0 ≤ Real.rpow (gnorm j) p.val :=
            Real.rpow_nonneg (hgnonneg j) _
          nlinarith
        have hsqrt : Tendsto (fun j => Real.sqrt (upper j)) atTop (𝓝 0) := by
          change Tendsto (Real.sqrt ∘ upper) atTop (𝓝 0)
          simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hupper
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
          hvnonneg (fun j => Real.le_sqrt_of_sq_le (hvSq j))
    have hnormEq (j : ℕ) : ENNReal.ofReal (vnorm j) =
        eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
          2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      exact ENNReal.ofReal_toReal ((hval j).eLpNorm_ne_top)
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    simpa only [ENNReal.ofReal_zero] using h.congr'
      (Filter.Eventually.of_forall hnormEq)
  have hgrad : Tendsto gnorm atTop (𝓝 0) := by
    by_cases hpLow : p.val ≤ 2
    · let upper : ℕ → ℝ := fun j => Csing * enorm j ^ 2
      have hupper : Tendsto upper atTop (𝓝 0) := by
        simpa [upper] using (henorm.pow 2).const_mul Csing
      have hsqrt : Tendsto (fun j => Real.sqrt (upper j)) atTop (𝓝 0) := by
        change Tendsto (Real.sqrt ∘ upper) atTop (𝓝 0)
        simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hupper
      have hgSq (j : ℕ) : gnorm j ^ 2 ≤ upper j := by
        have h := (hpairspec j).1 hpLow
        change vnorm j ^ 2 + gnorm j ^ 2 ≤ upper j at h
        nlinarith [sq_nonneg (vnorm j)]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
        hgnonneg (fun j => Real.le_sqrt_of_sq_le (hgSq j))
    · have hpHigh : 2 < p.val := lt_of_not_ge hpLow
      let upper : ℕ → ℝ := fun j => Cdeg * Real.rpow (enorm j) p.conjugate
      have hpow : Tendsto (fun j => Real.rpow (enorm j) p.conjugate)
          atTop (𝓝 0) := by
        have hpconj : 0 < p.conjugate := by
          simpa only [PParabolic.Exponent.dual_val] using p.dual.pos
        have h := (Real.continuous_rpow_const p.dual.pos.le).continuousAt.tendsto.comp henorm
        have hzero : Tendsto (fun j => enorm j ^ p.conjugate) atTop (𝓝 0) := by
          simpa only [Function.comp_def, PParabolic.Exponent.dual_val,
            Real.zero_rpow (ne_of_gt hpconj)] using h
        exact hzero.congr' (Filter.Eventually.of_forall fun j => rfl)
      have hupper : Tendsto upper atTop (𝓝 0) := by
        simpa [upper] using hpow.const_mul Cdeg
      refine tendsto_order.2 ⟨?_, ?_⟩
      · intro a ha
        filter_upwards [] with j
        exact lt_of_lt_of_le ha (hgnonneg j)
      · intro ε hε
        have heps : 0 < Real.rpow ε p.val := Real.rpow_pos_of_pos hε _
        filter_upwards [hupper.eventually (Iio_mem_nhds heps)] with j hj
        have hGradEst : Real.rpow (gnorm j) p.val ≤ upper j := by
          have h := (hpairspec j).2 hpHigh
          change vnorm j ^ 2 + Real.rpow (gnorm j) p.val ≤ upper j at h
          nlinarith [sq_nonneg (vnorm j)]
        by_contra hnot
        have hεle : ε ≤ gnorm j := le_of_not_gt hnot
        have hmono : Real.rpow ε p.val ≤ Real.rpow (gnorm j) p.val :=
          Real.rpow_le_rpow (le_of_lt hε) hεle p.pos.le
        exact (not_lt_of_ge hmono) (lt_of_le_of_lt hGradEst hj)
  exact ⟨hvalL2, hgrad⟩

end Wiener.Resolutivity.Argument
end
