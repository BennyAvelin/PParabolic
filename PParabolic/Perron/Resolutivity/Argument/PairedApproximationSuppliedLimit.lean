/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Fixed-index limit estimates for an arbitrary supplied paired source family. -/
module
import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationSuppliedFinite
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationSuppliedLsc
public import PParabolic.Perron.Resolutivity.Argument.PairedApproximationBasicHelpers
import PParabolic.Regularity.Continuity.Argument.FluxErrorInApproximateFlux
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

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.pairedSuppliedLimitQFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (volume.restrict d.Q) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_bounded d).measure_lt_top.ne

private theorem eLpNorm_toReal_tendsto_of_sub
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (fseq : ℕ → α → E) (f : α → E)
    (hseq : ∀ m, MemLp (fseq m) q μ) (hf : MemLp f q μ)
    (hsub : Tendsto (fun m => eLpNorm (fseq m - f) q μ) atTop (𝓝 0)) :
    Tendsto (fun m => (eLpNorm (fseq m) q μ).toReal) atTop
      (𝓝 (eLpNorm f q μ).toReal) := by
  let U : ℕ → Lp E q μ := fun m => (hseq m).toLp (fseq m)
  let V : Lp E q μ := hf.toLp f
  have hU : Tendsto U atTop (𝓝 V) := by
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    have hnbhd : Set.Iio ε ∈ 𝓝 (0 : ℝ≥0∞) := Iio_mem_nhds hε
    filter_upwards [hsub.eventually hnbhd] with m hm
    simpa [U, V] using hm
  have hnorm := continuous_norm.continuousAt.tendsto.comp hU
  simpa [Function.comp_def, U, V, Lp.norm_toLp] using hnorm

private theorem limitFluxError_memLp
    {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) :
    MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError a b u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have h1 := PParabolic.Equation.Internal.memLp_pFlux p ((Lp.memLp a).add (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u)))
  have h2 := PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp a)
  have h3 := PParabolic.Equation.Internal.memLp_pFlux p ((Lp.memLp b).add (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u)))
  have h4 := PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp b)
  change MemLp (fun z => PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u z) - PParabolic.Equation.pFlux p (a z) -
    PParabolic.Equation.pFlux p (b z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u z) + PParabolic.Equation.pFlux p (b z))
    (ENNReal.ofReal p.conjugate) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  exact ((h1.sub h2).sub h3).add h4

private theorem paired_limit_pass_low
    (Aseq Gseq Rseq : ℕ → ℝ) (A G R C L : ℝ) (κ : ℕ → ℕ)
    (hA : Tendsto Aseq atTop (𝓝 A))
    (hG : Tendsto (fun k => Gseq (κ k)) atTop (𝓝 L))
    (hR : Tendsto Rseq atTop (𝓝 R)) (hκ : Tendsto κ atTop atTop)
    (hG0 : 0 ≤ G) (hGle : G ≤ L)
    (hfinite : ∀ m, Aseq m ^ 2 + Gseq m ^ 2 ≤ C * Rseq m ^ 2) :
    A ^ 2 + G ^ 2 ≤ C * R ^ 2 := by
  have hAk := hA.comp hκ
  have hRk := hR.comp hκ
  have hleft : Tendsto (fun k => Aseq (κ k) ^ 2 + Gseq (κ k) ^ 2)
      atTop (𝓝 (A ^ 2 + L ^ 2)) := by
    exact (hAk.pow 2).add (hG.pow 2)
  have hright : Tendsto (fun k => C * Rseq (κ k) ^ 2)
      atTop (𝓝 (C * R ^ 2)) := tendsto_const_nhds.mul (hRk.pow 2)
  have hbound : A ^ 2 + L ^ 2 ≤ C * R ^ 2 :=
    le_of_tendsto_of_tendsto hleft hright
      (Filter.Eventually.of_forall (fun k => hfinite (κ k)))
  have hsq : G ^ 2 ≤ L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hGle) (add_nonneg hG0 (le_trans hG0 hGle))]
  linarith

private theorem paired_limit_pass_rpow
    (Aseq Gseq Rseq : ℕ → ℝ) (A G R C L e f : ℝ) (κ : ℕ → ℕ)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hG0 : 0 ≤ G) (_hL0 : 0 ≤ L)
    (hA : Tendsto Aseq atTop (𝓝 A))
    (hG : Tendsto (fun k => Gseq (κ k)) atTop (𝓝 L))
    (hR : Tendsto Rseq atTop (𝓝 R)) (hκ : Tendsto κ atTop atTop)
    (hGle : G ≤ L)
    (hfinite : ∀ m, Aseq m ^ 2 + Real.rpow (Gseq m) e ≤
      C * Real.rpow (Rseq m) f) :
    A ^ 2 + Real.rpow G e ≤ C * Real.rpow R f := by
  have hAk := hA.comp hκ
  have hRk := hR.comp hκ
  have hGpow : Tendsto (fun k => Real.rpow (Gseq (κ k)) e)
      atTop (𝓝 (Real.rpow L e)) :=
    (Real.continuous_rpow_const he).continuousAt.tendsto.comp hG
  have hRpow : Tendsto (fun k => Real.rpow (Rseq (κ k)) f)
      atTop (𝓝 (Real.rpow R f)) :=
    (Real.continuous_rpow_const hf).continuousAt.tendsto.comp hRk
  have hleft : Tendsto
      (fun k => Aseq (κ k) ^ 2 + Real.rpow (Gseq (κ k)) e)
      atTop (𝓝 (A ^ 2 + Real.rpow L e)) := (hAk.pow 2).add hGpow
  have hright : Tendsto
      (fun k => C * Real.rpow (Rseq (κ k)) f)
      atTop (𝓝 (C * Real.rpow R f)) := tendsto_const_nhds.mul hRpow
  have hbound : A ^ 2 + Real.rpow L e ≤ C * Real.rpow R f :=
    le_of_tendsto_of_tendsto hleft hright
      (Filter.Eventually.of_forall (fun k => hfinite (κ k)))
  have hpow : Real.rpow G e ≤ Real.rpow L e :=
    Real.rpow_le_rpow hG0 hGle he
  linarith

/-- The fixed-index paired estimates for arbitrary source corrections satisfying
negativeSourceBody, with the limit and flux witnesses retained explicitly. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.paired_supplied_limit (p : PParabolic.Exponent) (n : ℕ) (Cst T : ℝ)
    (hCst : 0 < Cst) (hT : 0 < T) :
    ∃ Cdeg : ℝ, 0 < Cdeg ∧
    ∀ (_hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (_hTeq : d.T = T)
      (Θ : Set (PParabolic.Space n × ℝ) ) (_hΘ : IsOpen Θ) (_hΘb : Bornology.IsBounded Θ)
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
      ∃ Csing : ℝ, 0 < Csing ∧ ∀ j,
        ∃ hval : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
          2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        ∃ herr : MemLp
          (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
            (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w)
          p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (p.val ≤ 2 →
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerPairValueL2 (wt j) w hval ^ 2 +
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ^ 2 ≤
          Csing * (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
            (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w herr) ^ 2) ∧
        (2 < p.val →
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerPairValueL2 (wt j) w hval ^ 2 +
          Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ p.val ≤
          Cdeg * Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
            (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w herr) p.conjugate) := by
  rcases PParabolic.Perron.Internal.Resolutivity.Argument.paired_supplied_finite p n Cst T hCst hT with ⟨Cdeg, hCdeg, hfiniteAll⟩
  refine ⟨Cdeg, hCdeg, ?_⟩
  intro hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30 W hW H ns ν hpositive
    wt w ms hnegative
  have hfiniteData := hfiniteAll hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30
    W hW H ns ν hpositive wt w ms hnegative
  rcases hfiniteData with ⟨Csing, hCsing, hfiniteJ⟩
  have hlsc := PParabolic.Perron.Internal.Resolutivity.Argument.paired_lsc_supplied p n Cst T hCst hT hn d hTeq Θ hΘ hΘb hΘQ D hD c hc
    Cen F R h30 W hW H ns ν hpositive wt w ms hnegative
  rcases hlsc with ⟨hgradLsc, hvalueSub⟩
  rcases hpositive with ⟨_, _, _, _, _, _, _, _, _, _, hbackground, _, _⟩
  rcases hbackground with ⟨hbackgroundAE, ⟨Bpos, hBpos, hBposNorm⟩⟩
  rcases hnegative with
    ⟨_, _, _, _, hnegativeLimit, _, _, _, hgradientBounds, _, _, _, _, _, _, _, _,
      hgradientAE⟩
  rcases hnegativeLimit with ⟨_, _, hLpAll, _, _⟩
  have hLp2 := hLpAll 2 (by norm_num) (by norm_num)
  have hμ : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d = volume.restrict d.Q :=
    (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm
  obtain ⟨Bgrad, hBgrad, hBfinite, _, _⟩ := hgradientBounds
  have hfiniteValue (j m : ℕ) :
      MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z)
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    exact (hLp2.1 j m).sub (hLp2.2.1 m)
  have hlimitValue (j : ℕ) :
      MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    exact (hLp2.2.2.1 j).sub hLp2.2.2.2
  have hfiniteValueConvergence (j : ℕ) :
      Tendsto (fun m => eLpNorm
        (fun z => (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z) -
          (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z))
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := hvalueSub j
  have hbackgroundMem : ∀ j, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := fun j => Lp.memLp _
  have hbackgroundBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) p.q
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ ENNReal.ofReal B := by
    refine ⟨Bpos, hBpos, ?_⟩
    intro j
    apply PParabolic.Perron.Internal.Resolutivity.Argument.eLpNorm_le_of_Lp_norm_le (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.q p.q_lt_top.ne
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) Bpos
    simpa [PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt, PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence] using hBposNorm j
  have hbackgroundAELocal : ∀ᵐ z ∂(volume.restrict d.Q),
      Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z) atTop
        (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z)) := by
    simpa only [hμ, PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt, PParabolic.Perron.Internal.Resolutivity.Argument.backgroundSequence] using hbackgroundAE
  have hfluxLimits (j : ℕ) :
      (∀ m, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2)
        p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
      MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
          (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
            (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w z)
        p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
    let aj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun i z =>
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns i z
    let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z
    let ξm : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun m z =>
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z
    let ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z
    have haj : ∀ i, MemLp (aj i) p.q (volume.restrict d.Q) := by
      intro i
      simpa only [hμ, aj] using hbackgroundMem i
    have hajaBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
        eLpNorm (aj i) p.q (volume.restrict d.Q) ≤ ENNReal.ofReal B := by
      rcases hbackgroundBound with ⟨B, hB, hbound⟩
      refine ⟨B, hB, ?_⟩
      intro i
      simpa only [hμ, aj] using hbound i
    have hajae : ∀ᵐ z ∂(volume.restrict d.Q),
        Tendsto (fun i => aj i z) atTop (𝓝 (a z)) := by
      simpa only [aj, a] using hbackgroundAELocal
    have hξm : ∀ m, MemLp (ξm m) p.q (volume.restrict d.Q) := by
      intro m
      simpa only [hμ, ξm] using
        (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2))
    have hξmBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
        eLpNorm (ξm m) p.q (volume.restrict d.Q) ≤ ENNReal.ofReal B := by
      refine ⟨Bgrad, hBgrad, ?_⟩
      intro m
      have hnorm : ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖ ≤ Bgrad := (hBfinite j (ms m)).2
      have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.eLpNorm_le_of_Lp_norm_le (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.q
        p.q_lt_top.ne (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2) Bgrad hnorm
      simpa only [hμ, ξm] using hbound
    have hξconv : ∀ᵐ z ∂(volume.restrict d.Q),
        Tendsto (fun m => ξm m z) atTop (𝓝 (ξ z)) := by
      simpa only [hμ, ξm, ξ, PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using hgradientAE
    have hF3 := PParabolic.Regularity.Internal.Resolutivity.source_flux_error_first_limit p hn d.Q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet a aj ξm ξ haj hajaBound hajae
      hξm hξmBound hξconv
    have hF3j := hF3 j
    have hfluxConvergence := hF3j.2.2
    have hqdual : p.dual.q = ENNReal.ofReal p.conjugate := by
      calc
        p.dual.q = ENNReal.ofReal p.dual.q.toReal :=
          (ENNReal.ofReal_toReal p.dual.q_lt_top.ne).symm
        _ = ENNReal.ofReal p.conjugate := by
          rw [p.dual.q_toReal]
          rfl
    refine ⟨?_, ?_, ?_⟩
    · intro m
      exact PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError_memLp (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2
    · exact Wiener.Resolutivity.Argument.limitFluxError_memLp (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w
    · have hfluxConvergenceProduct : Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p
            (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z)
            (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z)
            (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
              (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z) z -
            PParabolic.Regularity.Internal.Resolutivity.firstFluxError p
              (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z)
              (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z)
              (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) z)
          p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
        simpa only [← hqdual, ← hμ, aj, a, ξm, ξ] using hfluxConvergence
      have hsourceEq (m : ℕ) :
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
            (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
              (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w z) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p
            (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z)
            (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z)
            (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
              (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z) z -
            PParabolic.Regularity.Internal.Resolutivity.firstFluxError p
              (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z)
              (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z)
              (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) z) := by
        filter_upwards [] with z
        simp only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError, PParabolic.Regularity.Internal.Resolutivity.firstFluxError,
          PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError]
        abel
      have hnormEq (m : ℕ) :
          eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
            (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
              (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w z)
            p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          eLpNorm (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) (ξm m) z -
            PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) ξ z)
            p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        eLpNorm_congr_ae (hsourceEq m)
      exact hfluxConvergenceProduct.congr'
        (Filter.Eventually.of_forall (fun m => (hnormEq m).symm))
  refine ⟨Csing, hCsing, ?_⟩
  intro j
  have hflux := hfluxLimits j
  have hlimitErr : MemLp
      (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hflux.2.1
  have hAconv := @Wiener.Resolutivity.Argument.eLpNorm_toReal_tendsto_of_sub _ _ _ _
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) 2 (Fact.mk (by norm_num))
    (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 z -
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z)
    (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
    (fun m => hfiniteValue j (ms m)) (hlimitValue j) (hfiniteValueConvergence j)
  have hRconv := @Wiener.Resolutivity.Argument.eLpNorm_toReal_tendsto_of_sub _ _ _ _
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.dual.q (Fact.mk p.dual.q_one_lt.le)
    (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
      (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z)
    (PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
      (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w)
    (fun m => hflux.1 m) hlimitErr hflux.2.2
  let hvalM : ∀ m, MemLp
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := fun m => hfiniteValue j (ms m)
  let herrM : ∀ m, MemLp
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := fun m => hflux.1 m
  let hval := hlimitValue j
  let herr := hlimitErr
  let Aseq : ℕ → ℝ := fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2
    (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1
    (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 (hvalM m)
  let Gseq : ℕ → ℝ := fun m => ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
    (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 -
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖
  let Rseq : ℕ → ℝ := fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm
    (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
    (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 (herrM m)
  let A : ℝ := PParabolic.Perron.Internal.Resolutivity.Argument.bochnerPairValueL2 (wt j) w hval
  let G : ℝ := ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖
  let R : ℝ := PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
    (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w herr
  let normSeq : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (Gseq m)
  have hA : Tendsto Aseq atTop (𝓝 A) := by
    simpa only [Aseq, A, PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerPairValueL2] using hAconv
  have hR : Tendsto Rseq atTop (𝓝 R) := by
    simpa only [Rseq, R, PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm, PParabolic.Perron.Internal.Resolutivity.Argument.limitFluxErrorNorm] using hRconv
  have hgradBound (m : ℕ) : Gseq m ≤ 2 * Bgrad := by
    calc
      _ ≤ ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1‖ +
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖ := norm_sub_le _ _
      _ ≤ Bgrad + Bgrad := add_le_add (hBfinite j (ms m)).1 (hBfinite j (ms m)).2
      _ = 2 * Bgrad := by ring
  have hupper : IsBoundedUnder (· ≤ ·) atTop normSeq := by
    refine ⟨ENNReal.ofReal (2 * Bgrad), ?_⟩
    simpa only [Filter.eventually_map] using Filter.Eventually.of_forall (fun m =>
      ENNReal.ofReal_le_ofReal (hgradBound m))
  have hlower : IsBoundedUnder (· ≥ ·) atTop normSeq := by
    refine ⟨0, ?_⟩
    simpa only [Filter.eventually_map] using Filter.Eventually.of_forall (fun m =>
      by positivity)
  let L : ℝ≥0∞ := Filter.liminf normSeq atTop
  obtain ⟨κ, hκnorm, hκtop⟩ :=
    exists_seq_tendsto_liminf hupper.isCoboundedUnder_ge hlower
  have hLbound : L ≤ ENNReal.ofReal (2 * Bgrad) := by
    calc
      L ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal (2 * Bgrad)) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall (fun m =>
          ENNReal.ofReal_le_ofReal (hgradBound m)))
      _ = ENNReal.ofReal (2 * Bgrad) := Filter.liminf_const _
  have hLne : L ≠ ∞ := ne_of_lt (lt_of_le_of_lt hLbound ENNReal.ofReal_lt_top)
  have htargetGradLsc : ENNReal.ofReal G ≤ L := by
    simpa only [normSeq, G] using hgradLsc j
  have hGle : G ≤ L.toReal := by
    have h := ENNReal.toReal_mono hLne htargetGradLsc
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h
    exact h
  have hκNorm : Tendsto (fun k => normSeq (κ k)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, L] using hκnorm
  have hκReal :=
    (ENNReal.continuousAt_toReal hLne).tendsto.comp hκNorm
  have hκGrad : Tendsto (fun k => Gseq (κ k)) atTop (𝓝 L.toReal) := by
    simpa only [Function.comp_def, normSeq, Gseq,
      ENNReal.toReal_ofReal (norm_nonneg _)] using hκReal
  have hvalNormEq (m : ℕ) :
      Aseq m = (eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z)
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal := by
    rfl
  have hfluxNormEq (m : ℕ) :
      Rseq m = (eLpNorm
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
          (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2)
        p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal := by
    rfl
  have hG0 : 0 ≤ G := norm_nonneg _
  have hL0 : 0 ≤ L.toReal := ENNReal.toReal_nonneg
  have hlow (hp : p.val ≤ 2) (m : ℕ) :
      Aseq m ^ 2 + Gseq m ^ 2 ≤ Csing * Rseq m ^ 2 := by
    have hspec := Classical.choose_spec (Classical.choose_spec (hfiniteJ j (ms m)))
    simpa [Aseq, Gseq, Rseq, PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2, PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm] using hspec.1 hp
  have hhigh (hp : 2 < p.val) (m : ℕ) : Aseq m ^ 2 + Real.rpow (Gseq m) p.val ≤
      Cdeg * Real.rpow (Rseq m) p.conjugate := by
    have hspec := Classical.choose_spec (Classical.choose_spec (hfiniteJ j (ms m)))
    simpa [Aseq, Gseq, Rseq, PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2, PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm] using hspec.2 hp
  refine ⟨hval, herr, ?_, ?_⟩
  · intro hp
    exact Wiener.Resolutivity.Argument.paired_limit_pass_low Aseq Gseq Rseq A G R Csing L.toReal κ hA hκGrad
      hR hκtop hG0 hGle (fun m => hlow hp m)
  · intro hp
    exact Wiener.Resolutivity.Argument.paired_limit_pass_rpow Aseq Gseq Rseq A G R Cdeg L.toReal p.val
      p.conjugate κ p.pos.le p.dual.pos.le hG0 hL0 hA hκGrad hR hκtop hGle
      (fun m => hhigh hp m)

end Wiener.Resolutivity.Argument
end
