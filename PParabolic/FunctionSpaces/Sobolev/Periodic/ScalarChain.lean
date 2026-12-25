/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.SimultaneousDensity
public import PParabolic.FunctionSpaces.Sobolev.Periodic.ClosedGraph
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.Analysis.ConjugateExponent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.style.haveILetI false

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

private theorem memLp_continuous_torus {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : FlatTorus n ℓ → E} (hg : Continuous g) (q : ℝ≥0∞) :
    MemLp g q (torusVolume n ℓ) := by
  have hμ : IsFiniteMeasure (torusVolume n ℓ) := by
    refine ⟨?_⟩
    rw [torusVolume_univ]
    finiteness
  letI : IsFiniteMeasure (torusVolume n ℓ) := hμ
  obtain ⟨M, hM⟩ := (isCompact_univ.image hg).isBounded.exists_norm_le
  have hbound : ∀ᵐ z ∂torusVolume n ℓ, ‖g z‖ ≤ M :=
    ae_of_all _ fun z => hM (g z) ⟨z, Set.mem_univ _, rfl⟩
  exact (memLp_top_of_bound hg.aestronglyMeasurable M hbound).mono_exponent (by simp)

private theorem scalar_lipschitz_of_deriv_bound {H : ℝ → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (C : ℝ) (hC : ∀ s, |deriv H s| ≤ C) :
    LipschitzWith (Real.toNNReal C) H := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (deriv H 0)) (hC 0)
  have hderiv (s : ℝ) : ‖deriv H s‖ ≤ C := by
    simpa [Real.norm_eq_abs] using hC s
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := H) (x := x) (y := y) (C := C)
    (fun s _ => hH.differentiable (by simp) s)
    (fun s _ => hderiv s) (Set.mem_univ _) (Set.mem_univ _)
  calc
    dist (H x) (H y) = ‖H y - H x‖ := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ C * ‖y - x‖ := hmvt
    _ = C * dist x y := by rw [dist_eq_norm, norm_sub_rev]
    _ = (Real.toNNReal C : ℝ) * dist x y := by rw [Real.coe_toNNReal C hC0]

private theorem memLp_scalar_comp_of_deriv_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q : ℝ≥0∞}
    {f : α → ℝ} (hf : MemLp f q μ) (H : ℝ → ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (C : ℝ) (hC : ∀ s, |deriv H s| ≤ C) :
    MemLp (fun x => H (f x)) q μ := by
  let G : ℝ → ℝ := fun s => H s - H 0
  have hL := scalar_lipschitz_of_deriv_bound hH C hC
  have hGL : LipschitzWith (Real.toNNReal C) G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (G x) (G y) = dist (H x) (H y) := by simp [G, dist_eq_norm]
      _ ≤ (Real.toNNReal C : ℝ) * dist x y := hL.dist_le_mul x y
  have hG : MemLp (G ∘ f) q μ := hGL.comp_memLp (by simp [G]) hf
  have hconst : MemLp (fun _ : α => H 0) q μ := memLp_const (H 0)
  have heq : (fun x => H (f x)) = (G ∘ f) + (fun _ : α => H 0) := by
    funext x
    simp [G]
  rw [heq]
  exact hG.add hconst

private theorem periodicGradient_comp {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f : FlatTorus n ℓ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ quotient ℓ))
    {H : ℝ → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    periodicGradient ℓ (H ∘ f) =
      fun z => deriv H (f z) • periodicGradient ℓ f z := by
  funext z
  let x := chartRep ℓ z
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) ((H ∘ f) ∘ quotient ℓ) := hH.comp hf
  have hleft := periodicGradient_pullback (u := H ∘ f) hcomp x
  have hright := periodicGradient_pullback (u := f) hf x
  have hx : quotient ℓ x = z := by
    dsimp [x]
    exact quotient_chartRep ℓ z
  rw [← hx]
  apply PiLp.ext
  intro i
  have hlefti := congrArg (fun v : HilbertVec n => v i) hleft
  have hrighti := congrArg (fun v : HilbertVec n => v i) hright
  have hleftcoord : periodicGradient ℓ (H ∘ f) (quotient ℓ x) i =
      fderiv ℝ ((H ∘ f) ∘ quotient ℓ) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    simpa [HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.basisVec] using hlefti
  have hrightcoord : periodicGradient ℓ f (quotient ℓ x) i =
      fderiv ℝ (f ∘ quotient ℓ) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    simpa [HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.basisVec] using hrighti
  have hfd := fderiv_comp (f := fun y : Space n => f (quotient ℓ y)) (g := H)
    x
    (hH.differentiable (by simp) (f (quotient ℓ x)))
    (hf.differentiable (by simp) x)
  have hfd' : fderiv ℝ ((H ∘ f) ∘ quotient ℓ) x =
      fderiv ℝ H (f (quotient ℓ x)) ∘SL fderiv ℝ (f ∘ quotient ℓ) x := by
    simpa only [Function.comp_def] using hfd
  rw [hleftcoord]
  simp only [PiLp.smul_apply]
  change (fderiv ℝ ((H ∘ f) ∘ quotient ℓ) x)
      (PParabolic.FunctionSpaces.Internal.basisVec i) =
    deriv H (f (quotient ℓ x)) * periodicGradient ℓ f (quotient ℓ x) i
  calc
    _ = deriv H (f (quotient ℓ x)) *
        (fderiv ℝ (f ∘ quotient ℓ) x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      have h := congrArg (fun A : Space n →L[ℝ] ℝ => A
        (PParabolic.FunctionSpaces.Internal.basisVec i)) hfd'
      simpa [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul, mul_comm] using h
    _ = _ := by rw [← hrightcoord]

theorem exists_graph_smooth_comp {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) (H : ℝ → ℝ) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (C : ℝ) (hC : ∀ s, |deriv H s| ≤ C) :
    ∃ v : Graph n ℓ p,
      (value2 v : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] (fun z => H (value2 u z)) ∧
      (gradient v : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
        fun z => deriv H (value2 u z) • gradient u z := by
  classical
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let f : FlatTorus n ℓ → ℝ := value2 u
  let g : FlatTorus n ℓ → HilbertVec n := gradient u
  let sf : ℕ → FlatTorus n ℓ → ℝ := fun k => periodicSmooth k f
  let sg : ℕ → FlatTorus n ℓ → HilbertVec n := fun k => periodicSmooth k g
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change torusVolume n ℓ Set.univ < ∞
    rw [torusVolume_univ]
    finiteness
  letI : IsFiniteMeasure μ := hμ
  have hfP : MemLp f p.q μ := by
    dsimp [f, μ]
    exact (Lp.memLp (value u)).ae_eq u.property.1
  have hgP : MemLp g p.q μ := by
    dsimp [g, μ]
    exact Lp.memLp (gradient u)
  have hf2 : MemLp f 2 μ := by
    dsimp [f, μ]
    exact Lp.memLp (value2 u)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (deriv H 0)) (hC 0)
  have hLip := scalar_lipschitz_of_deriv_bound hH C hC
  obtain ⟨aSeq, haCoords, hValConv, hGradConv, hVal2Conv⟩ :=
    exists_smooth_graph_approximation u
  have hValApprox (k : ℕ) :
      (value (aSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[μ] sf k := by
    exact (aSeq k).property.1.trans (haCoords k).2.2
  have hVal2Approx (k : ℕ) :
      (value2 (aSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[μ] sf k := haCoords k |>.2.2
  have hGradApprox (k : ℕ) :
      (gradient (aSeq k) : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ] sg k :=
    (haCoords k).2.1
  have hUVal : (value u : FlatTorus n ℓ → ℝ) =ᵐ[μ] f := by
    simpa [μ, f] using u.property.1
  have hValueError :
      Tendsto (fun k => eLpNorm (sf k - f) p.q μ) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun k => value (aSeq k)) (value u)).1 hValConv
    apply h.congr
    intro k
    exact eLpNorm_congr_ae ((hValApprox k).sub hUVal)
  have hValue2Error :
      Tendsto (fun k => eLpNorm (sf k - f) 2 μ) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun k => value2 (aSeq k)) (value2 u)).1 hVal2Conv
    apply h.congr
    intro k
    exact eLpNorm_congr_ae ((hVal2Approx k).sub Filter.EventuallyEq.rfl)
  have hGradientError :
      Tendsto (fun k => eLpNorm (sg k - g) p.q μ) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun k => gradient (aSeq k)) (gradient u)).1 hGradConv
    apply h.congr
    intro k
    exact eLpNorm_congr_ae ((hGradApprox k).sub Filter.EventuallyEq.rfl)
  have hsfCont (k : ℕ) : Continuous (sf k) := by
    apply continuous_of_continuous_quotient_lift
    exact (periodicSmooth_contDiff p hfP k).continuous
  have hsgCont (k : ℕ) : Continuous (sg k) := by
    apply continuous_of_continuous_quotient_lift
    exact (periodicSmooth_contDiff p hgP k).continuous
  let pTwo : Exponent := ⟨2, by norm_num⟩
  have hpTwo : pTwo.q = 2 := by norm_num [pTwo, Exponent.q]
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hsf2 : Tendsto (fun k => eLpNorm (sf k - f) 2 μ) atTop (𝓝 0) := hValue2Error
  have hsfMeasure : TendstoInMeasure μ sf atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      hsf2
  obtain ⟨ns, hns, hsfAE⟩ := hsfMeasure.exists_seq_tendsto_ae
  have hsfSubAE : ∀ᵐ z ∂μ,
      Tendsto (fun j => sf (ns j) z) atTop (𝓝 (f z)) := hsfAE
  have hTargetValueP : MemLp (fun z => H (f z)) p.q μ :=
    memLp_scalar_comp_of_deriv_bound hfP H hH C hC
  have hTargetValue2 : MemLp (fun z => H (f z)) 2 μ :=
    memLp_scalar_comp_of_deriv_bound hf2 H hH C hC
  let targetGradient : FlatTorus n ℓ → HilbertVec n := fun z => deriv H (f z) • g z
  have hderivCont : Continuous (deriv H) := hH.continuous_deriv (by norm_num)
  have hcoeffSM : AEStronglyMeasurable (fun z => deriv H (f z)) μ :=
    hderivCont.comp_aestronglyMeasurable hfP.aestronglyMeasurable
  have hTargetGradientSM : AEStronglyMeasurable targetGradient μ := by
    exact hcoeffSM.smul hgP.aestronglyMeasurable
  have hTargetGradientBound : ∀ᵐ z ∂μ,
      ‖targetGradient z‖ ≤ C * ‖g z‖ := by
    filter_upwards with z
    change ‖deriv H (f z) • g z‖ ≤ C * ‖g z‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC (f z)) (norm_nonneg _)
  have hTargetGradient : MemLp targetGradient p.q μ :=
    hgP.of_le_mul hTargetGradientSM hTargetGradientBound
  let targetValueP : ValueLp n ℓ p := hTargetValueP.toLp _
  let targetValue2 : ValueL2 n ℓ := hTargetValue2.toLp _
  let targetGradientP : GradientLp n ℓ p := hTargetGradient.toLp _
  let vSeq : ℕ → Graph n ℓ p := fun k =>
    Classical.choose (exists_smooth_graph p (f := H ∘ sf k)
      (hH.comp (periodicSmooth_contDiff p hfP k)))
  have hvSeqSpec (k : ℕ) :=
    Classical.choose_spec (exists_smooth_graph p (f := H ∘ sf k)
      (hH.comp (periodicSmooth_contDiff p hfP k)))
  have hvSeqValue (k : ℕ) :
      (value (vSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[μ] fun z => H (sf k z) := by
    simpa [vSeq, sf, μ, f, Function.comp_def] using (hvSeqSpec k).1
  have hvSeqValue2 (k : ℕ) :
      (value2 (vSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[μ] fun z => H (sf k z) := by
    simpa [vSeq, sf, μ, f, Function.comp_def] using (hvSeqSpec k).2.2
  have hperiodicGradientSf (k : ℕ) : periodicGradient ℓ (sf k) = sg k := by
    simpa [sf, sg, f, g] using (periodicSmooth_gradient u k).2
  have hvSeqGradient (k : ℕ) :
      (gradient (vSeq k) : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ]
        fun z => deriv H (sf k z) • sg k z := by
    have hc := periodicGradient_comp (periodicSmooth_contDiff p hfP k) hH
    filter_upwards [(hvSeqSpec k).2.1] with z hz
    rw [hz, hc, hperiodicGradientSf]
  have hcompError {q : ℝ≥0∞}
      (hF : Tendsto (fun k => eLpNorm (sf k - f) q μ) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (fun z => H (sf k z) - H (f z)) q μ)
        atTop (𝓝 0) := by
    have hbound (k : ℕ) : ∀ᵐ z ∂μ,
        ‖H (sf k z) - H (f z)‖₊ ≤ Real.toNNReal C * ‖sf k z - f z‖₊ := by
      filter_upwards with z
      have hreal : ‖H (sf k z) - H (f z)‖ ≤
          (Real.toNNReal C : ℝ) * ‖sf k z - f z‖ := by
        calc
          ‖H (sf k z) - H (f z)‖ = dist (H (sf k z)) (H (f z)) := by
            rw [dist_eq_norm]
          _ ≤ (Real.toNNReal C : ℝ) * dist (sf k z) (f z) :=
            hLip.dist_le_mul _ _
          _ = (Real.toNNReal C : ℝ) * ‖sf k z - f z‖ := by rw [dist_eq_norm]
      exact_mod_cast hreal
    have hnorm (k : ℕ) :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        ((hLip.continuous.comp_aestronglyMeasurable (hsfCont k).aestronglyMeasurable).sub
          (hLip.continuous.comp_aestronglyMeasurable hfP.aestronglyMeasurable)) (hbound k) q
    have hmul : Tendsto (fun k =>
        (Real.toNNReal C : ℝ≥0∞) * eLpNorm (sf k - f) q μ)
        atTop (𝓝 0) := by
      have hmul0 := ENNReal.Tendsto.const_mul
        (a := (Real.toNNReal C : ℝ≥0∞)) hF (Or.inr (by simp))
      simpa using hmul0
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hmul ε hε] with k hk
    have hnorm' : eLpNorm (fun z => H (sf k z) - H (f z)) q μ ≤
        (Real.toNNReal C : ℝ≥0∞) * eLpNorm (sf k - f) q μ := by
      simpa [ENNReal.smul_def, smul_eq_mul, Pi.sub_def] using hnorm k
    exact hnorm'.trans hk
  have hcompErrorP := hcompError hValueError
  have hcompError2 := hcompError hValue2Error
  have hcompErrorPSub :
      Tendsto (fun j => eLpNorm (fun z => H (sf (ns j) z) - H (f z)) p.q μ)
        atTop (𝓝 0) := hcompErrorP.comp hns.tendsto_atTop
  have hcompError2Sub :
      Tendsto (fun j => eLpNorm (fun z => H (sf (ns j) z) - H (f z)) 2 μ)
        atTop (𝓝 0) := hcompError2.comp hns.tendsto_atTop
  have hValuePLimit : Tendsto (fun j => value (vSeq (ns j))) atTop (𝓝 targetValueP) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun j => value (vSeq (ns j))) targetValueP).2
    apply hcompErrorPSub.congr
    intro j
    have heq :
        ((value (vSeq (ns j)) : FlatTorus n ℓ → ℝ) - (targetValueP : FlatTorus n ℓ → ℝ)) =ᵐ[μ]
          (fun z => H (sf (ns j) z) - H (f z)) :=
      (hvSeqValue (ns j)).sub (MemLp.coeFn_toLp hTargetValueP)
    exact eLpNorm_congr_ae heq.symm
  have hValue2Limit : Tendsto (fun j => value2 (vSeq (ns j))) atTop (𝓝 targetValue2) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun j => value2 (vSeq (ns j))) targetValue2).2
    apply hcompError2Sub.congr
    intro j
    have heq :
        ((value2 (vSeq (ns j)) : FlatTorus n ℓ → ℝ) - (targetValue2 : FlatTorus n ℓ → ℝ)) =ᵐ[μ]
          (fun z => H (sf (ns j) z) - H (f z)) :=
      (hvSeqValue2 (ns j)).sub (MemLp.coeFn_toLp hTargetValue2)
    exact eLpNorm_congr_ae heq.symm
  let Aseq : ℕ → FlatTorus n ℓ → HilbertVec n := fun j z =>
    deriv H (sf (ns j) z) • (sg (ns j) z - g z)
  let Bseq : ℕ → FlatTorus n ℓ → HilbertVec n := fun j z =>
    (deriv H (sf (ns j) z) - deriv H (f z)) • g z
  let majorant : FlatTorus n ℓ → HilbertVec n := fun z => (2 * C) • g z
  have hGradientErrorSub :
      Tendsto (fun j => eLpNorm (sg (ns j) - g) p.q μ) atTop (𝓝 0) :=
    hGradientError.comp hns.tendsto_atTop
  have hAseqSM (j : ℕ) : AEStronglyMeasurable (Aseq j) μ := by
    have hcoef : Continuous (fun z => deriv H (sf (ns j) z)) :=
      hderivCont.comp (hsfCont (ns j))
    exact hcoef.aestronglyMeasurable.smul
      ((hsgCont (ns j)).aestronglyMeasurable.sub hgP.aestronglyMeasurable)
  have hBseqSM (j : ℕ) : AEStronglyMeasurable (Bseq j) μ := by
    have hcoef : AEStronglyMeasurable
        (fun z => deriv H (sf (ns j) z) - deriv H (f z)) μ := by
      exact (hderivCont.comp (hsfCont (ns j))).aestronglyMeasurable.sub hcoeffSM
    exact hcoef.smul hgP.aestronglyMeasurable
  have hAseqBound (j : ℕ) : ∀ᵐ z ∂μ,
      ‖Aseq j z‖₊ ≤ Real.toNNReal C * ‖sg (ns j) z - g z‖₊ := by
    filter_upwards with z
    have hreal : ‖Aseq j z‖ ≤
        (Real.toNNReal C : ℝ) * ‖sg (ns j) z - g z‖ := by
      dsimp [Aseq]
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |deriv H (sf (ns j) z)| * ‖sg (ns j) z - g z‖ ≤
            C * ‖sg (ns j) z - g z‖ :=
          mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
        _ = (Real.toNNReal C : ℝ) * ‖sg (ns j) z - g z‖ := by
          rw [Real.coe_toNNReal C hC0]
    exact_mod_cast hreal
  have hAnorm (j : ℕ) :
      eLpNorm (Aseq j) p.q μ ≤ Real.toNNReal C • eLpNorm (sg (ns j) - g) p.q μ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hAseqSM j) (hAseqBound j) p.q
  have hAmul : Tendsto (fun j =>
      (Real.toNNReal C : ℝ≥0∞) * eLpNorm (sg (ns j) - g) p.q μ)
      atTop (𝓝 0) := by
    have hmul0 := ENNReal.Tendsto.const_mul
      (a := (Real.toNNReal C : ℝ≥0∞)) hGradientErrorSub (Or.inr (by simp))
    simpa using hmul0
  have hAError : Tendsto (fun j => eLpNorm (Aseq j) p.q μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hAmul ε hε] with j hj
    have hbound : eLpNorm (Aseq j) p.q μ ≤
        (Real.toNNReal C : ℝ≥0∞) * eLpNorm (sg (ns j) - g) p.q μ := by
      simpa [ENNReal.smul_def, smul_eq_mul, Pi.sub_def] using hAnorm j
    exact hbound.trans hj
  have hmajorantMem : MemLp majorant p.q μ := by
    change MemLp (fun z => (2 * C) • g z) p.q μ
    exact hgP.const_smul (2 * C)
  have hBbound (j : ℕ) : ∀ᵐ z ∂μ, ‖Bseq j z‖ ≤ ‖majorant z‖ := by
    filter_upwards with z
    have hcoef : |deriv H (sf (ns j) z) - deriv H (f z)| ≤ 2 * C := by
      calc
        |deriv H (sf (ns j) z) - deriv H (f z)| ≤
            |deriv H (sf (ns j) z)| + |deriv H (f z)| := by
          simpa [abs_neg] using
            (abs_sub_le (a := deriv H (sf (ns j) z)) (b := 0) (deriv H (f z)))
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
    have htwo : 0 ≤ 2 * C := by positivity
    change ‖(deriv H (sf (ns j) z) - deriv H (f z)) • g z‖ ≤ ‖(2 * C) • g z‖
    calc
      ‖(deriv H (sf (ns j) z) - deriv H (f z)) • g z‖ =
          |deriv H (sf (ns j) z) - deriv H (f z)| * ‖g z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (2 * C) * ‖g z‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = ‖(2 * C) • g z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htwo]
  have hBae : ∀ᵐ z ∂μ, Tendsto (fun j => Bseq j z) atTop (𝓝 (0 : HilbertVec n)) := by
    filter_upwards [hsfSubAE] with z hz
    have hderivSeq : Tendsto (fun j => deriv H (sf (ns j) z)) atTop
        (𝓝 (deriv H (f z))) := (hderivCont.tendsto (f z)).comp hz
    have hdiff : Tendsto (fun j =>
        deriv H (sf (ns j) z) - deriv H (f z)) atTop (𝓝 0) := by
      simpa using hderivSeq.sub_const (deriv H (f z))
    simpa [Bseq] using hdiff.smul_const (g z)
  have hBError : Tendsto (fun j => eLpNorm (Bseq j) p.q μ) atTop (𝓝 0) := by
    simpa [Pi.sub_apply] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        p.q_ne_zero p.q_lt_top.ne (fun j => hBseqSM j)
        (memLp_const (0 : HilbertVec n)) hmajorantMem hBbound hBae
  have hdecomp (j : ℕ) :
      (fun z => deriv H (sf (ns j) z) • sg (ns j) z - targetGradient z) =
        Aseq j + Bseq j := by
    funext z
    change deriv H (sf (ns j) z) • sg (ns j) z - deriv H (f z) • g z =
      deriv H (sf (ns j) z) • (sg (ns j) z - g z) +
        (deriv H (sf (ns j) z) - deriv H (f z)) • g z
    module
  have htotalBound (j : ℕ) :
      eLpNorm (fun z => deriv H (sf (ns j) z) • sg (ns j) z - targetGradient z)
        p.q μ ≤ eLpNorm (Aseq j) p.q μ + eLpNorm (Bseq j) p.q μ := by
    rw [hdecomp j]
    exact eLpNorm_add_le p.q_one_lt.le
  have hsum : Tendsto (fun j => eLpNorm (Aseq j) p.q μ + eLpNorm (Bseq j) p.q μ)
      atTop (𝓝 0) := by
    simpa using hAError.add hBError
  have hGradientTargetError :
      Tendsto (fun j => eLpNorm
        (fun z => deriv H (sf (ns j) z) • sg (ns j) z - targetGradient z) p.q μ)
        atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hsum ε hε] with j hj
    exact (htotalBound j).trans hj
  have hGradientLimit :
      Tendsto (fun j => gradient (vSeq (ns j))) atTop (𝓝 targetGradientP) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun j => gradient (vSeq (ns j))) targetGradientP).2
    apply hGradientTargetError.congr
    intro j
    have heq :
        ((gradient (vSeq (ns j)) : FlatTorus n ℓ → HilbertVec n) -
          (targetGradientP : FlatTorus n ℓ → HilbertVec n)) =ᵐ[μ]
          (fun z => deriv H (sf (ns j) z) • sg (ns j) z - targetGradient z) :=
      (hvSeqGradient (ns j)).sub (MemLp.coeFn_toLp hTargetGradient)
    exact eLpNorm_congr_ae heq.symm
  let target : GraphProduct n ℓ p :=
    WithLp.toLp 1 (targetValueP, WithLp.toLp 1 (targetGradientP, targetValue2))
  have htailInput :
      Tendsto (fun j => (gradient (vSeq (ns j)), value2 (vSeq (ns j)))) atTop
        (𝓝 (targetGradientP, targetValue2)) := by
    simpa only [← nhds_prod_eq] using hGradientLimit.prodMk hValue2Limit
  have htail :
      Tendsto (fun j => WithLp.toLp 1
        (gradient (vSeq (ns j)), value2 (vSeq (ns j)))) atTop
        (𝓝 (WithLp.toLp 1 (targetGradientP, targetValue2))) := by
    exact (WithLp.prod_continuous_toLp 1 (GradientLp n ℓ p) (ValueL2 n ℓ)).tendsto
      (targetGradientP, targetValue2) |>.comp htailInput
  have hproductInput :
      Tendsto (fun j => (value (vSeq (ns j)),
        WithLp.toLp 1 (gradient (vSeq (ns j)), value2 (vSeq (ns j))))) atTop
        (𝓝 (targetValueP, WithLp.toLp 1 (targetGradientP, targetValue2))) := by
    simpa only [← nhds_prod_eq] using hValuePLimit.prodMk htail
  have hproduct : Tendsto (fun j => (vSeq (ns j) : GraphProduct n ℓ p)) atTop
      (𝓝 target) := by
    have hcont := (WithLp.prod_continuous_toLp 1 (ValueLp n ℓ p)
      (WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ))).tendsto
        (targetValueP, WithLp.toLp 1 (targetGradientP, targetValue2))
    have h := hcont.comp hproductInput
    apply h.congr
    intro j
    rfl
  have hmemSeq (j : ℕ) :
      (vSeq (ns j) : GraphProduct n ℓ p) ∈ graphSubmodule n ℓ p :=
    (vSeq (ns j)).property
  have hmem : target ∈ graphSubmodule n ℓ p :=
    (isClosed_graph p).mem_of_tendsto hproduct (Eventually.of_forall hmemSeq)
  let v : Graph n ℓ p := ⟨target, hmem⟩
  refine ⟨v, ?_, ?_⟩
  · change (targetValue2 : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (fun z => H (value2 u z))
    simpa [targetValue2, f, μ] using MemLp.coeFn_toLp hTargetValue2
  · change (targetGradientP : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
      (fun z => deriv H (value2 u z) • gradient u z)
    simpa [targetGradientP, targetGradient, f, g, μ] using
      MemLp.coeFn_toLp hTargetGradient

end PParabolic.FunctionSpaces.Internal.Periodic

end
