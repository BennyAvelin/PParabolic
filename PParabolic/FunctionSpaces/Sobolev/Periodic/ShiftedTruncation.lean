/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.SmoothHinge
public import PParabolic.FunctionSpaces.Sobolev.Periodic.ScalarChain
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.Analysis.ConjugateExponent
import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.style.haveILetI false

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

theorem exists_graph_shifted_posPart {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) (k : ℝ) :
    ∃ w : Graph n ℓ p,
      (value2 w : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
        (fun z => max (value2 u z - k) 0) ∧
      (gradient w : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
        {z | k < value2 u z}.indicator (gradient u : FlatTorus n ℓ → HilbertVec n) := by
  classical
  let c := k
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let f : FlatTorus n ℓ → ℝ := value2 u
  let g : FlatTorus n ℓ → HilbertVec n := gradient u
  let M : FlatTorus n ℓ → ℝ := fun z => max (f z - c) 0
  let gradTarget : FlatTorus n ℓ → HilbertVec n := {z | c < f z}.indicator g
  let δ : ℕ → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k |>.val
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change torusVolume n ℓ Set.univ < ∞
    rw [torusVolume_univ]
    finiteness
  letI : IsFiniteMeasure μ := hμ
  have hfP : MemLp f p.q μ := by
    dsimp [f, μ]
    exact (Lp.memLp (value u)).ae_eq u.property.1
  have hf2 : MemLp f 2 μ := by
    dsimp [f, μ]
    exact Lp.memLp (value2 u)
  have hgP : MemLp g p.q μ := by
    dsimp [g, μ]
    exact Lp.memLp (gradient u)
  have hfMeas : Measurable f := by
    dsimp [f]
    exact (Lp.stronglyMeasurable (value2 u)).measurable
  have hlevel : MeasurableSet {z | c < f z} :=
    measurableSet_lt measurable_const hfMeas
  have hMfun : Continuous (fun s : ℝ => max (s - c) 0) := by fun_prop
  have hMsm : AEStronglyMeasurable M μ := by
    exact hMfun.comp_aestronglyMeasurable hfP.aestronglyMeasurable
  have hshiftP : MemLp (fun z => f z - c) p.q μ := by
    have h := hfP.add (memLp_const (-c))
    change MemLp (f + fun _ => -c) p.q μ
    exact h
  have hshift2 : MemLp (fun z => f z - c) 2 μ := by
    have h := hf2.add (memLp_const (-c))
    change MemLp (f + fun _ => -c) 2 μ
    exact h
  have hMbound : ∀ᵐ z ∂μ, ‖M z‖ ≤ ‖f z - c‖ := by
    filter_upwards with z
    by_cases h : f z - c ≤ 0
    · simp [M, max_eq_right h]
    · have hpos : 0 ≤ f z - c := le_of_lt (lt_of_not_ge h)
      simp [M, max_eq_left hpos]
  have hMP : MemLp M p.q μ := hshiftP.of_le hMsm hMbound
  have hM2 : MemLp M 2 μ := hshift2.of_le hMsm hMbound
  have hgradTargetSM : AEStronglyMeasurable gradTarget μ :=
    hgP.aestronglyMeasurable.indicator hlevel
  have hgradTargetMem : MemLp gradTarget p.q μ := hgP.indicator hlevel.nullMeasurableSet
  have hδpos (k : ℕ) : 0 < δ k := by
    simpa [δ] using
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
  have hδle (k : ℕ) : δ k ≤ 1 := by
    dsimp [δ, PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius]
    have hk : (1 : ℝ) ≤ ↑k + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa [one_div] using inv_le_one_of_one_le₀ hk
  have hhingeSpec (k : ℕ) := smoothHinge_spec c (δ k) (hδpos k)
  have hhingeDerivBound (k : ℕ) (s : ℝ) :
      |deriv (smoothHinge c (δ k)) s| ≤ 1 := by
    have h := (hhingeSpec k).2.1 s
    rw [abs_of_nonneg h.1]
    exact h.2
  have hhingePoint (s : ℝ) :
      Tendsto (fun k => smoothHinge c (δ k) s) atTop (𝓝 (max (s - c) 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
    · intro k
      have h := (hhingeSpec k).2.2.1 s
      simpa [Real.norm_eq_abs] using h
    · exact hδlim
  have hhingeDerivPoint (s : ℝ) :
      Tendsto (fun k => deriv (smoothHinge c (δ k)) s) atTop
        (𝓝 (if c < s then 1 else 0)) := by
    by_cases hsc : s ≤ c
    · have heq : (fun k => deriv (smoothHinge c (δ k)) s) =ᶠ[atTop] fun _ => 0 := by
        filter_upwards with k
        exact (hhingeSpec k).2.2.2.1 s hsc
      simpa [not_lt_of_ge hsc] using Filter.Tendsto.congr' heq.symm tendsto_const_nhds
    · have hcs : c < s := lt_of_not_ge hsc
      have hδevent : ∀ᶠ k in atTop, δ k < s - c :=
        hδlim.eventually (Iio_mem_nhds (sub_pos.mpr hcs))
      have heq : (fun k => deriv (smoothHinge c (δ k)) s) =ᶠ[atTop] fun _ => 1 := by
        filter_upwards [hδevent] with k hk
        apply (hhingeSpec k).2.2.2.2 s
        linarith
      simpa [hcs] using Filter.Tendsto.congr' heq.symm tendsto_const_nhds
  let wSeq : ℕ → Graph n ℓ p := fun k => Classical.choose
    (exists_graph_smooth_comp u (smoothHinge c (δ k)) (hhingeSpec k).1 1
      (hhingeDerivBound k))
  have hwSeqSpec (k : ℕ) := Classical.choose_spec
    (exists_graph_smooth_comp u (smoothHinge c (δ k)) (hhingeSpec k).1 1
      (hhingeDerivBound k))
  have hwValue2 (k : ℕ) :
      (value2 (wSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[μ]
        fun z => smoothHinge c (δ k) (f z) := by
    simpa [wSeq, μ, f, Function.comp_def] using (hwSeqSpec k).1
  have hwGradient (k : ℕ) :
      (gradient (wSeq k) : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ]
        fun z => deriv (smoothHinge c (δ k)) (f z) • g z := by
    simpa [wSeq, μ, f, g] using (hwSeqSpec k).2
  have hwValue (k : ℕ) :
      (value (wSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[μ]
        fun z => smoothHinge c (δ k) (f z) :=
    (wSeq k).property.1.trans (hwValue2 k)
  let valueError : ℕ → FlatTorus n ℓ → ℝ := fun k z =>
    smoothHinge c (δ k) (f z) - M z
  have hvalueErrorSM (k : ℕ) : AEStronglyMeasurable (valueError k) μ := by
    have hhinge : AEStronglyMeasurable
        (fun z => smoothHinge c (δ k) (f z)) μ :=
      (hhingeSpec k).1.continuous.comp_aestronglyMeasurable hfP.aestronglyMeasurable
    exact hhinge.sub hMsm
  have hvalueErrorBound (k : ℕ) : ∀ᵐ z ∂μ, ‖valueError k z‖ ≤ 1 := by
    filter_upwards with z
    have h := (hhingeSpec k).2.2.1 (f z)
    have hreal : |smoothHinge c (δ k) (f z) - M z| ≤ 1 := by
      calc
        |smoothHinge c (δ k) (f z) - M z| ≤ δ k := by simpa [M] using h
        _ ≤ 1 := hδle k
    simpa [valueError, Real.norm_eq_abs] using hreal
  have hvalueErrorBound' (k : ℕ) : ∀ᵐ z ∂μ, ‖valueError k z‖ ≤ ‖(1 : ℝ)‖ := by
    filter_upwards [hvalueErrorBound k] with z hz
    simpa using hz
  have hvalueErrorAE : ∀ᵐ z ∂μ,
      Tendsto (fun k => valueError k z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with z
    have h := hhingePoint (f z)
    simpa [valueError, M] using h.sub_const (max (f z - c) 0)
  have hconst1 : MemLp (fun _ : FlatTorus n ℓ => (1 : ℝ)) p.q μ := memLp_const 1
  have hconst1_2 : MemLp (fun _ : FlatTorus n ℓ => (1 : ℝ)) 2 μ := memLp_const 1
  have hvalueErrorP : Tendsto (fun k => eLpNorm (valueError k) p.q μ) atTop (𝓝 0) := by
    simpa [valueError] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        p.q_ne_zero p.q_lt_top.ne hvalueErrorSM (memLp_const (0 : ℝ)) hconst1
        hvalueErrorBound' hvalueErrorAE
  have hvalueError2 : Tendsto (fun k => eLpNorm (valueError k) 2 μ) atTop (𝓝 0) := by
    simpa [valueError] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (by norm_num) (by norm_num) hvalueErrorSM (memLp_const (0 : ℝ)) hconst1_2
        hvalueErrorBound' hvalueErrorAE
  let gradApprox : ℕ → FlatTorus n ℓ → HilbertVec n := fun k z =>
    deriv (smoothHinge c (δ k)) (f z) • g z
  have hgradApproxSM (k : ℕ) : AEStronglyMeasurable (gradApprox k) μ := by
    have hderiv : Continuous (deriv (smoothHinge c (δ k))) :=
      (hhingeSpec k).1.continuous_deriv (by norm_num)
    exact hderiv.comp_aestronglyMeasurable hfP.aestronglyMeasurable |>.smul hgP.aestronglyMeasurable
  have hgradApproxBound (k : ℕ) : ∀ᵐ z ∂μ, ‖gradApprox k z‖ ≤ ‖g z‖ := by
    filter_upwards with z
    have h := (hhingeSpec k).2.1 (f z)
    change ‖deriv (smoothHinge c (δ k)) (f z) • g z‖ ≤ ‖g z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
    calc
      deriv (smoothHinge c (δ k)) (f z) * ‖g z‖ ≤ 1 * ‖g z‖ :=
        mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
      _ = ‖g z‖ := by ring
  have hgradApproxAE : ∀ᵐ z ∂μ,
      Tendsto (fun k => gradApprox k z) atTop (𝓝 (gradTarget z)) := by
    filter_upwards with z
    have hcoef := (hhingeDerivPoint (f z)).smul_const (g z)
    by_cases hz : c < f z
    · simpa [gradApprox, gradTarget, hz] using hcoef
    · simpa [gradApprox, gradTarget, hz] using hcoef
  have hgradError :
      Tendsto (fun k => eLpNorm (fun z => gradApprox k z - gradTarget z) p.q μ)
        atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      p.q_ne_zero p.q_lt_top.ne (fun k => hgradApproxSM k) hgradTargetMem hgP
      hgradApproxBound hgradApproxAE
  let targetValueP : ValueLp n ℓ p := hMP.toLp _
  let targetValue2 : ValueL2 n ℓ := hM2.toLp _
  let targetGradientP : GradientLp n ℓ p := hgradTargetMem.toLp _
  have hValueLimit : Tendsto (fun k => value (wSeq k)) atTop (𝓝 targetValueP) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => value (wSeq k)) targetValueP).2
    apply hvalueErrorP.congr
    intro k
    have heq :
        ((value (wSeq k) : FlatTorus n ℓ → ℝ) - (targetValueP : FlatTorus n ℓ → ℝ)) =ᵐ[μ]
          valueError k := (hwValue k).sub (MemLp.coeFn_toLp hMP)
    exact eLpNorm_congr_ae heq.symm
  have hValue2Limit : Tendsto (fun k => value2 (wSeq k)) atTop (𝓝 targetValue2) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => value2 (wSeq k)) targetValue2).2
    apply hvalueError2.congr
    intro k
    have heq :
        ((value2 (wSeq k) : FlatTorus n ℓ → ℝ) - (targetValue2 : FlatTorus n ℓ → ℝ)) =ᵐ[μ]
          valueError k := (hwValue2 k).sub (MemLp.coeFn_toLp hM2)
    exact eLpNorm_congr_ae heq.symm
  have hGradientLimit :
      Tendsto (fun k => gradient (wSeq k)) atTop (𝓝 targetGradientP) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun k => gradient (wSeq k)) targetGradientP).2
    apply hgradError.congr
    intro k
    have heq :
        ((gradient (wSeq k) : FlatTorus n ℓ → HilbertVec n) -
          (targetGradientP : FlatTorus n ℓ → HilbertVec n)) =ᵐ[μ]
          (fun z => gradApprox k z - gradTarget z) :=
      (hwGradient k).sub (MemLp.coeFn_toLp hgradTargetMem)
    exact eLpNorm_congr_ae heq.symm
  let target : GraphProduct n ℓ p :=
    WithLp.toLp 1 (targetValueP, WithLp.toLp 1 (targetGradientP, targetValue2))
  have htailInput :
      Tendsto (fun k => (gradient (wSeq k), value2 (wSeq k))) atTop
        (𝓝 (targetGradientP, targetValue2)) := by
    simpa only [← nhds_prod_eq] using hGradientLimit.prodMk hValue2Limit
  have htail :
      Tendsto (fun k => WithLp.toLp 1 (gradient (wSeq k), value2 (wSeq k))) atTop
        (𝓝 (WithLp.toLp 1 (targetGradientP, targetValue2))) := by
    exact (WithLp.prod_continuous_toLp 1 (GradientLp n ℓ p) (ValueL2 n ℓ)).tendsto
      (targetGradientP, targetValue2) |>.comp htailInput
  have hproductInput :
      Tendsto (fun k => (value (wSeq k), WithLp.toLp 1 (gradient (wSeq k), value2 (wSeq k))))
        atTop (𝓝 (targetValueP, WithLp.toLp 1 (targetGradientP, targetValue2))) := by
    simpa only [← nhds_prod_eq] using hValueLimit.prodMk htail
  have hproduct : Tendsto (fun k => (wSeq k : GraphProduct n ℓ p)) atTop (𝓝 target) := by
    have hcont := (WithLp.prod_continuous_toLp 1 (ValueLp n ℓ p)
      (WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ))).tendsto
        (targetValueP, WithLp.toLp 1 (targetGradientP, targetValue2))
    have h := hcont.comp hproductInput
    apply h.congr
    intro k
    rfl
  have hmemSeq (k : ℕ) : (wSeq k : GraphProduct n ℓ p) ∈ graphSubmodule n ℓ p :=
    (wSeq k).property
  have hmem : target ∈ graphSubmodule n ℓ p :=
    (isClosed_graph p).mem_of_tendsto hproduct (Eventually.of_forall hmemSeq)
  let w : Graph n ℓ p := ⟨target, hmem⟩
  refine ⟨w, ?_, ?_⟩
  · change (targetValue2 : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (fun z => max (value2 u z - c) 0)
    simpa [targetValue2, M, f, μ] using MemLp.coeFn_toLp hM2
  · change (targetGradientP : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
      {z | c < value2 u z}.indicator (gradient u : FlatTorus n ℓ → HilbertVec n)
    simpa [targetGradientP, gradTarget, f, g, μ] using
      MemLp.coeFn_toLp hgradTargetMem

end PParabolic.FunctionSpaces.Internal.Periodic

end
