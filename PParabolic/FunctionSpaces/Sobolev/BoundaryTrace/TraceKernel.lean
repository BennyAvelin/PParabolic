/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceMap.Operator
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Convergence
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.InteriorCutoffs
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.LayerEstimate
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! The kernel of the genuine spatial trace is the original zero-trace Sobolev subspace. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BoundaryTrace

private theorem complement_nonempty_of_bounded {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) : Dᶜ.Nonempty := by
  have hnpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  let : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  by_contra h
  have heq : D = univ := eq_univ_of_forall (fun x => by
    by_contra hx
    exact h ⟨x,hx⟩)
  exact NormedSpace.unbounded_univ ℝ (PParabolic.Space n) (heq ▸ hb)

/-- Absolute continuity on actual distance-to-complement strips; all field mass vanishes. -/
private theorem tendsto_eLpNorm_indicator_thin_strip {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hcomp : Dᶜ.Nonempty) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q (volume.restrict D)) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm
      ({x | Metric.infDist x Dᶜ ≤ r k}.indicator f) p.q (volume.restrict D))
      atTop (𝓝 0) := by
  let S : ℕ → Set (PParabolic.Space n) := fun k => {x | Metric.infDist x Dᶜ ≤ r k}
  have hS (k : ℕ) : MeasurableSet (S k) :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  let F : ℕ → PParabolic.Space n → ℝ≥0∞ := fun k x => ‖(S k).indicator f x‖ₑ ^ p.val
  let B : PParabolic.Space n → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ p.val
  have hmeas (k : ℕ) : AEMeasurable (F k) (volume.restrict D) :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (hf.aestronglyMeasurable.indicator (hS k)).enorm
  have hbound (k : ℕ) : F k ≤ᵐ[volume.restrict D] B :=
    Eventually.of_forall (fun x => ENNReal.rpow_le_rpow
      (enorm_indicator_le_enorm_self _ _) p.pos.le)
  have hp0 : p.q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr p.pos)
  have hpTop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have hB : ∫⁻ x, B x ∂volume.restrict D ≠ ⊤ := by
    apply ne_of_lt
    simpa only [B, p.q_toReal] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpTop hf.eLpNorm_lt_top
  have hlim : ∀ᵐ x ∂volume.restrict D, Tendsto (fun k => F k x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hd : 0 < Metric.infDist x Dᶜ :=
      (hD.isClosed_compl.notMem_iff_infDist_pos hcomp).1 (by simpa only [mem_compl_iff, not_not] using hx)
    have he : (fun k => F k x) =ᶠ[atTop] (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [hr.eventually (gt_mem_nhds hd)] with k hk
      have hxS : x ∉ S k := not_le.mpr hk
      simp only [F, indicator_of_notMem hxS, enorm_zero, ENNReal.zero_rpow_of_pos p.pos]
    exact tendsto_const_nhds.congr' he.symm
  have hlin : Tendsto (fun k => ∫⁻ x, F k x ∂volume.restrict D) atTop (𝓝 0) :=
    by simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' B hmeas hbound hB hlim
  have hroot := (ENNReal.continuous_rpow_const (y := 1/p.val)).tendsto 0 |>.comp hlin
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] at hroot
  simpa only [F, S, Function.comp_def,
    fun k => eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop
      (hf.aestronglyMeasurable.indicator (hS k)), p.q_toReal] using! hroot

private theorem tendsto_eLpNorm_add_zero {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (f g : ℕ → PParabolic.Space n → ℝ)
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict D))
    (hg : ∀ k, AEStronglyMeasurable (g k) (volume.restrict D))
    (htf : Tendsto (fun k => eLpNorm (f k) p.q (volume.restrict D)) atTop (𝓝 0))
    (htg : Tendsto (fun k => eLpNorm (g k) p.q (volume.restrict D)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => f k x+g k x) p.q (volume.restrict D)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => eLpNorm (f k) p.q (volume.restrict D)+
      eLpNorm (g k) p.q (volume.restrict D)) atTop (𝓝 0) := by
    simpa only [zero_add] using htf.add htg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    (fun _ => eLpNorm_add_le (Fact.out : 1 ≤ p.q))

/-- The plateau error is bounded by actual shrinking-strip tails of the ORIGINAL field. -/
private theorem tendsto_cutoff_remainder {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hcomp : Dᶜ.Nonempty) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → PParabolic.Space n → ℝ)
    (hχ : ∀ k, AEStronglyMeasurable (χ k) (volume.restrict D))
    (hrange : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    (hplateau : ∀ k x, x ∈ D → r k < Metric.infDist x Dᶜ → χ k x = 1)
    {f : PParabolic.Space n → ℝ} (hf : MemLp f p.q (volume.restrict D)) :
    Tendsto (fun k => eLpNorm (fun x => χ k x*f x-f x) p.q (volume.restrict D))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_indicator_thin_strip p hD hcomp hf r hr) (fun _ => zero_le)
  intro k
  apply eLpNorm_mono_ae (((hχ k).mul hf.aestronglyMeasurable).sub hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  by_cases hstrip : x ∈ {x | Metric.infDist x Dᶜ ≤ r k}
  · rw [indicator_of_mem hstrip]
    have hχ : |χ k x-1| ≤ 1 := abs_le.mpr
      ⟨by linarith only [(hrange k x).1], by linarith only [(hrange k x).2]⟩
    calc
      ‖χ k x*f x-f x‖ = |χ k x-1| *‖f x‖ := by
        rw [show χ k x*f x-f x = (χ k x-1)*f x by ring, norm_mul, Real.norm_eq_abs]
      _ ≤ ‖f x‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ (norm_nonneg (f x))
  · rw [indicator_of_notMem hstrip, Pi.sub_apply, Pi.mul_apply, hplateau k x hx (lt_of_not_ge hstrip), one_mul, sub_self]

private theorem raw_errors_of_class_tendsto {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (z : PParabolic.Sobolev p hD) (φ : ℕ → PParabolic.Space n → ℝ)
    (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) (hcφ : ∀ k, HasCompactSupport (φ k))
    (ht : Tendsto (fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hcφ k)) atTop (𝓝 z)) :
    Tendsto (fun k => eLpNorm (fun x => φ k x-z.val.fst x) p.q (volume.restrict D)) atTop (𝓝 0) ∧
    ∀ i : Fin n, Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-z.val.snd x i) p.q (volume.restrict D)) atTop (𝓝 0) := by
  have hpair := (continuous_subtype_val.tendsto z).comp ht
  have hv := (WithLp.continuous_fst p.q _ _).tendsto z.val |>.comp hpair
  have hg := (WithLp.continuous_snd p.q _ _).tendsto z.val |>.comp hpair
  constructor
  · have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun k => (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hcφ k)).val.fst) z.val.fst).1 hv
    apply hh.congr
    intro k
    exact eLpNorm_congr_ae ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD (φ k) (hφ k) (hcφ k)).1.sub EventuallyEq.rfl)
  · intro i
    apply (PParabolic.FunctionSpaces.Internal.tendsto_coordinate_eLpNorm p hg i).congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD (φ k) (hφ k) (hcφ k)).2] with x hx
    change (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hcφ k)).val.snd x i-z.val.snd x i = _
    rw [hx]
    rfl

/-- Assuming the approximations `ht` and vanishing cutoff cross term `hcross`,
the function `z` lies in the zero-trace subspace. -/
private theorem mem_zeroTrace_of_cutoff_cross_tendsto {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hcomp : Dᶜ.Nonempty)
    (z : PParabolic.Sobolev p hD) (φ χ : ℕ → PParabolic.Space n → ℝ)
    (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) (hcφ : ∀ k, HasCompactSupport (φ k))
    (hχ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k)) (hcχ : ∀ k, HasCompactSupport (χ k))
    (hsχ : ∀ k, tsupport (χ k) ⊆ D)
    (hrange : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hplateau : ∀ k x, x ∈ D → r k < Metric.infDist x Dᶜ → χ k x = 1)
    (ht : Tendsto (fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hcφ k)) atTop (𝓝 z))
    (hcross : Tendsto (fun k => eLpNorm
      (fun x => φ k x • PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x) p.q (volume.restrict D)) atTop (𝓝 0)) :
    z ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  obtain ⟨hv,hg⟩ := raw_errors_of_class_tendsto p hD z φ hφ hcφ ht
  let ψ : ℕ → PParabolic.Space n → ℝ := fun k => χ k*φ k
  have hψ (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := (hχ k).mul (hφ k)
  have hcψ (k : ℕ) : HasCompactSupport (ψ k) := (hcχ k).mul_right
  have hbounded (k : ℕ) (x : PParabolic.Space n) : ‖χ k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hrange k x).1]
    exact (hrange k x).2
  have hmulconv {f : ℕ → PParabolic.Space n → ℝ}
      (hf : Tendsto (fun k => eLpNorm (f k) p.q (volume.restrict D)) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (fun x => χ k x*f k x) p.q (volume.restrict D)) atTop (𝓝 0) := by
    have hsmall : ∀ᶠ k in atTop, eLpNorm (f k) p.q (volume.restrict D) < 1 :=
      hf.eventually_lt_const (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [hsmall] with k hk
    apply eLpNorm_mono ((hχ k).continuous.aestronglyMeasurable.mul
      (aestronglyMeasurable_of_eLpNorm_lt_top (hk.trans ENNReal.one_lt_top)))
    intro x
    rw [Pi.mul_apply, norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbounded k x) (norm_nonneg (f k x))
  have hψv : Tendsto (fun k => eLpNorm (fun x => ψ k x-z.val.fst x) p.q (volume.restrict D))
      atTop (𝓝 0) := by
    have hA (k : ℕ) := PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p
      ((((hφ k).continuous.memLp_of_hasCompactSupport (hcφ k)).restrict D).sub (Lp.memLp z.val.fst))
      (hχ k) (hcχ k)
    have hB (k : ℕ) := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p (Lp.memLp z.val.fst) (hχ k) (hcχ k)).sub
      (Lp.memLp z.val.fst)
    have hh := tendsto_eLpNorm_add_zero p
      (fun k x => χ k x*(φ k x-z.val.fst x)) (fun k x => χ k x*z.val.fst x-z.val.fst x)
      (fun k => (hA k).aestronglyMeasurable) (fun k => (hB k).aestronglyMeasurable)
      (hmulconv hv) (tendsto_cutoff_remainder p hD hcomp r hr χ (fun k => (hχ k).continuous.aestronglyMeasurable) hrange hplateau (Lp.memLp z.val.fst))
    apply hh.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards with x
    dsimp only [ψ]
    simp only [Pi.mul_apply]
    ring
  have hψg (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-z.val.snd x i) p.q (volume.restrict D)) atTop (𝓝 0) := by
    let A : ℕ → PParabolic.Space n → ℝ := fun k x => χ k x*(fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-z.val.snd x i)
    let B : ℕ → PParabolic.Space n → ℝ := fun k x => χ k x*z.val.snd x i-z.val.snd x i
    let C : ℕ → PParabolic.Space n → ℝ := fun k x => φ k x*fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hA (k : ℕ) : MemLp (A k) p.q (volume.restrict D) := PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p
      ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hφ k) (hcφ k)).eval_piLp i |>.sub ((Lp.memLp z.val.snd).eval_piLp i))
      (hχ k) (hcχ k)
    have hB (k : ℕ) : MemLp (B k) p.q (volume.restrict D) :=
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p ((Lp.memLp z.val.snd).eval_piLp i) (hχ k) (hcχ k)).sub
        ((Lp.memLp z.val.snd).eval_piLp i)
    have hC (k : ℕ) : MemLp (C k) p.q (volume.restrict D) := by
      have hd : Continuous (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
        ((hχ k).continuous_fderiv (by norm_num)).clm_apply continuous_const
      exact (((hφ k).continuous.mul hd).memLp_of_hasCompactSupport ((hcφ k).mul_right)).restrict D
    have htC : Tendsto (fun k => eLpNorm (C k) p.q (volume.restrict D)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcross (fun _ => zero_le)
      intro k
      apply eLpNorm_mono (hC k).aestronglyMeasurable
      intro x
      exact PiLp.norm_apply_le (φ k x • PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x) i
    have htAB := tendsto_eLpNorm_add_zero p A B (fun k => (hA k).aestronglyMeasurable)
      (fun k => (hB k).aestronglyMeasurable) (hmulconv (hg i))
      (tendsto_cutoff_remainder p hD hcomp r hr χ (fun k => (hχ k).continuous.aestronglyMeasurable) hrange hplateau ((Lp.memLp z.val.snd).eval_piLp i))
    have hh := tendsto_eLpNorm_add_zero p (fun k x => A k x+B k x) C
      (fun k => ((hA k).add (hB k)).aestronglyMeasurable) (fun k => (hC k).aestronglyMeasurable) htAB htC
    apply hh.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards with x
    rw [show ψ k = χ k*φ k from rfl,
      fderiv_mul ((hχ k).differentiable (by norm_num)).differentiableAt
        ((hφ k).differentiable (by norm_num)).differentiableAt]
    simp only [A,B,C,add_apply,smul_apply,smul_eq_mul]
    ring
  have hconv := PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_globalSmoothClass_of_raw p hD z ψ hψ hcψ hψv hψg
  apply (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD).mem_of_tendsto hconv
  apply Eventually.of_forall
  intro k
  change PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (ψ k) (hψ k) (hcψ k) ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD
  exact PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (ψ k) (hψ k) (hcψ k)
    (tsupport_mul_subset_left.trans (hsχ k))

private theorem exists_smooth_sequence_trace_small {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (T : PParabolic.Sobolev p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D))
    (z : PParabolic.Sobolev p hD) (hz : T z = 0) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) :
    ∃ φ : ℕ → PParabolic.Space n → ℝ, ∃ hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k),
      ∃ hc : ∀ k, HasCompactSupport (φ k), ∀ k,
        ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hc k)-z‖ < δ k ^ 2 ∧
        ‖T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hc k))‖ ≤ ‖T‖*δ k ^ 2 := by
  classical
  choose φ hφ hc herr _ _ using
    (fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_globalSmoothClass_approx hn p hD hb hl z (sq_pos_of_pos (hδ k)))
  refine ⟨φ,hφ,hc,fun k => ⟨herr k,?_⟩⟩
  have heq : T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hc k)) =
      T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hc k)-z) := by rw [map_sub,hz,sub_zero]
  rw [heq]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (herr k).le (show 0 ≤ ‖T‖ from norm_nonneg T))

/-- Real norm consequence of the literal layer moment estimate. -/
private theorem layer_norm_bound_of_moment (p : PParabolic.Exponent) {C δ a b v g : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hestimate : a ^ p.val ≤ C*(δ*b ^ p.val+δ ^ p.val*(v ^ p.val+g ^ p.val))) :
    a ≤ (3*C) ^ (1/p.val)*(δ ^ (1/p.val)*b+δ*(v+g)) := by
  let s := δ ^ (1/p.val)*b+δ*(v+g)
  have hroot : 0 < δ ^ (1/p.val) := Real.rpow_pos_of_pos hδ _
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hx : δ ^ (1/p.val)*b ≤ s := le_add_of_nonneg_right (mul_nonneg hδ.le (add_nonneg hv hg))
  have hy : δ*v ≤ s := by dsimp only [s]; nlinarith only [hδ, hroot, hb, hv, hg]
  have hz : δ*g ≤ s := by dsimp only [s]; nlinarith only [hδ, hroot, hb, hv, hg]
  have hp : p.val ≠ 0 := ne_of_gt p.pos
  have hxp : δ*b ^ p.val = (δ ^ (1/p.val)*b) ^ p.val := by
    rw [Real.mul_rpow (by positivity) hb, ← Real.rpow_mul hδ.le]
    simp only [one_div, inv_mul_cancel₀ hp, Real.rpow_one]
  have hyp : δ ^ p.val*v ^ p.val = (δ*v) ^ p.val := (Real.mul_rpow hδ.le hv).symm
  have hzp : δ ^ p.val*g ^ p.val = (δ*g) ^ p.val := (Real.mul_rpow hδ.le hg).symm
  have hap : a ^ p.val ≤ (3*C)*s ^ p.val := by
    calc
      a ^ p.val ≤ C*(δ*b ^ p.val+δ ^ p.val*(v ^ p.val+g ^ p.val)) := hestimate
      _ = C*((δ ^ (1/p.val)*b) ^ p.val+(δ*v) ^ p.val+(δ*g) ^ p.val) := by
        rw [hxp, ← hyp, ← hzp]; ring
      _ ≤ C*(s ^ p.val+s ^ p.val+s ^ p.val) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (Real.rpow_le_rpow (mul_nonneg hroot.le hb) hx p.pos.le)
          (Real.rpow_le_rpow (mul_nonneg hδ.le hv) hy p.pos.le))
          (Real.rpow_le_rpow (mul_nonneg hδ.le hg) hz p.pos.le)) hC.le
      _ = (3*C)*s ^ p.val := by ring
  have hK : 0 < 3*C := by positivity
  have heq : ((3*C) ^ (1/p.val)*s) ^ p.val = (3*C)*s ^ p.val := by
    rw [Real.mul_rpow (by positivity) hs, ← Real.rpow_mul hK.le]
    simp only [one_div, inv_mul_cancel₀ hp, Real.rpow_one]
  exact (Real.rpow_le_rpow_iff ha (mul_nonneg (Real.rpow_nonneg hK.le _) hs) p.pos).1
    (hap.trans_eq heq.symm)

private theorem cutoff_cross_rate_bound (p : PParabolic.Exponent) {C K M δ a b v g V G X : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : 0 ≤ b) (hbsmall : b ≤ M*δ ^ 2) (hv : v ≤ V+δ ^ 2) (hg : g ≤ G+δ ^ 2)
    (hlayer : a ≤ K*(δ ^ (1/p.val)*b+δ*(v+g))) (hcross : X ≤ C/δ*a) :
    X ≤ C*K*(M*δ+V+G+2*δ ^ 2) := by
  have hpow : δ ^ (1/p.val) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (one_div_pos.mpr p.pos).le
  have hterm : δ ^ (1/p.val)*b+δ*(v+g) ≤ M*δ ^ 2+δ*((V+δ ^ 2)+(G+δ ^ 2)) := by
    exact add_le_add ((mul_le_mul_of_nonneg_right hpow hb).trans (by simpa only [one_mul] using hbsmall))
      (mul_le_mul_of_nonneg_left (add_le_add hv hg) hδ.le)
  calc
    X ≤ C/δ*a := hcross
    _ ≤ C/δ*(K*(δ ^ (1/p.val)*b+δ*(v+g))) :=
      mul_le_mul_of_nonneg_left hlayer (div_nonneg hC hδ.le)
    _ ≤ C/δ*(K*(M*δ ^ 2+δ*((V+δ ^ 2)+(G+δ ^ 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm hK) (div_nonneg hC hδ.le)
    _ = C*K*(M*δ+V+G+2*δ ^ 2) := by field_simp;ring


private theorem lpNorm_pow_eq_moment {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] (p : PParabolic.Exponent) {μ : Measure α} {f : α → X}
    (hf : AEStronglyMeasurable f μ) :
    lpNorm f p.q μ ^ p.val = ∫ x, ‖f x‖ ^ p.val ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (p := p.q)
    (ne_of_gt (ENNReal.ofReal_pos.mpr p.pos)) ENNReal.ofReal_ne_top hf, p.q_toReal,
    ← Real.rpow_mul (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)),
    inv_mul_cancel₀ p.pos.ne', Real.rpow_one]

private theorem integral_indicator_norm_rpow {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] (p : PParabolic.Exponent) {D S : Set (PParabolic.Space n)}
    (hS : MeasurableSet S) (f : PParabolic.Space n → X)
    (hf : MemLp f p.q (volume.restrict D)) :
    lpNorm (S.indicator f) p.q (volume.restrict D) ^ p.val =
      ∫ x in {x | x ∈ D ∧ x ∈ S}, ‖f x‖ ^ p.val := by
  rw [lpNorm_pow_eq_moment p (hf.indicator hS.nullMeasurableSet).aestronglyMeasurable]
  have heq : (fun x => ‖S.indicator f x‖ ^ p.val) =
      S.indicator (fun x => ‖f x‖ ^ p.val) := by
    funext x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, norm_zero, Real.zero_rpow p.pos.ne']
  rw [heq, integral_indicator hS, Measure.restrict_restrict hS, inter_comm]
  rfl

private theorem cutoff_cross_lpNorm_bound {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (χgrad : PParabolic.Space n → PParabolic.HilbertVec n) {a C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hgrad : ∀ x, ‖χgrad x‖ ≤ C/ε)
    (hzero : ∀ x ∈ D, a < Metric.infDist x Dᶜ → χgrad x = 0) :
    lpNorm (fun x => φ x • χgrad x) p.q (volume.restrict D) ≤
      C/ε * lpNorm ({x | Metric.infDist x Dᶜ ≤ a}.indicator φ) p.q (volume.restrict D) := by
  let S : Set (PParabolic.Space n) := {x | Metric.infDist x Dᶜ ≤ a}
  have hS : MeasurableSet S :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hf : MemLp (S.indicator φ) p.q (volume.restrict D) :=
    (((hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D).indicator hS.nullMeasurableSet)
  have hbound : ∀ᵐ x ∂volume.restrict D,
      ‖φ x • χgrad x‖ ≤ ‖(C/ε) • S.indicator φ x‖ := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs, norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hC hε.le)]
      exact (mul_le_mul_of_nonneg_left (hgrad x) (norm_nonneg (φ x))).trans_eq (mul_comm _ _)
    · rw [indicator_of_notMem hs, smul_zero, norm_zero, hzero x hx (lt_of_not_ge hs), smul_zero, norm_zero]
  have hg : MemLp (fun x => (C/ε) • S.indicator φ x) p.q (volume.restrict D) := hf.const_smul (C/ε)
  by_cases hmeas : AEStronglyMeasurable (fun x => φ x • χgrad x) (volume.restrict D)
  · rw [← toReal_eLpNorm (p := p.q), ← toReal_eLpNorm (p := p.q)]
    calc
      _ ≤ (eLpNorm (fun x => (C/ε) • S.indicator φ x) p.q (volume.restrict D)).toReal :=
        ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hmeas hbound)
      _ = _ := by
        rw [toReal_eLpNorm (p := p.q)]
        change lpNorm ((C/ε) • S.indicator φ) p.q (volume.restrict D) = _
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (div_nonneg hC hε.le),
          toReal_eLpNorm (p := p.q)]
  · rw [lpNorm_of_not_aestronglyMeasurable hmeas]
    exact mul_nonneg (div_nonneg hC hε.le) lpNorm_nonneg


private theorem lpNorm_raw_errors_le_class_error {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.Sobolev p hD)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    lpNorm (fun x => φ x-z.val.fst x) p.q (volume.restrict D) ≤
      ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hcφ-z‖ ∧
    lpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient φ x-z.val.snd x) p.q (volume.restrict D) ≤
      ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hcφ-z‖ := by
  let a := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hcφ
  have hv : lpNorm (fun x => φ x-z.val.fst x) p.q (volume.restrict D) = ‖(a-z).val.fst‖ := by
    change lpNorm (φ-(z.val.fst : PParabolic.Space n → ℝ)) p.q (volume.restrict D) = _
    rw [← toReal_eLpNorm (p := p.q), Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    exact ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD φ hφ hcφ).1.sub EventuallyEq.rfl).symm.trans
      (Lp.coeFn_sub a.val.fst z.val.fst).symm
  have hg : lpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient φ x-z.val.snd x) p.q (volume.restrict D) =
      ‖(a-z).val.snd‖ := by
    change lpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient φ-(z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) p.q (volume.restrict D) = _
    rw [← toReal_eLpNorm (p := p.q), Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    exact ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD φ hφ hcφ).2.sub EventuallyEq.rfl).symm.trans
      (Lp.coeFn_sub a.val.snd z.val.snd).symm
  exact ⟨hv.trans_le (WithLp.norm_fst_le _ (a-z).val),
    hg.trans_le (WithLp.norm_snd_le _ (a-z).val)⟩

private theorem lpNorm_indicator_le_tail_add_error {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] (p : PParabolic.Exponent) {μ : Measure α} {f g : α → X}
    (hf : MemLp f p.q μ) (hg : MemLp g p.q μ) {S : Set α} (hS : MeasurableSet S) :
    lpNorm (S.indicator f) p.q μ ≤ lpNorm (S.indicator g) p.q μ+lpNorm (f-g) p.q μ := by
  have hfg := hf.sub hg
  have hmono : lpNorm (S.indicator (f-g)) p.q μ ≤ lpNorm (f-g) p.q μ := by
    rw [← toReal_eLpNorm (p := p.q),
      ← toReal_eLpNorm (p := p.q)]
    exact ENNReal.toReal_mono hfg.eLpNorm_ne_top (eLpNorm_indicator_le (f-g) hS.nullMeasurableSet)
  calc
    _ ≤ lpNorm (S.indicator g) p.q μ+lpNorm (S.indicator f-S.indicator g) p.q μ :=
      lpNorm_le_lpNorm_add_lpNorm_sub' (hg.indicator hS.nullMeasurableSet) (Fact.out : 1 ≤ p.q)
    _ = lpNorm (S.indicator g) p.q μ+lpNorm (S.indicator (f-g)) p.q μ := by
      rw [show S.indicator (f-g) = S.indicator f-S.indicator g from indicator_sub S f g]
    _ ≤ lpNorm (S.indicator g) p.q μ+lpNorm (f-g) p.q μ := add_le_add_right hmono _

/-- Assuming the layer moment bound, its moment integrand is integrable under the
stated hypotheses. -/
private theorem layer_lpNorm_of_moment {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (_hD : IsOpen D) (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ)
    (t : Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D))
    (ht : (t : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ => φ ξ.toVec))
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hmoment : (∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ δ}, |φ x| ^ p.val) ≤
      C*(δ*(∫ ξ : PParabolic.HilbertVec n, |φ ξ.toVec| ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)+
        δ ^ p.val*(∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C*δ},
          |φ x| ^ p.val+‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val))) :
    lpNorm ({x | Metric.infDist x Dᶜ ≤ δ}.indicator φ) p.q (volume.restrict D) ≤
      (3*C) ^ (1/p.val)*(δ ^ (1/p.val)*‖t‖+δ*(
        lpNorm ({x | Metric.infDist x Dᶜ ≤ C*δ}.indicator φ) p.q (volume.restrict D)+
        lpNorm ({x | Metric.infDist x Dᶜ ≤ C*δ}.indicator (PParabolic.FunctionSpaces.smoothSpatialGradient φ))
          p.q (volume.restrict D))) := by
  have hS (a : ℝ) : MeasurableSet {x : PParabolic.Space n | Metric.infDist x Dᶜ ≤ a} :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hv : MemLp φ p.q (volume.restrict D) :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D
  have hg := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hφ hcφ
  have hq0 : p.q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr p.pos)
  have hqtop : p.q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvg : Integrable (fun x => |φ x| ^ p.val)
      (volume.restrict {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C*δ}) := by
    simpa only [p.q_toReal, Real.norm_eq_abs] using
      (hv.integrable_norm_rpow hq0 hqtop).mono_measure (Measure.restrict_mono
        (show {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C*δ} ⊆ D from fun x hx => hx.1) le_rfl)
  have hgg : Integrable (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val)
      (volume.restrict {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C*δ}) := by
    simpa only [p.q_toReal] using
      (hg.integrable_norm_rpow hq0 hqtop).mono_measure (Measure.restrict_mono
        (show {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C*δ} ⊆ D from fun x hx => hx.1) le_rfl)
  have hb : ‖t‖ ^ p.val = ∫ ξ : PParabolic.HilbertVec n, |φ ξ.toVec| ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D := by
    calc
      _ = lpNorm (t : PParabolic.HilbertVec n → ℝ) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ^ p.val := by
        rw [← toReal_eLpNorm (p := p.q), Lp.norm_def]
      _ = ∫ ξ : PParabolic.HilbertVec n, ‖t ξ‖ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D :=
        lpNorm_pow_eq_moment p (Lp.memLp t).aestronglyMeasurable
      _ = _ := integral_congr_ae (ht.fun_comp (fun x : ℝ => |x| ^ p.val))
  apply layer_norm_bound_of_moment p hC hδ lpNorm_nonneg (norm_nonneg t)
    lpNorm_nonneg lpNorm_nonneg
  rw [integral_indicator_norm_rpow p (hS δ) φ hv,
    integral_indicator_norm_rpow p (hS (C*δ)) φ hv,
    integral_indicator_norm_rpow p (hS (C*δ)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ) hg, hb]
  simpa only [Real.norm_eq_abs, integral_add hvg hgg, mem_ofPred_eq] using hmoment


private theorem tendsto_lpNorm_indicator_thin_strip {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hcomp : Dᶜ.Nonempty) {f : PParabolic.Space n → X} (hf : MemLp f p.q (volume.restrict D))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k => lpNorm ({x | Metric.infDist x Dᶜ ≤ r k}.indicator f)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
  have hh := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
    (tendsto_eLpNorm_indicator_thin_strip p hD hcomp hf r hr)
  have hS (k : ℕ) : MeasurableSet {x : PParabolic.Space n | Metric.infDist x Dᶜ ≤ r k} :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  simpa only [Function.comp_def, toReal_eLpNorm (p := p.q),
    ENNReal.toReal_zero] using hh

/-- Assuming the layer moment bounds `hmoment`, cutoff gradient bounds `hgrad`,
and the stated approximation hypotheses, the physical cross term vanishes;
strip norms are evaluated on the original `z`. -/
private theorem tendsto_cutoff_cross_of_moments {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hcomp : Dᶜ.Nonempty) (z : PParabolic.Sobolev p hD)
    (φ χ : ℕ → PParabolic.Space n → ℝ)
    (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) (hcφ : ∀ k, HasCompactSupport (φ k))
    (hχ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (hδ1 : ∀ k, δ k ≤ 1)
    (htδ : Tendsto δ atTop (𝓝 0))
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hgrad : ∀ k x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x‖ ≤ C/δ k)
    (hzero : ∀ k x, x ∈ D → δ k < Metric.infDist x Dᶜ → PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x = 0)
    (t : ℕ → Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D))
    (ht : ∀ k, (t k : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ => φ k ξ.toVec))
    {M : ℝ} (hbsmall : ∀ k, ‖t k‖ ≤ M*δ k ^ 2)
    (happrox : ∀ k, ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hcφ k)-z‖ ≤ δ k ^ 2)
    (hmoment : ∀ k,
      (∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ δ k}, |φ k x| ^ p.val) ≤
        L*(δ k*(∫ ξ : PParabolic.HilbertVec n, |φ k ξ.toVec| ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)+
          δ k ^ p.val*(∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ L*δ k},
            |φ k x| ^ p.val+‖PParabolic.FunctionSpaces.smoothSpatialGradient (φ k) x‖ ^ p.val))) :
    Tendsto (fun k => eLpNorm (fun x => φ k x • PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
  let S : ℕ → Set (PParabolic.Space n) := fun k => {x | Metric.infDist x Dᶜ ≤ L*δ k}
  let V : ℕ → ℝ := fun k => lpNorm ((S k).indicator z.val.fst) p.q (volume.restrict D)
  let G : ℕ → ℝ := fun k => lpNorm ((S k).indicator z.val.snd) p.q (volume.restrict D)
  have hS (k : ℕ) : MeasurableSet (S k) :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hV : Tendsto V atTop (𝓝 0) := tendsto_lpNorm_indicator_thin_strip p hD hcomp
    (Lp.memLp z.val.fst) (fun k => L*δ k) (by simpa only [mul_zero] using htδ.const_mul L)
  have hG : Tendsto G atTop (𝓝 0) := tendsto_lpNorm_indicator_thin_strip p hD hcomp
    (Lp.memLp z.val.snd) (fun k => L*δ k) (by simpa only [mul_zero] using htδ.const_mul L)
  let K : ℝ := (3*L) ^ (1/p.val)
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  let X : ℕ → ℝ := fun k => lpNorm (fun x => φ k x • PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x)
    p.q (volume.restrict D)
  have hbound (k : ℕ) : X k ≤ C*K*(M*δ k+V k+G k+2*δ k ^ 2) := by
    have hv : MemLp (φ k) p.q (volume.restrict D) :=
      ((hφ k).continuous.memLp_of_hasCompactSupport (hcφ k)).restrict D
    have hg := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) (hφ k) (hcφ k)
    have herr := lpNorm_raw_errors_le_class_error p hD z (φ k) (hφ k) (hcφ k)
    have hvbound : lpNorm ((S k).indicator (φ k)) p.q (volume.restrict D) ≤ V k+δ k ^ 2 := by
      exact (lpNorm_indicator_le_tail_add_error p hv (Lp.memLp z.val.fst) (hS k)).trans
        (add_le_add_right (herr.1.trans (happrox k)) _)
    have hgbound : lpNorm ((S k).indicator (PParabolic.FunctionSpaces.smoothSpatialGradient (φ k))) p.q (volume.restrict D) ≤
        G k+δ k ^ 2 := by
      exact (lpNorm_indicator_le_tail_add_error p hg (Lp.memLp z.val.snd) (hS k)).trans
        (add_le_add_right (herr.2.trans (happrox k)) _)
    exact cutoff_cross_rate_bound p hC.le hK (hδ k) (hδ1 k) (norm_nonneg (t k))
      (hbsmall k) hvbound hgbound
      (layer_lpNorm_of_moment p hD (φ k) (hφ k) (hcφ k) (t k) (ht k) hL (hδ k) (hmoment k))
      (cutoff_cross_lpNorm_bound p hD (φ k) (hφ k) (hcφ k) (PParabolic.FunctionSpaces.smoothSpatialGradient (χ k))
        hC.le (hδ k) (hgrad k) (hzero k))
  have hlim : Tendsto (fun k => C*K*(M*δ k+V k+G k+2*δ k ^ 2)) atTop (𝓝 0) := by
    have hh := (((htδ.const_mul M).add hV).add hG).add ((htδ.pow 2).const_mul 2)
    simpa only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using hh.const_mul (C*K)
  have hX : Tendsto X atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => lpNorm_nonneg) hbound
  have hmem (k : ℕ) : MemLp (fun x => φ k x • PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x)
      p.q (volume.restrict D) := by
    have hcont := ((hχ k).continuous_fderiv (by norm_num))
    have hcontG : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient (χ k)) := by
      exact (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_pi (fun i => hcont.clm_apply continuous_const))
    exact (((hφ k).continuous.smul hcontG).memLp_of_hasCompactSupport ((hcφ k).smul_right)).restrict D
  have hh := ENNReal.continuous_ofReal.tendsto 0 |>.comp hX
  simpa only [Function.comp_def, X, ofReal_lpNorm (hmem _), ENNReal.ofReal_zero] using hh

/-- If a continuous linear map `T` agrees with smooth boundary values as in
`hT`, then it vanishes on the zero-trace subspace. -/
private theorem zeroTraceSubspace_le_ker_of_smooth_values {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (T : PParabolic.Sobolev p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D))
    (hT : ∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      (T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc) : PParabolic.HilbertVec n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ => φ ξ.toVec)) :
    PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ≤ T.ker := by
  change (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD : Set (PParabolic.Sobolev p hD)) ⊆ (T.ker : Set (PParabolic.Sobolev p hD))
  rw [PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses p hD]
  apply closure_minimal ?_ T.isClosed_ker
  intro z hz
  obtain ⟨φ,hφ,hc,hs,hz⟩ := hz
  have heq : z = PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc := Subtype.ext hz
  rw [heq]
  change T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc) = 0
  apply Lp.ext
  filter_upwards [hT φ hφ hc, PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary D,
    Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)] with ξ hv hx hzero
  obtain ⟨x,hxf,rfl⟩ := hx
  have hxn : x ∉ D := by
    have hh : x ∉ interior D := hxf.2
    simpa only [hD.interior_eq] using hh
  have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxn (hs h))
  exact hv.trans (hφzero.trans hzero.symm)


/-- Assuming the layer moment bound `hlayer`, the spatial trace kernel equals
the zero-trace subspace. -/
private theorem spatialTrace_ker_of_layer_moments {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {L δ0 : ℝ} (hL : 0 < L) (hδ0 : 0 < δ0)
    (hlayer : ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ (φ : PParabolic.Space n → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hcφ : HasCompactSupport φ),
        (∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ δ}, |φ x| ^ p.val) ≤
          L*(δ*(∫ ξ : PParabolic.HilbertVec n, |φ ξ.toVec| ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)+
            δ ^ p.val*(∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ L*δ},
              |φ x| ^ p.val+‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ^ p.val))) :
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl).ker = PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  classical
  apply le_antisymm
  · intro z hz
    change PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl z = 0 at hz
    let α : ℝ := min (δ0/2) 1
    have hα : 0 < α := lt_min (half_pos hδ0) zero_lt_one
    let δ : ℕ → ℝ := fun k => α/((k : ℝ)+1)
    have hδ (k : ℕ) : 0 < δ k := div_pos hα (by positivity)
    have hδα (k : ℕ) : δ k ≤ α := div_le_self hα.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
    have hδ1 (k : ℕ) : δ k ≤ 1 := (hδα k).trans (min_le_right _ _)
    have hδlt (k : ℕ) : δ k < δ0 :=
      lt_of_le_of_lt ((hδα k).trans (min_le_left _ _)) (half_lt_self hδ0)
    have htδ : Tendsto δ atTop (𝓝 0) := by
      simpa only [δ, div_eq_mul_inv, one_div, one_mul, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul α
    obtain ⟨φ,hφ,hcφ,happrox⟩ := exists_smooth_sequence_trace_small hn p hD hb hl
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl) z hz δ hδ
    obtain ⟨Cn,hCn,hcut⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_quantitative_interior_cutoff n hn
    choose χ hχ hcχ hsχ hrange hplateau hgrad hzero using
      (fun k => hcut D hD hb (δ k/3) (div_pos (hδ k) (by norm_num)))
    have hscale (k : ℕ) : 3*(δ k/3) = δ k := by ring
    have hplateau' (k : ℕ) (x : PParabolic.Space n) (hx : x ∈ D)
        (hs : δ k < Metric.infDist x Dᶜ) : χ k x = 1 := by
      apply hplateau k x hx
      rwa [hscale]
    have hgrad' (k : ℕ) (x : PParabolic.Space n) :
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x‖ ≤ (3*Cn)/δ k := by
      calc
        _ ≤ Cn/(δ k/3) := hgrad k x
        _ = _ := by field_simp
    have hzero' (k : ℕ) (x : PParabolic.Space n) (hx : x ∈ D)
        (hs : δ k < Metric.infDist x Dᶜ) : PParabolic.FunctionSpaces.smoothSpatialGradient (χ k) x = 0 := by
      apply hzero k x
      right
      rwa [hscale]
    have hcross := tendsto_cutoff_cross_of_moments p hD (complement_nonempty_of_bounded hn hb)
      z φ χ hφ hcφ hχ δ hδ hδ1 htδ (by positivity : 0 < 3*Cn) hL hgrad' hzero'
      (fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hcφ k)))
      (fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p hD hb hl (φ k) (hφ k) (hcφ k))
      (fun k => (happrox k).2) (fun k => (happrox k).1.le)
      (fun k => hlayer (δ k) (hδ k) (hδlt k) (φ k) (hφ k) (hcφ k))
    have hconv : Tendsto (fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hcφ k)) atTop (𝓝 z) := by
      apply tendsto_iff_norm_sub_tendsto_zero.2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_pow (by decide : 2 ≠ 0)] using htδ.pow 2)
        (fun _ => norm_nonneg _) (fun k => (happrox k).1.le)
    exact mem_zeroTrace_of_cutoff_cross_tendsto p hD (complement_nonempty_of_bounded hn hb)
      z φ χ hφ hcφ hχ hcχ hsχ hrange δ htδ hplateau' hconv hcross
  · exact zeroTraceSubspace_le_ker_of_smooth_values p hD (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl)
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p hD hb hl)

/-- The actual trace kernel equals the original full-norm closure of compact interior smooth classes. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) :
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl).ker = PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  obtain ⟨L, hL, δ0, hδ0, hlayer⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_boundary_layer_moment_estimate hn hD hb hl p
  exact Wiener.BoundaryTrace.spatialTrace_ker_of_layer_moments hn p hD hb hl hL hδ0 hlayer

end Wiener.BoundaryTrace
end
