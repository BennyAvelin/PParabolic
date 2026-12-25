/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
public import PParabolic.Equation.Operator.Flux.Singular
public import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FluxStructure
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
import Mathlib.Analysis.Calculus.Deriv.Prod
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Graph-space, zero-trace Poincare, and shifted-flux prerequisites. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

private theorem dd11_coord_line_holder {n : ℕ} (hn : 1 ≤ n)
    {p R r : ℝ} (hp : 1 < p) (hR : 0 < R) (hr : r < R / 2)
    {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfs : tsupport f ⊆ {y : PParabolic.Space n | ∀ i : Fin n, |y i| ≤ r}) :
    ∀ x : PParabolic.Space n, (∀ i : Fin n, |x i| ≤ R / 2) →
      |f x| ^ p ≤ R ^ (p - 1) *
        (∫ t in (-(R / 2))..x (⟨0, by omega⟩ : Fin n),
          |(fderiv ℝ f (Function.update x (⟨0, by omega⟩ : Fin n) t))
            (PParabolic.FunctionSpaces.Internal.basisVec (⟨0, by omega⟩ : Fin n))| ^ p) := by
  classical
  intro x hx
  let i : Fin n := ⟨0, by omega⟩
  let g : PParabolic.Space n → ℝ := fun y => (fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec i)
  let ell : ℝ → PParabolic.Space n := fun t => Function.update x i t
  let d : ℝ → ℝ := fun t => g (ell t)
  have ha : -(R / 2) ≤ x i := by
    have := hx i
    dsimp [i] at this ⊢
    rw [abs_le] at this
    linarith
  have hderivsupp : Function.support g ⊆ {y : PParabolic.Space n | ∀ j : Fin n, |y j| ≤ r} := by
    intro y hy j
    have hyts : y ∈ tsupport f := by
      apply support_fderiv_subset (𝕜 := ℝ) (f := f)
      change (fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec i) ≠ 0 at hy
      intro hz
      rw [hz] at hy
      exact hy rfl
    exact hfs hyts j
  have hφ1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hderivcont : Continuous g :=
    (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hellcont : Continuous ell := by
    apply continuous_pi
    intro j
    by_cases hij : j = i
    · subst j
      change Continuous id
      exact continuous_id
    · have hc : (fun t : ℝ => ell t j) = fun _ => x j := by
        funext t
        simp [ell, Function.update_of_ne hij]
      rw [hc]
      exact continuous_const
  have hdcont : Continuous d := by
    exact hderivcont.comp hellcont
  have hdsupp : Function.support d ⊆ Set.Icc (-(R / 2)) (R / 2) := by
    intro t ht
    have hcoord := hderivsupp ht i
    have htbound : |t| ≤ r := by simpa [ell, i] using hcoord
    rw [abs_le] at htbound
    constructor <;> linarith
  have hdcompact : HasCompactSupport d := by
    change IsCompact (tsupport d)
    exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport d)
      (closure_minimal hdsupp isClosed_Icc)
  have hdmem : MemLp d (.ofReal p) volume := hdcont.memLp_of_hasCompactSupport hdcompact
  have hline (t : ℝ) : HasDerivAt ell (PParabolic.FunctionSpaces.Internal.basisVec i) t := by
    apply hasDerivAt_pi.2
    intro j
    by_cases hij : j = i
    · subst j
      change HasDerivAt id 1 t
      exact hasDerivAt_id t
    · have hc : (fun s : ℝ => ell s j) = fun _ => x j := by
        funext s
        simp [ell, Function.update_of_ne hij]
      rw [hc]
      simpa [PParabolic.FunctionSpaces.Internal.basisVec, hij] using (hasDerivAt_const t (x j))
  have hcomp (t : ℝ) : HasDerivAt (fun s => f (ell s)) (d t) t := by
    have houter : HasFDerivAt f (fderiv ℝ f (ell t)) (ell t) :=
      ((hφ1.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have h := (houter.comp t (hline t).hasFDerivAt).hasDerivAt
    have hval :
        ((fderiv ℝ f (ell t) ∘SL ContinuousLinearMap.toSpanSingleton ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) 1) = d t := by
      simp [d, g, ContinuousLinearMap.comp_apply]
    rw [hval] at h
    exact h
  have hderivD (t : ℝ) : HasDerivAt (fun s => f (ell s)) (d t) t := hcomp t
  have hDintegrable : IntervalIntegrable d volume (-(R / 2)) (x i) :=
    hdcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hcomp t) hDintegrable
  have hleftzero : f (ell (-(R / 2))) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hts
    have hcoord := hfs hts i
    have habs : |(ell (-(R / 2))) i| = R / 2 := by simp [ell, i, abs_of_nonpos (by linarith : -(R / 2 : ℝ) ≤ 0)]
    rw [habs] at hcoord
    exact (not_le_of_gt hr) hcoord
  rw [hleftzero] at hFTC
  have hFTC' : (∫ t in (-(R / 2))..x i, d t) = f x := by
    have hxline : ell (x i) = x := by
      ext j
      by_cases hij : j = i
      · subst j
        simp [ell]
      · simp [ell, Function.update_of_ne hij]
    simpa [ell, hxline] using hFTC
  have habs : |f x| ≤ ∫ t in (-(R / 2))..x i, |d t| := by
    rw [← hFTC']
    exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-(R / 2)) (x i))
  have hμ : IsFiniteMeasure μ := by
    rw [MeasureTheory.isFiniteMeasure_restrict]
    dsimp [μ]
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hμinst : IsFiniteMeasure μ := hμ
  have hdmemI : MemLp d (.ofReal p) μ := by
    exact hdmem.restrict _
  have h1memI : MemLp (fun _ : ℝ => (1 : ℝ)) (.ofReal (p / (p - 1))) μ :=
    memLp_const 1
  have hpq : p.HolderConjugate (p / (p - 1)) := by
    exact (Real.HolderConjugate.conjExponent hp)
  have hholder0 := integral_mul_norm_le_Lp_mul_Lq hpq hdmemI h1memI
  have hholder :
      (∫ t in (-(R / 2))..x i, |d t|) ≤
        (∫ t in (-(R / 2))..x i, |d t| ^ p) ^ (1 / p) *
          (x i + R / 2) ^ (1 / (p / (p - 1))) := by
    have hmass : μ.real Set.univ = x i + R / 2 := by
      dsimp [μ]
      rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Ioc]
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ x i - (-(R / 2)))]
      ring
    have htmp :
        (∫ t, ‖d t‖ * ‖(1 : ℝ)‖ ∂μ) ≤
          (∫ t, ‖d t‖ ^ p ∂μ) ^ (1 / p) *
            (∫ t, ‖(1 : ℝ)‖ ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) := hholder0
    have hInt1 : (∫ t in (-(R / 2))..x i, |d t|) = ∫ t, ‖d t‖ ∂μ := by
      rw [intervalIntegral.integral_of_le ha]
      rfl
    have hIntP : (∫ t in (-(R / 2))..x i, |d t| ^ p) = ∫ t, ‖d t‖ ^ p ∂μ := by
      rw [intervalIntegral.integral_of_le ha]
      rfl
    have hconst :
        (∫ t, ‖(1 : ℝ)‖ ^ (p / (p - 1)) ∂μ) = μ.real Set.univ := by
      simp only [norm_one, Real.one_rpow, MeasureTheory.integral_const, smul_eq_mul,
        mul_one]
    rw [hconst, hmass] at htmp
    calc
      _ = ∫ t, ‖d t‖ ∂μ := hInt1
      _ ≤ (∫ t, ‖d t‖ ^ p ∂μ) ^ (1 / p) *
          (x i + R / 2) ^ (1 / (p / (p - 1))) := by
        have htmp' :
            (∫ t, ‖d t‖ ∂μ) ≤ (∫ t, ‖d t‖ ^ p ∂μ) ^ (1 / p) *
              (x i + R / 2) ^ (1 / (p / (p - 1))) := by
          simpa only [norm_one, mul_one] using htmp
        exact htmp' 
      _ = _ := by rw [← hIntP]
  have hlen : x i + R / 2 ≤ R := by
    have := hx i
    rw [abs_le] at this
    linarith
  have hA : 0 ≤ (∫ t in (-(R / 2))..x i, |d t| ^ p) := by
    apply intervalIntegral.integral_nonneg ha
    intro t ht
    exact Real.rpow_nonneg (abs_nonneg (d t)) p
  have hholderR :
      (∫ t in (-(R / 2))..x i, |d t|) ≤
        (∫ t in (-(R / 2))..x i, |d t| ^ p) ^ (1 / p) * R ^ (1 / (p / (p - 1))) := by
    apply hholder.trans
    apply mul_le_mul_of_nonneg_left
    · have hp0 : 0 < p := lt_trans zero_lt_one hp
      have hqpos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
      exact Real.rpow_le_rpow (by linarith : 0 ≤ x i + R / 2) hlen
        (one_div_nonneg.mpr hqpos.le)
    · exact Real.rpow_nonneg hA (1 / p)
  have habsR : |f x| ≤
      (∫ t in (-(R / 2))..x i, |d t| ^ p) ^ (1 / p) *
        R ^ (1 / (p / (p - 1))) := habs.trans hholderR
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpow := Real.rpow_le_rpow (abs_nonneg (f x)) habsR (le_of_lt hp0)
  have htarget : (1 / p) * p = 1 := by field_simp
  have hconj : (1 / (p / (p - 1))) * p = p - 1 := by field_simp
  have hqpos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  have hRexp : 0 ≤ 1 / (p / (p - 1)) := one_div_nonneg.mpr hqpos.le
  have hAexp : 0 ≤ 1 / p := one_div_nonneg.mpr (le_of_lt hp0)
  have hpowmul : (∫ t in (-(R / 2))..x i, |d t| ^ p) ^ (1 / p) *
        R ^ (1 / (p / (p - 1))) ≥ 0 :=
    mul_nonneg (Real.rpow_nonneg hA (1 / p))
      (Real.rpow_nonneg hR.le (1 / (p / (p - 1))))
  calc
    |f x| ^ p ≤
        ((∫ t in (-(R / 2))..x i, |d t| ^ p) ^ (1 / p) *
          R ^ (1 / (p / (p - 1)))) ^ p := hpow
    _ = R ^ (p - 1) * (∫ t in (-(R / 2))..x i, |d t| ^ p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hA (1 / p))
          (Real.rpow_nonneg hR.le (1 / (p / (p - 1)))),
        ← Real.rpow_mul hA (1 / p) p,
        ← Real.rpow_mul hR.le (1 / (p / (p - 1))) p, htarget, hconj,
        Real.rpow_one]
      ring
  

/-- The equal-value graph space for a bounded open Dirichlet domain is closed,
separable, and reflexive; its value inclusion into `L²` is continuous,
injective, and has dense range. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    IsClosed (PParabolic.MixedGraph p hD : Set (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D))) ∧
    TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) ∧
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.MixedGraph p hD)) ∧
    Continuous (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) ∧
    Function.Injective (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) ∧
    DenseRange (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) := by
  let _ : NeZero n := ⟨by omega⟩
  have hA1 := PParabolic.FunctionSpaces.Internal.source_function_space_A1 p hD
  have hA2 := PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb
  refine ⟨PParabolic.FunctionSpaces.Internal.sourceMixedGraph_isClosed p hD, ?_, hA1.2.1,
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous, hA2.1, hA2.2.1⟩
  let _ : Fact (p.q ≠ ⊤) := ⟨p.q_lt_top.ne⟩
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD) := inferInstance
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp D) := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp D
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) := inferInstance
  let _ : TopologicalSpace.SeparableSpace
      (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := inferInstance
  infer_instance

private theorem dd11_normLp_tendsto_of_sub
    {n : ℕ} {p : ENNReal} {μ : Measure (PParabolic.Space n)} (hp : 1 ≤ p)
    {F : ℕ → PParabolic.Space n → ℝ} {f : PParabolic.Space n → ℝ}
    (hF : ∀ k, MemLp (F k) p μ) (hf : MemLp f p μ)
    (h : Tendsto (fun k => eLpNorm (fun x => F k x - f x) p μ) atTop (𝓝 0)) :
    Tendsto (fun k => (eLpNorm (F k) p μ).toReal) atTop
      (𝓝 (eLpNorm f p μ).toReal) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have ht : Tendsto (fun k => (hF k).toLp (F k)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).2
      (by simpa only [Pi.sub_apply] using! h)
  simpa only [Lp.norm_toLp] using ht.norm

private theorem dd11_deriv_support_subset {n : ℕ} {f : PParabolic.Space n → ℝ}
    {D : Set (PParabolic.Space n)} (hsub : tsupport f ⊆ D) (i : Fin n) :
    Function.support (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D := by
  intro x hx
  apply hsub
  apply support_fderiv_subset (𝕜 := ℝ) (f := f)
  change (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i) ≠ 0 at hx
  intro hz
  rw [hz] at hx
  exact hx rfl

private theorem dd11_smooth_poincare
    {n : ℕ} (hn : 1 ≤ n) [NeZero n] (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (_hD : IsOpen D)
    {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hpr : p.val * r ≤ R)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ D)
    (hcoord : ∀ x ∈ tsupport φ, ∀ i : Fin n, |x i| ≤ r) :
    (eLpNorm φ p.q (volume.restrict D)).toReal ≤
      R * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
        (fun i : Fin n => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q
          (volume.restrict D)).toReal := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.HilbertVec.ofVec (fun j : Fin n => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec j))
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hcoord0 (x : PParabolic.Space n) (hx : x ∈ tsupport φ) : |x i| ≤ r := hcoord x hx i
  have hs := PParabolic.FunctionSpaces.Internal.smooth_poincare_coord hφ1 hφc i hr hcoord0 p.one_lt
  have hvalueRestrict := eLpNorm_restrict_eq_of_support_subset (p := p.q)
    (μ := volume) hφ.continuous.aestronglyMeasurable ((subset_tsupport φ).trans hφD)
  have hderivRestrict := eLpNorm_restrict_eq_of_support_subset (p := p.q)
    (μ := volume) ((hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
    (dd11_deriv_support_subset hφD i)
  have hs' :
      (eLpNorm φ p.q (volume.restrict D)).toReal ≤
        (p.val * r) * (eLpNorm
          (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q (volume.restrict D)).toReal := by
    have hs0 :
        (eLpNorm φ p.q volume).toReal ≤
          (p.val * r) * (eLpNorm
            (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume).toReal := by
      simpa only [PParabolic.Exponent.q] using hs
    rw [← hvalueRestrict, ← hderivRestrict] at hs0
    exact hs0
  have hGcoord : Continuous (fun x : PParabolic.Space n =>
      fun j : Fin n => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec j)) := by
    apply continuous_pi
    intro j
    exact (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hGcont : Continuous G := by
    exact (PParabolic.HilbertVec.ofVecL n).continuous.comp hGcoord
  have hGsupport : Function.support G ⊆ tsupport φ := by
    intro x hx
    apply support_fderiv_subset (𝕜 := ℝ) (f := φ)
    change G x ≠ 0 at hx
    intro hz
    apply hx
    ext j
    simp [G, hz]
  have hGcompact : HasCompactSupport G := by
    change IsCompact (tsupport G)
    exact IsCompact.of_isClosed_subset hφc (isClosed_tsupport G)
      (closure_minimal hGsupport (isClosed_tsupport φ))
  have hGmem : MemLp G p.q (volume.restrict D) :=
    (hGcont.memLp_of_hasCompactSupport hGcompact).restrict D
  have hcoordNorm :
      eLpNorm (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q (volume.restrict D) ≤
        eLpNorm G p.q (volume.restrict D) := by
    apply eLpNorm_mono ((hφ1.continuous_fderiv (by norm_num)).clm_apply
      continuous_const).aestronglyMeasurable
    intro x
    have hpix := PiLp.norm_apply_le (G x) i
    simpa [G] using hpix
  have hnormReal := ENNReal.toReal_mono hGmem.eLpNorm_ne_top hcoordNorm
  calc
    _ ≤ (p.val * r) *
        (eLpNorm (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
          (volume.restrict D)).toReal := hs'
    _ ≤ R *
        (eLpNorm (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
          (volume.restrict D)).toReal :=
      mul_le_mul_of_nonneg_right hpr (ENNReal.toReal_nonneg)
    _ ≤ R * (eLpNorm G p.q (volume.restrict D)).toReal :=
      mul_le_mul_of_nonneg_left hnormReal hR.le

private theorem dd11_zeroTrace_poincare
    {n : ℕ} [NeZero n] (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (_hD : IsOpen D)
    {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hpr : p.val * r ≤ R)
    (hcoordD : ∀ x ∈ D, ∀ i : Fin n, |x i| ≤ r) :
    ∀ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (eLpNorm w.toW1pFunction.toFun p.q (volume.restrict D)).toReal ≤
        R * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q
          (volume.restrict D)).toReal := by
  intro w
  have hm (k : ℕ) : MemLp (w.approx k) p.q (volume.restrict D) :=
    ((w.approx_smooth k).continuous.memLp_of_hasCompactSupport
      (w.approx_hasCompactSupport k)).restrict D
  have hdm (k : ℕ) :
      MemLp (fun x => (fderiv ℝ (w.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec (0 : Fin n))) p.q
        (volume.restrict D) := by
    have hc : Continuous (fun x =>
        (fderiv ℝ (w.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec (0 : Fin n))) :=
      ((w.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport
      ((w.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec (0 : Fin n)))).restrict D
  have hineq (k : ℕ) :
      (eLpNorm (w.approx k) p.q (volume.restrict D)).toReal ≤
        R * (eLpNorm (fun x => (fderiv ℝ (w.approx k) x)
          (PParabolic.FunctionSpaces.Internal.basisVec (0 : Fin n))) p.q (volume.restrict D)).toReal := by
    have hcoord (x : PParabolic.Space n) (hx : x ∈ tsupport (w.approx k)) :
        |x (0 : Fin n)| ≤ r := hcoordD x (w.approx_support_subset k hx) 0
    have hs := PParabolic.FunctionSpaces.Internal.smooth_poincare_coord ((w.approx_smooth k).of_le (by simp))
      (w.approx_hasCompactSupport k) (0 : Fin n) hr hcoord p.one_lt
    have hv := eLpNorm_restrict_eq_of_support_subset (p := p.q) (μ := volume)
      (w.approx_smooth k).continuous.aestronglyMeasurable
      ((subset_tsupport _).trans (w.approx_support_subset k))
    have hd := eLpNorm_restrict_eq_of_support_subset (p := p.q) (μ := volume)
      (((w.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
      (dd11_deriv_support_subset (w.approx_support_subset k) (0 : Fin n))
    have hpR : p.val * r ≤ R := hpr
    have hs' :
        (eLpNorm (w.approx k) p.q (volume.restrict D)).toReal ≤
          (p.val * r) * (eLpNorm (fun x => (fderiv ℝ (w.approx k) x)
            (PParabolic.FunctionSpaces.Internal.basisVec (0 : Fin n))) p.q (volume.restrict D)).toReal := by
      have hs0 :
          (eLpNorm (w.approx k) p.q volume).toReal ≤
            (p.val * r) * (eLpNorm (fun x => (fderiv ℝ (w.approx k) x)
              (PParabolic.FunctionSpaces.Internal.basisVec (0 : Fin n))) p.q volume).toReal := by
        simpa only [PParabolic.Exponent.q] using hs
      rw [← hv, ← hd] at hs0
      exact hs0
    exact hs'.trans (mul_le_mul_of_nonneg_right hpR (ENNReal.toReal_nonneg))
  have hleft := dd11_normLp_tendsto_of_sub (inferInstance : Fact (1 ≤ p.q)).out
    hm w.toW1pFunction.memLp w.tendsto_approx
  have hright := dd11_normLp_tendsto_of_sub (inferInstance : Fact (1 ≤ p.q)).out hdm
    (w.toW1pFunction.gradMemLp 0) (w.tendsto_approx_grad 0)
  have hcoordBound := le_of_tendsto_of_tendsto' hleft
    (tendsto_const_nhds.mul hright) hineq
  have hgrad : MemLp w.toW1pFunction.grad p.q (volume.restrict D) :=
    MemLp.of_eval w.toW1pFunction.gradMemLp
  have hvec : MemLp (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q
      (volume.restrict D) :=
    (PParabolic.HilbertVec.ofVecL n).lipschitz.comp_memLp (map_zero _) hgrad
  have hnorm : eLpNorm (fun x => w.toW1pFunction.grad x (0 : Fin n)) p.q
      (volume.restrict D) ≤
      eLpNorm (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q
        (volume.restrict D) :=
    eLpNorm_mono (w.toW1pFunction.gradMemLp (0 : Fin n)).aestronglyMeasurable (fun x => PiLp.norm_apply_le
      (PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) 0)
  calc
    _ ≤ R * (eLpNorm (fun x => w.toW1pFunction.grad x (0 : Fin n)) p.q
        (volume.restrict D)).toReal := hcoordBound
    _ ≤ R * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q
        (volume.restrict D)).toReal :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hvec.eLpNorm_ne_top hnorm) hR.le

/-- The source Poincare proof with its containing cube, coordinate-line Holder estimate,
smoothed estimate, and passage to the zero-trace graph. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 < R ∧
      D ⊆ {x : PParabolic.Space n | ∀ i : Fin n, |x i| ≤ R / 2} ∧
      (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        ∀ x : PParabolic.Space n, (∀ i : Fin n, |x i| ≤ R / 2) →
          |φ x| ^ p.val ≤ R ^ (p.val - 1) *
            (∫ t in (-(R / 2))..x (⟨0, by omega⟩ : Fin n),
              |(fderiv ℝ φ (Function.update x (⟨0, by omega⟩ : Fin n) t))
                (PParabolic.FunctionSpaces.Internal.basisVec (⟨0, by omega⟩ : Fin n))| ^ p.val)) ∧
      (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        (eLpNorm φ p.q (volume.restrict D)).toReal ≤
          R * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
            (fun i : Fin n => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q
              (volume.restrict D)).toReal) ∧
      (∀ v : PParabolic.MixedGraph p hD,
        (eLpNorm (fun x => v.val.fst.val.fst x) p.q
          (volume.restrict D)).toReal ≤
        R * (eLpNorm (fun x => v.val.fst.val.snd x) p.q
          (volume.restrict D)).toReal) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨Rb, hRb, hbound⟩ := hDb.exists_pos_norm_le
  let R : ℝ := max (2 * Rb) (p.val * Rb) + 1
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hrlt : Rb < R / 2 := by
    dsimp [R]
    have hmax : 2 * Rb ≤ max (2 * Rb) (p.val * Rb) := le_max_left _ _
    nlinarith [hRb, hmax]
  have hpR : p.val * Rb ≤ R := by
    dsimp [R]
    exact le_trans (le_max_right _ _) (by linarith)
  have hDcube : D ⊆ {x : PParabolic.Space n | ∀ i : Fin n, |x i| ≤ R / 2} := by
    intro x hx i
    have hxi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    have hnorm := hbound x hx
    have habs : |x i| = ‖x i‖ := Real.norm_eq_abs _
    calc
      |x i| = ‖x i‖ := habs
      _ ≤ Rb := (hxi.trans hnorm)
      _ ≤ R / 2 := le_of_lt hrlt
  have hcoords (x : PParabolic.Space n) (hx : x ∈ D) (i : Fin n) : |x i| ≤ Rb := by
    have hxi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    have hnorm := hbound x hx
    have habs : |x i| = ‖x i‖ := Real.norm_eq_abs _
    rw [habs]
    exact hxi.trans hnorm
  have hline :
      ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        ∀ x : PParabolic.Space n, (∀ i : Fin n, |x i| ≤ R / 2) →
          |φ x| ^ p.val ≤ R ^ (p.val - 1) *
            (∫ t in (-(R / 2))..x (⟨0, by omega⟩ : Fin n),
              |(fderiv ℝ φ (Function.update x (⟨0, by omega⟩ : Fin n) t))
                (PParabolic.FunctionSpaces.Internal.basisVec (⟨0, by omega⟩ : Fin n))| ^ p.val) := by
    intro φ hφ hφc hφD x hx
    apply Wiener.Resolutivity.Dirichlet.dd11_coord_line_holder hn p.one_lt hRpos hrlt hφ
    · intro y hy i
      exact hcoords y (hφD hy) i
    · exact hx
  have hsmooth :
      ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        (eLpNorm φ p.q (volume.restrict D)).toReal ≤
          R * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
            (fun i : Fin n => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q
              (volume.restrict D)).toReal := by
    intro φ hφ hφc hφD
    apply Wiener.Resolutivity.Dirichlet.dd11_smooth_poincare hn p hD hRpos hRb.le hpR φ hφ hφc hφD
    intro x hx i
    exact hcoords x (hφD hx) i
  have hgraph : ∀ v : PParabolic.MixedGraph p hD,
      (eLpNorm (fun x => v.val.fst.val.fst x) p.q
        (volume.restrict D)).toReal ≤
      R * (eLpNorm (fun x => v.val.fst.val.snd x) p.q
        (volume.restrict D)).toReal := by
    intro v
    obtain ⟨w, hwv, hwg⟩ := v.val.fst.property
    have hw := Wiener.Resolutivity.Dirichlet.dd11_zeroTrace_poincare p hD hRpos hRb.le hpR
      (fun x hx i => hcoords x hx i) w
    have hval : eLpNorm (fun x => v.val.fst.val.fst x) p.q
        (volume.restrict D) =
        eLpNorm w.toW1pFunction.toFun p.q (volume.restrict D) :=
      eLpNorm_congr_ae hwv
    have hgrad : eLpNorm (fun x => v.val.fst.val.snd x) p.q
        (volume.restrict D) =
        eLpNorm (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q
          (volume.restrict D) :=
      eLpNorm_congr_ae hwg
    calc
      _ = (eLpNorm w.toW1pFunction.toFun p.q
          (volume.restrict D)).toReal := by rw [hval]
      _ ≤ R * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
          (w.toW1pFunction.grad x)) p.q (volume.restrict D)).toReal := hw
      _ = R * (eLpNorm (fun x => v.val.fst.val.snd x) p.q
          (volume.restrict D)).toReal := by rw [hgrad]
  exact ⟨R, hRpos, hDcube, hline, hsmooth, hgraph⟩

/-- The unregularized shifted p-flux has the source monotonicity, strictness,
coercivity, and growth estimates with constants depending only on `p`. -/
private abbrev dd11ShiftedFluxSpec (p : PParabolic.Exponent) (c C : ℝ) :=
  ∀ n : ℕ, 1 ≤ n → ∀ (a z y : PParabolic.HilbertVec n),
    0 ≤ inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
      (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a)) (z - y) ∧
    (z ≠ y → 0 < inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
      (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a)) (z - y)) ∧
    c * ‖z‖ ^ p.val - C * ‖a‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a) z ∧
    ‖PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a‖ ≤
      C * (‖a‖ + ‖z‖) ^ (p.val - 1)

private theorem dd11_shifted_flux_core (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ dd11ShiftedFluxSpec p c C := by
  by_cases hp : p.val ≤ 2
  · obtain ⟨c, C₀, hc, hC₀, hcoercive⟩ :=
      PParabolic.Equation.Internal.singular_shifted_coercivity p hp
    let C := max C₀ 2
    have hC : 0 < C := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
    refine ⟨c, C, hc, hC, ?_⟩
    intro n hn a z y
    have hmono := PParabolic.Equation.Internal.pFlux_monotone p (a + z) (a + y)
    have hmono' : 0 ≤ inner ℝ
        (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a - (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a))
        (z - y) := by
      have hxy : (a + z) - (a + y) = z - y := by abel
      have hfluxdiff : PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
          (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a) =
          PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p (a + y) := by abel
      rw [hfluxdiff, ← hxy]
      exact hmono
    have hco := hcoercive hn 0 a z
    have hco0 : c * ‖z‖ ^ p.val - C₀ * (‖a‖ ^ p.val + (0 : ℝ) ^ p.val) ≤
        inner ℝ (PParabolic.Equation.Internal.regularizedFlux p 0 (a + z) - PParabolic.Equation.Internal.regularizedFlux p 0 a) z := hco
    have hco' : c * ‖z‖ ^ p.val - C * ‖a‖ ^ p.val ≤
        inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a) z := by
      have hco1 : c * ‖z‖ ^ p.val - C₀ * ‖a‖ ^ p.val ≤
          inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a) z := by
        simpa [Real.zero_rpow (ne_of_gt p.pos), PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using hco0
      have hnonneg : 0 ≤ ‖a‖ ^ p.val := Real.rpow_nonneg (norm_nonneg a) _
      have hCmul : C₀ * ‖a‖ ^ p.val ≤ C * ‖a‖ ^ p.val :=
        mul_le_mul_of_nonneg_right (le_max_left C₀ 2) hnonneg
      linarith
    have hgrowth₁ : ‖PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a‖ ≤
        2 * (‖a‖ + ‖z‖) ^ (p.val - 1) := by
      have hpow1 := Real.rpow_le_rpow (norm_nonneg (a + z))
        (norm_add_le a z) (sub_nonneg.mpr p.one_lt.le)
      have hpow2 := Real.rpow_le_rpow (norm_nonneg a)
        (le_add_of_nonneg_right (norm_nonneg z)) (sub_nonneg.mpr p.one_lt.le)
      calc
        _ ≤ ‖PParabolic.Equation.pFlux p (a + z)‖ + ‖PParabolic.Equation.pFlux p a‖ := norm_sub_le _ _
        _ = ‖a + z‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1) := by
          rw [PParabolic.Equation.Internal.norm_pFlux, PParabolic.Equation.Internal.norm_pFlux]
        _ ≤ (‖a‖ + ‖z‖) ^ (p.val - 1) +
            (‖a‖ + ‖z‖) ^ (p.val - 1) := add_le_add hpow1 hpow2
        _ = 2 * (‖a‖ + ‖z‖) ^ (p.val - 1) := by ring
    have hgrowth : ‖PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a‖ ≤
        C * (‖a‖ + ‖z‖) ^ (p.val - 1) := by
      exact hgrowth₁.trans (mul_le_mul_of_nonneg_right
        (le_max_right C₀ 2) (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))
    have hstrict : z ≠ y → 0 < inner ℝ
        (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a - (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a))
        (z - y) := by
      intro hzy
      by_cases hp2 : p.val = 2
      · have hflux (x : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p x = x :=
          PParabolic.Existence.Internal.Replacement.pFlux_eq_of_val_two p hp2 x
        have hfluxdiff : PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
            (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a) =
            PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p (a + y) := by abel
        rw [hfluxdiff]
        simp only [hflux]
        have hxy : (a + z) - (a + y) = z - y := by abel
        rw [hxy]
        have hnorm : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
        have hsq : 0 < ‖z - y‖ ^ 2 := sq_pos_of_pos hnorm
        simpa only [real_inner_self_eq_norm_sq] using hsq
      · have hp' : p.val < 2 := lt_of_le_of_ne hp hp2
        have hweight :=
          (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp hn 0 (a + z) (a + y))
        have hden : 0 < (0 : ℝ) + ‖a + z‖ + ‖a + y‖ := by
          by_contra hnot
          have hsum : 0 ≤ ‖a + z‖ + ‖a + y‖ := by positivity
          have hzero : ‖a + z‖ + ‖a + y‖ = 0 := by
            apply le_antisymm
            · linarith
            · exact hsum
          have hza : a + z = 0 := norm_eq_zero.mp (by
            nlinarith [norm_nonneg (a + z), norm_nonneg (a + y)])
          have hya : a + y = 0 := norm_eq_zero.mp (by
            nlinarith [norm_nonneg (a + z), norm_nonneg (a + y)])
          apply hzy
          have hza' : z + a = 0 := by rw [add_comm]; exact hza
          have hya' : y + a = 0 := by rw [add_comm]; exact hya
          have hz' : z = -a := eq_neg_of_add_eq_zero_left hza'
          have hy' : y = -a := eq_neg_of_add_eq_zero_left hya'
          exact hz'.trans hy'.symm
        have hweighted := hweight.2
        have hdiff : (a + z) - (a + y) = z - y := by abel
        rw [hdiff] at hweighted
        have hcoef : 0 < (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) :=
          hweight.1
        have hfrac : 0 < ‖z - y‖ ^ 2 /
            (‖a + z‖ + ‖a + y‖) ^ (2 - p.val) := by
          apply div_pos
          · exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzy))
          · exact Real.rpow_pos_of_pos (by linarith [hden]) _
        have hfluxdiff : PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
            (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a) =
            PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p (a + y) := by abel
        have hmul : 0 <
            ((p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2)) *
              (‖z - y‖ ^ 2 / (‖a + z‖ + ‖a + y‖) ^ (2 - p.val)) :=
          mul_pos hcoef hfrac
        rw [hfluxdiff]
        exact lt_of_lt_of_le hmul (by
          simpa only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter, NNReal.coe_zero, zero_add] using hweighted)
    exact ⟨hmono', hstrict, hco', hgrowth⟩
  · have hp' : 2 ≤ p.val := le_of_not_ge hp
    obtain ⟨hconst, hflux⟩ := PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp'
    let C : ℝ := p.val - 1
    have hC : 0 < C := sub_pos.mpr p.one_lt
    refine ⟨(2 : ℝ) ^ (2 - p.val) / (p.val - 1), C,
      hconst, hC, ?_⟩
    intro n hn a z y
    have hmono := PParabolic.Equation.Internal.pFlux_monotone p (a + z) (a + y)
    have hmono' : 0 ≤ inner ℝ
        (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a - (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a))
        (z - y) := by
      have hxy : (a + z) - (a + y) = z - y := by abel
      have hfluxdiff : PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
          (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a) =
          PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p (a + y) := by abel
      rw [hfluxdiff, ← hxy]
      exact hmono
    have hshiftco := hflux n (a + z) a
    have hdiff : a + z - a = z := by abel
    rw [hdiff] at hshiftco
    have hco' : (2 : ℝ) ^ (2 - p.val) / (p.val - 1) * ‖z‖ ^ p.val -
        C * ‖a‖ ^ p.val ≤ inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a) z := by
      have hnonneg : 0 ≤ ‖a‖ ^ p.val := Real.rpow_nonneg (norm_nonneg a) _
      dsimp [C]
      nlinarith [hshiftco, hnonneg]
    have hgrowth₁ := PParabolic.Existence.Internal.Resolutivity.pFlux_shifted_growth p hp' a z
    have hgrowth : ‖PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a‖ ≤
        C * (‖a‖ + ‖z‖) ^ (p.val - 1) := by
      by_cases hz : z = 0
      · subst z
        have hfluxzero : PParabolic.Equation.pFlux p (a + 0) - PParabolic.Equation.pFlux p a = 0 := by simp
        rw [hfluxzero, norm_zero]
        simpa only [add_zero] using
          (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg a) (p.val - 1)))
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hspos : 0 < ‖a‖ + ‖z‖ := by positivity
        have hpow : (‖a‖ + ‖z‖) ^ (p.val - 2) *
            (‖a‖ + ‖z‖) = (‖a‖ + ‖z‖) ^ (p.val - 1) := by
          calc
            (‖a‖ + ‖z‖) ^ (p.val - 2) * (‖a‖ + ‖z‖) =
                (‖a‖ + ‖z‖) ^ (p.val - 2) * (‖a‖ + ‖z‖) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
            _ = (‖a‖ + ‖z‖) ^ ((p.val - 2) + 1) := by
              rw [← Real.rpow_add hspos]
            _ = (‖a‖ + ‖z‖) ^ (p.val - 1) := by congr 1; ring
        calc
          _ ≤ C * ‖z‖ * (‖a‖ + ‖z‖) ^ (p.val - 2) := by
            simpa [C, mul_comm, mul_left_comm, mul_assoc] using hgrowth₁
          _ ≤ C * (‖a‖ + ‖z‖) * (‖a‖ + ‖z‖) ^ (p.val - 2) := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_left (norm_nonneg a)) hC.le
            · exact Real.rpow_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg z)) _
          _ = C * (‖a‖ + ‖z‖) ^ (p.val - 1) := by
            calc
              C * (‖a‖ + ‖z‖) * (‖a‖ + ‖z‖) ^ (p.val - 2) =
                  C * ((‖a‖ + ‖z‖) ^ (p.val - 2) * (‖a‖ + ‖z‖)) := by ring
              _ = C * (‖a‖ + ‖z‖) ^ (p.val - 1) := by rw [hpow]
    have hstrict : z ≠ y → 0 < inner ℝ
        (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a - (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a))
        (z - y) := by
      intro hzy
      have hs := hflux n (a + z) (a + y)
      have hxy : (a + z) - (a + y) = z - y := by abel
      rw [hxy] at hs
      have hnorm : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
      have hpow : 0 < ‖z - y‖ ^ p.val := Real.rpow_pos_of_pos hnorm _
      have hpositive := mul_pos hconst hpow
      have hfluxdiff : PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
          (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a) =
          PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p (a + y) := by abel
      rw [hfluxdiff]
      exact lt_of_lt_of_le hpositive hs
    exact ⟨hmono', hstrict, hco', hgrowth⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_shifted_flux (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ (a z y : PParabolic.HilbertVec n),
        0 ≤ inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
          (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a)) (z - y) ∧
        (z ≠ y → 0 < inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
          (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a)) (z - y)) ∧
        c * ‖z‖ ^ p.val - C * ‖a‖ ^ p.val ≤
          inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a) z ∧
        ‖PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a‖ ≤
          C * (‖a‖ + ‖z‖) ^ (p.val - 1) := by
  exact Wiener.Resolutivity.Dirichlet.dd11_shifted_flux_core p

private theorem dd11_parent :
    (∀ (n : ℕ) (_hn : 1 ≤ n) (p : PParabolic.Exponent)
      (D : Set (PParabolic.Space n)) (hD : IsOpen D) (_hDb : Bornology.IsBounded D),
      (IsClosed (PParabolic.MixedGraph p hD : Set (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D))) ∧
       TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) ∧
       Function.Surjective
         (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.MixedGraph p hD)) ∧
       Continuous (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) ∧
       Function.Injective (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) ∧
       DenseRange (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)) ∧
      (∃ C_D : ℝ, 0 < C_D ∧ ∀ v : PParabolic.MixedGraph p hD,
        let u : PParabolic.FunctionSpaces.ZeroTraceClass p hD := v.val.fst
        (eLpNorm (fun x => u.val.fst x) p.q
          (volume.restrict D)).toReal ≤
        C_D * (eLpNorm (fun x => u.val.snd x) p.q
          (volume.restrict D)).toReal)) ∧
    (∀ (p : PParabolic.Exponent),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ (a z y : PParabolic.HilbertVec n),
          0 ≤ inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
            (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a)) (z - y) ∧
          (z ≠ y → 0 < inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a -
            (PParabolic.Equation.pFlux p (a + y) - PParabolic.Equation.pFlux p a)) (z - y)) ∧
          c * ‖z‖ ^ p.val - C * ‖a‖ ^ p.val ≤
            inner ℝ (PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a) z ∧
          ‖PParabolic.Equation.pFlux p (a + z) - PParabolic.Equation.pFlux p a‖ ≤
            C * (‖a‖ + ‖z‖) ^ (p.val - 1)) := by
  constructor
  · intro n _hn p D hD _hDb
    constructor
    · exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space _hn p hD _hDb
    · obtain ⟨R, hR, _hcube, _hline, _hsmooth, hP⟩ :=
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare _hn p hD _hDb
      exact ⟨R, hR, hP⟩
  · intro p
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_shifted_flux p

end Wiener.Resolutivity.Dirichlet

end
