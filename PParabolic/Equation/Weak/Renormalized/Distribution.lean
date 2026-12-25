/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.PrimitiveMembership
public import PParabolic.Equation.Weak.Renormalized.AveragePairingLimit
public import PParabolic.Equation.Weak.PrimitiveDifference.Restoration
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Nonlinear renormalization from the literal original local weak
subsolution. Time jumps are allowed throughout the discrete convex proof. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized

/-- Source-facing interior distribution inequality in normalized global
coordinates. Every nonlinear test, residual, and convergence is constructed
internally from the original bounded weak subsolution. -/
private theorem local_source_normalized_distribution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T a c d m M : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b < a) (hac : a < c) (hcT : c < T) (hdc : d < c)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, V y ∈ Icc m M)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder U a d) (hq0 : ∀ y, 0 ≤ q y)
    (J N : ℝ → ℝ) (hJ : ∀ s, HasDerivAt J (N s) s)
    (hconv : ConvexOn ℝ univ J) (hN : ContDiff ℝ 1 N)
    {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A) (hN0 : ∀ s ∈ Icc m M, 0 ≤ N s) :
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c V
    let g := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c G;
    -(∫ y, (J (v y)-J 0)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) +
      (∑ i, (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c (fun z => PParabolic.Equation.pFlux p (G z) i) y *
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N v g y i)) ≤ 0 := by
  let hbU := hcU.isBounded.subset subset_closure
  have hE := H.localEnergy U hU hcU hUD a c hba hac hcT
  have hrU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, V y ∈ Icc m M :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun t ht => ⟨hba.trans ht.1,ht.2.trans hcT⟩)) hr
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c V
  let g := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c G
  let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c (fun z => PParabolic.Equation.pFlux p (G z) i)
  have hv : MemLp v p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hU hE.value_memLp
  have hg : MemLp g p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hU hE.gradient_memLp
  have hv2 : MemLp v 2 volume := by
    simpa only [id_eq, sub_zero] using PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.normalizedPrimitive_memLp hU hbU hE hrU continuous_id 2
  have hF (i : Fin n) : MemLp (F i) p.dual.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hU ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).eval_piLp i)
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun s => (hJ s).continuousAt
  let w : PParabolic.Space n × ℝ → ℝ := fun y => J (v y)-J 0
  have hw : Integrable w volume := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.normalizedPrimitive_memLp hU hbU hE hrU hJc 1)
  have hw2 : MemLp w 2 volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.normalizedPrimitive_memLp hU hbU hE hrU hJc 2
  let s : ℕ → ℝ := fun k => (((k+1 : ℕ) : ℝ))⁻¹
  have hs (k : ℕ) : 0 < s k := inv_pos.mpr (by positivity)
  have hst : Tendsto s atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let dg : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) g)
  let dg0 := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N v g
  have hdg (k : ℕ) : MemLp (dg k) p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_memLp_global p
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate p hv _) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate p hg _) hq hcq hN hA
  have hdg0 : MemLp dg0 p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_memLp_global p hv hg hq hcq hN hA
  have hdgt := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_nonlinearGradient_timeTranslate p hv hg hq hcq hN hA hst
  have hdgti (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun y => dg k y i-dg0 y i) p.q volume) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hdgt (C := 1)
    intro k
    filter_upwards with y
    change ‖(dg k y-dg0 y) i‖ ≤ 1*‖dg k y-dg0 y‖
    simpa only [one_mul] using PiLp.norm_apply_le (dg k y-dg0 y) i
    exact fun j => (((hdg j).sub hdg0).eval_piLp i).aestronglyMeasurable
  have hfluxt (i : Fin n) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_spatialMovingAverage_mul p (hF i)
    (hdg0.eval_piLp i) (fun k => (hdg k).eval_piLp i) (hdgti i) hs hst
  have hw1 : MemLp w 1 ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using
      (memLp_one_iff_integrable.mpr hw)
  have hspos : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hst,Eventually.of_forall hs⟩
  have hprimt : Tendsto (fun k => ∫ y, (s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) w y-w y)*q y)
      atTop (𝓝 (-(∫ y, w y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y))) := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate,
      Function.comp_def] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.tendsto_integral_forwardDifference hw1 hq hcq).comp hspos
  have htotal := hprimt.add (tendsto_finsetSum Finset.univ (fun i _ => hfluxt i))
  apply le_of_tendsto htotal
  filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hdc))] with k hk
  have hqsk : tsupport q ⊆ PParabolic.spaceTimeCylinder U a (c-s k) := by
    intro y hy
    obtain ⟨hyU,hyl,hyu⟩ := hsq hy
    exact ⟨hyU,hyl,by linarith only [hyu,hk]⟩
  have hineq := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.local_source_global_nonlinear_residual H U hU hcU hUD hba hac hcT hr
    (hs k) q hq hcq hqsk hq0 N hN hA hN0
  let two : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hv2' : MemLp v two.q volume := by simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using hv2
  have hw2' : MemLp w two.q volume := by simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using hw2
  have hQ : MemLp (fun y => (s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y-v y)) 2 volume := by
    simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat,Pi.sub_apply] using
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate two hv2' (s k)).sub hv2').const_mul (s k)⁻¹
  have hW : MemLp (fun y => (s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) w y-w y)) 2 volume := by
    simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat,Pi.sub_apply] using
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate two hw2' (s k)).sub hw2').const_mul (s k)⁻¹
  have htest : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v)) 2 volume := by
    simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_memLp_global (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate two hv2' (s k)) hq.continuous hcq hN hA
  have hAi : Integrable (fun y => (s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y-v y)*
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v) y) volume := hQ.integrable_mul htest
  have hDi : Integrable (fun y => (s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) w y-w y)*q y) volume :=
    hW.integrable_mul (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q 2 volume)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hFi (i : Fin n) : Integrable (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun t => F i (y.1,t)) y.2*dg k y i) volume := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage volume p.dual (hF i) (hs k)).integrable_mul
      ((hdg k).eval_piLp i)
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hFi i)
  have hpoint (y : PParabolic.Space n × ℝ) :
      (s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) w y-w y)*q y ≤
      (s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y-v y)*PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v) y := by
      have hcvy := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.convex_primitive_difference_le hJ hconv (v y) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y)
      have hm := mul_le_mul_of_nonneg_left hcvy
        (mul_nonneg (inv_nonneg.mpr (hs k).le) (hq0 y))
      calc
        _ = (s k)⁻¹*q y*(J (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y)-J (v y)) := by
          dsimp only [w,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate]
          ring
        _ ≤ (s k)⁻¹*q y*((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y-v y)*N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y)) := hm
        _ = _ := by dsimp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue]; ring
  have hle := integral_mono_ae (hDi.add hsum) (hAi.add hsum)
    (Eventually.of_forall fun y => add_le_add (hpoint y) (le_refl _))
  have hnonpos := hle.trans hineq
  change (∫ y, (s k)⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) w y-w y)*q y +
    ∑ i, PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun t => F i (y.1,t)) y.2*dg k y i) ≤ 0 at hnonpos
  rw [integral_add hDi hsum, integral_finsetSum Finset.univ (fun i _ => hFi i)] at hnonpos
  exact hnonpos

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand {n : ℕ} (p : PParabolic.Exponent) (J N : ℝ → ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (q : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  -J (V y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y +
    inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G y)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport {n : ℕ}
    {q : PParabolic.Space n × ℝ → ℝ} {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport q) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ q z (0,1))
    (fun hm => hy (tsupport_fderiv_apply_subset ℝ (0,1) hm))

private theorem renormalizedIntegrand_eq_zero_of_notMem_tsupport {n : ℕ} (p : PParabolic.Exponent)
    (J N : ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {q : PParabolic.Space n × ℝ → ℝ} {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport q) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q y = 0 := by
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport hy,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero q N V G hy, mul_zero, inner_zero_right, add_zero]

/-- Genuine original-source convex renormalization for every nonnegative
compact C1 JOINT cutoff. The original source permits time jumps. The theorem
constructs all nonlinear membership, density, residual and limit facts
internally, and restores arbitrary J(0). -/
private theorem source_convex_renormalized_distribution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T m M : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hbT : b < T) (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, V y ∈ Icc m M)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder D b T) (hq0 : ∀ y, 0 ≤ q y)
    (J N : ℝ → ℝ) (hJ : ∀ s, HasDerivAt J (N s) s)
    (hconv : ConvexOn ℝ univ J) (hN : ContDiff ℝ 1 N)
    {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A) (hN0 : ∀ s ∈ Icc m M, 0 ≤ N s) :
    Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q) volume ∧
      (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q y) ≤ 0 := by
  obtain ⟨U,hU,hcU,hUD,a,d,hba,had,hdT,hqUD⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hbT hcq hsq
  let a0 := (b+a)/2
  let c0 := (d+T)/2
  have hba0 : b < a0 := by dsimp only [a0]; linarith only [hba]
  have ha0a : a0 < a := by dsimp only [a0]; linarith only [hba]
  have hdc0 : d < c0 := by dsimp only [c0]; linarith only [hdT]
  have hc0T : c0 < T := by dsimp only [c0]; linarith only [hdT]
  have ha0c0 : a0 < c0 := ha0a.trans (had.trans hdc0)
  have hq0U : tsupport q ⊆ PParabolic.spaceTimeCylinder U a0 d :=
    fun y hy => ⟨(hqUD hy).1,ha0a.trans (hqUD hy).2.1,(hqUD hy).2.2⟩
  have hqsrc : tsupport q ⊆ PParabolic.spaceTimeCylinder U a0 c0 :=
    fun y hy => ⟨(hq0U hy).1,(hq0U hy).2.1,(hq0U hy).2.2.trans hdc0⟩
  have hnormalized := local_source_normalized_distribution H U hU hcU hUD
    hba0 ha0c0 hc0T hdc0 hr q hq hcq hq0U hq0 J N hJ hconv hN hA hN0
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a0 c0 V
  let g := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a0 c0 G
  let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a0 c0 (fun y => PParabolic.Equation.pFlux p (G y) i)
  let dg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N v g
  let w : PParabolic.Space n × ℝ → ℝ := fun y => J (v y)-J 0
  let hbU := hcU.isBounded.subset subset_closure
  have hE := H.localEnergy U hU hcU hUD a0 c0 hba0 ha0c0 hc0T
  have hrU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a0 c0, V y ∈ Icc m M :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun t ht => ⟨hba0.trans ht.1,ht.2.trans hc0T⟩)) hr
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun s => (hJ s).continuousAt
  have hw1 : MemLp w 1 ((volume.restrict (univ : Set (PParabolic.Space n))).prod volume) := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.normalizedPrimitive_memLp hU hbU hE hrU hJc 1
  have hrestore : Integrable (fun y => J (v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) volume ∧
      (∫ y, J (v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) = ∫ y, w y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y := by
    simpa only [w,sub_add_cancel,Measure.restrict_univ,← Measure.volume_eq_prod] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.add_const_timeDerivative_pairing hw1 hq hcq (J 0)
  have htimeEq (y : PParabolic.Space n × ℝ) : J (V y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y =
      J (v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y := by
    by_cases hy : y ∈ tsupport q
    · rw [show v y = V y from indicator_of_mem (hqsrc hy) V]
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
  have hv : MemLp v p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hU hE.value_memLp
  have hg : MemLp g p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hU hE.gradient_memLp
  have hdg : MemLp dg p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_memLp_global p hv hg hq hcq hN hA
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hF (i : Fin n) : MemLp (F i) p.dual.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hU ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).eval_piLp i)
  have hFi (i : Fin n) : Integrable (fun y => F i y*dg y i) volume :=
    (hF i).integrable_mul (hdg.eval_piLp i)
  have hfluxEq (y : PParabolic.Space n × ℝ) :
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G y) = ∑ i, F i y*dg y i := by
    by_cases hy : y ∈ tsupport q
    · have hyΩ := hqsrc hy
      have hvy : v y = V y := indicator_of_mem hyΩ V
      have hgy : g y = G y := indicator_of_mem hyΩ G
      have hFy (i : Fin n) : F i y = PParabolic.Equation.pFlux p (G y) i := indicator_of_mem hyΩ _
      simp only [hFy, dg, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, hvy, hgy, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    · have hdgz : dg y = 0 := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero q N v g hy
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero q N V G hy, inner_zero_right,
        hdgz,PiLp.zero_apply,mul_zero,Finset.sum_const_zero]
  have htimeI : Integrable (fun y => J (V y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) volume := by
    exact hrestore.1.congr (Eventually.of_forall fun y => (htimeEq y).symm)
  have hfluxI : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G y)) volume :=
    (integrable_finsetSum Finset.univ (fun i _ => hFi i)).congr
      (Eventually.of_forall fun y => (hfluxEq y).symm)
  have hbodyI : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q) volume := by
    apply (htimeI.neg.add hfluxI).congr
    filter_upwards with y
    change -(J (V y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) + _ = PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q y
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand,neg_mul]
  refine ⟨hbodyI,?_⟩
  have htimeInt : (∫ y, J (V y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) = ∫ y, w y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y :=
    (integral_congr_ae (Eventually.of_forall htimeEq)).trans hrestore.2
  have hfluxInt : (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G y)) =
      ∑ i, ∫ y, F i y*dg y i := by
    rw [integral_congr_ae (Eventually.of_forall hfluxEq),
      integral_finsetSum Finset.univ (fun i _ => hFi i)]
  have heq : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q = fun y =>
      -(J (V y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) +
        inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N V G y) := by
    funext y
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand,neg_mul]
  have htimeNeg : Integrable (fun y => -(J (V y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y)) volume := htimeI.neg
  rw [heq]
  dsimp only
  rw [integral_add htimeNeg hfluxI, integral_neg, htimeInt, hfluxInt]
  exact hnormalized

/-- The same genuine original-source inequality on the literal source
cylinder measure, with actual integrability retained. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.source_convex_renormalized_distribution_cylinder {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T m M : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hbT : b < T) (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, V y ∈ Icc m M)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder D b T) (hq0 : ∀ y, 0 ≤ q y)
    (J N : ℝ → ℝ) (hJ : ∀ s, HasDerivAt J (N s) s)
    (hconv : ConvexOn ℝ univ J) (hN : ContDiff ℝ 1 N)
    {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A) (hN0 : ∀ s ∈ Icc m M, 0 ≤ N s) :
    Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
  obtain ⟨hi,hineq⟩ := Wiener.LocalEnergy.Weak.Renormalized.source_convex_renormalized_distribution hD hbT H hr
    q hq hcq hsq hq0 J N hJ hconv hN hA hN0
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) :=
    Measure.prod_restrict D (Ioo b T)
  rw [hμ]
  refine ⟨hi.restrict,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
    Wiener.LocalEnergy.Weak.Renormalized.renormalizedIntegrand_eq_zero_of_notMem_tsupport p J N V G (fun hyt => hy (hsq hyt)))]
  exact hineq

end Wiener.LocalEnergy.Weak.Renormalized
