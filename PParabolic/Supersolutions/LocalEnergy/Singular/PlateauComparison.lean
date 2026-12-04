/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MovingBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Regularity.Singular.PlateauBarrier
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Regularity.Entropy.Estimate.InitialTrace
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.Equation.Weak.JointTest
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Singular.Lower.RawOrder
import PParabolic.Supersolutions.Properties
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Regularity.Plateau.EnergyPaths
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.Singular.Extinction.BarrierEquation
public import PParabolic.Regularity.Singular.Lower.BallBoundary
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy

public section

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Singular

/-- Finite-measure L2 convergence to zero supplies the L1 integral trace. -/
private theorem tendsto_integral_abs_of_l2_initial_trace {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {l : Filter ℝ} {f : ℝ → X → ℝ}
    (hmeas : ∀ᶠ t in l, AEStronglyMeasurable (f t) μ)
    (hL2 : Tendsto (fun t => eLpNorm (f t) 2 μ) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, |f t x| ∂μ) l (𝓝 0) := by
  classical
  have hbound : ∀ᶠ t in l, eLpNorm (f t) 1 μ ≤
      eLpNorm (f t) 2 μ * (μ Set.univ)^(1/2:ℝ) := by
    filter_upwards [hmeas] with t ht
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := μ) (by norm_num : (1:ℝ≥0∞) ≤ 2) ht
    have hpowers : (1:ℝ)/ENNReal.toReal 1-1/ENNReal.toReal 2 = (1:ℝ)/2 := by
      norm_num
    rw [hpowers] at hh
    exact hh
  have hfactor : (μ Set.univ)^(1/2:ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have hupper : Tendsto (fun t => eLpNorm (f t) 2 μ *
      (μ Set.univ)^(1/2:ℝ)) l (𝓝 (0:ℝ≥0∞)) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hL2 (Or.inr hfactor)
  let g : ℝ → ℝ≥0∞ := fun t =>
    if ht : AEStronglyMeasurable (f t) μ then eLpNorm (f t) 1 μ else 0
  have hg (t : ℝ) : 0 ≤ g t ∧ g t ≤
      eLpNorm (f t) 2 μ * (μ Set.univ)^(1/2:ℝ) := by
    by_cases ht : AEStronglyMeasurable (f t) μ
    · have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ) (by norm_num : (1:ℝ≥0∞) ≤ 2) ht
      have hpowers : (1:ℝ)/ENNReal.toReal 1-1/ENNReal.toReal 2 = (1:ℝ)/2 := by
        norm_num
      rw [hpowers] at hh
      simp only [g, dif_pos ht]
      exact ⟨by positivity, hh⟩
    · simp only [g, dif_neg ht]
      exact ⟨by positivity, by positivity⟩
  have hGlim : Tendsto g l (𝓝 (0:ℝ≥0∞)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun t => (hg t).1) (fun t => (hg t).2)
  have heq : g =ᶠ[l] (fun t => eLpNorm (f t) 1 μ) := by
    filter_upwards [hmeas] with t ht
    simp only [g, dif_pos ht]
  have hL1 : Tendsto (fun t => eLpNorm (f t) 1 μ) l (𝓝 (0:ℝ≥0∞)) :=
    hGlim.congr' heq
  have hzero : AEStronglyMeasurable (fun _ : X => (0:ℝ)) μ :=
    aestronglyMeasurable_const
  have hint := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tendsto_integral_abs_sub_of_eLpNorm
    hmeas hzero (by simpa only [Pi.zero_apply, sub_zero] using hL1)
  simpa only [sub_zero] using hint

/-- An actual scalar L1 trace gives the vanishing normalized lower collar. -/
private theorem tendsto_normalized_bottom_collar_of_initial_trace
    {s c S : ℝ} (hsc : s < c) (hcS : c < S) {F : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Ioo s c)))
    (hF0 : ∀ᵐ t ∂volume.restrict (Ioo s c), 0 ≤ F t)
    (hlim : Tendsto F (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) :
    Tendsto (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo s (s+δ), F t ∂volume.restrict (Ioo s c)))
      (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hlim (ε/2) (by linarith)
  have he' : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S, |F t| < ε/2 := by
    filter_upwards [he] with t ht
    simpa only [Real.dist_eq, sub_zero] using ht
  change ∀ᶠ t in 𝓝[Ioo s S] s ⊓ ae volume, |F t| < ε/2 at he'
  obtain ⟨A,hA,B,hB,hsmall⟩ := Filter.eventually_inf.mp he'
  obtain ⟨V,hV,hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp hV
  let e := min d (c-s)
  have hepos : 0 < e := lt_min hd (sub_pos.mpr hsc)
  filter_upwards [Ioo_mem_nhdsGT hepos] with δ hδ
  let J := Ioo s (s+δ)
  have hδc : s+δ < c := by
    have h := hδ.2.trans_le (min_le_right d (c-s))
    linarith
  have hJsub : J ⊆ Ioo s c := by
    intro t ht
    exact ⟨ht.1,ht.2.trans hδc⟩
  have hJmeas : MeasurableSet J := measurableSet_Ioo
  have hsmallJ : ∀ᵐ t ∂volume.restrict J, |F t| < ε/2 := by
    filter_upwards [ae_restrict_of_ae hB,ae_restrict_mem measurableSet_Ioo] with t htB ht
    apply hsmall t
    refine ⟨hVA ?_,htB⟩
    refine ⟨hdV ?_, ?_, ?_⟩
    · rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      have htd : t-s < δ := by linarith [ht.2]
      exact htd.trans (hδ.2.trans_le (min_le_left d (c-s)))
    · exact ht.1
    · exact ht.2.trans (hδc.trans hcS)
  have hnonnegJ : ∀ᵐ t ∂volume.restrict J, 0 ≤ F t := by
    have hF0' := (ae_restrict_iff' measurableSet_Ioo).mp hF0
    filter_upwards [ae_restrict_of_ae hF0',ae_restrict_mem measurableSet_Ioo] with t ht htJ
    exact ht (hJsub htJ)
  have hbounds : ∀ᵐ t ∂volume.restrict J, 0 ≤ F t ∧ F t ≤ ε/2 := by
    filter_upwards [hnonnegJ,hsmallJ] with t ht hn
    exact ⟨ht,by have := abs_lt.mp hn; linarith⟩
  let : IsFiniteMeasure (volume.restrict J) :=
    isFiniteMeasure_restrict.mpr (measure_Ioo_lt_top.ne)
  have hFJ : Integrable F (volume.restrict J) :=
    hF.mono_measure (Measure.restrict_mono hJsub le_rfl)
  have hconst : Integrable (fun _ : ℝ => ε/2) (volume.restrict J) := integrable_const (ε/2)
  have hupperAE : ∀ᵐ t ∂volume.restrict J, F t ≤ ε/2 := by
    filter_upwards [hbounds] with t ht
    exact ht.2
  have hmono : (∫ t, F t ∂volume.restrict J) ≤
      ∫ t, (fun _ : ℝ => ε/2) t ∂volume.restrict J :=
    integral_mono_ae hFJ hconst hupperAE
  have hmeasure : (volume.restrict J).real Set.univ = δ := by
    simp [J,hδ.1.le]
  have hconstInt : (∫ t, (fun _ : ℝ => ε/2) t ∂volume.restrict J) = (ε/2)*δ := by
    rw [integral_const,smul_eq_mul,hmeasure]
    ring
  have hset : (∫ t in J, F t ∂volume.restrict (Ioo s c)) =
      ∫ t, F t ∂volume.restrict J := by
    have hμ : (volume.restrict (Ioo s c)).restrict J = volume.restrict J := by
      rw [Measure.restrict_restrict hJmeas,Set.inter_eq_left.mpr hJsub]
    change (∫ t, F t ∂(volume.restrict (Ioo s c)).restrict J) = _
    rw [hμ]
  have hfinal : δ⁻¹ * (∫ t in J, F t ∂volume.restrict (Ioo s c)) ≤ ε/2 := by
    calc
      _ = δ⁻¹ * (∫ t, F t ∂volume.restrict J) := by rw [hset]
      _ ≤ δ⁻¹ * ((ε/2)*δ) := mul_le_mul_of_nonneg_left
        (hmono.trans_eq hconstInt) (inv_nonneg.mpr hδ.1.le)
      _ = ε/2 := by field_simp [ne_of_gt hδ.1]
  have hcollarNonneg : 0 ≤ (∫ t in J, F t ∂volume.restrict (Ioo s c)) := by
    rw [hset]
    exact integral_nonneg_of_ae hnonnegJ
  have havg0 : 0 ≤ δ⁻¹ *
      (∫ t in Ioo s (s+δ), F t ∂volume.restrict (Ioo s c)) :=
    mul_nonneg (inv_nonneg.mpr hδ.1.le) hcollarNonneg
  have hdist : dist (δ⁻¹ *
      (∫ t in Ioo s (s+δ), F t ∂volume.restrict (Ioo s c))) 0 < ε := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg havg0]
    linarith
  exact hdist

/-- The source deficit trace supplies the L1 spatial deficit trace on
each smaller ball, using the source's own L2 path for slice measurability. -/
private theorem HasPlateauDeficitTrace.integral_deficit_initial_trace {n : ℕ}
    {hn : 2 ≤ n} {p : PParabolic.Exponent} {R b s S : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hsS : s < S)
    (hsource : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G)
    (htrace : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v)
    (r : ℝ) (hr : 0 < r) (hrR : r < R) :
    Tendsto (fun t => ∫ x, max (b-v (x,t)) 0
      ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
  let c := (s+S)/2
  have hsc : s < c := by dsimp [c]; linarith
  have hcS : c < S := by dsimp [c]; linarith
  let D := PParabolic.euclideanBall (n := n) r
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top.ne
  obtain ⟨P,z,d,_hz,_hd,hrep,_hder⟩ := hsource r hr hrR c hsc hcS
  have hmeasSc : ∀ᵐ t ∂volume.restrict (Ioo s c),
      AEStronglyMeasurable (fun x => max (b-v (x,t)) 0) μ := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hrep] with t ht
    have hP : AEStronglyMeasurable (fun x => (P.interior t : PParabolic.FunctionSpaces.ValueLp D) x) μ :=
      Lp.aestronglyMeasurable (P.interior t)
    have hdefP : AEStronglyMeasurable
        (fun x => max (b-(P.interior t : PParabolic.FunctionSpaces.ValueLp D) x) 0) μ :=
      ((aemeasurable_const.sub hP.aemeasurable).max aemeasurable_const).aestronglyMeasurable
    have hEq : (fun x => max (b-v (x,t.val)) 0) =ᵐ[μ]
        (fun x => max (b-(P.interior t : PParabolic.FunctionSpaces.ValueLp D) x) 0) := by
      filter_upwards [ht.2.1] with x hx
      rw [hx]
    exact hdefP.congr hEq.symm
  have hgoodAE : ∀ᵐ t ∂volume,
      t ∈ Ioo s c → AEStronglyMeasurable (fun x => max (b-v (x,t)) 0) μ :=
    (ae_restrict_iff' measurableSet_Ioo).mp hmeasSc
  have hnear : Ioo s c ∈ 𝓝[Ioo s S] s := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio c,Iio_mem_nhds hsc,?_⟩
    intro t ht
    exact ⟨ht.2.1,ht.1⟩
  have hmeas : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
      AEStronglyMeasurable (fun x => max (b-v (x,t)) 0) μ := by
    change {t | AEStronglyMeasurable (fun x => max (b-v (x,t)) 0) μ} ∈
      𝓝[Ioo s S] s ⊓ ae volume
    apply Filter.eventually_inf.mpr
    refine ⟨Ioo s c,hnear,
      {t | t ∈ Ioo s c → AEStronglyMeasurable (fun x => max (b-v (x,t)) 0) μ},
      hgoodAE,?_⟩
    intro t htA
    exact htA.2 htA.1
  have hL2 := htrace.initialTrace r hr hrR
  have hL1 := Wiener.LocalEnergy.Singular.tendsto_integral_abs_of_l2_initial_trace
    hmeas hL2
  apply hL1.congr'
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with x
  exact abs_of_nonneg (le_max_right _ _)

/-- The cap primitive of a shifted positive deficit is controlled by the
original positive deficit whenever the shift is nonnegative. -/
private theorem cappedPositiveEnergy_shifted_le_deficit {ε b v B : ℝ}
    (hε : 0 ≤ ε) (hB : 0 ≤ B) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v-B) ≤
      ε * max (b-v) 0 := by
  have hmax : max (b-v-B) 0 ≤ max (b-v) 0 := by
    exact max_le_max (by linarith) le_rfl
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear hε (b-v-B)).trans
    (mul_le_mul_of_nonneg_left hmax hε)

/-- A capped comparison energy dominated by the L1 source deficit has a
vanishing normalized bottom collar. The domination is the integral form of
`cappedPositiveEnergy_shifted_le_deficit`. -/
private theorem tendsto_normalized_capped_deficit_collar
    {s c S ε : ℝ} (hsc : s < c) (hcS : c < S) (hε : 0 ≤ ε)
    {F D : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Ioo s c)))
    (hF0 : ∀ᵐ t ∂volume.restrict (Ioo s c), 0 ≤ F t)
    (hD0 : ∀ t, 0 ≤ D t)
    (hdom : ∀ᵐ t ∂volume.restrict (Ioo s c), F t ≤ ε*D t)
    (hDlim : Tendsto D (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) :
    Tendsto (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo s (s+δ), F t ∂volume.restrict (Ioo s c)))
      (𝓝[>] 0) (𝓝 0) := by
  have hF0' : ∀ᵐ t ∂volume, t ∈ Ioo s c → 0 ≤ F t :=
    (ae_restrict_iff' measurableSet_Ioo).mp hF0
  have hdom' : ∀ᵐ t ∂volume, t ∈ Ioo s c → F t ≤ ε*D t :=
    (ae_restrict_iff' measurableSet_Ioo).mp hdom
  have hgoodAE : ∀ᵐ t ∂volume, t ∈ Ioo s c →
      0 ≤ F t ∧ F t ≤ ε*D t := by
    filter_upwards [hF0',hdom'] with t ht₀ ht₁ ht
    exact ⟨ht₀ ht,ht₁ ht⟩
  have hnear : Ioo s c ∈ 𝓝[Ioo s S] s := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio c,Iio_mem_nhds hsc,?_⟩
    intro t ht
    exact ⟨ht.2.1,ht.1⟩
  let F' : ℝ → ℝ := fun t =>
    if ht : t ∈ Ioo s c then if hg : 0 ≤ F t ∧ F t ≤ ε*D t then F t else 0 else 0
  have hF'0 (t) : 0 ≤ F' t := by
    by_cases ht : t ∈ Ioo s c
    · simp only [F',dif_pos ht]
      split_ifs with hg
      · exact hg.1
      · exact le_rfl
    · simp only [F',dif_neg ht]
      exact le_rfl
  have hF'upper (t) : F' t ≤ ε*D t := by
    by_cases ht : t ∈ Ioo s c
    · simp only [F',dif_pos ht]
      split_ifs with hg
      · exact hg.2
      · exact mul_nonneg hε (hD0 t)
    · simp only [F',dif_neg ht]
      exact mul_nonneg hε (hD0 t)
  have hupper : Tendsto (fun t => ε*D t)
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
    simpa only [mul_zero] using hDlim.const_mul ε
  have hF'lim : Tendsto F' (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      hF'0 hF'upper
  have hEq : F' =ᶠ[PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S] F := by
    change {t | F' t = F t} ∈ 𝓝[Ioo s S] s ⊓ ae volume
    apply Filter.eventually_inf.mpr
    refine ⟨Ioo s c,hnear,
      {t | t ∈ Ioo s c → 0 ≤ F t ∧ F t ≤ ε*D t},hgoodAE,?_⟩
    intro t ht
    have htGood := ht.2 ht.1
    change (if h : t ∈ Ioo s c then
      if hg : 0 ≤ F t ∧ F t ≤ ε*D t then F t else 0 else 0) = F t
    rw [dif_pos ht.1,dif_pos htGood]
  have hFlim : Tendsto F (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) :=
    hF'lim.congr' hEq
  exact tendsto_normalized_bottom_collar_of_initial_trace hsc hcS hF hF0 hFlim

/-- For a nonnegative barrier, the source L2 deficit trace controls the
actual spatial integral of the capped comparison primitive at the bottom. -/
private theorem HasPlateauDeficitTrace.capped_barrier_bottom_collar
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {R b s S : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hsS : s < S)
    (hsource : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G)
    (htrace : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v)
    (r : ℝ) (hr : 0 < r) (hrR : r < R) (c : ℝ) (hsc : s < c) (hcS : c < S)
    (ε : ℝ) (hε : 0 < ε) (B : PParabolic.Space n × ℝ → ℝ)
    (hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall r) s c, 0 ≤ B y)
    (hcap : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε
      (b-v y-B y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall r) s c))
    (hdef : Integrable (fun y => max (b-v y) 0)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c)) :
    Tendsto (fun δ : ℝ => δ⁻¹ * (∫ t in Ioo s (s+δ),
      (∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε
        (b-v (x,t)-B (x,t)) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r))
        ∂volume.restrict (Ioo s c))) (𝓝[>] 0) (𝓝 0) := by
  let D := PParabolic.euclideanBall (n := n) r
  let F : ℝ → ℝ := fun t => ∫ x,
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v (x,t)-B (x,t))
      ∂PParabolic.FunctionSpaces.spatialMeasure D
  let H : ℝ → ℝ := fun t => ∫ x, max (b-v (x,t)) 0
      ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hF : Integrable F (volume.restrict (Ioo s c)) := hcap.integral_prod_right
  have hF0 (t : ℝ) : 0 ≤ F t := by
    apply integral_nonneg
    intro x
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hε.le _
  have hH0 (t : ℝ) : 0 ≤ H t := by
    apply integral_nonneg
    intro x
    exact le_max_right _ _
  have hdom : ∀ᵐ t ∂volume.restrict (Ioo s c), F t ≤ ε*H t := by
    have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hB
    filter_upwards [hsections,hcap.prod_left_ae,hdef.prod_left_ae] with t hBt hFt hHt
    have hpoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v (x,t)-B (x,t)) ≤
          ε*max (b-v (x,t)) 0 := by
      filter_upwards [hBt] with x hx
      exact cappedPositiveEnergy_shifted_le_deficit hε.le hx
    have hmono := integral_mono_ae hFt (hHt.const_mul ε) hpoint
    dsimp only [F,H]
    simpa only [integral_const_mul] using hmono
  have hDlim : Tendsto H (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
    simpa only [H,D] using
      Wiener.LocalEnergy.Singular.HasPlateauDeficitTrace.integral_deficit_initial_trace
        hsS hsource htrace r hr hrR
  have hF0' : ∀ᵐ t ∂volume.restrict (Ioo s c), 0 ≤ F t :=
    Filter.Eventually.of_forall hF0
  have hH0' : ∀ t, 0 ≤ H t := hH0
  exact tendsto_normalized_capped_deficit_collar hsc hcS hε.le hF hF0'
    hH0' hdom hDlim

/-- The untruncated source complement has the original negative physical
gradient and subsolution sign, for every exponent p > 1. The source complement preserves the subsolution sign on the selected time interval. -/
private theorem raw_plateau_complement_subsolution {n : ℕ} (p : PParabolic.Exponent)
    (R b s S : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.euclideanBall R ×ˢ Ioo s S) v G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.euclideanBall R ×ˢ Ioo s S)
      (fun y => b-v y) (fun y => -G y) ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.euclideanBall R ×ˢ Ioo s S),
      (∀ y, 0 ≤ φ.val y) →
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun y => b-v y) (fun y => -G y) φ.val y
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S)) ≤ 0 := by
  refine ⟨⟨aestronglyMeasurable_const.sub hv.1.1,hv.1.2.1.neg,?_⟩,?_⟩
  · intro D hD hc a c hac hQ
    have hDbdd : Bornology.IsBounded D := hc.isBounded.subset subset_closure
    have hE := hv.1.2.2 D hD hc a c hac hQ
    have hconst := PParabolic.Equation.Internal.Comparison.constant_energy p hDbdd a c b
    simpa only [zero_sub] using PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD hDbdd hconst hE
  · intro φ hφ
    have hshift := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const (p := p)
      (fun y => -v y) (fun y => -G y) φ b
    have hformula : (fun y => -v y+b) = fun y => b-v y := by
      funext y
      ring
    rw [hformula,PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict] at hshift
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun y => b-v y) (fun y => -G y) φ.val y
      ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) s S)) ≤ 0
    rw [hshift]
    simp_rw [PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient]
    rw [integral_neg]
    exact neg_nonpos.mpr (hv.2 φ hφ)

/-- The shifted blowup profile dominates the plateau on every sufficiently
large inner sphere, uniformly over the entire finite comparison interval.
The shifted profile dominates the plateau on the selected time interval. -/
private theorem shifted_plateau_lateral_domination {n : ℕ}
    (p : {p : PParabolic.Exponent // p.val < 2}) (C R b s c ε : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hε : 0 < ε) :
    ∃ r0 : ℝ, 0 < r0 ∧ r0 < R ∧ ∀ r : ℝ, r0 < r → r < R →
      ∀ x : PParabolic.Space n, PParabolic.spatialLength x = r → ∀ t ∈ Icc s c,
        b ≤ C*(t-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
          (1-(PParabolic.spatialLength x/R)^(p.val.val/(p.val.val-1)))^
            (-p.val.val/(2-p.val.val)) := by
  let d := p.val.val/(p.val.val-1)
  let β := p.val.val/(2-p.val.val)
  let δ := 1/(2-p.val.val)
  have hd : 0 < d := div_pos p.val.pos (sub_pos.mpr p.val.one_lt)
  have hδ : 0 < δ := one_div_pos.mpr (sub_pos.mpr p.property)
  have hbl := PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_lateral_blowup p C R
    (s-ε) s hC hR (by linarith only [hε])
  have heps : s-(s-ε) = ε := by ring
  dsimp only at hbl
  rw [heps] at hbl
  have hev : ∀ᶠ r : ℝ in 𝓝[<] R,
      b ≤ C*ε^δ*R^(-β)*(1-(r/R)^d)^(-β) :=
    hbl.eventually (eventually_ge_atTop b)
  obtain ⟨U,hU,hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨a,q,⟨haR,hRq⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let r0 := max (R/2) a
  have hr0 : 0 < r0 := (half_pos hR).trans_le (le_max_left _ _)
  have hr0R : r0 < R := max_lt (half_lt_self hR) haR
  refine ⟨r0,hr0,hr0R,?_⟩
  intro r hr0r hrR x hx t ht
  have hr : 0 < r := hr0.trans hr0r
  have hbound : b ≤ C*ε^δ*R^(-β)*(1-(r/R)^d)^(-β) := by
    apply hUS
    exact ⟨hsub ⟨(le_max_right _ _).trans_lt hr0r,hrR.trans hRq⟩,hrR⟩
  have htime : ε ≤ t-s+ε := by linarith only [ht.1]
  have hpow : ε^δ ≤ (t-s+ε)^δ := Real.rpow_le_rpow hε.le htime hδ.le
  have hbase : 0 ≤ 1-(r/R)^d := by
    have hh := Real.rpow_lt_one (div_nonneg hr.le hR.le)
      ((div_lt_one hR).mpr hrR) hd
    exact sub_nonneg.mpr hh.le
  have hspatial : 0 ≤ R^(-β)*(1-(r/R)^d)^(-β) :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hbase _)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hC.le) hspatial
  rw [hx]
  simp only [neg_div]
  change b ≤ C*(t-s+ε)^δ*R^(-β)*(1-(r/R)^d)^(-β)
  apply hbound.trans
  simpa only [mul_assoc] using hmul

/-- The actual shifted singular profile admits a compact spatial cutoff whose
transition lies where the profile is above the plateau. -/
private theorem exists_shifted_singular_barrier_cutoff {n : ℕ}
    (p : {p : PParabolic.Exponent // p.val < 2}) (C R b s c ε : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hε : 0 < ε) :
    ∃ r0 : ℝ, 0 < r0 ∧ r0 < R ∧
    ∃ χ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ PParabolic.euclideanBall R ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ r0 → χ x = 1) ∧
      (∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ r0 → PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0) ∧
      (∀ x : PParabolic.Space n, r0 < PParabolic.spatialLength x → PParabolic.spatialLength x < R →
        ∀ t ∈ Icc s c,
          b ≤ C*(t-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
            (1-(PParabolic.spatialLength x/R)^(p.val.val/(p.val.val-1)))^
              (-p.val.val/(2-p.val.val))) := by
  obtain ⟨r0,hr0,hr0R,hdom⟩ := shifted_plateau_lateral_domination p C R b s c ε hC hR hε
  let K : Set (PParabolic.Space n) :=
    (fun y : PParabolic.HilbertVec n => y.toVec) '' Metric.closedBall 0 r0
  have hKcompact : IsCompact K :=
    (isCompact_closedBall (0 : PParabolic.HilbertVec n) r0).image
      (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hKU : K ⊆ PParabolic.euclideanBall R := by
    rintro x ⟨y,hy,rfl⟩
    change PParabolic.spatialLength y.toVec < R
    rw [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVec_toVec]
    have hy' : ‖y‖ ≤ r0 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    linarith
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKcompact (PParabolic.Analysis.isOpen_euclideanBall R) hKU
  have hχone' : ∀ x, PParabolic.spatialLength x ≤ r0 → χ x = 1 := by
    intro x hx
    have hxK : x ∈ K := by
      refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
      have hnorm : ‖PParabolic.HilbertVec.ofVec x‖ ≤ r0 := by
        rw [← PParabolic.Analysis.spatialLength_eq_norm]
        exact hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
    exact hχone.self_of_nhdsSet x hxK
  have hχgrad : ∀ x, PParabolic.spatialLength x ≤ r0 →
      PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0 := by
    intro x hx
    have hxK : x ∈ K := by
      refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
      have hnorm : ‖PParabolic.HilbertVec.ofVec x‖ ≤ r0 := by
        rw [← PParabolic.Analysis.spatialLength_eq_norm]
        exact hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
    have hnear : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      eventually_nhdsSet_iff_forall.mp hχone x hxK
    apply PiLp.ext
    intro i
    change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [hnear.fderiv_eq, fderiv_const_apply]
    rfl
  refine ⟨r0,hr0,hr0R,χ,hχ,hcχ,hsχ,hχ01,hχone',hχgrad,?_⟩
  intro x hx hxR t ht
  exact hdom (PParabolic.spatialLength x) hx hxR x rfl t ht

/-- Original source nonnegativity and the literal annular barrier bound make
the cutoff-gradient contribution to the cap distribution vanish. -/
private theorem shifted_barrier_cutoff_inactive {n : ℕ}
    {R b s S Rcut r0 a c ε : ℝ} {v B : PParabolic.Space n × ℝ → ℝ}
    (hcutR' : Rcut < R)
    (ha : s < a) (hcS : c < S) (hε : 0 < ε)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S), 0 ≤ v y ∧ v y ≤ M)
    (χ : PParabolic.Space n → ℝ)
    (hgrad : ∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ r0 →
      PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0)
    (hdom : ∀ x : PParabolic.Space n, r0 < PParabolic.spatialLength x →
      PParabolic.spatialLength x < R → ∀ t ∈ Icc s c, b ≤ B (x,t)) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) Rcut) a c,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (b-v y-B y) •
        PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
  have hQ : PParabolic.euclideanBall (n := n) Rcut ×ˢ Ioo a c ⊆
      PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx.trans hcutR',ha.trans ht.1,ht.2.trans hcS⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall (n := n) Rcut) a c ≤
      volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_mono_set volume hQ
  obtain ⟨M,hM⟩ := hbounded
  have hvpos : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall (n := n) Rcut) a c, 0 ≤ v y := by
    filter_upwards [ae_mono hμ hM] with y hy
    exact hy.1
  have hmem : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall (n := n) Rcut) a c,
      y ∈ PParabolic.euclideanBall (n := n) Rcut ×ˢ Ioo a c := by
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) Rcut) a c =
      volume.restrict (PParabolic.euclideanBall (n := n) Rcut ×ˢ Ioo a c) by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,
          ← Measure.volume_eq_prod]]
    exact ae_restrict_mem
      ((PParabolic.Analysis.isOpen_euclideanBall (n := n) Rcut).measurableSet.prod measurableSet_Ioo)
  filter_upwards [hvpos,hmem] with y hy hmem
  obtain ⟨hx,ht⟩ := hmem
  by_cases hinner : PParabolic.spatialLength y.1 ≤ r0
  · rw [hgrad y.1 hinner,smul_zero]
  · have houter : r0 < PParabolic.spatialLength y.1 := lt_of_not_ge hinner
    have houterR : PParabolic.spatialLength y.1 < R := hx.trans hcutR'
    have htime : y.2 ∈ Icc s c := ⟨(ha.trans ht.1).le,ht.2.le⟩
    have hB := hdom y.1 houter houterR y.2 htime
    have hnonpos : b-v y-B y ≤ 0 := by linarith only [hy,hB]
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_right hnonpos,
      min_eq_right hε.le,zero_smul]

/-- Assuming the subsolution `hu`, supersolution `hB`, and cutoff condition
`hcut`, the capped positive energy has the scalar time distribution on every
compact inner cylinder. -/
private theorem two_source_positive_cap_scalar_distribution {n : ℕ} (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} {u B : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p Ω u)
    (hB : PParabolic.IsWeakSupersolution p Ω B)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b)
    (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : c < b)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y) •
        PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) :
    0 ≤ ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-B y) *
      χ y.1 * deriv θ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let η := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest χ θ
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := by
    change ContDiff ℝ 1 (fun y : PParabolic.Space n × ℝ => χ y.1 * θ y.2)
    exact (hχ1.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hcη : HasCompactSupport η := by
    simpa only [η] using PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcχ hcθ
  have hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c := by
    simpa only [η,PParabolic.spaceTimeCylinder] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset χ θ).trans
        (prod_mono hsχ hsθ)
  have hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := by
    intro y
    simp only [η,PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest]
    constructor
    · exact mul_nonneg (hχ01 y.1).1 (hθ01 y.2).1
    · calc
        χ y.1 * θ y.2 ≤ 1 * θ y.2 :=
          mul_le_mul_of_nonneg_right (hχ01 y.1).2 (hθ01 y.2).1
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hθ01 y.2).2 (by norm_num)
        _ = 1 := by ring
  obtain ⟨Gu,GB,hGu,hGB,hEi,hCu,hCB,hineq⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.two_source_positive_cap_distribution p hu hB D hD hcD a b hab hQ
      ε hε c hc η hη1 hcη hsη hη01
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let A := fun y : PParabolic.Space n × ℝ =>
    if -ε < B y-u y ∧ B y-u y < 0 then -(GB y-Gu y) else 0
  let W := fun y : PParabolic.Space n × ℝ =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y)
  let g := fun y : PParabolic.Space n × ℝ =>
    η y • A y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  have hCu' : Integrable (fun y =>
      inner ℝ (PParabolic.Equation.pFlux p (Gu y))
        (η y • (if -ε < B y-u y ∧ B y-u y < 0 then -(GB y-Gu y) else 0) +
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) μ := by
    exact hCu
  have hCB' : Integrable (fun y =>
      inner ℝ (PParabolic.Equation.pFlux p (GB y))
        (η y • (if -ε < B y-u y ∧ B y-u y < 0 then -(GB y-Gu y) else 0) +
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) μ := by
    exact hCB
  have hcut' : ∀ᵐ y ∂μ,
      W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 := by
    filter_upwards [hcut] with y hy
    rw [show PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y =
        θ y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 by
        simpa only [η] using
          PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest hχ1 hθ y]
    calc
      W y • (θ y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) =
          θ y.2 • (W y • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) := by
            rw [smul_smul,smul_smul]
            congr 1
            ring
      _ = 0 := by rw [hy]; simp
  have hfluxAE : ∀ᵐ y ∂μ,
      inner ℝ (PParabolic.Equation.pFlux p (Gu y))
          (η y • A y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) -
        inner ℝ (PParabolic.Equation.pFlux p (GB y))
          (η y • A y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) =
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (GB y)) (η y • A y) := by
    filter_upwards [hcut'] with y hy
    rw [hy,add_zero,inner_sub_left]
  have hAint : Integrable (fun y =>
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (GB y)) (η y • A y)) μ := by
    apply (hCu'.sub hCB').congr
    filter_upwards [hfluxAE] with y hy
    change inner ℝ (PParabolic.Equation.pFlux p (Gu y))
        (η y • (if -ε < B y-u y ∧ B y-u y < 0 then -(GB y-Gu y) else 0) +
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) -
      inner ℝ (PParabolic.Equation.pFlux p (GB y))
        (η y • (if -ε < B y-u y ∧ B y-u y < 0 then -(GB y-Gu y) else 0) +
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) = _
    exact hy
  have hA_nonneg : ∀ᵐ y ∂μ, 0 ≤
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (GB y)) (η y • A y) := by
    filter_upwards with y
    by_cases ha : -ε < B y-u y ∧ B y-u y < 0
    · simp only [A,if_pos ha,inner_smul_right]
      have hmono := PParabolic.Equation.Internal.pFlux_monotone p (Gu y) (GB y)
      have hscalar : 0 ≤ inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (GB y))
          (-(GB y-Gu y)) := by
        rw [show -(GB y-Gu y) = Gu y-GB y by abel]
        exact hmono
      exact mul_nonneg (hη01 y).1 hscalar
    · simp only [A,if_neg ha,smul_zero,inner_zero_right,le_refl]
  have hAintegral : 0 ≤ ∫ y,
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (GB y)) (η y • A y) ∂μ :=
    integral_nonneg_of_ae hA_nonneg
  have hflux_integral :
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y))
        (η y • A y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ) -
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (GB y))
        (η y • A y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ) =
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (GB y))
        (η y • A y) ∂μ := by
    rw [← integral_sub hCu' hCB']
    apply integral_congr_ae
    filter_upwards [hfluxAE] with y hy
    simpa only [A,W] using hy
  have htime :
      (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-B y) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ) =
      ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-B y) *
        χ y.1 * deriv θ y.2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with y
    rw [show PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y =
        χ y.1 * deriv θ y.2 by
        simpa only [η] using
          PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest hχ1 hθ y]
    ring
  rw [htime] at hineq
  have hineq' :
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-B y) *
          χ y.1 * deriv θ y.2 ∂μ) +
        ((∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y))
            (η y • (if -ε < B y-u y ∧ B y-u y < 0 then -(GB y-Gu y) else 0) +
              PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ) -
          ∫ y, inner ℝ (PParabolic.Equation.pFlux p (GB y))
            (η y • (if -ε < B y-u y ∧ B y-u y < 0 then -(GB y-Gu y) else 0) +
              PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ) ≤ 0 := by
    linarith only [hineq]
  have hflux_integral' := hflux_integral
  simp only [A,W] at hflux_integral'
  rw [hflux_integral'] at hineq'
  linarith only [hineq',hAintegral]

end Wiener.LocalEnergy.Singular


namespace Wiener.LocalEnergy.Singular
open Wiener

/-- A nonempty compact temporal support can be enclosed strictly inside its
original open time interval, leaving an additional upper test margin. -/
private theorem compact_time_support_enclosure {s c : ℝ} {θ : ℝ → ℝ}
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo s c)
    (hne : (tsupport θ).Nonempty) :
    ∃ a d e : ℝ, s < a ∧ a < d ∧ d < e ∧ e < c ∧
      tsupport θ ⊆ Ioo a d := by
  obtain ⟨lo,hlo,hmin⟩ := hcθ.isCompact.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨hi,hhi,hmax⟩ := hcθ.isCompact.exists_isMaxOn hne continuous_id.continuousOn
  have hslo := (hsθ hlo).1
  have hhic := (hsθ hhi).2
  have hlohi : lo ≤ hi := hmin hhi
  refine ⟨(s+lo)/2,(hi+c)/2,((hi+c)/2+c)/2,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · intro t ht
    have hlot : lo ≤ t := hmin ht
    have hthi : t ≤ hi := hmax ht
    constructor <;> linarith

/-- Compact inner tests for the two original PDEs supply the entire scalar
time-distribution callback, with actual Fubini transport. -/
private theorem two_source_cap_scalar_full_interval {n : ℕ} (p : PParabolic.Exponent)
    (U D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (hDU : closure D ⊆ U) (s c S : ℝ) (hcS : c < S)
    (u B : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSubsolution p (U ×ˢ Ioo s S) u)
    (hB : PParabolic.IsWeakSupersolution p (U ×ˢ Ioo s S) B)
    (ε : ℝ) (hε : 0 < ε)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-B y) • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0)
    (hfi : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-B y)*χ y.1)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c)) :
    ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo s c → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      0 ≤ ∫ t in Ioo s c,
        (∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u (x,t)-B (x,t))*χ x
          ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t := by
  intro θ hθ hcθ hsθ hθ01
  by_cases hempty : tsupport θ = ∅
  · have hz : θ = fun _ => 0 := by
      funext t
      apply Function.notMem_support.mp
      intro ht
      have hm := subset_tsupport θ ht
      rw [hempty] at hm
      exact hm
    simp only [hz,deriv_const,mul_zero,integral_zero,le_refl]
  obtain ⟨a,d,e,hsa,had,hde,hec,hsθ'⟩ := compact_time_support_enclosure
    hcθ hsθ (nonempty_iff_ne_empty.mpr hempty)
  have hae : a < e := had.trans hde
  have htime : Ioo a e ⊆ Ioo s c := fun t ht => ⟨hsa.trans ht.1,ht.2.trans hec⟩
  have hQ : closure D ×ˢ Icc a e ⊆ U ×ˢ Ioo s S := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hDU hx,hsa.trans_le ht.1,ht.2.trans_lt (hec.trans hcS)⟩
  have hcut' := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono subset_rfl htime) hcut
  have hlocal := two_source_positive_cap_scalar_distribution p hu hB D hD hcD
    a e hae hQ ε hε d hde χ hχ hcχ hsχ hχ01 hcut' θ hθ hcθ hsθ' hθ01
  let f : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-B y)*χ y.1
  let F : ℝ → ℝ := fun t => ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hfLocal : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a e) :=
    hfi.mono_measure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono subset_rfl htime)
  obtain ⟨L,hL⟩ := hcθ.deriv.exists_bound_of_continuous (hθ.continuous_deriv le_rfl)
  have hL' : ∀ t, ‖deriv θ t‖ ≤ L := fun t => by
    simpa only [Real.norm_eq_abs] using hL t
  obtain ⟨_hi,_hFi,hFubini⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul D a e f hfLocal
    (deriv θ) (measurable_deriv θ) L hL'
  have hlocal' : 0 ≤ ∫ t in Ioo a e, F t*deriv θ t := by
    rw [← hFubini]
    exact hlocal
  have hsupport : Function.support (fun t => F t*deriv θ t) ⊆ Ioo a e := by
    intro t ht
    have hd : deriv θ t ≠ 0 := right_ne_zero_of_mul ht
    have hts := support_deriv_subset (Function.mem_support.mpr hd)
    have hh := hsθ' hts
    exact ⟨hh.1,hh.2.trans hde⟩
  have heq₁ : (∫ t in Ioo a e, F t*deriv θ t) = ∫ t, F t*deriv θ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    exact Function.notMem_support.mp (fun hm => ht (hsupport hm))
  have heq₂ : (∫ t in Ioo s c, F t*deriv θ t) = ∫ t, F t*deriv θ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    exact Function.notMem_support.mp (fun hm => ht (htime (hsupport hm)))
  change 0 ≤ ∫ t in Ioo s c, F t*deriv θ t
  rw [heq₂,← heq₁]
  exact hlocal'

/-- The bounded original source, rather than a Sobolev embedding, gives all
finite-cap integrability needed on a smaller spatial cylinder. -/
private theorem original_deficit_cap_integrability {n : ℕ} (p : PParabolic.Exponent)
    {R r b s c S ε : ℝ} (hrR : r < R) (hcS : c < S)
    (hb : 0 < b) (hε : 0 < ε)
    (v B : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
      0 ≤ v y ∧ v y ≤ M)
    (hBm : AEStronglyMeasurable B (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c))
    (hB0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c, 0 ≤ B y)
    (χ : PParabolic.Space n → ℝ) (hχ : Continuous χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    Integrable (fun y => max (b-v y) 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c) ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v y-B y))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c) ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v y-B y)*χ y.1)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c) := by
  let D := PParabolic.euclideanBall (n := n) r
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo s c))))
  have hsub : D ×ˢ Ioo s c ⊆ PParabolic.euclideanBall R ×ˢ Ioo s S := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx.trans hrR,ht.1,ht.2.trans hcS⟩
  have hμ : μ ≤ volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S) := by
    dsimp only [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_mono_set volume hsub
  have hvm : AEStronglyMeasurable v μ := hv.1.1.mono_measure hμ
  obtain ⟨M,hM⟩ := hbounded
  have hv0 : ∀ᵐ y ∂μ, 0 ≤ v y := by
    filter_upwards [ae_mono hμ hM] with y hy
    exact hy.1
  have hdm : AEStronglyMeasurable (fun y => max (b-v y) 0) μ :=
    ((aemeasurable_const.sub hvm.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  have hdi : Integrable (fun y => max (b-v y) 0) μ := by
    apply (integrable_const b).mono' hdm
    filter_upwards [hv0] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hb.le
  have hcm : AEStronglyMeasurable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v y-B y)) μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff ε).continuous.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.sub hvm).sub hBm)
  have hci : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v y-B y)) μ := by
    apply (hdi.const_mul ε).mono' hcm
    filter_upwards [hB0] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hε.le _)]
    exact cappedPositiveEnergy_shifted_le_deficit hε.le hy
  have hw : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v y-B y)*χ y.1) μ := by
    apply hci.mono' (hcm.mul (hχ.comp continuous_fst).aestronglyMeasurable)
    filter_upwards with y
    change ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v y-B y)*χ y.1‖ ≤
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v y-B y)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hε.le _) (hχ01 y.1).1)]
    exact mul_le_of_le_one_right (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hε.le _) (hχ01 y.1).2
  exact ⟨hdi,hci,hw⟩

/-- On original bounded source data the weighted cap profile is integrable
and its bottom collar vanishes, including exponents below the L2 embedding. -/
private theorem original_weighted_cap_bottom_collar {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent)
    {R r b s c S ε : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsc : s < c) (hcS : c < S) (hb : 0 < b) (hε : 0 < ε)
    (v B : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
      0 ≤ v y ∧ v y ≤ M)
    (hsource : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G)
    (htrace : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v)
    (hBm : AEStronglyMeasurable B (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c))
    (hB0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c, 0 ≤ B y)
    (χ : PParabolic.Space n → ℝ) (hχ : Continuous χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v y-B y)*χ y.1)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c) ∧
    Tendsto (fun δ : ℝ => δ⁻¹ * (∫ t in Ioo s (s+δ),
      (∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v (x,t)-B (x,t))*χ x
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)) ∂volume.restrict (Ioo s c)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hdi,_hci,hwi⟩ := original_deficit_cap_integrability p hrR hcS hb hε
    v B G hv hbounded hBm hB0 χ hχ hχ01
  refine ⟨hwi,?_⟩
  let D := PParabolic.euclideanBall (n := n) r
  let F : ℝ → ℝ := fun t => ∫ x,
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v (x,t)-B (x,t))*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let H : ℝ → ℝ := fun t => ∫ x, max (b-v (x,t)) 0 ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hF : Integrable F (volume.restrict (Ioo s c)) := hwi.integral_prod_right
  have hF0 : ∀ᵐ t ∂volume.restrict (Ioo s c), 0 ≤ F t := by
    filter_upwards with t
    exact integral_nonneg fun x => mul_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hε.le _)
      (hχ01 x).1
  have hH0 : ∀ t, 0 ≤ H t := fun t => integral_nonneg fun _ => le_max_right _ _
  have hdom : ∀ᵐ t ∂volume.restrict (Ioo s c), F t ≤ ε*H t := by
    filter_upwards [hwi.prod_left_ae,hdi.prod_left_ae,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hB0]
      with t hw hd hBt
    have hpoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (b-v (x,t)-B (x,t))*χ x ≤
          ε*max (b-v (x,t)) 0 := by
      filter_upwards [hBt] with x hx
      exact (mul_le_of_le_one_right (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hε.le _)
        (hχ01 x).2).trans (cappedPositiveEnergy_shifted_le_deficit hε.le hx)
    have hm := integral_mono_ae hw (hd.const_mul ε) hpoint
    simpa only [F,H,integral_const_mul] using hm
  have hHlim : Tendsto H (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
    exact HasPlateauDeficitTrace.integral_deficit_initial_trace (hsc.trans hcS)
      hsource htrace r hr hrR
  exact tendsto_normalized_capped_deficit_collar hsc hcS hε.le hF hF0 hH0 hdom hHlim

/-- The original source and an actual nonnegative barrier are compared using
the cap distribution, source deficit collar, and scalar terminal theorem.
No scalar callback or cap integrability is assumed. -/
private theorem original_barrier_comparison_on_cutoff {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent)
    {R r r0 b s c S : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : 0 < b) (hsc : s < c) (hcS : c < S)
    (v B : PParabolic.Space n × ℝ → ℝ) (G GB : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
      0 ≤ v y ∧ v y ≤ M)
    (hsource : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G)
    (htrace : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v)
    (hBraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) B GB)
    (hB0 : ∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioo s S, 0 ≤ B y)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ PParabolic.euclideanBall r)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hgrad : ∀ x, PParabolic.spatialLength x ≤ r0 → PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0)
    (hdom : ∀ x : PParabolic.Space n, r0 < PParabolic.spatialLength x → PParabolic.spatialLength x < R →
      ∀ t ∈ Icc s c, b ≤ B (x,t)) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c,
      χ y.1 = 1 → b-v y ≤ B y := by
  let D := PParabolic.euclideanBall (n := n) r
  let Ω := PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c
  have hsub : D ×ˢ Ioo s c ⊆ Ω := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx.trans hrR,ht.1,ht.2.trans hcS⟩
  have hμ : μ ≤ volume.restrict Ω := by
    dsimp only [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_mono_set volume hsub
  have hmem : ∀ᵐ y ∂μ, y ∈ D ×ˢ Ioo s c := by
    dsimp only [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall r).measurableSet.prod measurableSet_Ioo)
  have hBm : AEStronglyMeasurable B μ := hBraw.1.1.mono_measure hμ
  have hB0ae : ∀ᵐ y ∂μ, 0 ≤ B y := by
    filter_upwards [hmem] with y hy
    exact hB0 y (hsub hy)
  obtain ⟨M,hM⟩ := hbounded
  have hv0 : ∀ᵐ y ∂μ, 0 ≤ v y := by
    filter_upwards [ae_mono hμ hM] with y hy
    exact hy.1
  have hcut : ∀ᵐ y ∂μ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (b-v y-B y) • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
    filter_upwards [hv0,hmem] with y hy hym
    by_cases hi : PParabolic.spatialLength y.1 ≤ r0
    · rw [hgrad y.1 hi,smul_zero]
    · have hd := hdom y.1 (lt_of_not_ge hi) (hym.1.trans hrR) y.2
        ⟨hym.2.1.le,hym.2.2.le⟩
      have hz : b-v y-B y ≤ 0 := by linarith only [hy,hd]
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_right hz,min_eq_right zero_le_one,zero_smul]
  obtain ⟨hfi,hbottom⟩ := original_weighted_cap_bottom_collar p hr hrR hsc hcS hb
    zero_lt_one v B G hv ⟨M,hM⟩ hsource htrace hBm hB0ae χ hχ.continuous hχ01
  have hraw := raw_plateau_complement_subsolution p R b s S v G hv
  have hu : PParabolic.IsWeakSubsolution p Ω (fun y => b-v y) :=
    ⟨hraw.1.hasLocalBochnerSobolev,fun y => -G y,
      hraw.1.hasCoherentSpatialGradient,hraw.2⟩
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < r from hx).le)
      (isClosed_Iic.preimage hlen)
  have hDU : closure D ⊆ PParabolic.euclideanBall R := fun _ hx => (hclosed hx).trans_lt hrR
  have hweak := two_source_cap_scalar_full_interval p (PParabolic.euclideanBall R) D
    (PParabolic.Analysis.isOpen_euclideanBall r) (PParabolic.Analysis.isBounded_euclideanBall r).isCompact_closure hDU
    s c S hcS (fun y => b-v y) B hu (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hBraw))
    1 zero_lt_one χ hχ hcχ hsχ hχ01 hcut hfi
  let f : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (b-v y-B y)*χ y.1
  let F : ℝ → ℝ := fun t => ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hFi : Integrable F (volume.restrict (Ioo s c)) := hfi.integral_prod_right
  have hf0 : ∀ y, 0 ≤ f y := fun y =>
    mul_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _) (hχ01 y.1).1
  have hF0 : ∀ t, 0 ≤ F t := fun _ => integral_nonneg fun _ => hf0 _
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_terminal_energy_of_capped_distribution
    (K := fun _ => 0) (H := fun _ => 0) hsc hFi
    (integrable_zero ℝ ℝ (volume.restrict (Ioo s c)))
    (integrable_zero ℝ ℝ (volume.restrict (Ioo s c)))
    hF0 hbottom (fun θ hθ hcθ hsθ hθ01 => by
      simpa only [zero_mul,integral_zero,add_zero] using hweak θ hθ hcθ hsθ hθ01)
  have hFnp : ∀ᵐ t ∂volume.restrict (Ioo s c), F t ≤ 0 := by
    filter_upwards [ht] with t htt
    simpa only [integral_zero,add_zero] using htt.2.2
  have hmass : (∫ y, f y ∂μ) ≤ 0 := by
    change (∫ y, f y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo s c))) ≤ 0
    rw [integral_prod_symm _ hfi]
    exact integral_nonpos_of_ae hFnp
  have hmass0 : (∫ y, f y ∂μ) = 0 := le_antisymm hmass (integral_nonneg hf0)
  have hae := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp hmass0
  filter_upwards [hae] with y hy hχy
  change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (b-v y-B y)*χ y.1 = 0 at hy
  rw [hχy,mul_one] at hy
  by_contra hn
  have hpos := PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one
    (show 0 < b-v y-B y by linarith only [lt_of_not_ge hn])
  exact hpos.ne' hy

/-- For `p < 2`, a raw supersolution barrier exists with the stated shifted
initial-time profile. -/
private theorem exists_shifted_plateau_raw_barrier (n : ℕ) (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // p.val < 2}) :
    ∃ Cbar : ℝ, 0 < Cbar ∧ ∀ (R : ℝ), 0 < R → ∀ s S : ℝ, s < S →
      ∀ ε : ℝ, 0 < ε → ∃ (B : PParabolic.Space n × ℝ → ℝ) (GB : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p.val (PParabolic.euclideanBall R ×ˢ Ioo s S) B GB ∧
        ∀ y ∈ PParabolic.euclideanBall R ×ˢ Ico s S,
          B y = Cbar*(y.2-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
            (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) := by
  have hall := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singular_plateau_barrier (n := n) (by omega : 1 ≤ n) p
  dsimp only at hall
  obtain ⟨_h1,_h2,_h3,Cphi,hCphi,P,H,F,_hP,_hH,_hPC,_hF1,_hF2,_hFC,_hdiv,hbar⟩ := hall
  let α := 2-p.val.val
  have hα : 0 < α := sub_pos.mpr p.property
  let Cbar := (Cphi*α)^(α⁻¹)
  have hCbar : 0 < Cbar := Real.rpow_pos_of_pos (mul_pos hCphi hα) _
  have hpow : Cbar^α = Cphi*α := Real.rpow_inv_rpow (mul_pos hCphi hα).le hα.ne'
  have hcoeff : Cphi ≤ Cbar^(2-p.val.val)/(2-p.val.val) := by
    change Cphi ≤ Cbar^α/α
    rw [hpow,mul_div_cancel_right₀ Cphi hα.ne']
  refine ⟨Cbar,hCbar,?_⟩
  intro R hR s S hsS ε hε
  obtain ⟨B,GB,hform,_hder,hraw,_hinit,_hlat⟩ :=
    hbar ⟨Cbar,hCbar⟩ ⟨R,hR⟩ (s-ε) S (by linarith) hcoeff
  have hsub : PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S ⊆
      PParabolic.euclideanBall R ×ˢ Ioo (s-ε) S := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx,by linarith only [ht.1,hε],ht.2⟩
  refine ⟨B,GB,hraw.restrict_open hsub ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo),?_⟩
  intro y hy
  have hf := hform y ⟨hy.1,by linarith only [hy.2.1,hε]⟩
  have ht : y.2-(s-ε) = y.2-s+ε := by ring
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.singularPlateauBarrier,ht,neg_div] using hf

private theorem shifted_plateau_formula_nonneg {n : ℕ}
    (p : {p : PParabolic.Exponent // p.val < 2}) {C R s t ε : ℝ}
    (hC : 0 < C) (hR : 0 < R) (ht : s < t) (hε : 0 < ε)
    (x : PParabolic.Space n) (hx : PParabolic.spatialLength x < R) :
    0 ≤ C*(t-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
      (1-(PParabolic.spatialLength x/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) := by
  have hx0 : 0 ≤ PParabolic.spatialLength x := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  have hd : 0 < p.val.val/(p.val.val-1) := div_pos p.val.pos (sub_pos.mpr p.val.one_lt)
  have hbase : 0 ≤ 1-(PParabolic.spatialLength x/R)^(p.val.val/(p.val.val-1)) :=
    (sub_pos.mpr (Real.rpow_lt_one (div_nonneg hx0 hR.le)
      ((div_lt_one hR).mpr hx) hd)).le
  exact mul_nonneg (mul_nonneg (mul_nonneg hC.le
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hR.le _))
    (Real.rpow_nonneg hbase _)

private theorem compact_cutoff_support_inside_ball {n : ℕ} {R : ℝ} (hR : 0 < R)
    {χ : PParabolic.Space n → ℝ} (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ PParabolic.euclideanBall R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ tsupport χ ⊆ PParabolic.euclideanBall r := by
  by_cases he : tsupport χ = ∅
  · refine ⟨R/2,half_pos hR,half_lt_self hR,?_⟩
    rw [he]
    exact empty_subset _
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  obtain ⟨x,hx,hmax⟩ := hcχ.isCompact.exists_isMaxOn
    (nonempty_iff_ne_empty.mpr he) hlen.continuousOn
  have hxR : PParabolic.spatialLength x < R := hsχ hx
  obtain ⟨r,hxr,hrR⟩ := exists_between hxR
  have hx0 : 0 ≤ PParabolic.spatialLength x := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  refine ⟨r,hx0.trans_lt hxr,hrR,?_⟩
  intro y hy
  exact (hmax hy).trans_lt hxr

/-- Given a raw supersolution with boundedness, source-energy, and deficit-trace
conditions, the singular barrier yields the shifted-profile comparison on the
full spatial cylinder. -/
private theorem exists_original_shifted_plateau_comparison (n : ℕ) (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // p.val < 2}) :
    ∃ Cbar : ℝ, 0 < Cbar ∧ ∀ (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p.val (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        0 ≤ v y ∧ v y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p.val R s S v G → PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
      ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, s < c → c < S →
      let E := fun y : PParabolic.Space n × ℝ =>
        Cbar*(y.2-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
          (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val))
      ∃ r0 : ℝ, 0 < r0 ∧ r0 < R ∧
        (∀ r : ℝ, r0 < r → r < R → ∀ x : PParabolic.Space n, PParabolic.spatialLength x = r →
          ∀ t ∈ Icc s c, b ≤ E (x,t)) ∧
        ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s c), b-v y ≤ E y := by
  obtain ⟨Cbar,hCbar,hbar⟩ := exists_shifted_plateau_raw_barrier n hn p
  refine ⟨Cbar,hCbar,?_⟩
  intro R b s S hR hb hsS v G hv hbounded hsource htrace ε hε c hsc hcS
  dsimp only
  obtain ⟨B,GB,hBraw,hform⟩ := hbar R hR s S hsS ε hε
  obtain ⟨r0,hr0,hr0R,χ,hχ,hcχ,hsχ,hχ01,hχone,hgrad,hdom⟩ :=
    exists_shifted_singular_barrier_cutoff (n := n) p Cbar R b s c ε hCbar hR hε
  obtain ⟨r,hr,hrR,hsχr⟩ := compact_cutoff_support_inside_ball hR hcχ hsχ
  have hB0 : ∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioo s S, 0 ≤ B y := by
    intro y hy
    rw [hform y ⟨hy.1,hy.2.1.le,hy.2.2⟩]
    exact shifted_plateau_formula_nonneg p hCbar hR hy.2.1 hε y.1 hy.1
  have hdomB : ∀ x : PParabolic.Space n, r0 < PParabolic.spatialLength x → PParabolic.spatialLength x < R →
      ∀ t ∈ Icc s c, b ≤ B (x,t) := by
    intro x hx hxR t ht
    rw [hform (x,t) ⟨hxR,ht.1,ht.2.trans_lt hcS⟩]
    exact hdom x hx hxR t ht
  have hcomp := original_barrier_comparison_on_cutoff p.val hr hrR hb hsc hcS
    v B G GB hv hbounded hsource htrace hBraw hB0 χ hχ hcχ hsχr hχ01 hgrad hdomB
  have hcomp' : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s c),
      χ y.1 = 1 → b-v y ≤ B y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hcomp
  have hcompGlobal : ∀ᵐ y ∂volume,
      y ∈ PParabolic.euclideanBall r ×ˢ Ioo s c → χ y.1 = 1 → b-v y ≤ B y :=
    (ae_restrict_iff' ((PParabolic.Analysis.isOpen_euclideanBall r).measurableSet.prod measurableSet_Ioo)).mp hcomp'
  refine ⟨r0,hr0,hr0R,?_,?_⟩
  · intro q hq0 hqR x hx t ht
    exact hdom x (by rw [hx]; exact hq0) (by rw [hx]; exact hqR) t ht
  · obtain ⟨M,hM⟩ := hbounded
    have hsub : PParabolic.euclideanBall (n := n) R ×ˢ Ioo s c ⊆
        PParabolic.euclideanBall R ×ˢ Ioo s S :=
      prod_mono subset_rfl (fun t ht => ⟨ht.1,ht.2.trans hcS⟩)
    have hv0 : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s c), 0 ≤ v y := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hM] with y hy
      exact hy.1
    filter_upwards [ae_restrict_of_ae hcompGlobal,hv0,
      ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo)]
      with y hycomp hy0 hym
    by_cases hi : PParabolic.spatialLength y.1 ≤ r0
    · have hχy := hχone y.1 hi
      have hxy : y.1 ∈ PParabolic.euclideanBall r :=
        hsχr (subset_tsupport χ (Function.mem_support.mpr (by rw [hχy]; norm_num)))
      have hh := hycomp ⟨hxy,hym.2⟩ hχy
      rw [hform y ⟨hym.1,hym.2.1.le,hym.2.2.trans hcS⟩] at hh
      exact hh
    · have hh := hdom y.1 (lt_of_not_ge hi) hym.1 y.2 ⟨hym.2.1.le,hym.2.2.le⟩
      linarith only [hh,hy0]

private theorem singular_plateau_scale_identity (p : {p : PParabolic.Exponent // p.val < 2})
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) :
    τ^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val)) =
      (τ/R^p.val.val)^(1/(2-p.val.val)) := by
  rw [Real.div_rpow hτ (Real.rpow_nonneg hR.le _),← Real.rpow_mul hR.le]
  rw [show -p.val.val/(2-p.val.val) = -(p.val.val*(1/(2-p.val.val))) by ring,
    Real.rpow_neg hR.le,div_eq_mul_inv]
  simp only [div_eq_mul_inv]

private theorem exists_singular_plateau_inner_loss_constant (p : {p : PParabolic.Exponent // p.val < 2})
    {Cbar : ℝ} (hCbar : 0 < Cbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R s t : ℝ), 0 < R → s < t →
      ∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ R/2 →
      Cbar*(t-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
        (1-(PParabolic.spatialLength x/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) ≤
      C*((t-s)/R^p.val.val)^(1/(2-p.val.val)) := by
  let d := p.val.val/(p.val.val-1)
  let β := p.val.val/(2-p.val.val)
  have hd : 0 < d := div_pos p.val.pos (sub_pos.mpr p.val.one_lt)
  have hβ : 0 < β := div_pos p.val.pos (sub_pos.mpr p.property)
  have hbase : 0 < 1-(1/2:ℝ)^d :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hd)
  let L := (1-(1/2:ℝ)^d)^(-β)
  have hL : 0 < L := Real.rpow_pos_of_pos hbase _
  refine ⟨Cbar*L,mul_pos hCbar hL,?_⟩
  intro n R s t hR hst x hx
  have hx0 : 0 ≤ PParabolic.spatialLength x := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  have hq : PParabolic.spatialLength x/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith only [hx])
  have hp : (PParabolic.spatialLength x/R)^d ≤ (1/2:ℝ)^d :=
    Real.rpow_le_rpow (div_nonneg hx0 hR.le) hq hd.le
  have hbases : 1-(1/2:ℝ)^d ≤ 1-(PParabolic.spatialLength x/R)^d := by linarith only [hp]
  have hbaseX : 0 < 1-(PParabolic.spatialLength x/R)^d := hbase.trans_le hbases
  have hprofile : (1-(PParabolic.spatialLength x/R)^d)^(-β) ≤ L := by
    rw [Real.rpow_neg hbaseX.le]
    dsimp only [L]
    rw [Real.rpow_neg hbase.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hbaseX _) (Real.rpow_pos_of_pos hbase _)).mpr
      (Real.rpow_le_rpow hbase.le hbases hβ.le)
  have hA : 0 ≤ Cbar*(t-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val)) :=
    mul_nonneg (mul_nonneg hCbar.le (Real.rpow_nonneg (sub_pos.mpr hst).le _))
      (Real.rpow_nonneg hR.le _)
  calc
    Cbar*(t-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
        (1-(PParabolic.spatialLength x/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) ≤
      Cbar*(t-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*L := by
        simpa only [d,β,neg_div] using mul_le_mul_of_nonneg_left hprofile hA
    _ = (Cbar*L)*((t-s)/R^p.val.val)^(1/(2-p.val.val)) := by
      rw [← singular_plateau_scale_identity p hR (sub_pos.mpr hst).le]
      ring

/-- Countable compact horizons and positive shifts preserve the original
comparison and give the unshifted barrier on the whole source cylinder. -/
private theorem exists_original_plateau_ae_comparison (n : ℕ) (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // p.val < 2}) :
    ∃ Cbar : ℝ, 0 < Cbar ∧ ∀ (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p.val (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        0 ≤ v y ∧ v y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p.val R s S v G → PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
      (∀ ε : ℝ, 0 < ε → ∀ c : ℝ, s < c → c < S →
        let E := fun y : PParabolic.Space n × ℝ =>
          Cbar*(y.2-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
            (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val))
        ∃ r0 : ℝ, 0 < r0 ∧ r0 < R ∧
          (∀ r : ℝ, r0 < r → r < R → ∀ x : PParabolic.Space n, PParabolic.spatialLength x = r →
            ∀ t ∈ Icc s c, b ≤ E (x,t)) ∧
          ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s c), b-v y ≤ E y) ∧
      ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        b-v y ≤ Cbar*(y.2-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
          (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) := by
  obtain ⟨Cbar,hCbar,hproducer⟩ := exists_original_shifted_plateau_comparison n hn p
  refine ⟨Cbar,hCbar,?_⟩
  intro R b s S hR hb hsS v G hv hbounded hsource htrace
  have hshift := hproducer R b s S hR hb hsS v G hv hbounded hsource htrace
  refine ⟨hshift,?_⟩
  let Ω := PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S
  have hΩ : MeasurableSet Ω := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo
  have hfull (ε : ℝ) (hε : 0 < ε) : ∀ᵐ y ∂volume.restrict Ω,
      b-v y ≤ Cbar*(y.2-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
        (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) := by
    have hq (q : ℚ) : ∀ᵐ y ∂volume.restrict Ω,
        s < (q:ℝ) → (q:ℝ) < S → y.2 < (q:ℝ) →
        b-v y ≤ Cbar*(y.2-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
          (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) := by
      by_cases hsq : s < (q:ℝ)
      · by_cases hqS : (q:ℝ) < S
        · obtain ⟨_r0,_hr0,_hr0R,_hlat,hbound⟩ := hshift ε hε q hsq hqS
          have hg := (ae_restrict_iff'
            ((PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo)).mp hbound
          filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem hΩ] with y hy hym _hs _hS htq
          exact hy ⟨hym.1,hym.2.1,htq⟩
        · filter_upwards with y _hs hS
          exact False.elim (hqS hS)
      · filter_upwards with y hs
        exact False.elim (hsq hs)
    have hallq : ∀ᵐ y ∂volume.restrict Ω, ∀ q : ℚ,
        s < (q:ℝ) → (q:ℝ) < S → y.2 < (q:ℝ) →
        b-v y ≤ Cbar*(y.2-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
          (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) :=
      ae_all_iff.mpr hq
    filter_upwards [hallq,ae_restrict_mem hΩ] with y hy hym
    obtain ⟨q,htq,hqS⟩ := exists_rat_btwn hym.2.2
    exact hy q (hym.2.1.trans htq) hqS htq
  let ε : ℕ → ℝ := fun j => ((j:ℝ)+1)⁻¹
  have hε (j : ℕ) : 0 < ε j := inv_pos.mpr (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 (0:ℝ)) := by
    have h : Tendsto (fun j : ℕ => (1:ℝ)/((j:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [ε,one_div] using h
  have hall : ∀ᵐ y ∂volume.restrict Ω, ∀ j : ℕ,
      b-v y ≤ Cbar*(y.2-s+ε j)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
        (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) :=
    ae_all_iff.mpr (fun j => hfull (ε j) (hε j))
  filter_upwards [hall,ae_restrict_mem hΩ] with y hy hym
  have htime : Tendsto (fun j => y.2-s+ε j) atTop (𝓝 (y.2-s)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hεlim
  have hpow := (Real.continuousAt_rpow_const (y.2-s) (1/(2-p.val.val))
    (Or.inl (sub_pos.mpr hym.2.1).ne')).tendsto.comp htime
  have hlim := ((hpow.const_mul Cbar).mul_const (R^(-p.val.val/(2-p.val.val)))).mul_const
    ((1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hy)

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy

/-- Singular comparison on all p in (1,2), including the closed inner ball.
The blowup formula and the resulting loss are conclusions on original data. -/
theorem _root_.PParabolic.Supersolutions.Internal.LocalEnergy.exists_singular_plateau_comparison (n : ℕ) (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // p.val < 2}) :
    ∃ C Cbar : ℝ, 0 < C ∧ 0 < Cbar ∧
      ∀ (R b s S : ℝ) (_hR : 0 < R), 0 < b → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p.val (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        0 ≤ v y ∧ v y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p.val R s S v G → PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.euclideanBall R ×ˢ Ioo s S)
        (fun y => b-v y) (fun y => -G y) ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo s S),
          (∀ y, 0 ≤ φ.val y) →
          (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (fun y => b-v y) (fun y => -G y) φ.val y
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S)) ≤ 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ c : ℝ, s < c → c < S →
        let Bε := fun y : PParabolic.Space n × ℝ =>
          Cbar*(y.2-s+ε)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
            (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val))
        ∃ r0 : ℝ, 0 < r0 ∧ r0 < R ∧ ∀ r : ℝ, r0 < r → r < R →
          (∀ x : PParabolic.Space n, PParabolic.spatialLength x = r → ∀ t ∈ Icc s c, b ≤ Bε (x,t)) ∧
          (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s c), b-v y ≤ Bε y)) ∧
      (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        b-v y ≤ Cbar*(y.2-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
          (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val))) ∧
      (∀ y : PParabolic.euclideanBall R ×ˢ Ioo s S,
        ((b-Cbar*(y.val.2-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
          (1-(PParabolic.spatialLength y.val.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val)) : ℝ) : EReal) ≤
          PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s S) v y) ∧
      (∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ R/2 → ∀ t ∈ Ioo s S,
        ∀ hx : (x,t) ∈ PParabolic.euclideanBall R ×ˢ Ioo s S,
        ((b-C*((t-s)/R^p.val.val)^(1/(2-p.val.val)) : ℝ) : EReal) ≤
          PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s S) v ⟨(x,t),hx⟩) := by
  obtain ⟨Cbar,hCbar,hproducer⟩ := Wiener.LocalEnergy.Singular.exists_original_plateau_ae_comparison n hn p
  obtain ⟨C,hC,hLoss⟩ := Wiener.LocalEnergy.Singular.exists_singular_plateau_inner_loss_constant p hCbar
  refine ⟨C,Cbar,hC,hCbar,?_⟩
  intro R b s S hR hb hsS v G hv hbounded hsource htrace
  obtain ⟨hshift,hae⟩ := hproducer R b s S hR hb hsS v G hv hbounded hsource htrace
  let Ω := PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S
  let E : PParabolic.Space n × ℝ → ℝ := fun y =>
    Cbar*(y.2-s)^(1/(2-p.val.val))*R^(-p.val.val/(2-p.val.val))*
      (1-(PParabolic.spatialLength y.1/R)^(p.val.val/(p.val.val-1)))^(-p.val.val/(2-p.val.val))
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hEc : ContinuousOn E Ω := by
    have hh := (PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_joint_barrier_contDiff (n := n) p Cbar R s S hR).continuousOn
    dsimp only at hh
    simpa only [E,Ω,PParabolic.Regularity.Internal.LocalEnergy.Singular.plateau_scaled_length R hR,neg_div] using hh
  have hbound : ∀ᵐ y ∂volume.restrict Ω, b-E y ≤ v y := by
    filter_upwards [hae] with y hy
    change b-v y ≤ E y at hy
    linarith only [hy]
  have hcanonical : ∀ y : Ω, ((b-E y.val : ℝ) : EReal) ≤
      PParabolic.essLiminf Ω v y := by
    intro y
    apply PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf Ω v (fun z => b-E z)
      y Ω (hΩ.mem_nhds y.property)
      ((continuousOn_const.sub hEc).continuousAt (hΩ.mem_nhds y.property))
    exact ae_restrict_of_ae hbound
  refine ⟨Wiener.LocalEnergy.Singular.raw_plateau_complement_subsolution p.val R b s S v G hv,?_,hae,hcanonical,?_⟩
  · intro ε hε c hsc hcS
    obtain ⟨r0,hr0,hr0R,hlat,hcomp⟩ := hshift ε hε c hsc hcS
    refine ⟨r0,hr0,hr0R,?_⟩
    intro r hr0r hrR
    refine ⟨hlat r hr0r hrR,?_⟩
    have hsub : PParabolic.euclideanBall (n := n) r ×ˢ Ioo s c ⊆ PParabolic.euclideanBall R ×ˢ Ioo s c :=
      prod_mono (fun x hx => hx.trans hrR) subset_rfl
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hcomp
  · intro x hx t ht hxt
    have hloss := hLoss n R s t hR ht.1 x hx
    have hreal : b-C*((t-s)/R^p.val.val)^(1/(2-p.val.val)) ≤ b-E (x,t) := by
      dsimp only [E]
      linarith only [hloss]
    exact (EReal.coe_le_coe_iff.mpr hreal).trans (hcanonical ⟨(x,t),hxt⟩)

end Wiener.LocalEnergy
