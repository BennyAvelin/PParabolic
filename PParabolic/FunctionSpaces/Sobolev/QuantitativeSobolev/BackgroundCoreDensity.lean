/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener


public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology

noncomputable section
namespace Wiener

private theorem bgs4_cutoff_data {n : ℕ} :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball (0 : PParabolic.Space n) 2 ∧
      (∀ x, χ x ∈ Set.Icc 0 1) ∧
      ∀ x, x ∈ Metric.closedBall (0 : PParabolic.Space n) 1 → χ x = 1 := by
  obtain ⟨χ, hχ, hcχ, hsχ, hvχ, hχ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (isCompact_closedBall (0 : PParabolic.Space n) (1 : ℝ))
      (show IsOpen (Metric.ball (0 : PParabolic.Space n) (2 : ℝ)) from Metric.isOpen_ball) (by
        intro x hx
        have hx' := (Metric.mem_closedBall.mp hx)
        have hxnorm : ‖x‖ ≤ 1 := by simpa [dist_eq_norm] using hx'
        have hxlt : ‖x‖ < 2 := by linarith
        exact Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hxlt))
  refine ⟨χ, hχ, hcχ, hsχ, hvχ, fun x hx => ?_⟩
  exact hχ1.self_of_nhdsSet x hx

private noncomputable def bgs4BaseCutoff {n : ℕ} : PParabolic.Space n → ℝ :=
  Classical.choose bgs4_cutoff_data

private theorem bgs4BaseCutoff_spec {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (@bgs4BaseCutoff n) ∧
      HasCompactSupport (@bgs4BaseCutoff n) ∧
      tsupport (@bgs4BaseCutoff n) ⊆ Metric.ball (0 : PParabolic.Space n) 2 ∧
      (∀ x, (@bgs4BaseCutoff n) x ∈ Set.Icc 0 1) ∧
      (∀ x, x ∈ Metric.closedBall (0 : PParabolic.Space n) 1 → (@bgs4BaseCutoff n) x = 1) :=
  Classical.choose_spec bgs4_cutoff_data

private def bgs4Scale (k : ℕ) : ℝ := (k : ℝ) + 1

private def bgs4Cutoff {n : ℕ} (k : ℕ) : PParabolic.Space n → ℝ :=
  fun x => bgs4BaseCutoff ((bgs4Scale k)⁻¹ • x)

private theorem bgs4Cutoff_smooth {n : ℕ} (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bgs4Cutoff (n := n) k) := by
  have hc := (bgs4BaseCutoff_spec (n := n)).1
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => (bgs4Scale k)⁻¹ • x) :=
    contDiff_id.const_smul _
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => bgs4BaseCutoff ((bgs4Scale k)⁻¹ • x))
  exact hc.comp hs

private theorem bgs4Cutoff_compact {n : ℕ} (k : ℕ) :
    HasCompactSupport (bgs4Cutoff (n := n) k) := by
  have hc := (bgs4BaseCutoff_spec (n := n)).2.1
  have hscale : (bgs4Scale k)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    dsimp [bgs4Scale]
    positivity
  change HasCompactSupport (fun x : PParabolic.Space n => bgs4BaseCutoff ((bgs4Scale k)⁻¹ • x))
  exact hc.comp_homeomorph (Homeomorph.smulOfNeZero ((bgs4Scale k)⁻¹) hscale)

private theorem bgs4Cutoff_range {n : ℕ} (k : ℕ) (x : PParabolic.Space n) :
    bgs4Cutoff (n := n) k x ∈ Set.Icc 0 1 := by
  exact (bgs4BaseCutoff_spec (n := n)).2.2.2.1 _

private theorem bgs4Cutoff_eq_one {n : ℕ} (k : ℕ) {x : PParabolic.Space n}
    (hx : x ∈ Metric.closedBall 0 (bgs4Scale k)) : bgs4Cutoff k x = 1 := by
  have hkpos : 0 < bgs4Scale k := by
    dsimp [bgs4Scale]
    positivity
  have hxnorm : ‖x‖ ≤ bgs4Scale k := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hnorm : ‖(bgs4Scale k)⁻¹ • x‖ = (bgs4Scale k)⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkpos)]
  have hscaled : (bgs4Scale k)⁻¹ • x ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
    calc
      (bgs4Scale k)⁻¹ * ‖x‖ ≤ (bgs4Scale k)⁻¹ * bgs4Scale k :=
        mul_le_mul_of_nonneg_left hxnorm (inv_nonneg.mpr hkpos.le)
      _ = 1 := inv_mul_cancel₀ hkpos.ne'
  exact (bgs4BaseCutoff_spec (n := n)).2.2.2.2 _ hscaled

private theorem bgs4Cutoff_support_ball {n : ℕ} (k : ℕ) :
    tsupport (bgs4Cutoff (n := n) k) ⊆ Metric.ball (0 : PParabolic.Space n) (2 * bgs4Scale k) := by
  intro x hx
  have hy : (bgs4Scale k)⁻¹ • x ∈ tsupport (@bgs4BaseCutoff n) :=
    tsupport_comp_subset_preimage (f := fun y : PParabolic.Space n => (bgs4Scale k)⁻¹ • y)
      (@bgs4BaseCutoff n) (by fun_prop) hx
  have hyball : (bgs4Scale k)⁻¹ • x ∈ Metric.ball 0 2 :=
    (bgs4BaseCutoff_spec (n := n)).2.2.1 hy
  have hkpos : 0 < bgs4Scale k := by
    dsimp [bgs4Scale]
    positivity
  have hnorm : ‖(bgs4Scale k)⁻¹ • x‖ = (bgs4Scale k)⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkpos)]
  have hscaled : (bgs4Scale k)⁻¹ * ‖x‖ < 2 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_zero, hnorm] using hyball
  have hxlt : ‖x‖ < 2 * bgs4Scale k := by
    have hmul := mul_lt_mul_of_pos_left hscaled hkpos
    have hinv : bgs4Scale k * (bgs4Scale k)⁻¹ = 1 := mul_inv_cancel₀ hkpos.ne'
    nlinarith [hmul]
  exact Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hxlt)

private theorem bgs4BaseCutoff_fderiv_zero {n : ℕ} {x : PParabolic.Space n}
    (hx : ‖x‖ < 1) : fderiv ℝ (@bgs4BaseCutoff n) x = 0 := by
  have hloc : ∀ᶠ y in 𝓝 x, bgs4BaseCutoff y = 1 := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
    have hyball : y ∈ Metric.closedBall (0 : PParabolic.Space n) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        calc
          ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      have hylt : ‖y - x‖ < 1 - ‖x‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith
    exact (bgs4BaseCutoff_spec (n := n)).2.2.2.2 y hyball
  have hloc' : (fun y : PParabolic.Space n => (@bgs4BaseCutoff n) y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    hloc
  rw [hloc'.fderiv_eq]
  simp

private theorem bgs4Cutoff_fderiv_coord {n : ℕ} (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
    fderiv ℝ (bgs4Cutoff (n := n) k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
      (bgs4Scale k)⁻¹ *
        fderiv ℝ (@bgs4BaseCutoff n) ((bgs4Scale k)⁻¹ • x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  let c : ℝ := (bgs4Scale k)⁻¹
  have hinner : HasFDerivAt (fun y : PParabolic.Space n => c • y)
      (c • ContinuousLinearMap.id ℝ (PParabolic.Space n)) x := by
    have hid : HasFDerivAt (fun y : PParabolic.Space n => y)
        (ContinuousLinearMap.id ℝ (PParabolic.Space n)) x := hasFDerivAt_id x
    have h := hid.const_smul c
    change HasFDerivAt (fun y : PParabolic.Space n => c • y)
      (c • ContinuousLinearMap.id ℝ (PParabolic.Space n)) x at h
    exact h
  have hcont : Differentiable ℝ (@bgs4BaseCutoff n) :=
    (bgs4BaseCutoff_spec (n := n)).1.differentiable (by norm_num)
  have houter : DifferentiableAt ℝ (@bgs4BaseCutoff n) ((bgs4Scale k)⁻¹ • x) :=
    hcont.differentiableAt
  have hcomp := houter.hasFDerivAt.comp x hinner
  have hcomp' : fderiv ℝ (fun y : PParabolic.Space n =>
      (@bgs4BaseCutoff n) ((bgs4Scale k)⁻¹ • y)) x =
      (fderiv ℝ (@bgs4BaseCutoff n) ((bgs4Scale k)⁻¹ • x)).comp
        ((bgs4Scale k)⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) := hcomp.fderiv
  change fderiv ℝ (fun y : PParabolic.Space n =>
      (@bgs4BaseCutoff n) ((bgs4Scale k)⁻¹ • y)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [hcomp']
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul,
    ContinuousLinearMap.id_apply]

private theorem bgs4BaseCutoff_deriv_bound {n : ℕ} :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x i,
      |fderiv ℝ (@bgs4BaseCutoff n) x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ B := by
  classical
  let q (i : Fin n) (x : PParabolic.Space n) :=
    |fderiv ℝ (@bgs4BaseCutoff n) x (PParabolic.FunctionSpaces.Internal.basisVec i)|
  have hDcont : Continuous (fderiv ℝ (@bgs4BaseCutoff n)) :=
    (bgs4BaseCutoff_spec (n := n)).1.continuous_fderiv (by norm_num)
  have hcont (i : Fin n) : Continuous (q i) := by
    change Continuous (fun x => |fderiv ℝ (@bgs4BaseCutoff n) x (PParabolic.FunctionSpaces.Internal.basisVec i)|)
    exact (hDcont.clm_apply continuous_const).abs
  have hcomp (i : Fin n) : HasCompactSupport (q i) := by
    change HasCompactSupport (fun x =>
      |fderiv ℝ (@bgs4BaseCutoff n) x (PParabolic.FunctionSpaces.Internal.basisVec i)|)
    exact ((bgs4BaseCutoff_spec (n := n)).2.1.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).norm
  have hbdd (i : Fin n) : BddAbove (Set.range (q i)) :=
    (hcont i).bddAbove_range_of_hasCompactSupport (hcomp i)
  let b (i : Fin n) : ℝ := Classical.choose (hbdd i)
  have hb (i : Fin n) (x : PParabolic.Space n) : q i x ≤ b i :=
    Classical.choose_spec (hbdd i) (Set.mem_range_self x)
  have hbnonneg (i : Fin n) : 0 ≤ b i := by
    exact (abs_nonneg _).trans (hb i 0)
  let B : ℝ := ∑ i : Fin n, b i
  refine ⟨B, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => hbnonneg i
  · intro x i
    have hle : b i ≤ ∑ j : Fin n, b j :=
      Finset.single_le_sum (fun j hj => hbnonneg j) (Finset.mem_univ i)
    exact (hb i x).trans hle

private theorem bgs4Cutoff_fderiv_coord_bound {n : ℕ} (B : ℝ) (hB : 0 ≤ B)
    (hbase : ∀ x i, |fderiv ℝ (@bgs4BaseCutoff n) x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ B)
    (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
    |fderiv ℝ (bgs4Cutoff (n := n) k) x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ B := by
  rw [bgs4Cutoff_fderiv_coord]
  have hkpos : 0 < bgs4Scale k := by
    dsimp [bgs4Scale]
    positivity
  have hscale1 : 1 ≤ bgs4Scale k := by
    dsimp [bgs4Scale]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hinv : (bgs4Scale k)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hkpos]
    exact hscale1
  rw [abs_mul, abs_of_pos (inv_pos.mpr hkpos)]
  calc
    (bgs4Scale k)⁻¹ *
        |fderiv ℝ (@bgs4BaseCutoff n) ((bgs4Scale k)⁻¹ • x) (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤
      (bgs4Scale k)⁻¹ * B :=
        mul_le_mul_of_nonneg_left (hbase _ _) (inv_nonneg.mpr hkpos.le)
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hinv hB
    _ = B := one_mul _

private theorem bgs4Cutoff_fderiv_coord_eventually_zero {n : ℕ} (x : PParabolic.Space n)
    (i : Fin n) :
    ∀ᶠ k in atTop, fderiv ℝ (bgs4Cutoff (n := n) k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with k hk
  have hkpos : 0 < bgs4Scale k := by
    dsimp [bgs4Scale]
    positivity
  have hklarge : ‖x‖ < bgs4Scale k := by
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [bgs4Scale]
    linarith
  have hscaled : ‖(bgs4Scale k)⁻¹ • x‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkpos)]
    calc
      (bgs4Scale k)⁻¹ * ‖x‖ = ‖x‖ / bgs4Scale k := by
        rw [div_eq_mul_inv]
        ring
      _ < 1 := (div_lt_one hkpos).2 hklarge
  rw [bgs4Cutoff_fderiv_coord, bgs4BaseCutoff_fderiv_zero hscaled]
  simp

private theorem bgs4_eLpNorm_lower_of_compact_support {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (d : ℝ) (hd : 1 ≤ d) (hdp : d ≤ p.val)
    {S : Set (PParabolic.Space n)} (hS : IsCompact S) {f : PParabolic.Space n → ℝ}
    (hsupp : Function.support f ⊆ S) (hsm : AEStronglyMeasurable f (volume.restrict D)) :
    eLpNorm f (ENNReal.ofReal d) (volume.restrict D) ≤
      eLpNorm f p.q (volume.restrict D) *
        ((volume.restrict D).restrict S Set.univ) ^
          (1 / (ENNReal.ofReal d).toReal - 1 / p.q.toReal) ∧
    ((volume.restrict D).restrict S Set.univ) ^
        (1 / (ENNReal.ofReal d).toReal - 1 / p.q.toReal) < ⊤ := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let μS : Measure (PParabolic.Space n) := μ.restrict S
  have hSmeas : MeasurableSet S := hS.measurableSet
  have hμS : μS Set.univ < ⊤ := by
    change ((volume.restrict D).restrict S) Set.univ < ⊤
    rw [Measure.restrict_apply_univ S, Measure.restrict_apply hSmeas]
    exact (measure_mono Set.inter_subset_left).trans_lt hS.measure_lt_top
  have hμStop : μS Set.univ ≠ ⊤ := ne_of_lt hμS
  have hdpos : 0 < d := by linarith
  have hdq : ENNReal.ofReal d ≤ p.q := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_le_ofReal hdp
  have hα : 0 ≤ 1 / (ENNReal.ofReal d).toReal - 1 / p.q.toReal := by
    rw [ENNReal.toReal_ofReal hdpos.le]
    have hqreal : p.q.toReal = p.val := by
      rw [PParabolic.Exponent.q, ENNReal.toReal_ofReal (lt_trans zero_lt_one p.one_lt).le]
    rw [hqreal]
    have hinv : 1 / p.val ≤ 1 / d := one_div_le_one_div_of_le hdpos hdp
    linarith
  have hcoeff : μS Set.univ ^ (1 / (ENNReal.ofReal d).toReal - 1 / p.q.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hα hμStop
  have hsmS : AEStronglyMeasurable f μS :=
    hsm.mono_measure Measure.restrict_le_self
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hdq hsmS
  have hzero : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (hsupp hne)
      simp [hx, hfx]
  constructor
  · change eLpNorm f (ENNReal.ofReal d) μ ≤
      eLpNorm f p.q μ * μS Set.univ ^
        (1 / (ENNReal.ofReal d).toReal - 1 / p.q.toReal)
    calc
      eLpNorm f (ENNReal.ofReal d) μ = eLpNorm (S.indicator f) (ENNReal.ofReal d) μ := by
        exact congrArg (fun g : PParabolic.Space n → ℝ => eLpNorm g (ENNReal.ofReal d) μ) hzero.symm
      _ = eLpNorm f (ENNReal.ofReal d) μS := eLpNorm_indicator_eq_eLpNorm_restrict hSmeas.nullMeasurableSet
      _ ≤ eLpNorm f p.q μS * μS Set.univ ^
            (1 / (ENNReal.ofReal d).toReal - 1 / p.q.toReal) := hcomp
      _ ≤ eLpNorm f p.q μ * μS Set.univ ^
            (1 / (ENNReal.ofReal d).toReal - 1 / p.q.toReal) := by
        apply mul_le_mul_of_nonneg_right
        · exact eLpNorm_mono_measure f Measure.restrict_le_self
        · exact zero_le
  · simpa only [μ, μS] using hcoeff

private theorem bgs4_cutoff_mul_tendsto {n : ℕ} {μ : Measure (PParabolic.Space n)}
    (χ : ℕ → PParabolic.Space n → ℝ)
    (hχsmooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k))
    (hχrange : ∀ k x, χ k x ∈ Set.Icc 0 1)
    (hχpoint : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1))
    {r : ℝ≥0∞} {w : PParabolic.Space n → ℝ} (hw : MemLp w r μ) (hr0 : r ≠ 0)
    (hrtop : r ≠ ⊤) :
    Tendsto (fun k => eLpNorm (fun x => χ k x * w x - w x) r μ) atTop (𝓝 0) := by
  have hmul (k : ℕ) : AEStronglyMeasurable (fun x => χ k x * w x) μ :=
    ((hχsmooth k).continuous.aestronglyMeasurable).mul hw.aestronglyMeasurable
  have hbound (k : ℕ) : ∀ᵐ x ∂μ, ‖χ k x * w x‖ ≤ ‖w x‖ := by
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχrange k x).1]
    calc
      χ k x * |w x| ≤ 1 * |w x| :=
        mul_le_mul_of_nonneg_right (hχrange k x).2 (abs_nonneg _)
      _ = |w x| := one_mul _
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun k => χ k x * w x) atTop (𝓝 (w x)) := by
    filter_upwards with x
    have ht := (hχpoint x).mul_const (w x)
    simpa using ht
  exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    hr0 hrtop hmul hw hw
    hbound hpoint

private theorem bgs4_eLpNorm_add_four_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ≥0∞} {f g h j : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) (hj : AEStronglyMeasurable j μ)
    (hr : 1 ≤ r) :
    eLpNorm (fun x => (f x + g x + h x) + j x) r μ ≤
      eLpNorm f r μ + eLpNorm g r μ + eLpNorm h r μ + eLpNorm j r μ := by
  calc
    eLpNorm (fun x => (f x + g x + h x) + j x) r μ ≤
        eLpNorm (fun x => f x + g x + h x) r μ + eLpNorm j r μ :=
      eLpNorm_add_le hr
    _ ≤ (eLpNorm (fun x => f x + g x) r μ + eLpNorm h r μ) + eLpNorm j r μ :=
      add_le_add_left (eLpNorm_add_le hr) _
    _ ≤ (eLpNorm f r μ + eLpNorm g r μ + eLpNorm h r μ) + eLpNorm j r μ := by
      gcongr
      exact eLpNorm_add_le hr
    _ = _ := by ring

private theorem bgs4_eLpNorm_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ≥0∞} {χ f : α → ℝ}
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1)
    (hm : AEStronglyMeasurable (fun x => χ x * f x) μ) :
    eLpNorm (fun x => χ x * f x) r μ ≤ eLpNorm f r μ := by
  apply eLpNorm_mono hm
  intro x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hχ x).1]
  calc
    χ x * |f x| ≤ 1 * |f x| := mul_le_mul_of_nonneg_right (hχ x).2 (abs_nonneg _)
    _ = |f x| := one_mul _

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_supportedSmooth_simultaneous_lowerMoment_approximation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (d : ℝ) (hd : 1 ≤ d) (hdp : d ≤ p.val)
    (hu : MemLp u.toFun (ENNReal.ofReal d) (volume.restrict D)) :
    ∃ φ : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧
        tsupport (φ k) ⊆ D) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x - u.toFun x) p.q
        (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x - u.toFun x) (ENNReal.ofReal d)
        (volume.restrict D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i) p.q
        (volume.restrict D)) atTop (𝓝 0) := by
  have _hD_open : IsOpen D := hD
  let χ : ℕ → PParabolic.Space n → ℝ := fun k => Wiener.bgs4Cutoff k
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  have hχsmooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ k) :=
    Wiener.bgs4Cutoff_smooth (n := n) k
  have hχcompact (k : ℕ) : HasCompactSupport (χ k) :=
    Wiener.bgs4Cutoff_compact (n := n) k
  have hχrange (k : ℕ) (x : PParabolic.Space n) : χ k x ∈ Set.Icc 0 1 :=
    Wiener.bgs4Cutoff_range (n := n) k x
  have hχsupport (k : ℕ) : tsupport (χ k) ⊆ Metric.ball 0 (2 * Wiener.bgs4Scale k) :=
    Wiener.bgs4Cutoff_support_ball (n := n) k
  obtain ⟨B, hB, hBbase⟩ := Wiener.bgs4BaseCutoff_deriv_bound (n := n)
  have hDχbound (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
      |fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ B := by
    exact Wiener.bgs4Cutoff_fderiv_coord_bound B hB hBbase k x i
  have hχpoint (x : PParabolic.Space n) : Tendsto (fun k => χ k x) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hev : ∀ᶠ k in atTop, χ k x = 1 := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hxle : ‖x‖ ≤ Wiener.bgs4Scale k := by
        dsimp [Wiener.bgs4Scale]
        linarith
      apply Wiener.bgs4Cutoff_eq_one (n := n) k
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxle
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
  have hp0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hpTop : p.q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdpos : 0 < d := by linarith
  have hd0 : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.mpr hdpos).ne'
  have hdTop : ENNReal.ofReal d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqone : (1 : ℝ≥0∞) ≤ p.q := by
    rw [PParabolic.Exponent.q, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal p.one_lt.le
  have hdone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hd
  have htailValueP : Tendsto
      (fun k => eLpNorm (fun x => χ k x * u.toFun x - u.toFun x) p.q μ)
      atTop (𝓝 0) :=
    Wiener.bgs4_cutoff_mul_tendsto χ hχsmooth hχrange hχpoint u.memLp hp0 hpTop
  have htailValueD : Tendsto
      (fun k => eLpNorm (fun x => χ k x * u.toFun x - u.toFun x)
        (ENNReal.ofReal d) μ) atTop (𝓝 0) :=
    Wiener.bgs4_cutoff_mul_tendsto χ hχsmooth hχrange hχpoint hu hd0 hdTop
  have htailGrad (i : Fin n) : Tendsto
      (fun k => eLpNorm (fun x => χ k x * u.grad x i - u.grad x i) p.q μ)
      atTop (𝓝 0) :=
    Wiener.bgs4_cutoff_mul_tendsto χ hχsmooth hχrange hχpoint (u.gradMemLp i) hp0 hpTop
  have hcrossTail (i : Fin n) : Tendsto
      (fun k => eLpNorm
        (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x) p.q μ)
      atTop (𝓝 0) := by
    let F (k : ℕ) : PParabolic.Space n → ℝ := fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x
    let H : PParabolic.Space n → ℝ := fun x => u.toFun x * B
    have hFsm (k : ℕ) : AEStronglyMeasurable (F k) μ := by
      have hDcont := (hχsmooth k).continuous_fderiv (by norm_num)
      have hDcoord : Continuous (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
        hDcont.clm_apply continuous_const
      exact hDcoord.aestronglyMeasurable.mul u.memLp.aestronglyMeasurable
    have hHmem : MemLp H p.q μ := by
      simpa only [H, mul_comm] using u.memLp.const_mul B
    have hbound (k : ℕ) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ ‖H x‖ := by
      filter_upwards with x
      change ‖fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x‖ ≤
        ‖u.toFun x * B‖
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hB]
      calc
        |fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)| * |u.toFun x| ≤ B * |u.toFun x| :=
          mul_le_mul_of_nonneg_right (hDχbound k x i) (abs_nonneg _)
        _ = |u.toFun x| * B := by ring
    have hpoint : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 0) := by
      filter_upwards with x
      have hev := Wiener.bgs4Cutoff_fderiv_coord_eventually_zero (n := n) x i
      have hzero : (fun k => F k x) =ᶠ[atTop] fun _ => 0 := by
        filter_upwards [hev] with k hk
        simp [F, χ, hk]
      exact tendsto_const_nhds.congr' hzero.symm
    have h := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      hp0 hpTop hFsm MemLp.zero hHmem hbound hpoint
    simpa only [F, Pi.zero_apply, sub_zero] using h
  have hlocalD (k : ℕ) : Tendsto
      (fun j => eLpNorm (fun x => χ k x * (u.approx j x - u.toFun x))
        (ENNReal.ofReal d) μ) atTop (𝓝 0) := by
    let S : Set (PParabolic.Space n) := tsupport (χ k)
    let F (j : ℕ) : PParabolic.Space n → ℝ := fun x => χ k x * (u.approx j x - u.toFun x)
    let C : ℝ≥0∞ := (μ.restrict S Set.univ) ^
      (1 / (ENNReal.ofReal d).toReal - 1 / p.q.toReal)
    have hFsm (j : ℕ) : AEStronglyMeasurable (F j) μ := by
      exact ((hχsmooth k).continuous.aestronglyMeasurable).mul
        ((u.approx_smooth j).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable)
    have hFsupp (j : ℕ) : Function.support (F j) ⊆ S := by
      intro x hx
      by_contra hxS
      have hχzero : χ k x = 0 := image_eq_zero_of_notMem_tsupport hxS
      apply hx
      simp [F, hχzero]
    have hpair (j : ℕ) := Wiener.bgs4_eLpNorm_lower_of_compact_support p d hd hdp
      (hχcompact k) (hFsupp j) (hFsm j)
    have hCtop : C < ⊤ := by simpa only [C, S, μ] using (hpair 0).2
    have hbound (j : ℕ) : eLpNorm (F j) (ENNReal.ofReal d) μ ≤
        C * eLpNorm (fun x => u.approx j x - u.toFun x) p.q μ := by
      calc
        eLpNorm (F j) (ENNReal.ofReal d) μ ≤
            eLpNorm (F j) p.q μ * C := by simpa only [C, S, μ] using (hpair j).1
        _ ≤ eLpNorm (fun x => u.approx j x - u.toFun x) p.q μ * C :=
          mul_le_mul_of_nonneg_right
            (Wiener.bgs4_eLpNorm_mul_le (hχrange k)
              ((hχsmooth k).continuous.aestronglyMeasurable.mul
                ((u.approx_smooth j).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable))) (zero_le)
        _ = C * eLpNorm (fun x => u.approx j x - u.toFun x) p.q μ := mul_comm _ _
    have hlim : Tendsto
        (fun j => C * eLpNorm (fun x => u.approx j x - u.toFun x) p.q μ)
        atTop (𝓝 0) := by
      have ht := ENNReal.Tendsto.const_mul (a := C) u.tendsto_approx (Or.inr (ne_of_lt hCtop))
      simpa only [mul_zero] using ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le)
    exact hbound
  let ε : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / ((k : ℝ) + 1))
  have hεpos (k : ℕ) : 0 < ε k := by
    apply ENNReal.ofReal_pos.mpr
    positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat)
  have hevValue (k : ℕ) : ∀ᶠ j in atTop,
      eLpNorm (fun x => u.approx j x - u.toFun x) p.q μ < ε k :=
    u.tendsto_approx.eventually (Iio_mem_nhds (hεpos k))
  have hevLower (k : ℕ) : ∀ᶠ j in atTop,
      eLpNorm (fun x => χ k x * (u.approx j x - u.toFun x))
        (ENNReal.ofReal d) μ < ε k :=
    (hlocalD k).eventually (Iio_mem_nhds (hεpos k))
  have hevGrad (k : ℕ) : ∀ᶠ j in atTop, ∀ i : Fin n,
      eLpNorm (fun x => fderiv ℝ (u.approx j) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)
        p.q μ < ε k := by
    rw [eventually_all]
    intro i
    exact (u.tendsto_approx_grad i).eventually (Iio_mem_nhds (hεpos k))
  have hevAll (k : ℕ) : ∀ᶠ j in atTop,
      eLpNorm (fun x => u.approx j x - u.toFun x) p.q μ < ε k ∧
      eLpNorm (fun x => χ k x * (u.approx j x - u.toFun x))
        (ENNReal.ofReal d) μ < ε k ∧
      ∀ i : Fin n, eLpNorm
        (fun x => fderiv ℝ (u.approx j) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i) p.q μ < ε k := by
    filter_upwards [hevValue k, hevLower k, hevGrad k] with j hv hl hg
    exact ⟨hv, hl, hg⟩
  let σ : ℕ → ℕ := fun k => Classical.choose (eventually_atTop.1 (hevAll k))
  have hσ (k : ℕ) :
      eLpNorm (fun x => u.approx (σ k) x - u.toFun x) p.q μ < ε k ∧
      eLpNorm (fun x => χ k x * (u.approx (σ k) x - u.toFun x))
        (ENNReal.ofReal d) μ < ε k ∧
      ∀ i : Fin n, eLpNorm
        (fun x => fderiv ℝ (u.approx (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i) p.q μ < ε k := by
    exact Classical.choose_spec (eventually_atTop.1 (hevAll k)) (σ k) le_rfl
  let φ : ℕ → PParabolic.Space n → ℝ := fun k x => χ k x * u.approx (σ k) x
  have hφsmooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ k) :=
    (hχsmooth k).mul (u.approx_smooth (σ k))
  have hφcompact (k : ℕ) : HasCompactSupport (φ k) :=
    (hχcompact k).mul_right
  have hφsupport (k : ℕ) : tsupport (φ k) ⊆ D := by
    exact tsupport_mul_subset_right.trans (u.approx_support_subset (σ k))
  have hφdata (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧
      tsupport (φ k) ⊆ D := ⟨hφsmooth k, hφcompact k, hφsupport k⟩
  have hq1 : Fact (1 ≤ p.q) := ⟨hqone⟩
  have hvalueEq (k : ℕ) :
      (fun x => φ k x - u.toFun x) =
        (fun x => χ k x * (u.approx (σ k) x - u.toFun x)) +
          (fun x => χ k x * u.toFun x - u.toFun x) := by
    funext x
    simp only [φ, Pi.add_apply]
    ring
  have hvalueP : Tendsto
      (fun k => eLpNorm (fun x => φ k x - u.toFun x) p.q μ) atTop (𝓝 0) := by
    have hconv : Tendsto (fun k => eLpNorm (fun x => φ k x - u.toFun x) p.q μ)
        atTop (𝓝 (0 + 0)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hεlim.add htailValueP) (fun _ => by simp)
      intro k
      change eLpNorm (fun x => φ k x - u.toFun x) p.q μ ≤
        ε k + eLpNorm (fun x => χ k x * u.toFun x - u.toFun x) p.q μ
      calc
        eLpNorm (fun x => φ k x - u.toFun x) p.q μ ≤
            eLpNorm (fun x => χ k x * (u.approx (σ k) x - u.toFun x)) p.q μ +
              eLpNorm (fun x => χ k x * u.toFun x - u.toFun x) p.q μ := by
          rw [hvalueEq k]
          exact eLpNorm_add_le hqone
        _ ≤ ε k + eLpNorm (fun x => χ k x * u.toFun x - u.toFun x) p.q μ :=
          add_le_add
            ((Wiener.bgs4_eLpNorm_mul_le (r := p.q) (μ := μ)
              (χ := χ k) (f := fun x => u.approx (σ k) x - u.toFun x)
              (hχrange k) ((hχsmooth k).continuous.aestronglyMeasurable.mul
                ((u.approx_smooth (σ k)).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable))).trans
              (le_of_lt (hσ k).1)) le_rfl
    simpa only [zero_add] using hconv
  have hvalueD : Tendsto
      (fun k => eLpNorm (fun x => φ k x - u.toFun x) (ENNReal.ofReal d) μ)
        atTop (𝓝 0) := by
    have hconv : Tendsto
        (fun k => eLpNorm (fun x => φ k x - u.toFun x) (ENNReal.ofReal d) μ)
        atTop (𝓝 (0 + 0)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hεlim.add htailValueD) (fun _ => by simp)
      intro k
      change eLpNorm (fun x => φ k x - u.toFun x) (ENNReal.ofReal d) μ ≤
        ε k + eLpNorm (fun x => χ k x * u.toFun x - u.toFun x)
          (ENNReal.ofReal d) μ
      calc
        eLpNorm (fun x => φ k x - u.toFun x) (ENNReal.ofReal d) μ ≤
            eLpNorm (fun x => χ k x * (u.approx (σ k) x - u.toFun x))
                (ENNReal.ofReal d) μ +
              eLpNorm (fun x => χ k x * u.toFun x - u.toFun x) (ENNReal.ofReal d) μ := by
          rw [hvalueEq k]
          exact eLpNorm_add_le hdone
        _ ≤ ε k + eLpNorm (fun x => χ k x * u.toFun x - u.toFun x)
            (ENNReal.ofReal d) μ := add_le_add (le_of_lt (hσ k).2.1) le_rfl
    simpa only [zero_add] using hconv
  have hgradEq (k : ℕ) (i : Fin n) :
      (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i) =
        ((fun x => χ k x * (fderiv ℝ (u.approx (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)) +
          (fun x => χ k x * u.grad x i - u.grad x i) +
          (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x)) +
          (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) *
            (u.approx (σ k) x - u.toFun x)) := by
    funext x
    have hprod : fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.approx (σ k) x +
          χ k x * fderiv ℝ (u.approx (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      change fderiv ℝ (χ k * u.approx (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [fderiv_mul ((hχsmooth k).differentiable (by norm_num)).differentiableAt
        ((u.approx_smooth (σ k)).differentiable (by norm_num)).differentiableAt]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hprod]
    simp only [Pi.add_apply]
    ring
  have hgradP (i : Fin n) : Tendsto
      (fun k => eLpNorm (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)
        p.q μ) atTop (𝓝 0) := by
    have hcrossBound (k : ℕ) : eLpNorm
        (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) *
          (u.approx (σ k) x - u.toFun x)) p.q μ ≤
        ENNReal.ofReal B * eLpNorm
          (fun x => u.approx (σ k) x - u.toFun x) p.q μ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((((hχsmooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable.mul
          ((u.approx_smooth (σ k)).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable))
      filter_upwards with x
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hDχbound k x i) (norm_nonneg _)
    have hcrossBoundLim : Tendsto
        (fun k => ENNReal.ofReal B * ε k) atTop (𝓝 0) := by
      have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hεlim
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using ht
    let a (k : ℕ) : PParabolic.Space n → ℝ := fun x =>
      χ k x * (fderiv ℝ (u.approx (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)
    let b (k : ℕ) : PParabolic.Space n → ℝ := fun x => χ k x * u.grad x i - u.grad x i
    let c (k : ℕ) : PParabolic.Space n → ℝ := fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x
    let e (k : ℕ) : PParabolic.Space n → ℝ := fun x =>
      fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * (u.approx (σ k) x - u.toFun x)
    have hasm (k : ℕ) : AEStronglyMeasurable (a k) μ := by
      exact ((hχsmooth k).continuous.aestronglyMeasurable).mul
        ((((u.approx_smooth (σ k)).continuous_fderiv (by norm_num)).clm_apply
          continuous_const).aestronglyMeasurable.sub (u.gradMemLp i).aestronglyMeasurable)
    have hbsm (k : ℕ) : AEStronglyMeasurable (b k) μ := by
      exact (((hχsmooth k).continuous.aestronglyMeasurable).mul (u.gradMemLp i).aestronglyMeasurable).sub
        (u.gradMemLp i).aestronglyMeasurable
    have hDsm (k : ℕ) : AEStronglyMeasurable
        (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) μ := by
      exact (((hχsmooth k).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).aestronglyMeasurable
    have hcsm (k : ℕ) : AEStronglyMeasurable (c k) μ := hDsm k |>.mul u.memLp.aestronglyMeasurable
    have hesm (k : ℕ) : AEStronglyMeasurable (e k) μ := by
      exact hDsm k |>.mul
        ((u.approx_smooth (σ k)).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable)
    have hbound : ∀ k, eLpNorm (a k) p.q μ ≤ ε k := by
      intro k
      exact (Wiener.bgs4_eLpNorm_mul_le (hχrange k) (hasm k)).trans (le_of_lt ((hσ k).2.2 i))
    have hsumBound (k : ℕ) :
        eLpNorm (fun x => ((a k x + b k x + c k x) + e k x)) p.q μ ≤
          ε k + eLpNorm (b k) p.q μ + eLpNorm (c k) p.q μ +
            eLpNorm (e k) p.q μ := by
      have htri := Wiener.bgs4_eLpNorm_add_four_le (hasm k) (hbsm k) (hcsm k) (hesm k) hqone
      calc
        _ ≤ eLpNorm (a k) p.q μ + eLpNorm (b k) p.q μ +
            eLpNorm (c k) p.q μ + eLpNorm (e k) p.q μ := htri
        _ ≤ _ := by gcongr; exact hbound k
    have hupperLim : Tendsto
        (fun k => ε k + eLpNorm (fun x => χ k x * u.grad x i - u.grad x i) p.q μ +
          eLpNorm (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x) p.q μ +
          ENNReal.ofReal B * ε k) atTop (𝓝 0) := by
      simpa [Pi.add_apply] using
        (((hεlim.add (htailGrad i)).add (hcrossTail i)).add hcrossBoundLim)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupperLim
      (fun _ => zero_le)
    intro k
    change eLpNorm (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i) p.q μ ≤
      ε k + eLpNorm (fun x => χ k x * u.grad x i - u.grad x i) p.q μ +
        eLpNorm (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x) p.q μ +
          ENNReal.ofReal B * ε k
    have hEq := hgradEq k i
    rw [hEq]
    have harg :
        (((fun x => χ k x * ((fderiv ℝ (u.approx (σ k)) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)) +
          (fun x => χ k x * u.grad x i - u.grad x i) +
          (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x)) +
          (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) *
            (u.approx (σ k) x - u.toFun x))) =
        (fun x => ((a k x + b k x + c k x) + e k x)) := by
      funext x
      simp [a, b, c, e]
    calc
      _ ≤
        ε k + eLpNorm (b k) p.q μ + eLpNorm (c k) p.q μ + eLpNorm (e k) p.q μ :=
          by rw [harg]; exact hsumBound k
      _ ≤ ε k + eLpNorm (fun x => χ k x * u.grad x i - u.grad x i) p.q μ +
          eLpNorm (fun x => fderiv ℝ (χ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) * u.toFun x) p.q μ +
          ENNReal.ofReal B * ε k := by
        apply add_le_add
        · apply add_le_add
          · exact add_le_add le_rfl le_rfl
          · rfl
        · exact (hcrossBound k).trans
            (mul_le_mul_of_nonneg_left (le_of_lt (hσ k).1) zero_le)
  refine ⟨φ, hφdata, hvalueP, hvalueD, hgradP⟩

end Wiener
end
