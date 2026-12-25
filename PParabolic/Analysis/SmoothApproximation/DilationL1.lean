/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Sequences
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener

private def centeredDilation {n : ℕ} (x0 : PParabolic.Space n) (a : ℝ) (x : PParabolic.Space n) : PParabolic.Space n :=
  x0 + a • (x - x0)

private def dilationMeasureFactor {n : ℕ} (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(a ^ Module.finrank ℝ (PParabolic.Space n))⁻¹|

private theorem map_centeredDilation_volume {n : ℕ} (x0 : PParabolic.Space n) {a : ℝ} (ha : a ≠ 0) :
    Measure.map (centeredDilation x0 a) volume = dilationMeasureFactor (n := n) a • volume := by
  let L : PParabolic.Space n → PParabolic.Space n := fun x => x - x0
  let S : PParabolic.Space n → PParabolic.Space n := fun x => a • x
  let R : PParabolic.Space n → PParabolic.Space n := fun x => x + x0
  have hcomp : centeredDilation x0 a = R ∘ S ∘ L := by
    funext x
    simp [centeredDilation, L, S, R, Function.comp_def, add_comm]
  have hLmeas : Measurable L := by fun_prop
  have hSmeas : Measurable S := by fun_prop
  have hRmeas : Measurable R := by fun_prop
  rw [hcomp]
  calc
    Measure.map (R ∘ S ∘ L) volume = Measure.map R (Measure.map S (Measure.map L volume)) := by
      rw [← Measure.map_map hRmeas (hSmeas.comp hLmeas), ← Measure.map_map hSmeas hLmeas]
    _ = Measure.map R (Measure.map S volume) := by
      rw [(measurePreserving_sub_right volume x0).map_eq]
    _ = Measure.map R (dilationMeasureFactor a • volume) := by
      rw [dilationMeasureFactor, Measure.map_addHaar_smul volume ha]
    _ = dilationMeasureFactor a • volume := by
      rw [Measure.map_smul _ hRmeas.aemeasurable, (measurePreserving_add_right volume x0).map_eq]

private theorem dilationMeasureFactor_le_of_half_le {n : ℕ} {a : ℝ}
    (ha : (1 / 2 : ℝ) ≤ a) :
    dilationMeasureFactor (n := n) a ≤
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ (PParabolic.Space n)) := by
  have ha0 : 0 < a := by linarith
  let d := Module.finrank ℝ (PParabolic.Space n)
  have hpow : (1 / 2 : ℝ) ^ d ≤ a ^ d := by
    gcongr
  have hpowpos : 0 < (1 / 2 : ℝ) ^ d := pow_pos (by norm_num) _
  have hinv : (a ^ d)⁻¹ ≤ ((1 / 2 : ℝ) ^ d)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hpowpos hpow
  have htwo : ((1 / 2 : ℝ) ^ d)⁻¹ = (2 : ℝ) ^ d := by
    rw [← inv_pow]
    norm_num
  have habs : |(a ^ d)⁻¹| = (a ^ d)⁻¹ := abs_of_pos (inv_pos.mpr (pow_pos ha0 _))
  rw [dilationMeasureFactor, habs]
  apply ENNReal.ofReal_le_ofReal
  simpa [d] using hinv.trans_eq htwo

private theorem aestronglyMeasurable_centeredDilation {n : ℕ}
    {f : PParabolic.Space n → ℝ} (hf : AEStronglyMeasurable f volume) (x0 : PParabolic.Space n)
    {a : ℝ} (ha : 0 < a) :
    AEStronglyMeasurable (fun x => f (centeredDilation x0 a x)) volume := by
  have hmap := map_centeredDilation_volume x0 ha.ne'
  have hfmap : AEStronglyMeasurable f (Measure.map (centeredDilation x0 a) volume) := by
    rw [hmap]
    exact hf.mono_ac Measure.smul_absolutelyContinuous
  exact hfmap.comp_aemeasurable (by fun_prop [centeredDilation])

private theorem eLpNorm_centeredDilation {n : ℕ} (x0 : PParabolic.Space n)
    {f : PParabolic.Space n → ℝ} (hf : MemLp f (1 : ℝ≥0∞) volume) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x => f (centeredDilation x0 a x)) (1 : ℝ≥0∞) volume =
      dilationMeasureFactor (n := n) a ^ (1 / (1 : ℝ≥0∞)).toReal * eLpNorm f (1 : ℝ≥0∞) volume := by
  have hmap := map_centeredDilation_volume x0 ha.ne'
  have hfac : 0 < dilationMeasureFactor (n := n) a := by
    apply ENNReal.ofReal_pos.mpr
    apply abs_pos.mpr
    exact inv_ne_zero (pow_ne_zero _ ha.ne' )
  have hfmap : AEStronglyMeasurable f (Measure.map (centeredDilation x0 a) volume) := by
    rw [hmap]
    exact hf.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  change eLpNorm (f ∘ centeredDilation x0 a) (1 : ℝ≥0∞) volume = _
  calc
    eLpNorm (f ∘ centeredDilation x0 a) (1 : ℝ≥0∞) volume =
        eLpNorm f (1 : ℝ≥0∞) (Measure.map (centeredDilation x0 a) volume) :=
      (eLpNorm_map_measure hfmap (by fun_prop [centeredDilation])).symm
    _ = eLpNorm f (1 : ℝ≥0∞) (dilationMeasureFactor (n := n) a • volume) := by rw [hmap]
    _ = dilationMeasureFactor (n := n) a ^ (1 / (1 : ℝ≥0∞)).toReal * eLpNorm f (1 : ℝ≥0∞) volume := by
      simpa [ENNReal.smul_def] using
        (eLpNorm_smul_measure_of_ne_zero hfac.ne' f (1 : ℝ≥0∞) volume)

private theorem tendsto_eLpNorm_centered_dilation_sub_continuous
    {n : ℕ} (x0 : PParabolic.Space n) {g : PParabolic.Space n → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => eLpNorm (fun x => g (centeredDilation x0 (a k) x)-g x) (1 : ℝ≥0∞) volume)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ∞
  · simp [hεtop]
  have hK : IsCompact (tsupport g) := by
    change HasCompactSupport g at hgc
    exact hgc
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall x0
  let R : ℝ := max r 1
  let B : ℝ := 2 * R
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hRleB : R ≤ B := by dsimp [B]; nlinarith
  have hKball : tsupport g ⊆ Metric.closedBall x0 R := by
    intro x hx
    rw [Metric.mem_closedBall]
    exact (Metric.mem_closedBall.mp (hr hx)).trans (by dsimp [R]; exact le_max_left _ _)
  have hCcompact : IsCompact (Metric.closedBall x0 B) := isCompact_closedBall x0 B
  have hCmeas : MeasurableSet (Metric.closedBall x0 B) := hCcompact.isClosed.measurableSet
  have hvol : volume (Metric.closedBall x0 B) < ∞ := hCcompact.measure_lt_top
  let C : ℝ≥0∞ := volume (Metric.closedBall x0 B) ^ (1 / (1 : ℝ≥0∞).toReal)
  have hCtop : C ≠ ∞ := by
    dsimp [C]
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) hvol.ne).ne
  let η : ℝ := ε.toReal / (C.toReal + 1)
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos (ENNReal.toReal_pos hε.ne' hεtop) (by positivity)
  have hηbound : ENNReal.ofReal η * C ≤ ε := by
    have hreal : η * C.toReal ≤ ε.toReal := by
      dsimp [η]
      have hden : 0 < C.toReal + 1 := by positivity
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).2
      have hc : 0 ≤ C.toReal := by positivity
      have he : 0 ≤ ε.toReal := by positivity
      nlinarith [hc, he]
    calc
      ENNReal.ofReal η * C = ENNReal.ofReal η * ENNReal.ofReal C.toReal := by
        rw [ENNReal.ofReal_toReal hCtop]
      _ = ENNReal.ofReal (η * C.toReal) := (ENNReal.ofReal_mul hη.le).symm
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hreal
      _ = ε := ENNReal.ofReal_toReal hεtop
  have huc : UniformContinuous g := hgc.uniformContinuous_of_continuous hg
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp huc η hη
  let τ : ℝ := min (1 / 2) (δ / (2 * B))
  have hτ : 0 < τ := by
    dsimp [τ]
    exact lt_min (by norm_num) (div_pos hδ (by positivity))
  have hτB : τ ≤ δ / (2 * B) := min_le_right _ _
  have hnear : ∀ᶠ k : ℕ in atTop, |a k - 1| < τ := by
    have hb := halim.eventually (Metric.ball_mem_nhds 1 hτ)
    filter_upwards [hb] with k hk
    have hkd := Metric.mem_ball.mp hk
    simpa [Real.dist_eq] using hkd
  have hsmall (k : ℕ) (hk : |a k - 1| < τ) :
      (1 / 2 : ℝ) ≤ a k ∧ a k ≤ 2 := by
    have hdiff : |a k - 1| < (1 / 2 : ℝ) := hk.trans_le (min_le_left _ _)
    rcases abs_lt.mp hdiff with ⟨hlo, hhi⟩
    constructor <;> linarith
  have hsub (k : ℕ) (x : PParabolic.Space n) :
      centeredDilation x0 (a k) x - x = (a k - 1) • (x - x0) := by
    ext i
    simp [centeredDilation]
    ring
  have hdist (k : ℕ) (x : PParabolic.Space n) :
      dist (centeredDilation x0 (a k) x) x = |a k - 1| * dist x x0 := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  have hcenter (k : ℕ) (x : PParabolic.Space n) :
      centeredDilation x0 (a k) x - x0 = a k • (x - x0) := by
    ext i
    simp [centeredDilation]
  have hdistcenter (k : ℕ) (x : PParabolic.Space n) :
      dist (centeredDilation x0 (a k) x) x0 = a k * dist x x0 := by
    rw [dist_eq_norm, hcenter, norm_smul, Real.norm_eq_abs, abs_of_pos (ha k), dist_eq_norm]
  have hbound (k : ℕ) (hk : |a k - 1| < τ) :
      eLpNorm (fun x => g (centeredDilation x0 (a k) x) - g x) (1 : ℝ≥0∞) volume ≤ ENNReal.ofReal η * C := by
    have hpoint : ∀ x, ‖g (centeredDilation x0 (a k) x) - g x‖ₑ ≤
        ‖(Metric.closedBall x0 B).indicator (fun _ : PParabolic.Space n => η) x‖ₑ := by
      intro x
      by_cases hx : x ∈ Metric.closedBall x0 B
      · have hdistx : dist x x0 ≤ B := Metric.mem_closedBall.mp hx
        have hclose : dist (centeredDilation x0 (a k) x) x < δ := by
          have hεa : |a k - 1| < δ / (2 * B) := lt_of_lt_of_le hk hτB
          have hprod : |a k - 1| * dist x x0 < δ := by
            calc
              |a k - 1| * dist x x0 ≤ |a k - 1| * B := mul_le_mul_of_nonneg_left hdistx (abs_nonneg _)
              _ < (δ / (2 * B)) * B := mul_lt_mul_of_pos_right hεa hB
              _ < δ := by
                have hcalc : (δ / (2 * B)) * B = δ / 2 := by field_simp [ne_of_gt hB]
                rw [hcalc]
                linarith
          simpa [hdist] using hprod
        have hval : dist (g (centeredDilation x0 (a k) x)) (g x) < η := hδg hclose
        simp only [Set.indicator_of_mem hx]
        change (‖g (centeredDilation x0 (a k) x) - g x‖₊ : ℝ≥0∞) ≤
          (‖η‖₊ : ℝ≥0∞)
        have hnorm : ‖g (centeredDilation x0 (a k) x) - g x‖ ≤ ‖η‖ := by
          simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_pos hη] using hval.le
        exact_mod_cast hnorm
      · have hRtoB : Metric.closedBall x0 R ⊆ Metric.closedBall x0 B := by
          intro y hy
          rw [Metric.mem_closedBall] at hy ⊢
          exact hy.trans hRleB
        have hxnotK : x ∉ tsupport g := fun hxK => hx (hRtoB (hKball hxK))
        have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hxnotK
        have hTxnotK : centeredDilation x0 (a k) x ∉ tsupport g := by
          intro hTxK
          have hTxR : dist (centeredDilation x0 (a k) x) x0 ≤ R :=
            Metric.mem_closedBall.mp (hKball hTxK)
          rw [hdistcenter] at hTxR
          have ha' := (hsmall k hk).1
          have hleft : (1 / 2 : ℝ) * dist x x0 ≤ a k * dist x x0 :=
            mul_le_mul_of_nonneg_right ha' (dist_nonneg)
          have hxB : dist x x0 ≤ B := by
            dsimp [B]
            nlinarith
          exact hx (Metric.mem_closedBall.mpr hxB)
        have hgTx : g (centeredDilation x0 (a k) x) = 0 :=
          image_eq_zero_of_notMem_tsupport hTxnotK
        simp [hx, hgx, hgTx]
    calc
      _ ≤ eLpNorm ((Metric.closedBall x0 B).indicator (fun _ : PParabolic.Space n => η)) (1 : ℝ≥0∞) volume :=
        eLpNorm_mono_eNorm
          (((hg.comp (by unfold centeredDilation; fun_prop)).sub hg).aestronglyMeasurable) hpoint
      _ = ENNReal.ofReal η * C := by
        have hq0 : (1 : ℝ≥0∞) ≠ 0 := by
          norm_num
        have hqtop : (1 : ℝ≥0∞) ≠ ∞ := by simp
        rw [eLpNorm_indicator_const hCmeas.nullMeasurableSet hq0 hqtop]
        rw [Real.enorm_eq_ofReal hη.le]
  filter_upwards [hnear] with k hk
  exact (hbound k hk).trans hηbound

/- The requested interface is proved below from compactly supported continuous density. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_centered_dilation_sub_l1
    {n : ℕ} (x0 : PParabolic.Space n) {f : PParabolic.Space n → ℝ}
    (hf : MemLp f (1 : ℝ≥0∞) volume) (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => eLpNorm (fun x => f (x0+a k • (x-x0))-f x) (1 : ℝ≥0∞) volume)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ∞
  · simp [hεtop]
  let r : ℝ := (1 / (1 : ℝ≥0∞)).toReal
  let S : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ (PParabolic.Space n)) ^ r
  have hSfinite : S ≠ ∞ := by
    dsimp [S]
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  let δreal : ℝ := ε.toReal / (S.toReal + 2)
  have hδreal : 0 < δreal := by
    dsimp [δreal]
    exact div_pos (ENNReal.toReal_pos hε.ne' hεtop) (by positivity)
  let δ : ℝ≥0∞ := ENNReal.ofReal δreal
  have hδ : 0 < δ := by
    dsimp [δ]
    exact ENNReal.ofReal_pos.mpr hδreal
  have hscale : ∀ᶠ k : ℕ in atTop,
      Wiener.dilationMeasureFactor (n := n) (a k) ^ r ≤ S := by
    have hnear : ∀ᶠ k : ℕ in atTop, |a k - 1| < 1 / 2 := by
      have hb := halim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hb] with k hk
      have hkd := Metric.mem_ball.mp hk
      simpa [Real.dist_eq] using hkd
    filter_upwards [hnear] with k hk
    have hhalf : (1 / 2 : ℝ) ≤ a k := by
      have h := abs_lt.mp hk
      linarith
    have hbase := Wiener.dilationMeasureFactor_le_of_half_le (n := n) hhalf
    have hrnonneg : 0 ≤ r := by dsimp [r]; positivity
    dsimp [S]
    exact ENNReal.rpow_le_rpow hbase hrnonneg
  have hsmallErr : S * δ + δ + δ ≤ ε := by
    have hreal : (S.toReal + 2) * δreal ≤ ε.toReal := by
      dsimp [δreal]
      have hden : 0 < S.toReal + 2 := by positivity
      field_simp [ne_of_gt hden]
      exact le_rfl
    have hsum : S * δ + δ + δ =
        ENNReal.ofReal ((S.toReal + 2) * δreal) := by
      have hS : S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hSfinite).symm
      have hmul : S * δ = ENNReal.ofReal S.toReal * ENNReal.ofReal δreal := by
        calc
          S * δ = ENNReal.ofReal S.toReal * δ := congrArg (fun y : ℝ≥0∞ => y * δ) hS
          _ = ENNReal.ofReal S.toReal * ENNReal.ofReal δreal := by rfl
      calc
        S * δ + δ + δ = ENNReal.ofReal S.toReal * ENNReal.ofReal δreal +
            ENNReal.ofReal δreal + ENNReal.ofReal δreal := by
              rw [hmul]
        _ = ENNReal.ofReal (S.toReal * δreal) +
            ENNReal.ofReal δreal + ENNReal.ofReal δreal := by
              rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ S.toReal)]
        _ = ENNReal.ofReal (S.toReal * δreal + δreal) +
            ENNReal.ofReal δreal := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal (S.toReal * δreal + δreal + δreal) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal ((S.toReal + 2) * δreal) := by
              congr 1
              ring
    rw [hsum]
    calc
      ENNReal.ofReal ((S.toReal + 2) * δreal) ≤ ENNReal.ofReal ε.toReal :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ε := ENNReal.ofReal_toReal hεtop
  obtain ⟨g, hgc, herr, hg, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by simp) hδ.ne'
  have hfg : MemLp (fun x => f x - g x) (1 : ℝ≥0∞) volume := hf.sub hgm
  have hgf : MemLp (fun x => g x - f x) (1 : ℝ≥0∞) volume := hgm.sub hf
  have hcpt := Wiener.tendsto_eLpNorm_centered_dilation_sub_continuous x0 hg hgc a ha halim
  have hcptδ : ∀ᶠ k : ℕ in atTop,
      eLpNorm (fun x => g (Wiener.centeredDilation x0 (a k) x)-g x) (1 : ℝ≥0∞) volume ≤ δ :=
    (ENNReal.tendsto_nhds_zero.mp hcpt) δ hδ
  have herrsymm : eLpNorm (fun x => g x-f x) (1 : ℝ≥0∞) volume ≤ δ := by
    rw [← eLpNorm_neg]
    change eLpNorm (fun x => -(g x - f x)) (1 : ℝ≥0∞) volume ≤ δ
    have hfun : (fun x => -(g x - f x)) = (fun x => f x - g x) := by
      funext x
      ring
    rw [hfun]
    exact herr
  have hmeasf (k : ℕ) : AEStronglyMeasurable (fun x => f (Wiener.centeredDilation x0 (a k) x)) volume :=
    Wiener.aestronglyMeasurable_centeredDilation hf.aestronglyMeasurable x0 (ha k)
  have hmeasg (k : ℕ) : AEStronglyMeasurable (fun x => g (Wiener.centeredDilation x0 (a k) x)) volume := by
    fun_prop [Wiener.centeredDilation]
  have hmeasfg (k : ℕ) : AEStronglyMeasurable
      (fun x => (fun y => f y-g y) (Wiener.centeredDilation x0 (a k) x)) volume := by
    exact Wiener.aestronglyMeasurable_centeredDilation hfg.aestronglyMeasurable x0 (ha k)
  have hcompBound (k : ℕ) (hk : Wiener.dilationMeasureFactor (n := n) (a k) ^ r ≤ S) :
      eLpNorm (fun x => (fun y => f y-g y) (Wiener.centeredDilation x0 (a k) x)) (1 : ℝ≥0∞) volume ≤ S * δ := by
    rw [Wiener.eLpNorm_centeredDilation x0 hfg (ha k)]
    gcongr
    · exact herr
  have hdecomp (k : ℕ) :
      (fun x => f (Wiener.centeredDilation x0 (a k) x)-f x) =
      (fun x => (fun y => f y-g y) (Wiener.centeredDilation x0 (a k) x) +
        (g (Wiener.centeredDilation x0 (a k) x)-f x)) := by
    funext x
    ring
  have hdecomp₂ (k : ℕ) :
      (fun x => g (Wiener.centeredDilation x0 (a k) x)-f x) =
      (fun x => (g (Wiener.centeredDilation x0 (a k) x)-g x) + (g x-f x)) := by
    funext x
    ring
  have hboundFinal (k : ℕ)
      (hk : Wiener.dilationMeasureFactor (n := n) (a k) ^ r ≤ S)
      (hkδ : eLpNorm (fun x => g (Wiener.centeredDilation x0 (a k) x)-g x) (1 : ℝ≥0∞) volume ≤ δ) :
      eLpNorm (fun x => f (Wiener.centeredDilation x0 (a k) x)-f x) (1 : ℝ≥0∞) volume ≤ ε := by
    rw [hdecomp]
    calc
      eLpNorm ((fun x => (fun y => f y-g y) (Wiener.centeredDilation x0 (a k) x)) +
          (fun x => g (Wiener.centeredDilation x0 (a k) x)-f x)) (1 : ℝ≥0∞) volume
        ≤ eLpNorm (fun x => (fun y => f y-g y) (Wiener.centeredDilation x0 (a k) x)) (1 : ℝ≥0∞) volume +
          eLpNorm (fun x => g (Wiener.centeredDilation x0 (a k) x)-f x) (1 : ℝ≥0∞) volume :=
            eLpNorm_add_le (Fact.out : 1 ≤ (1 : ℝ≥0∞))
      _ ≤ S * δ + (δ + δ) := by
        rw [hdecomp₂]
        have hfirst := hcompBound k hk
        have hsecondRaw := eLpNorm_add_le (f := fun x => g (Wiener.centeredDilation x0 (a k) x) - g x)
          (g := fun x => g x - f x) (μ := volume) (Fact.out : 1 ≤ (1 : ℝ≥0∞))
        have hsecond : eLpNorm
            ((fun x => g (Wiener.centeredDilation x0 (a k) x)-g x) +
              (fun x => g x-f x)) (1 : ℝ≥0∞) volume ≤
            eLpNorm (fun x => g (Wiener.centeredDilation x0 (a k) x)-g x) (1 : ℝ≥0∞) volume +
              eLpNorm (fun x => g x-f x) (1 : ℝ≥0∞) volume := by
          have hfun : ((fun x => g (Wiener.centeredDilation x0 (a k) x)-g x) +
              (fun x => g x-f x)) =
              ((fun x => g (Wiener.centeredDilation x0 (a k) x)) - g + (fun x => g x-f x)) := by
            funext x
            rfl
          rw [hfun]
          exact hsecondRaw
        calc
          _ ≤ S * δ + eLpNorm
              ((fun x => g (Wiener.centeredDilation x0 (a k) x)-g x) + (fun x => g x-f x)) (1 : ℝ≥0∞) volume :=
                add_le_add hfirst le_rfl
          _ ≤ S * δ +
              (eLpNorm (fun x => g (Wiener.centeredDilation x0 (a k) x)-g x) (1 : ℝ≥0∞) volume +
                eLpNorm (fun x => g x-f x) (1 : ℝ≥0∞) volume) := add_le_add le_rfl hsecond
          _ ≤ S * δ + (δ + δ) := by gcongr
      _ ≤ ε := by simpa [add_assoc] using hsmallErr
  filter_upwards [hscale, hcptδ] with k hk hkc
  exact hboundFinal k hk hkc

theorem _root_.PParabolic.Analysis.Internal.aestronglyMeasurable_centered_dilation {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : AEStronglyMeasurable f volume) (x0 : PParabolic.Space n) {a : ℝ} (ha : 0 < a) :
    AEStronglyMeasurable (fun x => f (x0+a • (x-x0))) volume :=
  Wiener.aestronglyMeasurable_centeredDilation hf x0 ha

theorem _root_.PParabolic.Analysis.Internal.eLpNorm_centered_dilation_le {n : ℕ} {q : ℝ≥0∞} (x0 : PParabolic.Space n)
    {f : PParabolic.Space n → ℝ} (hf : MemLp f q volume) {a : ℝ} (ha : 1 ≤ a) :
    eLpNorm (fun x => f (x0+a • (x-x0))) q volume ≤ eLpNorm f q volume := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hmap := Wiener.map_centeredDilation_volume x0 ha0.ne'
  have hfmap : AEStronglyMeasurable f (Measure.map (Wiener.centeredDilation x0 a) volume) := by
    rw [hmap]
    exact hf.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  have hfac : 0 < Wiener.dilationMeasureFactor (n := n) a := by
    apply ENNReal.ofReal_pos.mpr
    exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ ha0.ne'))
  have hfac1 : Wiener.dilationMeasureFactor (n := n) a ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha0.le _))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ ha)
  have heq : eLpNorm (fun x => f (x0+a • (x-x0))) q volume =
      Wiener.dilationMeasureFactor (n := n) a ^ (1/q).toReal * eLpNorm f q volume := by
    change eLpNorm (f ∘ Wiener.centeredDilation x0 a) q volume = _
    rw [← eLpNorm_map_measure hfmap (by fun_prop [Wiener.centeredDilation]),hmap]
    simpa [ENNReal.smul_def] using
      eLpNorm_smul_measure_of_ne_zero hfac.ne' f q volume
  rw [heq]
  calc
    _ ≤ (1 : ℝ≥0∞) ^ (1/q).toReal * eLpNorm f q volume := by
      gcongr
    _ = _ := by simp

end Wiener
end
