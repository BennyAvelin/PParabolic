/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Integral.Layercake
public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Order.IsLUB
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

/-- Rational tail bounds extend to all levels by continuity from above in the
level parameter, hence continuity from below of the strict superlevel sets. -/
private theorem strict_tail_bound_of_rat {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (a : ℝ) (F B : ℝ → ℝ) (M : ℝ≥0∞)
    (hM : M ≠ ∞) (hF : MonotoneOn F (Ici a))
    (hFc : ∀ k ∈ Ici a, ContinuousAt F k)
    (hBc : ∀ k ∈ Ici a, ContinuousAt B k)
    (hb : ∀ q : ℚ, a ≤ (q : ℝ) → μ {x | F q < f x} ≤ ENNReal.ofReal (B q)*M) :
    ∀ k : ℝ, a ≤ k → μ {x | F k < f x} ≤ ENNReal.ofReal (B k)*M := by
  intro k hk
  obtain ⟨q, hq, hqk, hlim⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
    (fun x y h => Rat.cast_le.mpr h) k
  have hFa : Tendsto (fun j => F (q j)) atTop (𝓝 (F k)) := (hFc k hk).tendsto.comp hlim
  have hu : (⋃ j, {x | F (q j) < f x}) = {x | F k < f x} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj⟩
      exact (hF hk (hk.trans (hqk j).le) (hqk j).le).trans_lt hj
    · intro hx
      exact ((hFa.eventually (gt_mem_nhds hx)).exists).imp (fun _ hj => hj)
  have hm : Monotone (fun j => {x | F (q j) < f x}) := by
    intro i j hij x hx
    exact (hF (hk.trans (hqk j).le) (hk.trans (hqk i).le)
      (Rat.cast_le.mpr (hq.antitone hij))).trans_lt hx
  have hleft := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hu] at hleft
  have hright : Tendsto (fun j => ENNReal.ofReal (B (q j))*M) atTop
      (𝓝 (ENNReal.ofReal (B k)*M)) :=
    (ENNReal.continuous_mul_const hM).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hBc k hk).tendsto.comp hlim))
  exact le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall (fun j => hb (q j) (hk.trans (hqk j).le)))

/-- The exact weighted layer-cake identity for a positive moment. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.lintegral_positive_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (d : ℝ) (hd : 0 < d)
    (hf : AEMeasurable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal ((f x)^d) ∂μ) =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (d*l^(d-1))*μ {x | l < f x} := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hn hf hd,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  rw [ENNReal.ofReal_mul hd.le]
  ac_rfl

/-- An integrable majorant for a subcritical moment: near zero its exponent
is d-1, and beyond the threshold its exponent is d-1-a. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_moment_majorant (d a A B M : ℝ)
    (hd : 0 < d) (hda : d < a) (hA : 0 < A) :
    IntegrableOn (fun l : ℝ => if l ≤ A then d*l^(d-1)*M
      else d*B*l^(d-1-a)*M) (Ioi 0) := by
  have hsmall : IntegrableOn (fun l : ℝ => d*l^(d-1)*M) (Ioc 0 A) := by
    have hi : IntervalIntegrable (fun l : ℝ => l^(d-1)) volume 0 A :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < d-1)
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mp hi).const_mul d).mul_const M
  have hlarge : IntegrableOn (fun l : ℝ => d*B*l^(d-1-a)*M) (Ioi A) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : d-1-a < -1) hA).const_mul (d*B)).mul_const M
  rw [← Ioc_union_Ioi_eq_Ioi hA.le]
  apply IntegrableOn.union
  · apply hsmall.congr_fun _ measurableSet_Ioc
    intro l hl
    exact (if_pos hl.2).symm
  · apply hlarge.congr_fun _ measurableSet_Ioi
    intro l hl
    exact (if_neg (not_le.mpr hl)).symm

/-- A finite measure with a uniform power tail has every smaller positive
moment, with one bound chosen before the function. -/
private theorem exists_moment_bound_of_power_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (d a A B : ℝ)
    (hd : 0 < d) (hda : d < a) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : α → ℝ, AEMeasurable f μ →
      (∀ᵐ x ∂μ, 0 ≤ f x) →
      (∀ l : ℝ, A ≤ l → μ {x | l < f x} ≤ ENNReal.ofReal (B*l^(-a))*μ univ) →
      Integrable (fun x => (f x)^d) μ ∧ (∫ x, (f x)^d ∂μ) ≤ C := by
  let g := fun l : ℝ => if l ≤ A then d*l^(d-1)*(μ univ).toReal
    else d*B*l^(d-1-a)*(μ univ).toReal
  have hgi : Integrable g (volume.restrict (Ioi 0)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_moment_majorant d a A B (μ univ).toReal hd hda hA
  have hg0 : ∀ᵐ l ∂volume.restrict (Ioi 0), 0 ≤ g l := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hl0 : 0 < l := hl
    dsimp only [g]
    split_ifs
    · exact mul_nonneg (mul_nonneg hd.le (Real.rpow_nonneg hl0.le _)) ENNReal.toReal_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg hd.le hB.le)
        (Real.rpow_nonneg hl0.le _)) ENNReal.toReal_nonneg
  let L := ∫⁻ l in Ioi 0, ENNReal.ofReal (g l)
  have hL : L < ∞ := (hasFiniteIntegral_iff_ofReal hg0).mp hgi.2
  refine ⟨L.toReal+1, by positivity, ?_⟩
  intro f hf hn ht
  have hfm : AEStronglyMeasurable (fun x => (f x)^d) μ :=
    (hf.pow_const d).aestronglyMeasurable
  have hfn : ∀ᵐ x ∂μ, 0 ≤ (f x)^d := hn.mono (fun x hx => Real.rpow_nonneg hx d)
  have hdom : (∫⁻ x, ENNReal.ofReal ((f x)^d) ∂μ) ≤ L := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.lintegral_positive_moment μ f d hd hf hn]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hm : ENNReal.ofReal (μ univ).toReal = μ univ := ENNReal.ofReal_toReal (measure_ne_top _ _)
    by_cases hlA : l ≤ A
    · dsimp only [g]
      rw [if_pos hlA, ENNReal.ofReal_mul (mul_nonneg hd.le (Real.rpow_nonneg hl.le _)), hm]
      exact mul_le_mul_right (measure_mono (subset_univ _)) _
    · have hpow : l^(d-1)*l^(-a) = l^(d-1-a) := by
        rw [← Real.rpow_add hl, ← sub_eq_add_neg]
      calc
        ENNReal.ofReal (d*l^(d-1))*μ {x | l < f x} ≤
            ENNReal.ofReal (d*l^(d-1))*(ENNReal.ofReal (B*l^(-a))*μ univ) :=
          mul_le_mul_right (ht l (le_of_not_ge hlA)) _
        _ = ENNReal.ofReal (g l) := by
          have heq : g l = ((d*l^(d-1))*(B*l^(-a)))*(μ univ).toReal := by
            dsimp only [g]
            rw [if_neg hlA]
            rw [show d*B*l^(d-1-a) = (d*l^(d-1))*(B*l^(-a)) by
              rw [← hpow]; ring]
          rw [heq, ENNReal.ofReal_mul
            (mul_nonneg (mul_nonneg hd.le (Real.rpow_nonneg hl.le _))
              (mul_nonneg hB.le (Real.rpow_nonneg hl.le _))),
            ENNReal.ofReal_mul (mul_nonneg hd.le (Real.rpow_nonneg hl.le _)), hm,
            mul_assoc]
  have hfi : Integrable (fun x => (f x)^d) μ :=
    ⟨hfm, (hasFiniteIntegral_iff_ofReal hfn).mpr (hdom.trans_lt hL)⟩
  refine ⟨hfi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hfn hfm]
  exact (ENNReal.toReal_mono hL.ne hdom).trans (le_add_of_nonneg_right zero_le_one)

/-- The source substitution k=((l-1)/8)^(1/(1+sigma)), with an explicit
structural bound after replacing l-1 by l/2. -/
private theorem shifted_tail_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (sigma : ℝ) (hs : 0 < sigma)
    (ht : ∀ k : ℝ, 8^(1/sigma) ≤ k →
      μ {x | 8*k^(1+sigma) < f x} ≤ ENNReal.ofReal (8*k^(-sigma))*μ univ) :
    ∀ l : ℝ, 1+8*(8^(1/sigma))^(1+sigma) ≤ l →
      μ {x | l < f x+1} ≤
        ENNReal.ofReal ((8/(16^(-sigma/(1+sigma))))*l^(-sigma/(1+sigma)))*μ univ := by
  intro l hl
  have hs1 : 0 < 1+sigma := by linarith
  have hk0 : 0 < (8 : ℝ)^(1/sigma) := Real.rpow_pos_of_pos (by norm_num) _
  have hk01 : 1 ≤ (8 : ℝ)^(1/sigma) := Real.one_le_rpow (by norm_num) (by positivity)
  have hL : 9 ≤ 1+8*((8 : ℝ)^(1/sigma))^(1+sigma) := by
    have h := Real.one_le_rpow hk01 hs1.le
    linarith only [h]
  have hl0 : 0 < l := by linarith only [hl, hL]
  have hl2 : 2 ≤ l := by linarith only [hl, hL]
  have hx : 0 < (l-1)/8 := by linarith only [hl2]
  let k := ((l-1)/8)^(1/(1+sigma))
  have hk : 8^(1/sigma) ≤ k := by
    have hbase : ((8 : ℝ)^(1/sigma))^(1+sigma) ≤ (l-1)/8 := by linarith only [hl]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hk0.le _) hbase (by positivity : 0 ≤ (1+sigma)⁻¹)
    rw [Real.rpow_rpow_inv hk0.le hs1.ne'] at h
    simpa only [k, one_div] using h
  have hkeq : 8*k^(1+sigma) = l-1 := by
    dsimp only [k]
    rw [one_div, Real.rpow_inv_rpow hx.le hs1.ne']
    ring
  have hset : {x | l < f x+1} = {x | 8*k^(1+sigma) < f x} := by
    rw [hkeq]
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith only [h]
  have hpow : k^(-sigma) = ((l-1)/8)^(-sigma/(1+sigma)) := by
    dsimp only [k]
    rw [← Real.rpow_mul hx.le]
    congr 1
    ring
  have hnegative : -sigma/(1+sigma) ≤ 0 := (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hs1).le
  have hb : k^(-sigma) ≤ l^(-sigma/(1+sigma))/(16^(-sigma/(1+sigma))) := by
    rw [hpow, ← Real.div_rpow hl0.le (by norm_num : (0 : ℝ) ≤ 16)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith only [hl2] : l/16 ≤ (l-1)/8) hnegative
  rw [hset]
  exact (ht k hk).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (show 8*k^(-sigma) ≤ (8/(16^(-sigma/(1+sigma))))*l^(-sigma/(1+sigma)) from
      calc
        8*k^(-sigma) ≤ 8*(l^(-sigma/(1+sigma))/(16^(-sigma/(1+sigma)))) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = _ := by ring)) (μ univ))

/-- Uniform tail-to-moment composition, including the actual layer-cake identity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_tail_small_moment (n : ℕ) (p sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PParabolic.Space n × ℝ → ℝ,
      (∀ᵐ t ∂volume.restrict (Ioo 0 (2 ^ p)),
        AEStronglyMeasurable (fun x => u (x,t))
          (volume.restrict ((PParabolic.euclideanBall (n := n) 2))) ∧
        (∀ᵐ x ∂volume.restrict ((PParabolic.euclideanBall (n := n) 2)), 0 ≤ u (x,t))) →
      (∀ k : ℝ, 8 ^ (1 / sigma) ≤ k →
        ∀ᵐ t ∂volume.restrict (Ioo 0 (2 ^ p)),
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8 * k ^ (1+sigma) < u (x,t)} ≤
            ENNReal.ofReal (8 * k ^ (-sigma)) * volume ((PParabolic.euclideanBall (n := n) 2))) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 (2 ^ p)),
        (∀ l : ℝ, 1 + 8 * (8 ^ (1 / sigma)) ^ (1+sigma) ≤ l →
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < u (x,t)+1} ≤
            ENNReal.ofReal (C * l ^ (-sigma/(1+sigma))) *
              volume ((PParabolic.euclideanBall (n := n) 2))) ∧
        Integrable (fun x => (u (x,t)+1) ^ (sigma/(2+2*sigma)))
          (volume.restrict ((PParabolic.euclideanBall (n := n) 2))) ∧
        (∫⁻ x in (PParabolic.euclideanBall (n := n) 2),
          ENNReal.ofReal ((u (x,t)+1) ^ (sigma/(2+2*sigma)))) =
          ∫⁻ l in Ioi (0 : ℝ),
            ENNReal.ofReal ((sigma/(2+2*sigma))*l^(sigma/(2+2*sigma)-1)) *
              volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < u (x,t)+1} ∧
        (∫ x in (PParabolic.euclideanBall (n := n) 2),
          (u (x,t)+1) ^ (sigma/(2+2*sigma))) ≤ C := by
  let mu : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall 2)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).measure_lt_top.ne
  let d := sigma/(2+2*sigma)
  let a := sigma/(1+sigma)
  let A := 1+8*((8 : ℝ)^(1/sigma))^(1+sigma)
  let B := 8/((16 : ℝ)^(-sigma/(1+sigma)))
  have hd : 0 < d := div_pos hsigma (by linarith)
  have hda : d < a := by
    dsimp only [d, a]
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [hsigma, sq_nonneg sigma]
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨C0, hC0, hmoment⟩ := Wiener.LocalEnergy.Degenerate.exists_moment_bound_of_power_tail mu d a A B hd hda hA hB
  refine ⟨max B C0, hB.trans_le (le_max_left _ _), ?_⟩
  intro u hmeas htail
  have hmu (f : PParabolic.Space n → ℝ) (l : ℝ) :
      mu {x | l < f x} = volume {x | x ∈ PParabolic.euclideanBall 2 ∧ l < f x} := by
    dsimp only [mu]
    rw [Measure.restrict_apply' (PParabolic.Analysis.isOpen_euclideanBall (n := n) 2).measurableSet]
    congr 1
    ext x
    exact and_comm
  have hq : ∀ᵐ t ∂volume.restrict (Ioo 0 (2^p)),
      ∀ q : ℚ, (8 : ℝ)^(1/sigma) ≤ q →
        mu {x | 8*(q : ℝ)^(1+sigma) < u (x,t)} ≤
          ENNReal.ofReal (8*(q : ℝ)^(-sigma))*mu univ := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : (8 : ℝ)^(1/sigma) ≤ q
    · filter_upwards [htail q hq] with t ht
      intro _
      simpa only [hmu, mu, Measure.restrict_apply_univ] using ht
    · exact Eventually.of_forall (fun _ h => (hq h).elim)
  filter_upwards [hmeas, hq] with t hm hqt
  have hk0 : 0 < (8 : ℝ)^(1/sigma) := Real.rpow_pos_of_pos (by norm_num) _
  have hfull : ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
      mu {x | 8*k^(1+sigma) < u (x,t)} ≤ ENNReal.ofReal (8*k^(-sigma))*mu univ := by
    apply Wiener.LocalEnergy.Degenerate.strict_tail_bound_of_rat mu (fun x => u (x,t)) ((8 : ℝ)^(1/sigma))
      (fun k => 8*k^(1+sigma)) (fun k => 8*k^(-sigma)) (mu univ) (measure_ne_top _ _)
    · intro k hk l _ hkl
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hk0.le.trans hk) hkl
        (by linarith : 0 ≤ 1+sigma)) (by norm_num)
    · intro k _
      exact (Real.continuousAt_rpow_const k (1+sigma) (Or.inr (by linarith))).const_mul 8
    · intro k hk
      exact (Real.continuousAt_rpow_const k (-sigma) (Or.inl (ne_of_gt (hk0.trans_le hk)))).const_mul 8
    · exact hqt
  have hshift := Wiener.LocalEnergy.Degenerate.shifted_tail_bound mu (fun x => u (x,t)) sigma hsigma hfull
  have hfm : AEMeasurable (fun x => u (x,t)+1) mu := hm.1.aemeasurable.add_const 1
  have hfn : ∀ᵐ x ∂mu, 0 ≤ u (x,t)+1 := hm.2.mono (fun _ hx => by linarith only [hx])
  have htail' : ∀ l : ℝ, A ≤ l → mu {x | l < u (x,t)+1} ≤ ENNReal.ofReal (B*l^(-a))*mu univ := by
    simpa only [B, a, neg_div] using hshift
  obtain ⟨hi, hb⟩ := hmoment (fun x => u (x,t)+1) hfm hfn htail'
  refine ⟨?_, hi, ?_, hb.trans (le_max_right _ _)⟩
  · intro l hl
    rw [← hmu (fun x => u (x,t)+1) l]
    rw [show volume (PParabolic.euclideanBall (n := n) 2) = mu univ from
      (Measure.restrict_apply_univ _).symm]
    exact (hshift l hl).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left B C0) (Real.rpow_nonneg
        (hA.le.trans hl) _))) _)
  · simpa only [hmu] using PParabolic.Regularity.Internal.LocalEnergy.Degenerate.lintegral_positive_moment mu (fun x => u (x,t)+1) d hd hfm hfn
end Wiener.LocalEnergy.Degenerate
