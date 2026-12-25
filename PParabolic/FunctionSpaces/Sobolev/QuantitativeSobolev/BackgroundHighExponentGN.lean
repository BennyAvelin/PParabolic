/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundSmoothGN
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundCoreDensity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener


public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Wiener

private theorem bgs1_clm_norm_le_sum_basisVec {n : ℕ} (T : PParabolic.Space n →L[ℝ] ℝ) :
    ‖T‖ ≤ ∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ i, x i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, PParabolic.FunctionSpaces.Internal.basisVec_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j (fun i => x i)]
    simp
  calc
    ‖T x‖ = ‖T (∑ i, x i • PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [← hx]
    _ = ‖∑ i, x i • T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i, ‖x i • T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by simp only [norm_smul]
    _ ≤ ∑ i, ‖x‖ * ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (norm_nonneg _)
    _ = (∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖) * ‖x‖ := by rw [← Finset.mul_sum]; ring

private theorem bgs1_tendsto_eLpNorm_of_tendsto_sub
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ≥0∞}
    (hr : 1 ≤ r) {F : ℕ → α → ℝ} {f : α → ℝ}
    (hF : ∀ k, AEStronglyMeasurable (F k) μ) (hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f r μ ≠ ⊤)
    (h : Tendsto (fun k => eLpNorm (fun x => F k x - f x) r μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) r μ) atTop (𝓝 (eLpNorm f r μ)) := by
  have hupper : ∀ k, eLpNorm (F k) r μ ≤
      eLpNorm f r μ + eLpNorm (fun x => F k x - f x) r μ := by
    intro k
    refine (le_of_eq ?_).trans (eLpNorm_add_le hr)
    congr 1
    funext x
    simp only [Pi.add_apply]
    ring
  have hneg : ∀ k, eLpNorm (fun x => f x - F k x) r μ =
      eLpNorm (fun x => F k x - f x) r μ := by
    intro k
    rw [show (fun x => f x - F k x) = -(fun x => F k x - f x) by
      funext x; simp only [Pi.neg_apply]; ring, eLpNorm_neg]
  have hlower : ∀ k, eLpNorm f r μ - eLpNorm (fun x => F k x - f x) r μ ≤
      eLpNorm (F k) r μ := by
    intro k
    rw [tsub_le_iff_right]
    calc
      eLpNorm f r μ = eLpNorm (fun x => F k x + (f x - F k x)) r μ := by
        congr 1; funext x; ring
      _ ≤ eLpNorm (F k) r μ + eLpNorm (fun x => f x - F k x) r μ :=
        eLpNorm_add_le hr
      _ = _ := by rw [hneg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun k => eLpNorm f r μ - eLpNorm (fun x => F k x - f x) r μ)
    (h := fun k => eLpNorm f r μ + eLpNorm (fun x => F k x - f x) r μ) ?_ ?_ hlower hupper
  · simpa using ENNReal.Tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => eLpNorm f r μ) atTop
        (𝓝 (eLpNorm f r μ))) h (Or.inl hfin)
  · simpa using Tendsto.const_add (eLpNorm f r μ) h

private theorem bgs1_fderiv_coord_support_subset {n : ℕ} {D : Set (PParabolic.Space n)}
    {φ : PParabolic.Space n → ℝ} (hφ : tsupport φ ⊆ D) (i : Fin n) :
    Function.support (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D := by
  intro x hx
  by_contra hxD
  have hxSupp : x ∉ tsupport φ := fun h => hxD (hφ h)
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxSupp] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  apply hx
  change (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [hzero.fderiv_eq]
  simp

private theorem eLpNorm_rpow_eq_moment
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) (f : X → F) {a : ℝ} (ha : 0 < a) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal a) μ ^ a = ∫⁻ x, ‖f x‖ₑ ^ a ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal ha.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel ha.ne', ENNReal.rpow_one]

private theorem smooth_fderiv_eLpNorm_le_sum
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : tsupport φ ⊆ D) :
    eLpNorm (fderiv ℝ φ) p.q volume ≤
      ∑ i, eLpNorm (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
        (volume.restrict D) := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  calc
    _ ≤ eLpNorm (fun x => ∑ i, ‖fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) p.q volume :=
      eLpNorm_mono hc.aestronglyMeasurable fun x => (bgs1_clm_norm_le_sum_basisVec _).trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).symm
    _ = eLpNorm (∑ i : Fin n, fun x => ‖fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) p.q volume := by
      congr 1
      funext x
      simp only [Finset.sum_apply]
    _ ≤ ∑ i, eLpNorm (fun x => ‖fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) p.q volume :=
      eLpNorm_sum_le Fact.out
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      have hm := (hc.clm_apply (continuous_const (y := PParabolic.FunctionSpaces.Internal.basisVec i))).aestronglyMeasurable
        (μ := (volume : Measure (PParabolic.Space n)))
      rw [eLpNorm_norm _ hm]
      exact (eLpNorm_restrict_eq_of_support_subset hm
        (bgs1_fderiv_coord_support_subset hs i)).symm

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_zeroTrace_highExponent_gn_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpn : (n : ℝ) ≤ p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (d : ℝ), 1 ≤ d → d ≤ p.val →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        MemLp u.toFun (ENNReal.ofReal d) (volume.restrict D) →
        MemLp u.toFun (ENNReal.ofReal (p.val + p.val * d / (n : ℝ)))
          (volume.restrict D) ∧
        (∫⁻ x, ‖u.toFun x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂volume.restrict D) ≤
          (C : ℝ≥0∞) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂volume.restrict D) *
          (∫⁻ x, ‖u.toFun x‖ₑ ^ d ∂volume.restrict D) ^ (p.val / (n : ℝ)) := by
  obtain ⟨C₀, hC₀, Hsmooth⟩ := PParabolic.FunctionSpaces.Internal.exists_smooth_compact_highExponent_gn_constant hn p hpn
  let C : ℝ≥0 := C₀ * (n : ℝ≥0) ^ p.val + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro d hd hdp D hD u hu
  obtain ⟨φ, hφ, hvalp, hvald, hgrad⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_supportedSmooth_simultaneous_lowerMoment_approximation p hD u d hd hdp hu
  let μ := volume.restrict D
  let s : ℝ := p.val + p.val * d / (n : ℝ)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hp0 : 0 < p.val := p.pos
  have hs0 : 0 < s := by dsimp [s]; positivity
  let G : ℕ → ℝ≥0∞ := fun k =>
    ∑ i, eLpNorm (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q μ
  let L : ℝ≥0∞ := ∑ i, eLpNorm (fun x => u.grad x i) p.q μ
  let V : ℕ → ℝ≥0∞ := fun k => eLpNorm (φ k) (ENNReal.ofReal d) μ
  let v : ℝ≥0∞ := eLpNorm u.toFun (ENNReal.ofReal d) μ
  have hG : Tendsto G atTop (𝓝 L) := by
    apply tendsto_finsetSum
    intro i _hi
    apply Wiener.bgs1_tendsto_eLpNorm_of_tendsto_sub Fact.out
    · intro k
      exact (((hφ k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
    · exact (u.gradMemLp i).aestronglyMeasurable
    · exact (u.gradMemLp i).eLpNorm_ne_top
    · exact hgrad i
  have hV : Tendsto V atTop (𝓝 v) := by
    apply Wiener.bgs1_tendsto_eLpNorm_of_tendsto_sub
      (show 1 ≤ ENNReal.ofReal d by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hd)
    · intro k
      exact (hφ k).1.continuous.aestronglyMeasurable
    · exact hu.aestronglyMeasurable
    · exact hu.eLpNorm_ne_top
    · exact hvald
  have hbound (k : ℕ) :
      (∫⁻ x, ‖φ k x‖ₑ ^ s ∂μ) ≤
        (C₀ : ℝ≥0∞) * G k ^ p.val * V k ^ (d * (p.val / (n : ℝ))) := by
    have H := Hsmooth d hd hdp (φ k) ((hφ k).1.of_le (by norm_num)) (hφ k).2.1
    have hφm : AEStronglyMeasurable (φ k) volume := (hφ k).1.continuous.aestronglyMeasurable
    have hrestrict : (∫⁻ x, ‖φ k x‖ₑ ^ d ∂volume) =
        (∫⁻ x, ‖φ k x‖ₑ ^ d ∂μ) := by
      rw [← Wiener.eLpNorm_rpow_eq_moment volume (φ k) hd0 hφm,
        ← Wiener.eLpNorm_rpow_eq_moment μ (φ k) hd0 hφm.restrict]
      rw [eLpNorm_restrict_eq_of_support_subset hφm ((subset_tsupport _).trans (hφ k).2.2)]
    rw [hrestrict, ← Wiener.eLpNorm_rpow_eq_moment volume (fderiv ℝ (φ k)) p.pos
        (((hφ k).1.continuous_fderiv (by norm_num)).aestronglyMeasurable),
      ← Wiener.eLpNorm_rpow_eq_moment μ (φ k) hd0 hφm.restrict, ← ENNReal.rpow_mul] at H
    calc
      _ ≤ ∫⁻ x, ‖φ k x‖ₑ ^ s ∂volume := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ ≤ (C₀ : ℝ≥0∞) * eLpNorm (fderiv ℝ (φ k)) p.q volume ^ p.val *
          V k ^ (d * (p.val / (n : ℝ))) := H
      _ ≤ _ := by
        exact mul_le_mul' (mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow (Wiener.smooth_fderiv_eLpNorm_le_sum p (hφ k).1 (hφ k).2.2) p.pos.le)) le_rfl
  have hLfin : L ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => (u.gradMemLp i).eLpNorm_ne_top
  have hcoefFin : (C₀ : ℝ≥0∞) * L ^ p.val ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg p.pos.le hLfin)
  have hVfin : v ^ (d * (p.val / (n : ℝ))) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hd0.le (div_nonneg p.pos.le hn0.le)) hu.eLpNorm_ne_top
  have hlim : Tendsto (fun k => (C₀ : ℝ≥0∞) * G k ^ p.val *
      V k ^ (d * (p.val / (n : ℝ)))) atTop
      (𝓝 ((C₀ : ℝ≥0∞) * L ^ p.val * v ^ (d * (p.val / (n : ℝ))))) := by
    apply ENNReal.Tendsto.mul
    · exact ENNReal.Tendsto.const_mul (hG.ennrpow_const p.val) (Or.inr ENNReal.coe_ne_top)
    · exact Or.inr hVfin
    · exact hV.ennrpow_const _
    · exact Or.inr hcoefFin
  have hmeas : ∀ k, AEStronglyMeasurable (φ k) μ :=
    fun k => (hφ k).1.continuous.aestronglyMeasurable
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p.pos).ne' hvalp).exists_seq_tendsto_ae
  have hfatou : (∫⁻ x, ‖u.toFun x‖ₑ ^ s ∂μ) ≤
      (C₀ : ℝ≥0∞) * L ^ p.val * v ^ (d * (p.val / (n : ℝ))) := by
    calc
      _ = ∫⁻ x, liminf (fun k => ‖φ (σ k) x‖ₑ ^ s) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx
        exact ((hx.enorm).ennrpow_const s).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x, ‖φ (σ k) x‖ₑ ^ s ∂μ) atTop :=
        lintegral_liminf_le' (fun k => (hmeas (σ k)).enorm.pow_const s)
      _ ≤ liminf (fun k => (C₀ : ℝ≥0∞) * G (σ k) ^ p.val *
          V (σ k) ^ (d * (p.val / (n : ℝ)))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => hbound (σ k))
      _ = _ := (hlim.comp hσ.tendsto_atTop).liminf_eq
  have hgradMeas : AEStronglyMeasurable (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) μ :=
    (MemLp.of_eval_piLp (fun i => u.gradMemLp i) : MemLp
      (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ).aestronglyMeasurable
  have hL : L ≤ (n : ℝ≥0∞) * eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ := by
    calc
      _ ≤ ∑ _i : Fin n, eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ :=
        Finset.sum_le_sum fun i _ => eLpNorm_mono (u.gradMemLp i).aestronglyMeasurable
          (fun x => PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (u.grad x)) i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hC : (C₀ : ℝ≥0∞) * (n : ℝ≥0∞) ^ p.val ≤ (C : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_rpow_of_nonneg _ p.pos.le, ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)
  have hGnorm : eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ ^ p.val =
      (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂μ) :=
    Wiener.eLpNorm_rpow_eq_moment μ (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.pos hgradMeas
  have hineq : (∫⁻ x, ‖u.toFun x‖ₑ ^ s ∂μ) ≤
      (C : ℝ≥0∞) * (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂μ) *
        (∫⁻ x, ‖u.toFun x‖ₑ ^ d ∂μ) ^ (p.val / (n : ℝ)) := by
    calc
      _ ≤ (C₀ : ℝ≥0∞) * L ^ p.val * v ^ (d * (p.val / (n : ℝ))) := hfatou
      _ ≤ (C₀ : ℝ≥0∞) * ((n : ℝ≥0∞) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ) ^ p.val *
          v ^ (d * (p.val / (n : ℝ))) :=
        mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hL p.pos.le)) le_rfl
      _ = ((C₀ : ℝ≥0∞) * (n : ℝ≥0∞) ^ p.val) *
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ p.val ∂μ) *
          (∫⁻ x, ‖u.toFun x‖ₑ ^ d ∂μ) ^ (p.val / (n : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.rpow_mul,
          Wiener.eLpNorm_rpow_eq_moment μ u.toFun hd0 hu.aestronglyMeasurable,
          hGnorm]
        ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' hC le_rfl) le_rfl
  have hgradMem : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ :=
    MemLp.of_eval_piLp (fun i => u.gradMemLp i)
  have hfinite : (∫⁻ x, ‖u.toFun x‖ₑ ^ s ∂μ) < ⊤ := by
    apply hineq.trans_lt
    apply ENNReal.mul_lt_top
    · apply ENNReal.mul_lt_top ENNReal.coe_lt_top
      simpa only [ENNReal.toReal_ofReal p.pos.le] using
        lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
          (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top hgradMem.eLpNorm_lt_top
    · apply ENNReal.rpow_lt_top_of_nonneg (div_nonneg p.pos.le hn0.le)
      have H := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (ENNReal.ofReal_pos.mpr hd0).ne' ENNReal.ofReal_ne_top hu.eLpNorm_lt_top
      simpa only [ENNReal.toReal_ofReal hd0.le] using H.ne
  refine ⟨(memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hs0).ne'
    ENNReal.ofReal_ne_top u.memLp.aestronglyMeasurable).2 ?_, hineq⟩
  simpa only [ENNReal.toReal_ofReal hs0.le] using hfinite

end Wiener
