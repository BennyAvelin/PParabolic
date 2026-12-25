/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.Analysis.SmoothCompactApproximation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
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

private theorem bgs1_approx_fderiv_eLpNorm_le_sum {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (k : ℕ)
    (r : ℝ≥0∞) (hr : 1 ≤ r) :
    eLpNorm (fderiv ℝ (u.approx k)) r volume ≤
      ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) r
        (volume.restrict D) := by
  have hcont : Continuous (fderiv ℝ (u.approx k)) :=
    (u.approx_smooth k).continuous_fderiv (by simp)
  have hsum_eq : (fun x => ∑ i, ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) =
      ∑ i, (fun x => ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) := by
    funext x
    rw [Finset.sum_apply]
  calc
    eLpNorm (fderiv ℝ (u.approx k)) r volume ≤
        eLpNorm (fun x => ∑ i, ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) r volume :=
      eLpNorm_mono hcont.aestronglyMeasurable fun x => (bgs1_clm_norm_le_sum_basisVec _).trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).symm
    _ ≤ ∑ i, eLpNorm (fun x => ‖fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖) r volume := by
      rw [hsum_eq]
      exact eLpNorm_sum_le hr
    _ = ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) r
        (volume.restrict D) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hm := (hcont.clm_apply (continuous_const
        (y := PParabolic.FunctionSpaces.Internal.basisVec i))).aestronglyMeasurable
        (μ := (volume : Measure (PParabolic.Space n)))
      rw [eLpNorm_norm _ hm, eLpNorm_restrict_eq_of_support_subset hm
        (bgs1_fderiv_coord_support_subset (u.approx_support_subset k) i)]

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_euclidean_zeroTrace_critical_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        MemLp u.toFun (ENNReal.ofReal ((n : ℝ) * p.val / ((n : ℝ) - p.val)))
          (volume.restrict D) ∧
        eLpNorm u.toFun (ENNReal.ofReal ((n : ℝ) * p.val / ((n : ℝ) - p.val)))
          (volume.restrict D) ≤ (C : ℝ≥0∞) *
            eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) := by
  let qval : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hgap : 0 < (n : ℝ) - p.val := sub_pos.mpr hpn
  have hqpos : 0 < qval := by
    dsimp [qval]
    exact div_pos (mul_pos hn0 p.pos) hgap
  let q : ℝ≥0 := ⟨qval, hqpos.le⟩
  let r : ℝ≥0 := ⟨p.val, p.pos.le⟩
  have hr : 1 ≤ r := by exact_mod_cast p.one_lt.le
  have hrn : 0 < Module.finrank ℝ (PParabolic.Space n) := by
    have hnNat : 0 < n := by omega
    simpa [PParabolic.Space] using hnNat
  have hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    change qval⁻¹ = p.val⁻¹ - (n : ℝ)⁻¹
    dsimp [qval]
    field_simp [hn0.ne', hgap.ne', p.pos.ne']
  have hqSpace : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ -
      (Module.finrank ℝ (PParabolic.Space n) : ℝ)⁻¹ := by
    simpa [PParabolic.Space] using hq
  let S : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) p.val
  let C₀ : ℝ≥0 := S * n
  let C : ℝ≥0 := C₀ + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro D hD u
  let μ := volume.restrict D
  let G : ℕ → ℝ≥0∞ := fun k =>
    ∑ i, eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q μ
  let L : ℝ≥0∞ :=
    ∑ i, eLpNorm (fun x => u.grad x i) p.q μ
  have hcoord (i : Fin n) : Tendsto
      (fun k => eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q μ)
        atTop (𝓝 (eLpNorm (fun x => u.grad x i) p.q μ)) := by
    apply Wiener.bgs1_tendsto_eLpNorm_of_tendsto_sub (inferInstance : Fact (1 ≤ p.q)).out
    · intro k
      exact ((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply
        continuous_const |>.aestronglyMeasurable
    · exact (u.gradMemLp i).aestronglyMeasurable
    · exact (u.gradMemLp i).eLpNorm_ne_top
    · exact u.tendsto_approx_grad i
  have hG : Tendsto G atTop (𝓝 L) := by
    simpa only [G, L] using tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
  have hbound (k : ℕ) :
      eLpNorm (u.approx k) (ENNReal.ofReal qval) μ ≤ (S : ℝ≥0∞) * G k := by
    have hsob := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := volume)
      ((u.approx_smooth k).of_le (by simp)) (u.approx_hasCompactSupport k) hr hrn hqSpace
    have hqcast : (q : ℝ≥0∞) = ENNReal.ofReal qval := by
      rw [ENNReal.coe_nnreal_eq]
      rfl
    have hrcast : (r : ℝ≥0∞) = p.q := by
      rw [ENNReal.coe_nnreal_eq, PParabolic.Exponent.q]
      rfl
    have hrReal : (r : ℝ) = p.val := rfl
    rw [hqcast, hrcast, hrReal] at hsob
    have hsob' : eLpNorm (u.approx k) (ENNReal.ofReal qval) volume ≤
        (S : ℝ≥0∞) * eLpNorm (fderiv ℝ (u.approx k)) p.q volume := by
      simpa only [S, ENNReal.coe_nnreal_eq] using hsob
    calc
      eLpNorm (u.approx k) (ENNReal.ofReal qval) μ ≤
          eLpNorm (u.approx k) (ENNReal.ofReal qval) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ (S : ℝ≥0∞) * eLpNorm (fderiv ℝ (u.approx k)) p.q volume := hsob'
      _ ≤ (S : ℝ≥0∞) * G k := by
        gcongr
        exact Wiener.bgs1_approx_fderiv_eLpNorm_le_sum p u k p.q
          (inferInstance : Fact (1 ≤ p.q)).out
  have htendMeasure : TendstoInMeasure μ u.approx atTop u.toFun :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr p.pos).ne' u.tendsto_approx
  have hlimit : Tendsto (fun k => (S : ℝ≥0∞) * G k) atTop
      (𝓝 ((S : ℝ≥0∞) * L)) :=
    ENNReal.Tendsto.const_mul hG (Or.inr ENNReal.coe_ne_top)
  have htarget : eLpNorm u.toFun (ENNReal.ofReal qval) μ ≤
      (S : ℝ≥0∞) * L := by
    by_contra h
    obtain ⟨b, hb, hbn⟩ := exists_between (lt_of_not_ge h)
    have hevent : ∀ᶠ k in atTop,
        eLpNorm (u.approx k) (ENNReal.ofReal qval) μ ≤ b := by
      filter_upwards [(tendsto_order.1 hlimit).2 b hb] with k hk
      exact (hbound k).trans hk.le
    exact (not_lt_of_ge (eLpNorm_le_of_tendstoInMeasure hevent htendMeasure
      (fun k => (u.approx_smooth k).continuous.aestronglyMeasurable))) hbn
  have hL : L ≤ (n : ℝ≥0∞) *
      eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ := by
    dsimp [L]
    calc
      _ ≤ ∑ i : Fin n, eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ :=
        Finset.sum_le_sum fun i _ => eLpNorm_mono (u.gradMemLp i).aestronglyMeasurable fun x =>
          PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (u.grad x)) i
      _ = (n : ℝ≥0∞) * eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have htarget' : eLpNorm u.toFun (ENNReal.ofReal qval) μ ≤
      ((C₀ : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ := by
    calc
      _ ≤ (S : ℝ≥0∞) * L := htarget
      _ ≤ (S : ℝ≥0∞) *
          ((n : ℝ≥0∞) * eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ) :=
        mul_le_mul' le_rfl hL
      _ = ((C₀ : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ := by
        simp only [C₀, S, ENNReal.coe_mul, ENNReal.coe_natCast]
        ac_rfl
  have hC₀ : ((C₀ : ℝ≥0) : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by
    exact_mod_cast (le_add_of_nonneg_right (zero_le_one : (0 : ℝ≥0) ≤ 1))
  have htarget'' : eLpNorm u.toFun (ENNReal.ofReal qval) μ ≤
      (C : ℝ≥0∞) * eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ :=
    htarget'.trans (mul_le_mul' hC₀ le_rfl)
  have hgradMem : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ :=
    MemLp.of_eval_piLp (fun i => u.gradMemLp i)
  have hRhsTop : (C : ℝ≥0∞) *
      eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hgradMem.eLpNorm_lt_top
  have hmem : MemLp u.toFun (ENNReal.ofReal qval) μ := by
    exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hqpos)).2
      (htarget''.trans_lt hRhsTop)
  refine ⟨?_, ?_⟩
  · simpa only [qval] using hmem
  · simpa only [qval] using htarget''

private theorem bgs1_spatial_interpolation
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p q d : ℝ) (hp : 0 < p) (hqp : p < q) (hd : 0 < d)
    (f : α → E) (g : α → F) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (B : ℝ≥0∞)
    (hSob : eLpNorm f (ENNReal.ofReal q) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (p + d * (1 - p / q)) ∂μ) ≤
      B ^ p * (∫⁻ x, ‖f x‖ₑ ^ d ∂μ) ^ (1 - p / q) *
        (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) := by
  have hq : 0 < q := hp.trans hqp
  have hθ : 0 ≤ 1 - p / q := sub_nonneg.mpr ((div_le_one hq).2 hqp.le)
  have hpow : p / q + (1 - p / q) = 1 := by ring
  have hfN : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.enorm
  have hH := ENNReal.lintegral_mul_norm_pow_le
    (hfN.pow_const q) (hfN.pow_const d)
    (div_nonneg hp.le hq.le) hθ hpow
  have hsplit (x : α) : ‖f x‖ₑ ^ (p + d * (1 - p / q)) =
      (‖f x‖ₑ ^ q) ^ (p / q) * (‖f x‖ₑ ^ d) ^ (1 - p / q) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have hcancel : q * (p / q) = p := by field_simp
    rw [hcancel, ENNReal.rpow_add_of_nonneg p (d * (1 - p / q)) hp.le (mul_nonneg hd.le hθ)]
  have hnormq : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (p / q) =
      eLpNorm f (ENNReal.ofReal q) μ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul]
    congr 1
    ring
  have hnormp : eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  calc
    (∫⁻ x, ‖f x‖ₑ ^ (p + d * (1 - p / q)) ∂μ) =
        ∫⁻ x, (‖f x‖ₑ ^ q) ^ (p / q) * (‖f x‖ₑ ^ d) ^ (1 - p / q) ∂μ := by
      apply lintegral_congr
      exact hsplit
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (p / q) *
        (∫⁻ x, ‖f x‖ₑ ^ d ∂μ) ^ (1 - p / q) := hH
    _ = eLpNorm f (ENNReal.ofReal q) μ ^ p *
        (∫⁻ x, ‖f x‖ₑ ^ d ∂μ) ^ (1 - p / q) := by rw [hnormq]
    _ ≤ (B * eLpNorm g (ENNReal.ofReal p) μ) ^ p *
        (∫⁻ x, ‖f x‖ₑ ^ d ∂μ) ^ (1 - p / q) := by
      exact mul_le_mul' (ENNReal.rpow_le_rpow hSob hp.le) le_rfl
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hnormp]; ring

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_zeroTrace_critical_parabolic_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ (d : ℝ), 0 < d →
      ∀ (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ) (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
      (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        f t =ᵐ[volume.restrict D] u.toFun ∧
        g t =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x)) →
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) ≠ ⊤ →
      essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν ≠ ⊤ →
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ))
        ∂volume.restrict D ∂ν) < ⊤ ∧
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ))
        ∂volume.restrict D ∂ν) ≤
        (C : ℝ≥0∞) * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^
            (p.val / (n : ℝ)) := by
  obtain ⟨Ccrit, hCcrit, hcritical⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_euclidean_zeroTrace_critical_constant hn p hpn
  let qval : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hden : 0 < (n : ℝ) - p.val := sub_pos.mpr hpn
  have hqpos : 0 < qval := div_pos (mul_pos hn0 p.pos) hden
  have hqp : p.val < qval := by
    dsimp [qval]
    apply (lt_div_iff₀ hden).2
    nlinarith [p.pos, hn0]
  have htheta : 1 - p.val / qval = p.val / (n : ℝ) := by
    dsimp [qval]
    field_simp [p.pos.ne', hn0.ne', hden.ne']
    ring
  have htheta_nonneg : 0 ≤ p.val / (n : ℝ) := div_nonneg p.pos.le hn0.le
  let C₀ : ℝ≥0 := Ccrit ^ p.val
  let C : ℝ≥0 := C₀ + 1
  have hC₀pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro D hD d hd ν f g hslices hEnergy hM
  let μ := volume.restrict D
  let M := essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂μ) ν
  have hExp : p.val + d * (1 - p.val / qval) =
      p.val + p.val * d / (n : ℝ) := by rw [htheta]; ring
  have htheta' : 0 ≤ 1 - p.val / qval := by rw [htheta]; exact htheta_nonneg
  have hcoef : ((Ccrit : ℝ≥0∞) ^ p.val) * M ^ (p.val / (n : ℝ)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.coe_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg htheta_nonneg hM
  have hpoint : ∀ᵐ t ∂ν,
      (∫⁻ x, ‖f t x‖ₑ ^ (p.val + d * (1 - p.val / qval)) ∂μ) ≤
        (((Ccrit : ℝ≥0∞) ^ p.val) * M ^ (p.val / (n : ℝ))) *
          (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) := by
    filter_upwards [hslices, ENNReal.ae_le_essSup
      (μ := ν) (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂μ)] with t hs ht
    obtain ⟨u, hfu, hgu⟩ := hs
    have hf : AEStronglyMeasurable (f t) μ := u.memLp.aestronglyMeasurable.congr hfu.symm
    have hsob : eLpNorm (f t) (ENNReal.ofReal qval) μ ≤
        (Ccrit : ℝ≥0∞) * eLpNorm (g t) (ENNReal.ofReal p.val) μ := by
      rw [eLpNorm_congr_ae hfu, eLpNorm_congr_ae hgu]
      exact (hcritical D hD u).2
    have hinterp := Wiener.bgs1_spatial_interpolation μ p.val qval d p.pos hqp hd
      (f t) (g t) hf
      (((MemLp.of_eval_piLp fun i => u.gradMemLp i).aestronglyMeasurable).congr hgu.symm)
      (Ccrit : ℝ≥0∞) hsob
    have hMpow : (∫⁻ x, ‖f t x‖ₑ ^ d ∂μ) ^ (1 - p.val / qval) ≤
        M ^ (p.val / (n : ℝ)) := by
      rw [← htheta]
      exact ENNReal.rpow_le_rpow ht htheta'
    calc
      _ ≤ ((Ccrit : ℝ≥0∞) ^ p.val) *
          (∫⁻ x, ‖f t x‖ₑ ^ d ∂μ) ^ (1 - p.val / qval) *
          (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) := hinterp
      _ ≤ ((Ccrit : ℝ≥0∞) ^ p.val) * M ^ (p.val / (n : ℝ)) *
          (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) := by
        exact mul_le_mul' (mul_le_mul' le_rfl hMpow) le_rfl
  have hglobal :
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂μ ∂ν) ≤
        ((Ccrit : ℝ≥0∞) ^ p.val) * M ^ (p.val / (n : ℝ)) *
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) := by
    have hcoef' : ((Ccrit : ℝ≥0∞) ^ p.val) * M ^ (p.val / (n : ℝ)) ≠ ⊤ := hcoef
    calc
      _ ≤ ∫⁻ t, (((Ccrit : ℝ≥0∞) ^ p.val) * M ^ (p.val / (n : ℝ))) *
          (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hpoint] with t ht
        simpa only [hExp] using ht
      _ = _ := by rw [lintegral_const_mul' _ _ hcoef']
  have hCdom : ((Ccrit : ℝ≥0∞) ^ p.val) ≤ (C : ℝ≥0∞) := by
    rw [← ENNReal.coe_rpow_of_nonneg _ p.pos.le]
    exact_mod_cast (le_add_of_nonneg_right (zero_le_one : (0 : ℝ≥0) ≤ 1))
  have hineq :
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂μ ∂ν) ≤
        (C : ℝ≥0∞) * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) * M ^ (p.val / (n : ℝ)) := by
    calc
      _ ≤ ((Ccrit : ℝ≥0∞) ^ p.val) * M ^ (p.val / (n : ℝ)) *
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) := hglobal
      _ = ((Ccrit : ℝ≥0∞) ^ p.val) *
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) * M ^ (p.val / (n : ℝ)) := by ac_rfl
      _ ≤ (C : ℝ≥0∞) * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) * M ^
          (p.val / (n : ℝ)) := by gcongr
  have henergy : (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) < ⊤ := lt_top_iff_ne_top.mpr hEnergy
  have hM' : M ≠ ⊤ := by dsimp [M, μ]; exact hM
  have hboundTop : (C : ℝ≥0∞) *
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂μ ∂ν) * M ^ (p.val / (n : ℝ)) < ⊤ := by
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top henergy
    · exact ENNReal.rpow_lt_top_of_nonneg htheta_nonneg hM'
  refine ⟨hineq.trans_lt hboundTop, ?_⟩
  simpa only [M, μ] using hineq

end Wiener
