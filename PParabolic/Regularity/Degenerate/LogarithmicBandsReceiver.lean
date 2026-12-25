/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import PParabolic.FunctionSpaces.Sobolev.Poincare.BallZeroSetL1
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Degenerate.IntrinsicOneStepReduction
import PParabolic.Equation.Evolution.TruncationDissipativity
import PParabolic.Regularity.Moser.Degenerate.Estimate
import PParabolic.Equation.Scaling.Physical
import PParabolic.Regularity.Singular.Mass.LocalCover
import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Degenerate
private def br2Clock (a t : ℝ) : ℝ := (Real.exp (a*t)-1)/a
private theorem br2Clock_hasDerivAt {a t : ℝ} (ha : 0 < a) :
    HasDerivAt (br2Clock a) (Real.exp (a*t)) t := by
  change HasDerivAt (fun s : ℝ => (Real.exp (a*s)-1)/a) (Real.exp (a*t)) t
  have hlin : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  have hexp := (Real.hasDerivAt_exp (a*t)).comp t hlin
  have hsub := hexp.sub_const 1
  have hdiv := hsub.div_const a
  simpa only [br2Clock, Function.comp_apply, mul_div_cancel_right₀ _ ha.ne'] using hdiv
private theorem br2Clock_strictMono {a : ℝ} (ha : 0 < a) :
    StrictMono (br2Clock a) := by
  intro x y hxy
  dsimp only [br2Clock]
  rw [div_lt_div_iff_of_pos_right ha]
  exact sub_lt_sub_right (Real.exp_strictMono (mul_lt_mul_of_pos_left hxy ha)) _
private theorem br2Clock_leftInverse {a t : ℝ} (ha : 0 < a) :
    Real.log (1+a*br2Clock a t)/a = t := by
  have harg : 1+a*br2Clock a t = Real.exp (a*t) := by
    dsimp [br2Clock]
    field_simp [ha.ne']
    ring
  rw [harg, Real.log_exp]
  field_simp [ha.ne']
private theorem br2Clock_preimage_Ioo {a b : ℝ} (ha : 0 < a) :
    br2Clock a ⁻¹' Ioo 0 (br2Clock a b) = Ioo 0 b := by
  ext t
  simp only [Set.mem_preimage, Set.mem_Ioo]
  constructor
  · rintro ⟨h0, htb⟩
    constructor
    · by_contra ht
      have ht0 : t ≤ 0 := le_of_not_gt ht
      have hm := (br2Clock_strictMono ha).monotone ht0
      have hzero : br2Clock a 0 = 0 := by simp [br2Clock]
      rw [hzero] at hm
      linarith
    · by_contra htb'
      have hbt : b ≤ t := le_of_not_gt htb'
      have hm := (br2Clock_strictMono ha).monotone hbt
      linarith
  · intro ht
    constructor
    · have hzero : br2Clock a 0 = 0 := by simp [br2Clock]
      rw [← hzero]
      exact (br2Clock_strictMono ha) ht.1
    · exact (br2Clock_strictMono ha) ht.2
private theorem br2_intrinsic_clock_derivative_balance {p : PParabolic.Exponent}
    {N c κ t : ℝ} (hN : 0 < N) (hc : 0 < c) :
    N^(2-p.val)*c^(2-p.val)*Real.exp (κ*(p.val-2)*c^(2-p.val)*t) =
      (c⁻¹*N⁻¹*Real.exp (κ*c^(2-p.val)*t))^(p.val-2) := by
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hNi : 0 ≤ N⁻¹ := (inv_pos.mpr hN).le
  have he : 0 < Real.exp (κ*c^(2-p.val)*t) := Real.exp_pos _
  rw [Real.mul_rpow (mul_nonneg hci hNi) he.le,
    Real.mul_rpow hci hNi, Real.inv_rpow hc.le, Real.inv_rpow hN.le,
    ← Real.exp_mul]
  have hneg : -(p.val-2) = 2-p.val := by ring
  rw [← Real.rpow_neg hc.le (p.val-2), ← Real.rpow_neg hN.le (p.val-2), ← hneg]
  congr 1 <;> ring_nf
private theorem br2_intrinsic_q_hasDerivAt {p : PParabolic.Exponent}
    {N c κ t : ℝ} (hN : 0 < N) (hc : 0 < c) (hκ : 0 < κ)
    (hp : 2 < p.val) :
    HasDerivAt (fun s => N^(2-p.val)*br2Clock (κ*(p.val-2))
      (c^(2-p.val)*s))
      ((c⁻¹*N⁻¹*Real.exp (κ*c^(2-p.val)*t))^(p.val-2)) t := by
  let a := κ*(p.val-2)
  let d := c^(2-p.val)
  let L := N^(2-p.val)
  have ha : 0 < a := mul_pos hκ (sub_pos.mpr hp)
  have hd : 0 < d := Real.rpow_pos_of_pos hc _
  have hlin : HasDerivAt (fun s : ℝ => d*s) d t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul d
  have hcomp := (br2Clock_hasDerivAt (a := a) (t := d*t) ha).comp t hlin
  have hscaled := hcomp.const_mul L
  have hbalance := br2_intrinsic_clock_derivative_balance
    (p := p) (N := N) (c := c) (κ := κ) (t := t) hN hc
  change HasDerivAt (fun s => L*br2Clock a (d*s)) _ t at hscaled
  convert hscaled using 1
  have hexp : a*(d*t) = κ*(p.val-2)*c^(2-p.val)*t := by
    dsimp only [a,d]
    ring
  calc
    _ = N^(2-p.val)*c^(2-p.val)*Real.exp (κ*(p.val-2)*c^(2-p.val)*t) := hbalance.symm
    _ = L*(Real.exp (a*(d*t))*d) := by
      rw [hexp]
      dsimp only [L]
      ring
private theorem br2_raw_affine_transport {n : ℕ} (p : PParabolic.Exponent) (N : ℝ)
    (hN : 0 < N) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p
      ((fun z : PParabolic.Space n × ℝ => (z.1,N^(2-p.val)*z.2)) ⁻¹' U)
      (fun z => u (z.1,N^(2-p.val)*z.2)/N)
      (fun z => N⁻¹ • G (z.1,N^(2-p.val)*z.2)) := by
  let L := N^(2-p.val)
  have hL : 0 < L := Real.rpow_pos_of_pos hN _
  have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.raw_supersolution_time_dilation p N L hN hL
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance p.val N hN) U u G hu
  simpa only [L] using h


private theorem br_deriv_cappedBand {lo hi r : ℝ} (hlohi : lo < hi)
    (hrlo : r ≠ lo) (hrhi : r ≠ hi) :
    deriv (fun s : ℝ => min (max (hi-s) 0) (hi-lo)) r =
      if lo < r ∧ r < hi then -1 else 0 := by
  rcases lt_or_gt_of_ne hrlo with hr | hr
  · have hlocal : (fun s : ℝ => min (max (hi-s) 0) (hi-lo)) =ᶠ[𝓝 r]
        (fun _ => hi-lo) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      change s < lo at hs
      have hnonneg : 0 ≤ hi-s := by linarith
      have hcap : hi-lo ≤ hi-s := by linarith
      simp [max_eq_left hnonneg, min_eq_right hcap]
    rw [hlocal.deriv_eq, deriv_const]
    have hnot : ¬ (lo < r ∧ r < hi) := by
      rintro ⟨hlt, _⟩
      exact (not_lt_of_gt hr) hlt
    simp [hnot]
  · rcases lt_or_gt_of_ne hrhi with hr' | hr'
    · have hlocal : (fun s : ℝ => min (max (hi-s) 0) (hi-lo)) =ᶠ[𝓝 r]
          (fun s => hi-s) := by
        filter_upwards [Ioo_mem_nhds hr hr'] with s hs
        change lo < s ∧ s < hi at hs
        have hnonneg : 0 ≤ hi-s := by linarith
        have hcap : hi-s ≤ hi-lo := by linarith
        simp [max_eq_left hnonneg, min_eq_left hcap]
      have hderiv : deriv (fun s : ℝ => hi-s) r = -1 :=
        ((hasDerivAt_id r).const_sub hi).deriv
      rw [hlocal.deriv_eq, hderiv]
      simp [hr, hr']
    · have hlocal : (fun s : ℝ => min (max (hi-s) 0) (hi-lo)) =ᶠ[𝓝 r]
          (fun _ => 0) := by
        filter_upwards [Ioi_mem_nhds hr'] with s hs
        change hi < s at hs
        have hnonpos : hi-s ≤ 0 := by linarith
        simp [max_eq_right hnonpos, min_eq_left (sub_pos.mpr hlohi).le]
      rw [hlocal.deriv_eq, deriv_const]
      have hnot : ¬ (lo < r ∧ r < hi) := by
        rintro ⟨_, hlt⟩
        exact (not_lt_of_gt hr') hlt
      simp [hnot]

private theorem br_cappedBand_hasWeakGradientOn {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.W1pFunction D p.q) {lo hi : ℝ} (hlohi : lo < hi) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => min (max (hi-w x) 0) (hi-lo))
      (fun x i => if lo < w x ∧ w x < hi then -w.grad x i else 0) := by
  let F : ℝ → ℝ := fun r => min (max (hi-r) 0) (hi-lo)
  have hlin : LipschitzWith 1 (fun r : ℝ => hi-r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, id_eq] using
      (LipschitzWith.id.dist_le_mul x y)
  have hF : LipschitzWith 1 F := (hlin.max_const 0).min_const (hi-lo)
  have hcomp := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hb p w F 1 hF
  have hzeroLo := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w
    {lo} (measure_singleton lo)
  have hzeroHi := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w
    {hi} (measure_singleton hi)
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hcomp) EventuallyEq.rfl)
  intro i
  filter_upwards [hzeroLo, hzeroHi] with x hxlo hxhi
  by_cases hxl : w x = lo
  · have hz := hxlo (by simpa only [mem_singleton_iff] using hxl)
    simp [F, hxl, hz]
  · by_cases hxh : w x = hi
    · have hz := hxhi (by simpa only [mem_singleton_iff] using hxh)
      simp [F, hxh, hz]
    · have hd := br_deriv_cappedBand hlohi hxl hxh
      rw [hd]
      by_cases hband : lo < w x ∧ w x < hi <;> simp [hband]

private theorem br_W11_zero_set_poincare_constant (n : ℕ) (hn : 2 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧
      ∀ (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n) (ν : ℝ),
        MemLp f 1 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) →
        MemLp g 1 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) →
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) f (fun x => (g x).toVec) →
        0 < ν → ν ≤ 1 →
        ∀ Z : Set (PParabolic.Space n), MeasurableSet Z → Z ⊆ PParabolic.euclideanBall 3 →
          (volume Z).toReal ≥ ν*(volume (PParabolic.euclideanBall (n := n) 3)).toReal →
          (∀ᵐ x ∂volume.restrict Z, f x = 0) →
          (∫ x in PParabolic.euclideanBall (n := n) 3, |f x|) ≤
            (Cn/ν)*(∫ x in PParabolic.euclideanBall (n := n) 3, ‖g x‖) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨C0, hC0, _, hzero⟩ := PParabolic.FunctionSpaces.Internal.exists_ball_mean_and_zero_set_poincare_l1 n hn1
  refine ⟨6*C0, by positivity, ?_⟩
  intro f g ν hf hg hgrad hν hν1 Z hZm hZsub hZvol hzeroAE
  let D : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.Internal.poincareBall 0 3
  have hball : D = PParabolic.euclideanBall (n := n) 3 := by
    ext x
    change ‖PParabolic.HilbertVec.ofVec (x-0)‖ < 3 ↔ PParabolic.spatialLength x < 3
    rw [sub_zero, PParabolic.Analysis.spatialLength_eq_norm]
  let w : PParabolic.FunctionSpaces.Internal.W11Function D :=
    { toFun := f
      grad := fun x => (g x).toVec
      memLp := by simpa only [D, hball] using hf
      gradMemLp := fun i => by
        simpa only [D, hball] using (hg.eval_piLp i)
      hasWeakGradient := by simpa only [D, hball] using hgrad }
  have hZvol' : (volume Z).toReal ≥ ν*(volume D).toReal := by
    simpa only [hball] using hZvol
  have hp := hzero 0 3 (by norm_num) ν hν hν1 w Z hZm
    (by simpa only [D, hball] using hZsub) hZvol' hzeroAE
  have hp' : (∫ x in PParabolic.euclideanBall (n := n) 3, |f x|) ≤
      (2*C0/ν)*3*(∫ x in PParabolic.euclideanBall (n := n) 3, ‖g x‖) := by
    simpa only [D, hball] using hp
  calc
    _ ≤ (2*C0/ν)*3*(∫ x in PParabolic.euclideanBall (n := n) 3, ‖g x‖) := hp'
    _ = (6*C0/ν)*(∫ x in PParabolic.euclideanBall (n := n) 3, ‖g x‖) := by ring

private theorem br_W11_zero_set_poincare_lintegral (n : ℕ) (hn : 2 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧
      ∀ (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n) (ν : ℝ),
        MemLp f 1 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) →
        MemLp g 1 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) →
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) f (fun x => (g x).toVec) →
        0 < ν → ν ≤ 1 →
        ∀ Z : Set (PParabolic.Space n), MeasurableSet Z → Z ⊆ PParabolic.euclideanBall 3 →
          (volume Z).toReal ≥ ν*(volume (PParabolic.euclideanBall (n := n) 3)).toReal →
          (∀ᵐ x ∂volume.restrict Z, f x = 0) →
          (∫⁻ x in PParabolic.euclideanBall (n := n) 3, ENNReal.ofReal |f x|) ≤
            ENNReal.ofReal (Cn/ν)*
              (∫⁻ x in PParabolic.euclideanBall (n := n) 3, ENNReal.ofReal ‖g x‖) := by
  obtain ⟨Cn, hCn, hPoincare⟩ := br_W11_zero_set_poincare_constant n hn
  refine ⟨Cn, hCn, ?_⟩
  intro f g ν hf hg hgrad hν hν1 Z hZm hZsub hZvol hzero
  let μ := volume.restrict (PParabolic.euclideanBall (n := n) 3)
  have hfi : Integrable f μ := memLp_one_iff_integrable.mp hf
  have hgi : Integrable g μ := memLp_one_iff_integrable.mp hg
  have hfabs : Integrable (fun x => |f x|) μ := hfi.abs
  have hgnorm : Integrable (fun x => ‖g x‖) μ := hgi.norm
  have hf0 : ∀ᵐ x ∂μ, 0 ≤ |f x| := ae_of_all _ (fun x => abs_nonneg _)
  have hg0 : ∀ᵐ x ∂μ, 0 ≤ ‖g x‖ := ae_of_all _ (fun x => norm_nonneg _)
  have hreal := hPoincare f g ν hf hg hgrad hν hν1 Z hZm hZsub hZvol hzero
  have hreal0 : 0 ≤ (∫ x in PParabolic.euclideanBall (n := n) 3, ‖g x‖) :=
    integral_nonneg (fun _ => norm_nonneg _)
  have hcoef : 0 ≤ Cn/ν := (div_pos hCn hν).le
  have hext := ENNReal.ofReal_le_ofReal hreal
  rw [ofReal_integral_eq_lintegral_ofReal hfabs hf0,
    ENNReal.ofReal_mul hcoef,
    ofReal_integral_eq_lintegral_ofReal hgnorm hg0] at hext
  exact hext

private theorem br_cappedBand_slice_W11 {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {W : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b W G) {lo hi : ℝ} (hlohi : lo < hi)
    (hhi1 : hi ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemLp (fun x => min (max (hi-W (x,t)) 0) (hi-lo)) 1 (volume.restrict D) ∧
      MemLp (fun x => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0)
        1 (volume.restrict D) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => min (max (hi-W (x,t)) 0) (hi-lo))
        (fun x => ((if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0).toVec)) ∧
      (∀ x, 1 ≤ W (x,t) → min (max (hi-W (x,t)) 0) (hi-lo) = 0) ∧
      (∀ x, W (x,t) ≤ lo → min (max (hi-W (x,t)) 0) (hi-lo) = hi-lo) := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t hWt hGt hweak
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => W (x,t)
      grad := fun x i => G (x,t) i
      memLp := hWt
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := hweak }
  have hcapGrad := br_cappedBand_hasWeakGradientOn hD hb w hlohi
  have hmask : NullMeasurableSet {x | lo < W (x,t) ∧ W (x,t) < hi} μ :=
    (nullMeasurableSet_lt aemeasurable_const hWt.aestronglyMeasurable.aemeasurable).inter
      (nullMeasurableSet_lt hWt.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hgmeas : AEStronglyMeasurable
      (fun x => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0) μ := by
    apply (hGt.aestronglyMeasurable.neg.indicator₀ hmask).congr
    filter_upwards with x
    by_cases hx : lo < W (x,t) ∧ W (x,t) < hi
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  have hgq : MemLp
      (fun x => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0) p.q μ := by
    apply hGt.norm.mono' hgmeas
    filter_upwards with x
    split_ifs
    · exact (norm_neg _).le
    · simpa only [norm_zero] using norm_nonneg (G (x,t))
  have hgm : MemLp
      (fun x => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0) 1 μ :=
    hgq.mono_exponent (show 1 ≤ p.q from Fact.out)
  let f : PParabolic.Space n → ℝ := fun x => min (max (hi-W (x,t)) 0) (hi-lo)
  have hfmeas : AEStronglyMeasurable f μ := by
    have hlin : Continuous (fun r : ℝ => hi-r) := continuous_const.sub continuous_id
    have hcont : Continuous (fun r : ℝ => min (max (hi-r) 0) (hi-lo)) := by
      simpa [Function.comp_def, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, min_comm] using
        (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz (hi-lo)).continuous.comp hlin
    exact (hcont.comp_aestronglyMeasurable hWt.aestronglyMeasurable).congr (by
      filter_upwards with x
      rfl)
  have hfmq : MemLp f p.q μ := by
    apply MemLp.of_bound hfmeas (hi-lo)
    filter_upwards with x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (le_min (le_max_right _ _) (sub_nonneg.mpr hlohi.le))]
    exact min_le_right _ _
  have hfm : MemLp f 1 μ := hfmq.mono_exponent (show 1 ≤ p.q from Fact.out)
  have hgrad' : PParabolic.FunctionSpaces.HasWeakGradientOn D f
      (fun x => ((if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0).toVec)) := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hcapGrad) EventuallyEq.rfl)
    intro i
    filter_upwards with x
    by_cases hx : lo < W (x,t) ∧ W (x,t) < hi <;> simp [w, hx]
  have hzero : ∀ x, 1 ≤ W (x,t) → f x = 0 := by
    intro x hx
    dsimp [f]
    rw [max_eq_right (sub_nonpos.mpr (by linarith)), min_eq_left (sub_nonneg.mpr hlohi.le)]
  have hsat : ∀ x, W (x,t) ≤ lo → f x = hi-lo := by
    intro x hx
    dsimp [f]
    rw [max_eq_left (sub_nonneg.mpr (by linarith)), min_eq_right (by linarith)]
  exact ⟨hfm, hgm, hgrad', hzero, hsat⟩

private theorem br_raw_positive_part_local_subsolution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {Z : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : IsOpen U) (hD : IsOpen D) (hc : IsCompact (closure D))
    (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (hZ : PParabolic.IsWeakSupersolutionWith p U Z G)
    (hZnon : ∀ᵐ y ∂volume.restrict U, 0 ≤ Z y) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b
      (fun y => 2-min (Z y) 1)
      (fun y => if Z y < 1 then -G y else 0) ∧
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      1 ≤ 2-min (Z y) 1 ∧ 2-min (Z y) 1 ≤ 2 := by
  have hmin := PParabolic.IsWeakSupersolutionWith.min_const hU hZ 1
  have hsub := hmin.neg_local_subsolution D hD hc a b hab hQ
  have hadd := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const (h := hsub) 2)
  have hlocal : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b
      (fun y => 2-min (Z y) 1)
      (fun y => if Z y < 1 then -G y else 0) := by
    simpa only [sub_eq_add_neg, add_comm, neg_ite, neg_zero] using hadd
  have hcylinder : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    intro y hy
    exact hQ ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono_set (volume.prod volume) hcylinder
  have hnon : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ Z y :=
    ae_mono hmeasure hZnon
  refine ⟨hlocal, ?_⟩
  filter_upwards [hnon] with y hy
  have hm0 : 0 ≤ min (Z y) 1 := le_min hy (by norm_num)
  have hm1 : min (Z y) 1 ≤ 1 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

private def brDyadicLevel (j : ℕ) : ℝ := (2 : ℝ)^(-(j : ℝ))

private theorem brDyadicLevel_antitone {i j : ℕ} (hij : i ≤ j) :
    brDyadicLevel j ≤ brDyadicLevel i := by
  unfold brDyadicLevel
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  exact neg_le_neg (by exact_mod_cast hij)

private theorem brDyadic_bands_pairwise {α : Type*} (A : Set α) (W : α → ℝ)
    (M : ℕ) :
    Pairwise (fun i j : Fin M => Disjoint
      {z | z ∈ A ∧ brDyadicLevel (i.val+1) < W z ∧ W z < brDyadicLevel i.val}
      {z | z ∈ A ∧ brDyadicLevel (j.val+1) < W z ∧ W z < brDyadicLevel j.val}) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  have hv : i.val ≠ j.val := by
    intro h
    exact hij (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h | h
  · have hlevel := brDyadicLevel_antitone (i := i.val+1) (j := j.val)
      (Nat.succ_le_iff.mpr h)
    exact (not_lt_of_ge hlevel) (hi.2.1.trans hj.2.2)
  · have hlevel := brDyadicLevel_antitone (i := j.val+1) (j := i.val)
      (Nat.succ_le_iff.mpr h)
    exact (not_lt_of_ge hlevel) (hj.2.1.trans hi.2.2)
private theorem br2_ennreal_volume_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (B Z : Set α) (ν : ℝ)
    (hZB : Z ⊆ B) (hBfinite : μ B < ⊤) (hν : 0 ≤ ν)
    (hvol : ENNReal.ofReal ν * μ B ≤ μ Z) :
    ν * (μ B).toReal ≤ (μ Z).toReal := by
  have hZfinite : μ Z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hZB) hBfinite)
  have hreal := ENNReal.toReal_mono hZfinite hvol
  rw [ENNReal.toReal_ofReal_mul _ _ hν] at hreal
  exact hreal

private theorem br2_level_energy_absorb {k p T : ℝ} (hk : 0 < k)
    (hT : k^(2-p) ≤ T) : k^2 ≤ k^p*T := by
  have hkp : 0 ≤ k^p := Real.rpow_nonneg hk.le _
  calc
    k^2 = k^(2:ℝ) := (Real.rpow_natCast k 2).symm
    _ = k^p*k^(2-p) := by
      rw [← Real.rpow_add hk]
      congr 1
      ring
    _ ≤ k^p*T := mul_le_mul_of_nonneg_left hT hkp

private theorem br3_choose_M0 {p : PParabolic.Exponent} {C Cvol η : ℝ}
    (hp : 2 < p.val) (hη : 0 < η) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      C*(M:ℝ)^(-(p.val-1)/p.val)*Cvol ≤ η := by
  let α : ℝ := (p.val-1)/p.val
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos (by linarith) p.pos
  have hlim0 : Tendsto (fun M : ℕ => (M:ℝ)^(-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun M : ℕ => C*(M:ℝ)^(-α)*Cvol) atTop (𝓝 0) := by
    have h := hlim0.const_mul (C*Cvol)
    convert h using 1 <;> ext M <;> simp [mul_assoc, mul_comm, mul_left_comm]
  have hev := hlim.eventually (Iio_mem_nhds hη)
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 hev
  refine ⟨M0, ?_⟩
  intro M hM
  have hlt := hM0 M hM
  have hαeq : -α=-(p.val-1)/p.val := by dsimp [α]; ring
  rw [← hαeq]
  exact le_of_lt hlt

private theorem br3_transport_window_alignment {p : PParabolic.Exponent}
    {N c κ cp δ T : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hκ : 0 < κ) (hp : 2 < p.val) :
    let Qκ := fun r : ℝ => (Real.exp (κ*(p.val-2)*r)-1)/(κ*(p.val-2))
    let S0 := cp*δ^(p.val+1)
    let TD := S0+Qκ (c^(2-p.val)*7*T/2)
    let S := N^(2-p.val)*S0
    let H := N^(2-p.val)*TD
    let Θ := fun t : ℝ => Real.log
      (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ =>
      (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let b := Θ (H-S)
    (∀ s : ℝ, Θ (q s)=s) →
      b=c^(2-p.val)*7*T/2 ∧ c^(p.val-2)*b=7*T/2 := by
  intro Qκ S0 TD S H Θ q b hinverse
  have hNpow : N^(2-p.val)=(N^(p.val-2))⁻¹ := by
    rw [show 2-p.val=-(p.val-2) by ring, Real.rpow_neg hN.le]
  have ha : κ*(p.val-2) ≠ 0 := ne_of_gt (mul_pos hκ (sub_pos.mpr hp))
  have hb : N^(p.val-2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  have hq (s : ℝ) : q s=N^(2-p.val)*Qκ s := by
    dsimp only [q, Qκ]
    rw [hNpow]
    field_simp [ha, hb]
  have hs : 0 < c^(2-p.val) := Real.rpow_pos_of_pos hc _
  have hclock_arg : H-S=q (c^(2-p.val)*7*T/2) := by
    change N^(2-p.val)*(S0+Qκ (c^(2-p.val)*7*T/2)) -
      N^(2-p.val)*S0 = q (c^(2-p.val)*7*T/2)
    rw [hq]
    ring
  have hbval : b=c^(2-p.val)*7*T/2 := by
    dsimp only [b]
    rw [hclock_arg]
    exact hinverse _
  have hcpow : c^(p.val-2)*c^(2-p.val)=1 := by
    rw [← Real.rpow_add hc]
    rw [show (p.val-2)+(2-p.val)=0 by ring, Real.rpow_zero]
  refine ⟨hbval, ?_⟩
  rw [hbval]
  calc
    c^(p.val-2)*(c^(2-p.val)*7*T/2) =
        (c^(p.val-2)*c^(2-p.val))*(7*T/2) := by ring
    _ = 7*T/2 := by rw [hcpow, one_mul]

private theorem br3_inverse_clock_interval_placement {p : PParabolic.Exponent}
    {N c κ S0 TD T : ℝ} (hN : 0 < N)
    (hTD : TD=S0+(Real.exp (κ*(p.val-2)*(c^(2-p.val)*7*T/2))-1)/
      (κ*(p.val-2)))
    (hLow2 : S0+(Real.exp (κ*(p.val-2)*(c^(2-p.val)*3*T))-1)/
      (κ*(p.val-2)) ≤ TD/2)
    (hLow4 : S0+(Real.exp (κ*(p.val-2)*(c^(2-p.val)*3*T))-1)/
      (κ*(p.val-2)) ≤ TD/4) :
    let Qκ := fun r : ℝ => (Real.exp (κ*(p.val-2)*r)-1)/(κ*(p.val-2))
    let S := N^(2-p.val)*S0
    (Ioo (N^(2-p.val)*TD/2) (N^(2-p.val)*TD) ⊆
      Ioo (S+N^(2-p.val)*Qκ (c^(2-p.val)*3*T))
        (S+N^(2-p.val)*Qκ (c^(2-p.val)*7*T/2))) ∧
    (Ioo (N^(2-p.val)*TD/4) (N^(2-p.val)*TD) ⊆
      Ioo (S+N^(2-p.val)*Qκ (c^(2-p.val)*3*T))
        (S+N^(2-p.val)*Qκ (c^(2-p.val)*7*T/2))) := by
  intro Qκ S
  have hNpow : 0 < N^(2-p.val) := Real.rpow_pos_of_pos hN _
  have hLow2' : S+N^(2-p.val)*Qκ (c^(2-p.val)*3*T) ≤ N^(2-p.val)*TD/2 := by
    dsimp only [S, Qκ]
    have h := mul_le_mul_of_nonneg_left hLow2 hNpow.le
    nlinarith
  have hLow4' : S+N^(2-p.val)*Qκ (c^(2-p.val)*3*T) ≤ N^(2-p.val)*TD/4 := by
    dsimp only [S, Qκ]
    have h := mul_le_mul_of_nonneg_left hLow4 hNpow.le
    nlinarith
  have hUpper : S+N^(2-p.val)*Qκ (c^(2-p.val)*7*T/2)=N^(2-p.val)*TD := by
    dsimp only [S, Qκ]
    rw [hTD]
    ring
  constructor
  · intro t ht
    change N^(2-p.val)*TD/2 < t ∧ t < N^(2-p.val)*TD at ht
    change S+N^(2-p.val)*Qκ (c^(2-p.val)*3*T) < t ∧
      t < S+N^(2-p.val)*Qκ (c^(2-p.val)*7*T/2)
    constructor <;> linarith [hLow2', hUpper]
  · intro t ht
    change N^(2-p.val)*TD/4 < t ∧ t < N^(2-p.val)*TD at ht
    change S+N^(2-p.val)*Qκ (c^(2-p.val)*3*T) < t ∧
      t < S+N^(2-p.val)*Qκ (c^(2-p.val)*7*T/2)
    constructor <;> linarith [hLow4', hUpper]

private theorem br3_terminal_pointwise_transfer {n : ℕ} {p : PParabolic.Exponent}
    {N c κ cp δ : ℝ} (hN : 0 < N) (hc : 0 < c)
    (u : PParabolic.Space n × ℝ → ℝ) (x : PParabolic.Space n) (σ : ℝ) :
    let Qκ := fun r : ℝ => (Real.exp (κ*(p.val-2)*r)-1)/(κ*(p.val-2))
    let S := N^(2-p.val)*(cp*δ^(p.val+1))
    let V := fun z : PParabolic.Space n × ℝ =>
      N⁻¹*Real.exp (κ*z.2)*u (z.1,S+N^(2-p.val)*Qκ z.2)
    let W := fun z : PParabolic.Space n × ℝ => c⁻¹*V (z.1,c^(2-p.val)*z.2)
    u (x,S+N^(2-p.val)*Qκ (c^(2-p.val)*σ)) =
      N*c*Real.exp (-κ*c^(2-p.val)*σ)*W (x,σ) := by
  intro Qκ S V W
  dsimp only [W, V]
  let E : ℝ := κ*c^(2-p.val)*σ
  have hEarg : -κ*c^(2-p.val)*σ=-E := by dsimp [E]; ring
  have hEpos : κ*(c^(2-p.val)*σ)=E := by dsimp [E]; ring
  rw [hEarg, hEpos]
  have hexp : Real.exp (-E)*Real.exp E=1 := by
    rw [← Real.exp_add]
    simp [E]
  change u (x,S+N^(2-p.val)*Qκ (c^(2-p.val)*σ)) =
    N*c*Real.exp (-E)*(c⁻¹*(N⁻¹*Real.exp E*
      u (x,S+N^(2-p.val)*Qκ (c^(2-p.val)*σ))))
  symm
  calc
    N*c*Real.exp (-E)*(c⁻¹*(N⁻¹*Real.exp E*
        u (x,S+N^(2-p.val)*Qκ (c^(2-p.val)*σ)))) =
      (N*c*c⁻¹*N⁻¹)*(Real.exp (-E)*Real.exp E)*
        u (x,S+N^(2-p.val)*Qκ (c^(2-p.val)*σ)) := by ring
    _ = u (x,S+N^(2-p.val)*Qκ (c^(2-p.val)*σ)) := by
      rw [hexp]
      field_simp [hN.ne', hc.ne']

private theorem br3_transport_source_margin {p : PParabolic.Exponent}
    {N cp δ c κ T : ℝ} (hN : 0 < N) (hc : 0 < c) (hκ : 0 < κ) (hT : 0 < T) (hp : 2 < p.val) :
    let Qκ := fun r : ℝ => (Real.exp (κ*(p.val-2)*r)-1)/(κ*(p.val-2))
    let S0 := cp*δ^(p.val+1)
    let TD := S0+Qκ (c^(2-p.val)*7*T/2)
    let S := N^(2-p.val)*S0
    let H := N^(2-p.val)*TD
    S < H := by
  intro Qκ S0 TD S H
  have ha : 0 < κ*(p.val-2) := mul_pos hκ (sub_pos.mpr hp)
  have hx : 0 < c^(2-p.val)*7*T/2 := by positivity
  have hQ : 0 < Qκ (c^(2-p.val)*7*T/2) := by
    dsimp only [Qκ]
    apply div_pos
    · have harg : 0 < κ*(p.val-2)*(c^(2-p.val)*7*T/2) := mul_pos ha hx
      have hexp : Real.exp 0 < Real.exp (κ*(p.val-2)*(c^(2-p.val)*7*T/2)) :=
        Real.exp_strictMono harg
      have hexp' : 1 < Real.exp (κ*(p.val-2)*(c^(2-p.val)*7*T/2)) := by
        simpa only [Real.exp_zero] using hexp
      linarith
    · exact ha
  have hNp : 0 < N^(2-p.val) := Real.rpow_pos_of_pos hN _
  dsimp only [S,H,TD,S0]
  nlinarith [mul_pos hNp hQ]

private theorem exists_band_caccioppoli_distribution (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
      ∀ a b c : ℝ, a < b → c < b → closure D ×ˢ Icc a b ⊆ U →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y) →
      ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : NNReal), LipschitzWith L zeta →
      (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      tsupport (fun y => zeta y^p.val*θ y.2) ⊆ PParabolic.spaceTimeCylinder D a c →
      ∀ k : ℝ, 0 < k →
      let P := fun y => (max (k-u y) 0)^2*zeta y^p.val*deriv θ y.2
      let T := fun y => (max (k-u y) 0)^2*(θ y.2*p.val*zeta y^(p.val-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
      let S := fun y => (max (k-u y) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2
      let A := fun y => zeta y^p.val*θ y.2*
        ‖if u y < k then -G y else 0‖^p.val
      Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
        (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
        C*(∫ y, S y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_capped_flux_absorption_constant p p.val le_rfl
  refine ⟨2*C,mul_pos (by norm_num) hC,?_⟩
  intro n U u G hu D hD hc a b c hab hcb hQ hnon zeta L hζ hζ01 θ hθ hcθ hθ01 hs k hk
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let η := fun y => zeta y^p.val*θ y.2
  let M := 2*k
  have hM : 0 < M := mul_pos (by norm_num) hk
  have hb : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD hc a b hab hQ
  obtain ⟨⟨Lη,hLη⟩,hη01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_lipschitz hζ hζ01 p.one_lt.le θ hθ hcθ hθ01
  have hcη : HasCompactSupport η :=
    (hc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (hs.trans (Set.prod_mono subset_closure Ioo_subset_Icc_self))
  obtain ⟨hIsT,hIA,hIsX,hsign⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution (hu := hu) D hD hc a b hab hQ k M hM c hcb
    η Lη hLη hcη hs hη01)
  let P := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^p.val*deriv θ y.2
  let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(θ y.2*p.val*zeta y^(p.val-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
  let A := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*η y
  let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*(θ y.2*p.val*zeta y^(p.val-1))*
    inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
  let S := fun y => (max (k-u y) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2
  obtain ⟨hP,hT,hS'⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.lower_cutoff_energy_terms (hE := hE) hb zeta L hζ hζ01 p.val le_rfl θ hθ hcθ hθ01 k M hM)
  have hS : Integrable S mu := by
    simpa only [sub_self,Real.rpow_zero,mul_one] using hS'
  have hmu : mu ≤ (volume : Measure (PParabolic.Space n × ℝ)) := by
    rw [show mu = volume.restrict (PParabolic.spaceTimeCylinder D a b) by
      dsimp only [mu,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder]
      rw [Measure.prod_restrict,Measure.volume_eq_prod]]
    exact Measure.restrict_le_self
  have hder := ae_mono hmu (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_derivatives hζ p.val p.one_lt.le θ hθ)
  have hTf : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) =ᵐ[mu]
      (fun y => P y+T y) := by
    filter_upwards [hder] with y hy
    rw [hy.2]
    dsimp only [P,T]
    ring
  have hXf : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) =ᵐ[mu] X := by
    filter_upwards [hder] with y hy
    rw [hy.1,real_inner_smul_right]
    dsimp only [X]
    ring
  have hX : Integrable X mu := hIsX.congr hXf
  have hA : Integrable A mu := hIA
  have hsign' : (∫ y, A y ∂mu) ≤ (∫ y, P y ∂mu)+(∫ y, T y ∂mu)+(∫ y, X y ∂mu) := by
    rw [integral_congr_ae hTf,integral_add hP hT,integral_congr_ae hXf] at hsign
    exact hsign
  have hbound : ∀ᵐ y ∂mu, X y ≤ (1/2:ℝ)*A y+C*S y := by
    filter_upwards [hnon] with y hy
    have htail : ¬ M ≤ max (k-u y) 0 := by
      have hw : max (k-u y) 0 ≤ k := max_le (by linarith only [hy]) hk.le
      dsimp only [M]
      linarith only [hw,hk]
    have hh := hY n (G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y) k (u y) M (zeta y) (θ y.2)
      hM (hζ01 y).1 (hθ01 y.2).1 (hθ01 y.2).2
    simpa only [if_neg htail,add_zero,sub_self,Real.rpow_zero,mul_one,A,X,S,η,mul_assoc] using hh
  have hint := integral_mono_ae hX ((hA.const_mul (1/2)).add (hS.const_mul C)) hbound
  change (∫ y, X y ∂mu) ≤ ∫ y, (1/2:ℝ)*A y+C*S y ∂mu at hint
  rw [integral_add (hA.const_mul (1/2)) (hS.const_mul C),integral_const_mul,integral_const_mul] at hint
  have hcore : (∫ y, A y ∂mu) ≤
      2*(∫ y, P y ∂mu)+2*(∫ y, T y ∂mu)+(2*C)*(∫ y, S y ∂mu) := by
    linarith only [hsign',hint]
  let P2 := fun y => (max (k-u y) 0)^2*zeta y^p.val*deriv θ y.2
  let T2 := fun y => (max (k-u y) 0)^2*(θ y.2*p.val*zeta y^(p.val-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
  have hquad : ∀ᵐ y ∂mu, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y) = (max (k-u y) 0)^2/2 := by
    filter_upwards [hnon] with y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hM.le (by dsimp only [M]; linarith only [hy,hk])
  have hP2 : P2 =ᵐ[mu] (fun y => 2*P y) := by
    filter_upwards [hquad] with y hy
    dsimp only [P2,P]
    rw [hy]
    ring
  have hT2 : T2 =ᵐ[mu] (fun y => 2*T y) := by
    filter_upwards [hquad] with y hy
    dsimp only [T2,T]
    rw [hy]
    ring
  let A2 := fun y => zeta y^p.val*θ y.2*
    ‖if u y < k then -G y else 0‖^p.val
  have hA2 : A2 =ᵐ[mu] A := by
    filter_upwards [hnon] with y hy
    by_cases hl : u y < k
    · have hlo : k-M < u y := by dsimp only [M]; linarith only [hy,hk]
      simp only [A2,A,η,hl,hlo,and_self,ite_true,norm_neg]
      ring
    · simp only [A2,A,η,hl,and_false,ite_false,norm_zero,Real.zero_rpow p.pos.ne',mul_zero,zero_mul]
  have hA2int : Integrable A2 mu := hA.congr hA2.symm
  refine ⟨(hP.const_mul 2).congr hP2.symm,(hT.const_mul 2).congr hT2.symm,hS,hA2int,?_⟩
  change (∫ y, A2 y ∂mu) ≤
    (∫ y, P2 y ∂mu)+(∫ y, T2 y ∂mu)+(2*C)*(∫ y, S y ∂mu)
  rw [integral_congr_ae hA2,integral_congr_ae hP2,integral_congr_ae hT2,
    integral_const_mul,integral_const_mul]
  exact hcore

private theorem disjoint_band_sum_le_volume {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E : Set α) (B : ℕ → Set α) (M : ℕ)
    (hm : ∀ j < M, NullMeasurableSet (B j) μ)
    (hs : ∀ j < M, B j ⊆ E)
    (hd : Pairwise (fun i j : Fin M => Disjoint (B i.val) (B j.val))) :
    (∑ j ∈ Finset.range M, μ (B j)) ≤ μ E := by
  have hd' : Pairwise (fun i j : Fin M => AEDisjoint μ (B i.val) (B j.val)) :=
    fun i j hij => (hd hij).aedisjoint
  calc
    (∑ j ∈ Finset.range M, μ (B j)) = ∑ i : Fin M, μ (B i.val) :=
      (Fin.sum_univ_eq_sum_range (fun j => μ (B j)) M).symm
    _ = ∑' i : Fin M, μ (B i.val) := (tsum_fintype _).symm
    _ = μ (⋃ i : Fin M, B i.val) :=
      (measure_iUnion₀ hd' (fun i => hm i.val i.isLt)).symm
    _ ≤ μ E := measure_mono (iUnion_subset (fun i => hs i.val i.isLt))

private theorem band_power_sum {a K : ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    (M : ℕ) (b : Fin M → ℝ≥0∞)
    (hb : ∀ i, a ≤ K*(b i)^(1-1/p)) :
    (M : ℝ≥0∞)*a^(p/(p-1)) ≤ K^(p/(p-1))*(∑ i, b i) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hr : 0 < p/(p-1) := div_pos hp0 (sub_pos.mpr hp)
  have hgr : (1-1/p)*(p/(p-1))=1 := by field_simp [hp0.ne', (sub_pos.mpr hp).ne']
  have hi (i : Fin M) : a^(p/(p-1)) ≤ K^(p/(p-1))*b i := by
    have h := ENNReal.rpow_le_rpow (hb i) hr.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
      hgr, ENNReal.rpow_one] at h
  have hsum := Finset.sum_le_sum (fun (i : Fin M) (_hi : i ∈ Finset.univ) => hi i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum] using hsum

private theorem band_decay_from_power_bound {a C T : ℝ≥0∞} {p : ℝ}
    (hp : 1 < p) {M : ℕ} (hM : 0 < M)
    (h : (M : ℝ≥0∞)*a^(p/(p-1)) ≤ C*T^(p/(p-1))) :
    a ≤ C^((p-1)/p)*T/(M : ℝ≥0∞)^((p-1)/p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hg : 0 < (p-1)/p := div_pos (sub_pos.mpr hp) hp0
  have hrg : (p/(p-1))*((p-1)/p)=1 := by field_simp [hp0.ne', (sub_pos.mpr hp).ne']
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hdiv : a^(p/(p-1)) ≤ C*T^(p/(p-1))/(M : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hMtop)).mpr
      (by simpa only [mul_comm] using h)
  have hroot := ENNReal.rpow_le_rpow hdiv hg.le
  rwa [← ENNReal.rpow_mul, hrg, ENNReal.rpow_one,
    ENNReal.div_rpow_of_nonneg _ _ hg.le,
    ENNReal.mul_rpow_of_nonneg _ _ hg.le,
    ← ENNReal.rpow_mul, hrg, ENNReal.rpow_one] at hroot

private theorem restricted_predicate_congr {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : Set α} (hB : MeasurableSet B) {f g : α → ℝ}
    (hfg : f =ᵐ[μ.restrict B] g) (P : ℝ → Prop) :
    {x | x ∈ B ∧ P (f x)} =ᵐ[μ] {x | x ∈ B ∧ P (g x)} := by
  filter_upwards [(ae_restrict_iff' hB).mp hfg] with x hx
  change (x ∈ B ∧ P (f x)) ↔ (x ∈ B ∧ P (g x))
  by_cases hxB : x ∈ B
  · rw [hx hxB]
  · simp only [hxB, false_and]

private theorem exists_capped_band_slice_poincare (n : ℕ) (hn : 2 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (p : PParabolic.Exponent) (a b ν lo hi : ℝ)
      (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall 3) a b W G →
      0 < ν → ν ≤ 1 → lo < hi → hi ≤ 1 →
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
          volume {x | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,t)}) →
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        let f := fun x : PParabolic.Space n => min (max (hi-W (x,t)) 0) (hi-lo)
        let g := fun x : PParabolic.Space n => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0
        MemLp f 1 (volume.restrict (PParabolic.euclideanBall 3)) ∧
        MemLp g 1 (volume.restrict (PParabolic.euclideanBall 3)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) f (fun x => (g x).toVec) ∧
        (∀ x, 1 ≤ W (x,t) → f x=0) ∧
        (∀ x, W (x,t) ≤ lo → f x=hi-lo) ∧
        ENNReal.ofReal (hi-lo)*volume {x | x ∈ PParabolic.euclideanBall 3 ∧ W (x,t) ≤ lo} ≤
          ENNReal.ofReal (Cn/ν)*(∫⁻ x in {x | x ∈ PParabolic.euclideanBall 3 ∧ lo < W (x,t) ∧ W (x,t) < hi},
            ENNReal.ofReal ‖G (x,t)‖) := by
  obtain ⟨Cn,hCn,hP⟩ := br_W11_zero_set_poincare_lintegral n hn
  refine ⟨Cn,hCn,?_⟩
  intro p a b ν lo hi W G hE hν hν1 hlohi hhi1 hhigh
  let B := PParabolic.euclideanBall (n := n) 3
  let μ := volume.restrict B
  have hB : MeasurableSet B := (PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet
  have hBfin : volume B < ⊤ := (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) 3)) :=
    isFiniteMeasure_restrict.mpr hBfin.ne
  have hcap := br_cappedBand_slice_W11 (PParabolic.Analysis.isOpen_euclideanBall 3)
    (PParabolic.Analysis.isBounded_euclideanBall 3) hE hlohi hhi1
  filter_upwards [hcap,PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,hhigh] with t ht hWt hhigh
  let f := fun x : PParabolic.Space n => min (max (hi-W (x,t)) 0) (hi-lo)
  let g := fun x : PParabolic.Space n => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0
  obtain ⟨hf,hg,hgrad,hzero,hsat⟩ := ht
  let w0 := hWt.aestronglyMeasurable.mk (fun x => W (x,t))
  have hw0 : Measurable w0 := hWt.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : (fun x => W (x,t)) =ᵐ[μ] w0 := hWt.aestronglyMeasurable.ae_eq_mk
  let Z := {x | x ∈ B ∧ 1 < w0 x}
  let L := {x | x ∈ B ∧ w0 x ≤ lo}
  have hZ : MeasurableSet Z := hB.inter (measurableSet_lt measurable_const hw0)
  have hL : MeasurableSet L := hB.inter (measurableSet_le hw0 measurable_const)
  have hZsub : Z ⊆ B := fun x hx => hx.1
  have hLsub : L ⊆ B := fun x hx => hx.1
  have hZeq : volume {x | x ∈ B ∧ 1 < W (x,t)}=volume Z :=
    measure_congr (restricted_predicate_congr hB heq (fun r => 1 < r))
  have hLeq : volume {x | x ∈ B ∧ W (x,t) ≤ lo}=volume L :=
    measure_congr (restricted_predicate_congr hB heq (fun r => r ≤ lo))
  have hZvol : ENNReal.ofReal ν*volume B ≤ volume Z := by
    rw [← hZeq]
    exact hhigh
  have hzeroZ : ∀ᵐ x ∂volume.restrict Z, f x=0 := by
    have heqZ := heq.filter_mono (ae_mono (Measure.restrict_mono hZsub le_rfl))
    filter_upwards [heqZ,ae_restrict_mem hZ] with x hx hxZ
    exact hzero x (by rw [hx]; exact hxZ.2.le)
  have hPoincare := hP f g ν hf hg hgrad hν hν1 Z hZ hZsub
    (br2_ennreal_volume_lower_bound volume B Z ν hZsub hBfin hν.le hZvol) hzeroZ
  have hlowcap : ENNReal.ofReal (hi-lo)*volume L ≤
      ∫⁻ x in B, ENNReal.ofReal |f x| := by
    have heqL := heq.filter_mono (ae_mono (Measure.restrict_mono hLsub le_rfl))
    have hsatL : (fun x => ENNReal.ofReal |f x|) =ᵐ[volume.restrict L]
        (fun _ => ENNReal.ofReal (hi-lo)) := by
      filter_upwards [heqL,ae_restrict_mem hL] with x hx hxL
      have hval := hsat x (by rw [hx]; exact hxL.2)
      change f x=hi-lo at hval
      rw [hval,abs_of_pos (sub_pos.mpr hlohi)]
    calc
      _ = ∫⁻ x in L, ENNReal.ofReal |f x| := by
        rw [lintegral_congr_ae hsatL,lintegral_const,Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in B, ENNReal.ofReal |f x| := lintegral_mono_set hLsub
  let band := {x | x ∈ B ∧ lo < W (x,t) ∧ W (x,t) < hi}
  have hmask : NullMeasurableSet {x | lo < W (x,t) ∧ W (x,t) < hi} μ :=
    (nullMeasurableSet_lt aemeasurable_const hWt.aestronglyMeasurable.aemeasurable).inter
      (nullMeasurableSet_lt hWt.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hband : NullMeasurableSet band μ := hB.nullMeasurableSet.inter hmask
  have hgeq : (fun x => ENNReal.ofReal ‖g x‖) =ᵐ[μ]
      band.indicator (fun x => ENNReal.ofReal ‖G (x,t)‖) := by
    filter_upwards [ae_restrict_mem hB] with x hxB
    by_cases hx : lo < W (x,t) ∧ W (x,t) < hi
    · simp [g,band,hxB,hx]
    · simp [g,band,hxB,hx]
  have hgintegral : (∫⁻ x in B, ENNReal.ofReal ‖g x‖) =
      ∫⁻ x in band, ENNReal.ofReal ‖G (x,t)‖ := by
    change (∫⁻ x, ENNReal.ofReal ‖g x‖ ∂μ) = _
    rw [lintegral_congr_ae hgeq,lintegral_indicator₀ hband]
    rw [show μ.restrict band=volume.restrict band from
      Measure.restrict_restrict_of_subset (fun x hx => hx.1)]
  refine ⟨hf,hg,hgrad,hzero,hsat,?_⟩
  change ENNReal.ofReal (hi-lo)*volume {x | x ∈ B ∧ W (x,t) ≤ lo} ≤ _
  rw [hLeq]
  exact hlowcap.trans (hPoincare.trans_eq (by rw [hgintegral]))

private theorem closure_band_ball_subset {n : ℕ} {r R : ℝ} (h : r < R) :
    closure (PParabolic.euclideanBall (n := n) r) ⊆ PParabolic.euclideanBall R := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hs : closure (PParabolic.euclideanBall (n := n) r) ⊆ {x | PParabolic.spatialLength x ≤ r} :=
    closure_minimal (fun x hx => show PParabolic.spatialLength x ≤ r from le_of_lt hx)
      (isClosed_Iic.preimage hc)
  exact fun x hx => (hs hx).trans_lt h

private theorem exists_capped_band_raw_poincare (n : ℕ) (hn : 2 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (p : PParabolic.Exponent) (L ν lo hi : ℝ)
      (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 L) W G →
      0 < ν → ν ≤ 1 → lo < hi → hi ≤ 1 →
      (∀ᵐ t ∂volume.restrict (Ioo 0 L),
        ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
          volume {x | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,t)}) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 L),
        let f := fun x : PParabolic.Space n => min (max (hi-W (x,t)) 0) (hi-lo)
        let g := fun x : PParabolic.Space n => if lo < W (x,t) ∧ W (x,t) < hi then -G (x,t) else 0
        MemLp f 1 (volume.restrict (PParabolic.euclideanBall 3)) ∧
        MemLp g 1 (volume.restrict (PParabolic.euclideanBall 3)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) f (fun x => (g x).toVec) ∧
        (∀ x, 1 ≤ W (x,t) → f x=0) ∧
        (∀ x, W (x,t) ≤ lo → f x=hi-lo) ∧
        ENNReal.ofReal (hi-lo)*volume {x | x ∈ PParabolic.euclideanBall 3 ∧ W (x,t) ≤ lo} ≤
          ENNReal.ofReal (Cn/ν)*(∫⁻ x in {x | x ∈ PParabolic.euclideanBall 3 ∧ lo < W (x,t) ∧ W (x,t) < hi},
            ENNReal.ofReal ‖G (x,t)‖) := by
  obtain ⟨Cn,hCn,hlocal⟩ := exists_capped_band_slice_poincare n hn
  refine ⟨Cn,hCn,?_⟩
  intro p L ν lo hi W G hraw hν hν1 hlohi hhi1 hhigh
  let I : ℚ × ℚ → Set ℝ := fun q =>
    if 0 < (q.1:ℝ) ∧ (q.1:ℝ) < q.2 ∧ (q.2:ℝ) < L then
      Ioo (q.1:ℝ) (q.2:ℝ) else ∅
  have hUnion : (⋃ q, I q)=Ioo 0 L := by
    ext t
    constructor
    · intro ht
      obtain ⟨q,hqt⟩ := mem_iUnion.mp ht
      dsimp only [I] at hqt
      split_ifs at hqt with hq
      · exact ⟨hq.1.trans hqt.1,hqt.2.trans hq.2.2⟩
      · exact False.elim hqt
    · intro ht
      obtain ⟨a,ha0,hat⟩ := exists_rat_btwn ht.1
      obtain ⟨b,htb,hbL⟩ := exists_rat_btwn ht.2
      apply mem_iUnion.mpr
      refine ⟨(a,b),?_⟩
      have hab : (a:ℝ)<b := hat.trans htb
      have hgood : 0 < (a:ℝ) ∧ (a:ℝ)<b ∧ (b:ℝ)<L := ⟨ha0,hab,hbL⟩
      simpa only [I,if_pos hgood] using (show t ∈ Ioo (a:ℝ) (b:ℝ) from ⟨hat,htb⟩)
  rw [← hUnion,ae_restrict_iUnion_iff]
  intro q
  by_cases hq : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < q.2 ∧ (q.2:ℝ) < L
  · simp only [I,if_pos hq]
    have hslab : closure (PParabolic.euclideanBall (n := n) 3) ×ˢ Icc (q.1:ℝ) (q.2:ℝ) ⊆
        PParabolic.euclideanBall 4 ×ˢ Ioo 0 L := by
      intro z hz
      exact ⟨closure_band_ball_subset (by norm_num : (3:ℝ)<4) hz.1,
        hq.1.trans_le hz.2.1,hz.2.2.trans_lt hq.2.2⟩
    have hE := hraw.1.2.2 (PParabolic.euclideanBall 3) (PParabolic.Analysis.isOpen_euclideanBall 3)
      (PParabolic.Analysis.isBounded_euclideanBall 3).isCompact_closure _ _ hq.2.1 hslab
    have hI : Ioo (q.1:ℝ) (q.2:ℝ) ⊆ Ioo 0 L :=
      fun t ht => ⟨hq.1.trans ht.1,ht.2.trans hq.2.2⟩
    exact hlocal p _ _ ν lo hi W G hE hν hν1 hlohi hhi1
      (ae_mono (Measure.restrict_mono hI le_rfl) hhigh)
  · simp only [I,if_neg hq,Measure.restrict_empty,ae_zero,Filter.eventually_bot]

private theorem band_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : PParabolic.Exponent) {F : α → ℝ} (hF : AEStronglyMeasurable F μ)
    (hF0 : ∀ x, 0 ≤ F x) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal ((F x)^p.val) ∂μ)^(1/p.val)*
        (μ univ)^(1-1/p.val) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ p.q from Fact.out) hF
  rw [eLpNorm_one_eq_lintegral_eNorm hF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hF] at h
  simpa only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hF0 _),p.q_toReal,
    ENNReal.toReal_one,one_div_one,ENNReal.ofReal_rpow_of_nonneg (hF0 _) p.pos.le] using h

private theorem finite_band_decay {a K V : ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    {M : ℕ} (hM : 0 < M) (b : Fin M → ℝ≥0∞)
    (hb : ∀ i, a ≤ K*(b i)^(1-1/p)) (hV : (∑ i, b i) ≤ V) :
    a ≤ K*V^((p-1)/p)/(M : ℝ≥0∞)^((p-1)/p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hg : 0 < (p-1)/p := div_pos (sub_pos.mpr hp) hp0
  have hrg : (p/(p-1))*((p-1)/p)=1 := by
    field_simp [hp0.ne', (sub_pos.mpr hp).ne']
  have hpower := (band_power_sum hp M b hb).trans
    (mul_le_mul' (le_refl (K^(p/(p-1)))) hV)
  have hbound : (M : ℝ≥0∞)*a^(p/(p-1)) ≤ (K^(p/(p-1))*V)*1^(p/(p-1)) := by
    simpa only [ENNReal.one_rpow,mul_one] using hpower
  have hroot := band_decay_from_power_bound hp hM hbound
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hg.le,← ENNReal.rpow_mul,
    hrg,ENNReal.rpow_one,mul_one] using hroot

private theorem exists_local_band_energy_bound (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U W G →
      ∀ (D E : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      MeasurableSet E → E ⊆ D →
      ∀ a b c s t : ℝ, a < b → c < b →
      closure D ×ˢ Icc a b ⊆ U → Ioo s t ⊆ Ioo a b →
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ W z) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal) (B : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → LipschitzWith L f →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ B) → (∀ x ∈ E, f x=1) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) → (∀ r ∈ Ioo s t, θ r=1) →
      tsupport (fun z : PParabolic.Space n × ℝ => f z.1^p.val*θ z.2) ⊆ PParabolic.spaceTimeCylinder D a c →
      ∀ k : ℝ, 0 < k →
      (∫⁻ z in E ×ˢ Ioo s t, ENNReal.ofReal (‖if W z < k then -G z else 0‖^p.val)) ≤
        ENNReal.ofReal (k^2*(volume D).toReal*(∫ r in Ioo a b, |deriv θ r|)+
          C*k^p.val*B^p.val*(volume D).toReal*(b-a)) := by
  obtain ⟨C,hC,henergy⟩ := exists_band_caccioppoli_distribution p
  refine ⟨C,hC,?_⟩
  intro n U W G hraw D E hD hcD hE hED a b c s t hab hcb hslab htime hnon
    f L B hf hLf hf01 hgrad hfone θ hθ hcθ hθ01 hθone hsupport k hk
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo a b)
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr
    (hcD.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => f z.1
  have hfst : LipschitzWith 1 (Prod.fst : PParabolic.Space n × ℝ → PParabolic.Space n) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist x.1 y.1 ≤ (1:ℝ)*max (dist x.1 y.1) (dist x.2 y.2)
    simpa only [one_mul] using le_max_left (dist x.1 y.1) (dist x.2 y.2)
  have hζ : LipschitzWith L ζ := by simpa only [mul_one,Function.comp_def,ζ] using hLf.comp hfst
  have hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1 := fun z => hf01 z.1
  obtain ⟨hP,hT,hS,hA,hbound⟩ := henergy n U W G hraw D hD hcD a b c hab hcb
    hslab hnon ζ L hζ hζ01 θ hθ hcθ hθ01 hsupport k hk
  let P := fun z => (max (k-W z) 0)^2*f z.1^p.val*deriv θ z.2
  let S := fun z => (max (k-W z) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f z.1‖^p.val*θ z.2
  let A := fun z => f z.1^p.val*θ z.2*‖if W z < k then -G z else 0‖^p.val
  have hSint : Integrable S μ := by
    simpa only [ζ,(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf _).1] using hS
  have hTzero : (∫ z, (max (k-W z) 0)^2*(θ z.2*p.val*ζ z^(p.val-1))*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∂μ)=0 := by
    simp only [ζ,(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf _).2,mul_zero,integral_zero]
  have hdt : Integrable (fun r => |deriv θ r|) μt :=
    ((hθ.continuous_deriv le_rfl).abs.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hPmajor : Integrable (fun z : PParabolic.Space n × ℝ => k^2*|deriv θ z.2|) μ :=
    (integrable_const (k^2) : Integrable (fun _ : PParabolic.Space n => k^2) μx).mul_prod hdt
  have hPbound : (∫ z, P z ∂μ) ≤ k^2*(volume D).toReal*(∫ r in Ioo a b, |deriv θ r|) := by
    have hmono := integral_mono_ae hP hPmajor (show ∀ᵐ z ∂μ, P z ≤ k^2*|deriv θ z.2| from by
      filter_upwards [hnon] with z hz
      have hh0 : 0 ≤ max (k-W z) 0 := le_max_right _ _
      have hhk : max (k-W z) 0 ≤ k := max_le (by linarith) hk.le
      have hsq : (max (k-W z) 0)^2 ≤ k^2 := pow_le_pow_left₀ hh0 hhk 2
      have hfp : f z.1^p.val ≤ 1 := Real.rpow_le_one (hf01 _).1 (hf01 _).2 p.pos.le
      have hcoef : (max (k-W z) 0)^2*f z.1^p.val ≤ k^2 :=
        (mul_le_mul_of_nonneg_left hfp (sq_nonneg _)).trans (by simpa only [mul_one] using hsq)
      dsimp only [P]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (hf01 _).1 _))).trans
          (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)))
    have hprod := integral_prod_mul (μ := μx) (ν := μt) (fun _ : PParabolic.Space n => k^2)
      (fun r => |deriv θ r|)
    change (∫ z, k^2*|deriv θ z.2| ∂μ) = _ at hprod
    rw [integral_const,smul_eq_mul,Measure.real] at hprod
    dsimp only [μx] at hprod
    rw [Measure.restrict_apply_univ] at hprod
    exact hmono.trans_eq (hprod.trans (by dsimp only [μx,μt]; ring))
  have hSbound : (∫ z, S z ∂μ) ≤ k^p.val*B^p.val*(volume D).toReal*(b-a) := by
    have hmajor : ∀ᵐ z ∂μ, S z ≤ k^p.val*B^p.val := by
      filter_upwards [hnon] with z hz
      have hh0 : 0 ≤ max (k-W z) 0 := le_max_right _ _
      have hhk : max (k-W z) 0 ≤ k := max_le (by linarith) hk.le
      have hhp := Real.rpow_le_rpow hh0 hhk p.pos.le
      have hgp := Real.rpow_le_rpow (norm_nonneg _) (hgrad z.1) p.pos.le
      have hprod := mul_le_mul hhp hgp (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg hk.le _)
      dsimp only [S]
      exact (mul_le_mul_of_nonneg_left (hθ01 z.2).2 (mul_nonneg
        (Real.rpow_nonneg hh0 _) (Real.rpow_nonneg (norm_nonneg _) _))).trans
          (by simpa only [mul_one] using hprod)
    have hmono := integral_mono_ae hSint (integrable_const (k^p.val*B^p.val)) hmajor
    rw [integral_const,smul_eq_mul,Measure.real] at hmono
    have hμ : (μ Set.univ).toReal=(volume D).toReal*(b-a) := by
      simp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,← univ_prod_univ,Measure.prod_prod,
        Measure.restrict_apply_univ,ENNReal.toReal_mul,Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
    rw [hμ] at hmono
    exact hmono.trans_eq (by ring)
  have hmain : (∫ z, A z ∂μ) ≤
      k^2*(volume D).toReal*(∫ r in Ioo a b, |deriv θ r|)+
        C*k^p.val*B^p.val*(volume D).toReal*(b-a) := by
    change (∫ z, A z ∂μ) ≤ (∫ z, P z ∂μ)+_+_ at hbound
    rw [hTzero] at hbound
    have hSbound' := mul_le_mul_of_nonneg_left hSbound hC.le
    have hSequ : (∫ z, (max (k-W z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val*θ z.2 ∂μ)=
        ∫ z, S z ∂μ := by simp only [ζ,(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf _).1,S]
    rw [hSequ] at hbound
    linarith only [hbound,hPbound,hSbound']
  have hA0 : ∀ z, 0 ≤ A z := fun z => by
    dsimp only [A]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hf01 _).1 _) (hθ01 _).1)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hμeq : μ=volume.restrict (D ×ˢ Ioo a b) := by
    dsimp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  calc
    _ = ∫⁻ z in E ×ˢ Ioo s t, ENNReal.ofReal (A z) := by
      apply setLIntegral_congr_fun (hE.prod measurableSet_Ioo)
      intro z hz
      simp only [A,hfone z.1 hz.1,hθone z.2 hz.2,Real.one_rpow,one_mul]
    _ ≤ ∫⁻ z in D ×ˢ Ioo a b, ENNReal.ofReal (A z) :=
      lintegral_mono_set (Set.prod_mono hED htime)
    _ = ENNReal.ofReal (∫ z, A z ∂μ) := by
      rw [← hμeq]
      exact (ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ hA0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmain

private theorem band_time_window_variation {a τ ε r s : ℝ}
    (hε : 0 < ε) (hgap : a+ε ≤ τ) :
    (∫ t in Ioo r s, |deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) t|) ≤ 2 := by
  have hkcompact : HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε)
  have hkint : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε) volume :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff ε).continuous.integrable_of_hasCompactSupport hkcompact
  have hi0 := hkint.comp_sub_left (a+ε)
  have hi1 := hkint.comp_sub_left τ
  have hwindowcompact : HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support hε hgap)
  have hdint : Integrable (fun t => |deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) t|) volume :=
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a τ ε).continuous_deriv (by simp)).abs.integrable_of_hasCompactSupport
      hwindowcompact.deriv.abs
  have hmono : (∫ t in Ioo r s, |deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) t|) ≤
      ∫ t in Ioo r s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)+PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t) := by
    apply integral_mono_ae hdint.restrict (hi0.add hi1).restrict
    filter_upwards with t
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_deriv]
    simpa only [Pi.add_apply,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε _)] using
      abs_sub (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))
  have hfull : (∫ t in Ioo r s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)+PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) ≤
      ∫ t, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)+PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t) :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun t => add_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε _)
        (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε _))) (hi0.add hi1)
  have heq : (∫ t, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)+PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))=2 := by
    rw [integral_add hi0 hi1,integral_sub_left_eq_self,integral_sub_left_eq_self,
      PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeKernel hε]
    norm_num
  exact hmono.trans (hfull.trans_eq heq)

private theorem band_product_tsupport {n : ℕ} {p : ℝ} (hp : p ≠ 0)
    (f : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) :
    tsupport (fun z : PParabolic.Space n × ℝ => f z.1^p*θ z.2) ⊆ tsupport f ×ˢ tsupport θ := by
  apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport θ))
  intro z hz
  refine ⟨subset_tsupport _ ?_,subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  intro hf
  exact hz (by simp only [hf,Real.zero_rpow hp,zero_mul])

private theorem band_time_window_one {a τ ε s : ℝ} (hε : 0 < ε)
    (hs : a+2*ε ≤ s) :
    ∀ r ∈ Ioo s τ, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε r=1 := by
  intro r hr
  have htop : 1 ≤ 1+(τ-r)/ε := le_add_of_nonneg_right
    (div_nonneg (sub_pos.mpr hr.2).le hε.le)
  have hbottom : 1+(a+ε-r)/ε ≤ 0 := by
    have hdiv : (a+ε-r)/ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith only [hs,hr.1])
    linarith only [hdiv]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.one_of_one_le htop,
    Real.smoothTransition.zero_of_nonpos hbottom,sub_zero]

private theorem exists_band_ball_prefix_energy (n : ℕ) (p : PParabolic.Exponent) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ T : ℝ, 0 < T →
      ∀ (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)) W G →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)), 0 ≤ W z) →
      ∀ τ : ℝ, τ ∈ Ioo T (7*T/2) → ∀ k : ℝ, 0 < k →
      (∫⁻ z in PParabolic.euclideanBall 3 ×ˢ Ioo T τ,
        ENNReal.ofReal (‖if W z < k then -G z else 0‖^p.val)) ≤
          ENNReal.ofReal (Ce*(k^p.val*T+k^2)) := by
  obtain ⟨C,hC,hlocal⟩ := exists_local_band_energy_bound p
  obtain ⟨K,hK,hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
  obtain ⟨f,L,hf,hcf,hLf,hf01,hfone,hfs,hgrad⟩ :=
    hcut (0 : PParabolic.Space n) 3 (7/2) (by norm_num) (by norm_num)
  let D := PParabolic.euclideanBall (n := n) (15/4)
  let VD := (volume D).toReal
  let B := K/(7/2-3)
  let Acoef := (7/2)*C*B^p.val*VD
  let Dcoef := 2*VD
  let Ce := Acoef+Dcoef+1
  have hVD : 0 ≤ VD := ENNReal.toReal_nonneg
  have hB : 0 < B := div_pos hK (by norm_num)
  have hAc : 0 ≤ Acoef := by dsimp only [Acoef]; positivity
  have hDc : 0 ≤ Dcoef := by dsimp only [Dcoef]; positivity
  have hCe : 0 < Ce := by dsimp only [Ce]; linarith only [hAc,hDc]
  have hfone' : ∀ x ∈ PParabolic.euclideanBall (n := n) 3, f x=1 := by
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero,PParabolic.euclideanBall] using hfone
  have hfs' : tsupport f ⊆ PParabolic.euclideanBall (n := n) (7/2) := by
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero,PParabolic.euclideanBall] using hfs
  refine ⟨Ce,hCe,?_⟩
  intro T hT W G hraw hnon τ hτ k hk
  let ε := min (T/8) ((7*T/2-τ)/8)
  have hε : 0 < ε := lt_min (by linarith) (by linarith only [hτ.2])
  have hεT : ε ≤ T/8 := min_le_left _ _
  have hετ : ε ≤ (7*T/2-τ)/8 := min_le_right _ _
  let a := T/8
  let b := τ+3*ε
  let c := τ+2*ε
  let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow (T/4) τ ε
  have hab : a < b := by dsimp only [a,b]; linarith only [hT,hτ.1,hε]
  have hcb : c < b := by dsimp only [c,b]; linarith only [hε]
  have hbtop : b < 7*T/2 := by dsimp only [b]; linarith only [hετ,hτ.2]
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have hslab : closure D ×ˢ Icc a b ⊆ PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2) := by
    intro z hz
    exact ⟨closure_band_ball_subset (by norm_num : (15/4:ℝ)<4) hz.1,
      ha0.trans_le hz.2.1,hz.2.2.trans_lt hbtop⟩
  have htime : Ioo T τ ⊆ Ioo a b := by
    intro r hr
    dsimp only [a,b]
    exact ⟨by linarith only [hr.1,hT],by linarith only [hr.2,hε]⟩
  have hgap : T/4+ε ≤ τ := by linarith only [hεT,hτ.1,hT]
  have hupp : τ+ε < c := by dsimp only [c]; linarith only [hε]
  obtain ⟨hθ,hcθ,hsθ,hθ01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible hε hgap hupp
  have hθone : ∀ r ∈ Ioo T τ, θ r=1 :=
    band_time_window_one hε (by linarith only [hεT,hT])
  have hsupport : tsupport (fun z : PParabolic.Space n × ℝ => f z.1^p.val*θ z.2) ⊆
      PParabolic.spaceTimeCylinder D a c := by
    intro z hz
    have hprod := band_product_tsupport p.pos.ne' f θ hz
    refine ⟨?_,?_,(hsθ hprod.2).2⟩
    · exact (hfs' hprod.1).trans (by norm_num : (7/2:ℝ)<15/4)
    · have ht := (hsθ hprod.2).1
      dsimp only [a]
      linarith only [ht,hT]
  have hopen : D ×ˢ Ioo a b ⊆ PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2) :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hslab
  have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ W z := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hnon.filter_mono (ae_mono (Measure.restrict_mono hopen le_rfl))
  have hbound := hlocal n _ W G hraw D (PParabolic.euclideanBall 3) (PParabolic.Analysis.isOpen_euclideanBall _)
    (PParabolic.Analysis.isBounded_euclideanBall _).isCompact_closure (PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet
    (fun x hx => hx.trans (by norm_num : (3:ℝ)<15/4))
    a b c T τ hab hcb hslab htime hnon' f L B hf hLf hf01 hgrad hfone'
    θ hθ hcθ hθ01 hθone hsupport k hk
  have hvar : (∫ r in Ioo a b, |deriv θ r|) ≤ 2 := band_time_window_variation hε hgap
  have hlen : b-a ≤ (7/2)*T := by linarith only [hbtop,ha0]
  have h1 := mul_le_mul_of_nonneg_left hvar (mul_nonneg (sq_nonneg k) hVD)
  have h2 := mul_le_mul_of_nonneg_left hlen
    (show 0 ≤ C*k^p.val*B^p.val*VD by positivity)
  have hcoef1 : Dcoef ≤ Ce := by dsimp only [Ce]; linarith only [hAc]
  have hcoef2 : Acoef ≤ Ce := by dsimp only [Ce]; linarith only [hDc]
  have h3 := add_le_add (mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg k))
    (mul_le_mul_of_nonneg_right hcoef2 (mul_nonneg (Real.rpow_nonneg hk.le p.val) hT.le))
  apply hbound.trans
  apply ENNReal.ofReal_le_ofReal
  change k^2*VD*(∫ r in Ioo a b, |deriv θ r|)+C*k^p.val*B^p.val*VD*(b-a) ≤ _
  dsimp only [Acoef,Dcoef] at h3
  nlinarith only [h1,h2,h3]

private theorem exists_uniform_band_energy (n : ℕ) (p : PParabolic.Exponent) :
    ∃ Cenergy : ℝ, 0 < Cenergy ∧ ∀ T : ℝ, 0 < T →
      ∀ (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)) W G →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)), 0 ≤ W z) →
      ∀ k : ℝ, 0 < k →
      (∫⁻ z in PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2),
        ENNReal.ofReal (‖if W z < k then -G z else 0‖^p.val)) ≤
          ENNReal.ofReal (Cenergy*(k^p.val*T+k^2)) ∧
      (k^(2-p.val) ≤ T →
        (∫⁻ z in PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2),
          ENNReal.ofReal (‖if W z < k then -G z else 0‖^p.val)) ≤
            ENNReal.ofReal (Cenergy*k^p.val*T)) := by
  obtain ⟨Ce,hCe,hprefix⟩ := exists_band_ball_prefix_energy n p
  refine ⟨2*Ce,by positivity,?_⟩
  intro T hT W G hraw hnon k hk
  obtain ⟨d,hanti,hd,hdt⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_exhaustion_buffers
    (by norm_num : (0:ℝ)<1) (show T<7*T/2 by linarith only [hT])
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun j => PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2-d j)
  let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖if W z<k then -G z else 0‖^p.val)
  have hQm : ∀ j, MeasurableSet (Q j) := fun _ =>
    (PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet.prod measurableSet_Ioo
  have hQmono : Monotone Q := by
    intro i j hij z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.trans_le (sub_le_sub_left (hanti.antitone hij) _)⟩
  have hUnion : (⋃ j, Q j)=PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2) := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact ⟨hj.1,hj.2.1,hj.2.2.trans (by linarith only [(hd j).1])⟩
    · intro hz
      obtain ⟨j,hj⟩ := (hdt.eventually (gt_mem_nhds (sub_pos.mpr hz.2.2))).exists
      exact mem_iUnion.mpr ⟨j,hz.1,hz.2.1,by linarith only [hj]⟩
  have hprefix' (j : ℕ) : (volume.withDensity F) (Q j) ≤
      ENNReal.ofReal (Ce*(k^p.val*T+k^2)) := by
    rw [withDensity_apply F (hQm j)]
    exact hprefix T hT W G hraw hnon _
      ⟨by linarith only [(hd j).2.2,(hd j).1],by linarith only [(hd j).1]⟩ k hk
  have hlimit := tendsto_measure_iUnion_atTop (μ := volume.withDensity F) hQmono
  have hglobal := le_of_tendsto hlimit (Eventually.of_forall hprefix')
  rw [hUnion,withDensity_apply F ((PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet.prod measurableSet_Ioo)] at hglobal
  constructor
  · apply hglobal.trans
    apply ENNReal.ofReal_le_ofReal
    have hsum : 0 ≤ k^p.val*T+k^2 := by positivity
    nlinarith only [hCe,hsum]
  · intro htime
    have hk2 := br2_level_energy_absorb hk htime
    apply hglobal.trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hCe,hk2]

private theorem dyadic_band_time_bound {p : PParabolic.Exponent} (hp : 2 < p.val)
    {j M : ℕ} (hj : j ≤ M) :
    ((2:ℝ)^(-(j:ℝ)))^(2-p.val) ≤ 2*((2:ℝ)^(-(M:ℝ)))^(2-p.val) := by
  have hp2 : 0 ≤ p.val-2 := (sub_pos.mpr hp).le
  have hcast : (j:ℝ) ≤ M := by exact_mod_cast hj
  have hpow (i : ℕ) : ((2:ℝ)^(-(i:ℝ)))^(2-p.val)=(2:ℝ)^((i:ℝ)*(p.val-2)) := by
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [hpow j,hpow M]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right hcast hp2)
  have hpos : 0 ≤ (2:ℝ)^((M:ℝ)*(p.val-2)) := Real.rpow_nonneg (by norm_num) _
  linarith only [h,hpos]

private theorem exists_uniform_dyadic_band_energy (n : ℕ) (p : PParabolic.Exponent)
    (hp : 2 < p.val) :
    ∃ Cenergy : ℝ, 0 < Cenergy ∧ ∀ M : ℕ,
      let k := fun j : ℕ => (2:ℝ)^(-(j:ℝ))
      let T := 2*(k M)^(2-p.val)
      ∀ (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)) W G →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)), 0 ≤ W z) →
      ∀ j ≤ M, (k j)^(2-p.val) ≤ T ∧
        (∫⁻ z in PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2),
          ENNReal.ofReal (‖if W z < k j then -G z else 0‖^p.val)) ≤
            ENNReal.ofReal (Cenergy*((k j)^p.val*T+(k j)^2)) ∧
        (∫⁻ z in PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2),
          ENNReal.ofReal (‖if W z < k j then -G z else 0‖^p.val)) ≤
            ENNReal.ofReal (Cenergy*(k j)^p.val*T) := by
  obtain ⟨C,hC,henergy⟩ := exists_uniform_band_energy n p
  refine ⟨C,hC,?_⟩
  intro M k T W G hraw hnon j hj
  have hk (i : ℕ) : 0 < k i := Real.rpow_pos_of_pos (by norm_num) _
  have hT : 0 < T := mul_pos (by norm_num) (Real.rpow_pos_of_pos (hk M) _)
  have htime : (k j)^(2-p.val) ≤ T := dyadic_band_time_bound hp hj
  have h := henergy T hT W G hraw hnon (k j) (hk j)
  exact ⟨htime,h.1,h.2 htime⟩

private theorem cylinder_sublevel_volume {n : ℕ} (D : Set (PParabolic.Space n))
    (I : Set ℝ) (hD : MeasurableSet D) (hI : MeasurableSet I)
    (W : PParabolic.Space n × ℝ → ℝ) (lo : ℝ)
    (hW : AEStronglyMeasurable W ((volume.restrict D).prod (volume.restrict I))) :
    volume {z | z ∈ D ×ˢ I ∧ W z ≤ lo} =
      ∫⁻ t in I, volume {x | x ∈ D ∧ W (x,t) ≤ lo} := by
  let μx := volume.restrict D
  let μt := volume.restrict I
  let μ := μx.prod μt
  let S := {z | W z ≤ lo}
  have hS : NullMeasurableSet S μ := nullMeasurableSet_le hW.aemeasurable aemeasurable_const
  have hμ : μ=volume.restrict (D ×ˢ I) := by
    dsimp only [μ,μx,μt]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hset : μ S=volume {z | z ∈ D ×ˢ I ∧ W z ≤ lo} := by
    rw [hμ,Measure.restrict_apply₀' (hD.prod hI).nullMeasurableSet]
    congr 1
    ext z
    simp only [S,Set.mem_inter_iff,Set.mem_ofPred_eq,and_comm]
  have hind : AEMeasurable (S.indicator (fun _ => (1:ℝ≥0∞))) μ :=
    aemeasurable_const.indicator₀ hS
  calc
    _ = μ S := hset.symm
    _ = ∫⁻ z, S.indicator (fun _ => (1:ℝ≥0∞)) z ∂μ := by
      rw [lintegral_indicator₀ hS,lintegral_const,Measure.restrict_apply_univ,one_mul]
    _ = ∫⁻ t, (∫⁻ x, S.indicator (fun _ => (1:ℝ≥0∞)) (x,t) ∂μx) ∂μt :=
      lintegral_prod_symm _ hind
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hW.prodMk_right] with t ht
      have hSt : NullMeasurableSet {x | W (x,t) ≤ lo} μx :=
        nullMeasurableSet_le ht.aemeasurable aemeasurable_const
      have heq : (fun x => S.indicator (fun _ => (1:ℝ≥0∞)) (x,t))=
          {x | W (x,t) ≤ lo}.indicator (fun _ => (1:ℝ≥0∞)) := rfl
      rw [heq,lintegral_indicator₀ hSt,lintegral_const,Measure.restrict_apply_univ,one_mul]
      dsimp only [μx]
      rw [Measure.restrict_apply₀' hD.nullMeasurableSet]
      congr 1
      ext x
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,and_comm]

private theorem cylinder_band_integral {n : ℕ} (D : Set (PParabolic.Space n))
    (I : Set ℝ)
    (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (lo hi : ℝ)
    (hW : AEStronglyMeasurable W ((volume.restrict D).prod (volume.restrict I)))
    (hG : AEStronglyMeasurable G ((volume.restrict D).prod (volume.restrict I))) :
    (∫⁻ z in {z | z ∈ D ×ˢ I ∧ lo < W z ∧ W z < hi}, ENNReal.ofReal ‖G z‖) =
      ∫⁻ t in I, ∫⁻ x in {x | x ∈ D ∧ lo < W (x,t) ∧ W (x,t) < hi},
        ENNReal.ofReal ‖G (x,t)‖ := by
  let μx := volume.restrict D
  let μt := volume.restrict I
  let μ := μx.prod μt
  let S := {z | lo < W z ∧ W z < hi}
  have hS : NullMeasurableSet S μ :=
    (nullMeasurableSet_lt aemeasurable_const hW.aemeasurable).inter
      (nullMeasurableSet_lt hW.aemeasurable aemeasurable_const)
  have hμ : μ=volume.restrict (D ×ˢ I) := by
    dsimp only [μ,μx,μt]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hind : AEMeasurable (S.indicator (fun z => ENNReal.ofReal ‖G z‖)) μ :=
    hG.norm.aemeasurable.ennreal_ofReal.indicator₀ hS
  have heqμ : μ.restrict S=volume.restrict {z | z ∈ D ×ˢ I ∧ lo < W z ∧ W z < hi} := by
    rw [hμ] at hS ⊢
    rw [Measure.restrict_restrict₀ hS]
    congr 1
    ext z
    simp only [S,Set.mem_inter_iff,Set.mem_ofPred_eq,and_comm]
  calc
    _ = ∫⁻ z, S.indicator (fun z => ENNReal.ofReal ‖G z‖) z ∂μ := by
      rw [lintegral_indicator₀ hS,heqμ]
    _ = ∫⁻ t, (∫⁻ x, S.indicator (fun z => ENNReal.ofReal ‖G z‖) (x,t) ∂μx) ∂μt :=
      lintegral_prod_symm _ hind
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hW.prodMk_right] with t ht
      let St := {x | lo < W (x,t) ∧ W (x,t) < hi}
      have hSt : NullMeasurableSet St μx :=
        (nullMeasurableSet_lt aemeasurable_const ht.aemeasurable).inter
          (nullMeasurableSet_lt ht.aemeasurable aemeasurable_const)
      have heq : (fun x => S.indicator (fun z => ENNReal.ofReal ‖G z‖) (x,t))=
          St.indicator (fun x => ENNReal.ofReal ‖G (x,t)‖) := rfl
      rw [heq,lintegral_indicator₀ hSt]
      dsimp only [μx] at hSt ⊢
      rw [Measure.restrict_restrict₀ hSt]
      congr 2
      ext x
      simp only [St,Set.mem_inter_iff,Set.mem_ofPred_eq,and_comm]

private theorem exists_spacetime_band_poincare (n : ℕ) (hn : 2 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (p : PParabolic.Exponent) (L a b ν lo hi : ℝ)
      (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 L) W G →
      Ioo a b ⊆ Ioo 0 L → 0 < ν → ν ≤ 1 → lo < hi → hi ≤ 1 →
      (∀ᵐ t ∂volume.restrict (Ioo 0 L),
        ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
          volume {x | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,t)}) →
      ENNReal.ofReal (hi-lo)*volume {z | z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo a b ∧ W z ≤ lo} ≤
        ENNReal.ofReal (Cn/ν)*(∫⁻ z in
          {z | z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo a b ∧ lo < W z ∧ W z < hi},
          ENNReal.ofReal ‖G z‖) := by
  obtain ⟨Cn,hCn,hP⟩ := exists_capped_band_raw_poincare n hn
  refine ⟨Cn,hCn,?_⟩
  intro p L a b ν lo hi W G hraw hI hν hν1 hlohi hhi1 hhigh
  have hsmall : PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo a b ⊆ PParabolic.euclideanBall 4 ×ˢ Ioo 0 L := by
    intro z hz
    exact ⟨hz.1.trans (by norm_num : (3:ℝ)<4),hI hz.2⟩
  have hWm : AEStronglyMeasurable W
      ((volume.restrict (PParabolic.euclideanBall 3)).prod (volume.restrict (Ioo a b))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using
      hraw.1.1.mono_measure (Measure.restrict_mono hsmall le_rfl)
  have hGm : AEStronglyMeasurable G
      ((volume.restrict (PParabolic.euclideanBall 3)).prod (volume.restrict (Ioo a b))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using
      hraw.1.2.1.mono_measure (Measure.restrict_mono hsmall le_rfl)
  have hslices := ae_mono (Measure.restrict_mono hI le_rfl)
    (hP p L ν lo hi W G hraw hν hν1 hlohi hhi1 hhigh)
  have hslicele : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ENNReal.ofReal (hi-lo)*volume {x | x ∈ PParabolic.euclideanBall 3 ∧ W (x,t) ≤ lo} ≤
        ENNReal.ofReal (Cn/ν)*(∫⁻ x in
          {x | x ∈ PParabolic.euclideanBall 3 ∧ lo < W (x,t) ∧ W (x,t) < hi}, ENNReal.ofReal ‖G (x,t)‖) := by
    filter_upwards [hslices] with t ht
    exact ht.2.2.2.2.2
  have hineq := lintegral_mono_ae hslicele
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hineq
  rw [← cylinder_sublevel_volume (PParabolic.euclideanBall 3) (Ioo a b)
      (PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet measurableSet_Ioo W lo hWm,
    ← cylinder_band_integral (PParabolic.euclideanBall 3) (Ioo a b) W G lo hi hWm hGm] at hineq
  exact hineq

private theorem dyadic_band_level_succ (j : ℕ) :
    (2:ℝ)^(-((j+1:ℕ):ℝ))=(2:ℝ)^(-(j:ℝ))/2 := by
  rw [Nat.cast_add,Nat.cast_one,
    show -((j:ℝ)+1)=-(j:ℝ)-1 by ring,
    Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]

private theorem restricted_band_nullmeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Set α} (hE : MeasurableSet E) {W : α → ℝ}
    (hW : AEStronglyMeasurable W (μ.restrict E)) (lo hi : ℝ) :
    NullMeasurableSet {z | z ∈ E ∧ lo < W z ∧ W z < hi} μ := by
  let w0 := hW.mk W
  have hw0 : Measurable w0 := hW.stronglyMeasurable_mk.measurable
  have hrep : MeasurableSet {z | z ∈ E ∧ lo < w0 z ∧ w0 z < hi} :=
    hE.inter ((measurableSet_lt measurable_const hw0).inter
      (measurableSet_lt hw0 measurable_const))
  exact hrep.nullMeasurableSet.congr
    (restricted_predicate_congr hE hW.ae_eq_mk (fun r => lo < r ∧ r < hi)).symm

private theorem exists_dyadic_band_measure_estimate (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      let k := fun j : ℕ => (2:ℝ)^(-(j:ℝ))
      let T := 2*(k M)^(2-p.val)
      ∀ (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)) W G →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)), 0 ≤ W z) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 (7*T/2)),
        ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
          volume {x | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,t)}) →
      let A := {z | z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2) ∧ W z ≤ k M}
      let bands := fun j : ℕ => {z | z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2) ∧
        k (j+1) < W z ∧ W z < k j}
      ∀ j < M, volume A ≤ ENNReal.ofReal (C*T^(1/p.val))*(volume (bands j))^(1-1/p.val) := by
  obtain ⟨Cn,hCn,hP⟩ := exists_spacetime_band_poincare n hn
  obtain ⟨Ce,hCe,henergy⟩ := exists_uniform_dyadic_band_energy n p hp
  let C := (2*Cn/ν)*Ce^(1/p.val)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro M k T W G hraw hnon hhigh A bands j hj
  have hk (i : ℕ) : 0 < k i := Real.rpow_pos_of_pos (by norm_num) _
  have hT : 0 < T := mul_pos (by norm_num) (Real.rpow_pos_of_pos (hk M) _)
  have hstep : k (j+1)=k j/2 := dyadic_band_level_succ j
  have hlohi : k (j+1)<k j := by rw [hstep]; linarith only [hk j]
  have hhi1 : k j ≤ 1 := by
    simpa only [brDyadicLevel,Nat.cast_zero,neg_zero,Real.rpow_zero] using
      brDyadicLevel_antitone (i := 0) (j := j) (Nat.zero_le j)
  have hlow : k M ≤ k (j+1) :=
    brDyadicLevel_antitone (Nat.succ_le_iff.mpr hj)
  let Q := PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2)
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet.prod measurableSet_Ioo
  have hQsub : Q ⊆ PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2) := by
    intro z hz
    exact ⟨hz.1.trans (by norm_num : (3:ℝ)<4),hT.trans hz.2.1,hz.2.2⟩
  have hWQ : AEStronglyMeasurable W (volume.restrict Q) :=
    hraw.1.1.mono_measure (Measure.restrict_mono hQsub le_rfl)
  have hBand : NullMeasurableSet (bands j) volume :=
    restricted_band_nullmeasurable hQ hWQ (k (j+1)) (k j)
  have hBandSub : bands j ⊆ Q := fun z hz => hz.1
  have hBandRaw : bands j ⊆ PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2) := hBandSub.trans hQsub
  have hGBand : AEStronglyMeasurable G (volume.restrict (bands j)) :=
    hraw.1.2.1.mono_measure (Measure.restrict_mono hBandRaw le_rfl)
  have hHolder := band_holder (volume.restrict (bands j)) p hGBand.norm (fun z => norm_nonneg (G z))
  rw [Measure.restrict_apply_univ] at hHolder
  have hE := (henergy M W G hraw hnon j hj.le).2.2
  have hEband : (∫⁻ z in bands j, ENNReal.ofReal (‖G z‖^p.val)) ≤
      ENNReal.ofReal (Ce*(k j)^p.val*T) := by
    calc
      _ = ∫⁻ z in bands j, ENNReal.ofReal (‖if W z < k j then -G z else 0‖^p.val) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem₀ hBand] with z hz
        rw [if_pos hz.2.2,norm_neg]
      _ ≤ ∫⁻ z in Q, ENNReal.ofReal (‖if W z < k j then -G z else 0‖^p.val) :=
        lintegral_mono_set hBandSub
      _ ≤ _ := hE
  have hHolder' := hHolder.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow hEband (by positivity : 0 ≤ 1/p.val)) le_rfl)
  have hPoincare := hP p (7*T/2) T (7*T/2) ν (k (j+1)) (k j) W G hraw
    (fun t ht => ⟨hT.trans ht.1,ht.2⟩) hν hν1 hlohi hhi1 hhigh
  have hAlo : A ⊆ {z | z ∈ Q ∧ W z ≤ k (j+1)} :=
    fun z hz => ⟨hz.1,hz.2.trans hlow⟩
  have hmain := (mul_le_mul' le_rfl (measure_mono hAlo)).trans hPoincare
  have hmain' := hmain.trans (mul_le_mul' le_rfl hHolder')
  have hroot : (Ce*(k j)^p.val*T)^(1/p.val)=Ce^(1/p.val)*(k j)*T^(1/p.val) := by
    rw [Real.mul_rpow (mul_nonneg hCe.le (Real.rpow_nonneg (hk j).le _)) hT.le,
      Real.mul_rpow hCe.le (Real.rpow_nonneg (hk j).le _),
      ← Real.rpow_mul (hk j).le,mul_one_div_cancel p.pos.ne',Real.rpow_one]
  have hcoef : (Cn/ν)*(Ce*(k j)^p.val*T)^(1/p.val)=
      (k j-k (j+1))*(C*T^(1/p.val)) := by
    rw [hroot,hstep]
    dsimp only [C]
    ring
  have hcoefENN : ENNReal.ofReal (Cn/ν)*(ENNReal.ofReal (Ce*(k j)^p.val*T))^(1/p.val)=
      ENNReal.ofReal (k j-k (j+1))*ENNReal.ofReal (C*T^(1/p.val)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (div_pos hCn hν).le,hcoef,
      ENNReal.ofReal_mul (sub_pos.mpr hlohi).le]
  change ENNReal.ofReal (k j-k (j+1))*volume A ≤
    ENNReal.ofReal (Cn/ν)*((ENNReal.ofReal (Ce*(k j)^p.val*T))^(1/p.val)*
      (volume (bands j))^(1-1/p.val)) at hmain'
  rw [← mul_assoc,hcoefENN,mul_assoc] at hmain'
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlohi)).ne'
    ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm] using hmain')

private theorem exists_dyadic_band_decay (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M →
      let k := fun j : ℕ => (2:ℝ)^(-(j:ℝ))
      let T := 2*(k M)^(2-p.val)
      ∀ (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)) W G →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)), 0 ≤ W z) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 (7*T/2)),
        ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
          volume {x | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,t)}) →
      volume {z | z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2) ∧ W z ≤ k M} ≤
        ENNReal.ofReal (C*T*(M:ℝ)^(-(p.val-1)/p.val)) := by
  obtain ⟨Cb,hCb,hband⟩ := exists_dyadic_band_measure_estimate n hn p hp ν hν hν1
  let γ : ℝ := (p.val-1)/p.val
  let V : ℝ := (5/2)*(volume (PParabolic.euclideanBall (n := n) 3)).toReal+1
  let C := Cb*V^γ
  have hγ : 0 < γ := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hV : 0 < V := by dsimp only [V]; positivity
  have hC : 0 < C := mul_pos hCb (Real.rpow_pos_of_pos hV _)
  refine ⟨C,hC,?_⟩
  intro M hM k T W G hraw hnon hhigh
  let Q := PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2)
  let A := {z | z ∈ Q ∧ W z ≤ k M}
  let bands := fun j : ℕ => {z | z ∈ Q ∧ k (j+1)<W z ∧ W z<k j}
  have hT : 0 < T := by dsimp only [T,k]; positivity
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet.prod measurableSet_Ioo
  have hQsub : Q ⊆ PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2) := by
    intro z hz
    exact ⟨hz.1.trans (by norm_num : (3:ℝ)<4),hT.trans hz.2.1,hz.2.2⟩
  have hWQ := hraw.1.1.mono_measure (Measure.restrict_mono hQsub le_rfl)
  have hmeas : ∀ j < M, NullMeasurableSet (bands j) volume :=
    fun j _ => restricted_band_nullmeasurable hQ hWQ (k (j+1)) (k j)
  have hsub : ∀ j < M, bands j ⊆ Q := fun _ _ z hz => hz.1
  have hdisj : Pairwise (fun i j : Fin M => Disjoint (bands i.val) (bands j.val)) :=
    brDyadic_bands_pairwise Q W M
  have hsum : (∑ i : Fin M, volume (bands i.val)) ≤ volume Q := by
    rw [Fin.sum_univ_eq_sum_range (fun j => volume (bands j)) M]
    exact disjoint_band_sum_le_volume volume Q bands M hmeas hsub hdisj
  have hvolQ : volume Q ≤ ENNReal.ofReal (V*T) := by
    have hBfin : volume (PParabolic.euclideanBall (n := n) 3) ≠ ⊤ :=
      (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top.ne
    have heq : volume Q=ENNReal.ofReal ((5/2)*(volume (PParabolic.euclideanBall (n := n) 3)).toReal*T) := by
      dsimp only [Q]
      rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
      conv_lhs => rw [← ENNReal.ofReal_toReal hBfin,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1
      ring
    rw [heq]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [V]
    nlinarith only [hT]
  have hbands : ∀ i : Fin M, volume A ≤
      ENNReal.ofReal (Cb*T^(1/p.val))*(volume (bands i.val))^(1-1/p.val) :=
    fun i => hband M W G hraw hnon hhigh i.val i.isLt
  have hdec := finite_band_decay p.one_lt hM (fun i : Fin M => volume (bands i.val))
    hbands (hsum.trans hvolQ)
  have hMreal : 0 < (M:ℝ) := by exact_mod_cast hM
  have hexp : 1/p.val+γ=1 := by dsimp only [γ]; field_simp [p.pos.ne']; ring
  have hγexp : -γ=-(p.val-1)/p.val := by dsimp only [γ]; ring
  have hcoef : (Cb*T^(1/p.val))*(V*T)^γ/(M:ℝ)^γ =
      C*T*(M:ℝ)^(-(p.val-1)/p.val) := by
    rw [Real.mul_rpow hV.le hT.le]
    calc
      _ = Cb*V^γ*(T^(1/p.val)*T^γ)/(M:ℝ)^γ := by ring
      _ = Cb*V^γ*T/(M:ℝ)^γ := by rw [← Real.rpow_add hT,hexp,Real.rpow_one]
      _ = C*T*(M:ℝ)^(-(p.val-1)/p.val) := by
        rw [← hγexp,Real.rpow_neg hMreal.le]
        dsimp only [C]
        ring
  have hcoefENN : ENNReal.ofReal (Cb*T^(1/p.val))*(ENNReal.ofReal (V*T))^γ/
      (M:ℝ≥0∞)^γ=ENNReal.ofReal (C*T*(M:ℝ)^(-(p.val-1)/p.val)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos hV hT).le hγ.le,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast M,
      ENNReal.ofReal_rpow_of_nonneg hMreal.le hγ.le,
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hMreal _),hcoef]
  exact hdec.trans_eq hcoefENN

private theorem exists_literal_zero_set_poincare (n : ℕ) (hn : 2 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n),
      MemLp f 1 (volume.restrict (PParabolic.euclideanBall 3)) →
      MemLp g 1 (volume.restrict (PParabolic.euclideanBall 3)) →
      PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) f (fun x => (g x).toVec) →
      ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x | x ∈ PParabolic.euclideanBall 3 ∧ f x=0} →
      (∫⁻ x in PParabolic.euclideanBall 3, ENNReal.ofReal |f x|) ≤
        ENNReal.ofReal (Cn/ν)*(∫⁻ x in PParabolic.euclideanBall 3, ENNReal.ofReal ‖g x‖) := by
  obtain ⟨Cn,hCn,hP⟩ := br_W11_zero_set_poincare_lintegral n hn
  refine ⟨Cn,hCn,?_⟩
  intro ν hν hν1 f g hf hg hgrad hvol
  let B := PParabolic.euclideanBall (n := n) 3
  let f0 := hf.aestronglyMeasurable.mk f
  let Z := {x | x ∈ B ∧ f0 x=0}
  have hB : MeasurableSet B := (PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet
  have hZ : MeasurableSet Z := hB.inter (measurableSet_eq_fun hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const)
  have hZsub : Z ⊆ B := fun x hx => hx.1
  have heq : f =ᵐ[volume.restrict B] f0 := hf.aestronglyMeasurable.ae_eq_mk
  have hZeq : volume {x | x ∈ B ∧ f x=0}=volume Z :=
    measure_congr (restricted_predicate_congr hB heq (fun r => r=0))
  have hvolZ : ENNReal.ofReal ν*volume B ≤ volume Z := by rw [← hZeq]; exact hvol
  have hzeroZ : ∀ᵐ x ∂volume.restrict Z, f x=0 := by
    filter_upwards [heq.filter_mono (ae_mono (Measure.restrict_mono hZsub le_rfl)),ae_restrict_mem hZ]
      with x hx hxZ
    exact hx.trans hxZ.2
  exact hP f g ν hf hg hgrad hν hν1 Z hZ hZsub
    (br2_ennreal_volume_lower_bound volume B Z ν hZsub
      (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top hν.le hvolZ) hzeroZ

private theorem raw_product_neg_local_subsolution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) u G) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b (fun z => -u z) (fun z => -G z) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b=volume.restrict (D ×ˢ Ioo a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [hμ]
    exact hu.1.1.neg
  · rw [hμ]
    exact hu.1.2.1.neg
  · intro E hE hcE hED s t has hst htb
    have hslab : closure E ×ˢ Icc s t ⊆ D ×ˢ Ioo a b := by
      intro z hz
      exact ⟨hED hz.1,has.trans_le hz.2.1,hz.2.2.trans_lt htb⟩
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := (hu.1.2.2 E hE hcE s t hst hslab)))
  · intro φ hφ
    have hpos := hu.2 φ hφ
    rw [hμ]
    have hneg : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z) (fun z => -G z) φ.val=
        fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left]
      ring
    rw [hneg,integral_neg]
    exact neg_nonpos.mpr hpos

private theorem raw_product_deficit_subsolution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    {Z : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hZ : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) Z G)
    (hnon : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 0 ≤ Z z) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b
      (fun z => 1-min (Z z) 1) (fun z => if Z z<1 then -G z else 0) ∧
    (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ 1-min (Z z) 1 ∧ 1-min (Z z) 1 ≤ 1) ∧
    (∀ z, 1 ≤ Z z → 1-min (Z z) 1=0) := by
  have hmin := PParabolic.IsWeakSupersolutionWith.min_const (hD.prod isOpen_Ioo) hZ 1
  have hsub := raw_product_neg_local_subsolution hmin
  have hadd := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const (h := hsub) 1)
  have hlocal : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b
      (fun z => 1-min (Z z) 1) (fun z => if Z z<1 then -G z else 0) := by
    simpa only [sub_eq_add_neg,add_comm,neg_ite,neg_zero] using hadd
  refine ⟨hlocal,?_,?_⟩
  · have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ Z z := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnon
    filter_upwards [hnon'] with z hz
    have hmin0 : 0 ≤ min (Z z) 1 := le_min hz zero_le_one
    have hmin1 : min (Z z) 1 ≤ 1 := min_le_right _ _
    constructor <;> linarith only [hmin0,hmin1]
  · intro z hz
    rw [min_eq_right hz,sub_self]

private theorem exists_moser_exceptional_set_bound (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ D : ℝ, 0 < D ∧ ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
      ∀ M : ℝ,
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1, 1 ≤ v z ∧ v z ≤ M) →
      essSup v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2)) ≤
        D*((PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 2) 0 1) Set.univ).toReal+
        D*M^(p.val-1)*((PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1) {z | 1 < v z}).toReal := by
  obtain ⟨C,γ,hC,_hγ,hmoser⟩ := PParabolic.moser_degenerate n hn p hp 1 zero_lt_one
  let D := C/(1/2:ℝ)^γ
  have hD : 0 < D := div_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨D,hD,?_⟩
  intro v g H M hrange
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 2) 0 1
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) 2)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict (PParabolic.euclideanBall (n := n) 2)).prod (volume.restrict (Ioo (0:ℝ) 1))))
  have hμeq : PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) 1=μ := by
    norm_num only [PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure,show (1:ℝ)+1=2 by norm_num,
      sub_self,zero_div,μ]
  have hq : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hE : NullMeasurableSet {z | 1 < v z} μ :=
    nullMeasurableSet_lt aemeasurable_const H.value_aestronglyMeasurable.aemeasurable
  have hInd : Integrable ({z | 1 < v z}.indicator (fun _ => M^(p.val-1))) μ :=
    (integrable_const (M^(p.val-1))).indicator₀ hE
  have hpow : Integrable (fun z => v z^(p.val-1)) μ := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable H.toHasLocalEnergy hrange le_rfl (p.val-1)
    change Integrable (fun z => v z^(p.val-1)) (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure 1) at h
    rwa [hμeq] at h
  have hbound : (∫ z, v z^(p.val-1) ∂μ) ≤
      (μ Set.univ).toReal+M^(p.val-1)*(μ {z | 1 < v z}).toReal := by
    have hpt : ∀ᵐ z ∂μ, v z^(p.val-1) ≤
        1+{z | 1 < v z}.indicator (fun _ => M^(p.val-1)) z := by
      filter_upwards [hrange] with z hz
      by_cases hlow : 1 < v z
      · rw [Set.indicator_of_mem (show z ∈ {z | 1 < v z} from hlow)]
        have h := Real.rpow_le_rpow (zero_le_one.trans hz.1) hz.2 hq.le
        linarith only [h]
      · rw [Set.indicator_of_notMem (show z ∉ {z | 1 < v z} from hlow)]
        have hv : v z=1 := le_antisymm (le_of_not_gt hlow) hz.1
        simp only [hv,Real.one_rpow,add_zero,le_refl]
    have hi := integral_mono_ae hpow ((integrable_const 1).add hInd) hpt
    change (∫ z, v z^(p.val-1) ∂μ) ≤
      ∫ z, 1+{z | 1 < v z}.indicator (fun _ => M^(p.val-1)) z ∂μ at hi
    simp only [integral_add (integrable_const 1) hInd,integral_indicator₀ hE,
      integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,mul_one] at hi
    exact hi.trans_eq (by ring)
  have hm := hmoser v g H M hrange (1/2) 1 (by norm_num) (by norm_num) le_rfl
  have hm' : essSup v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2)) ≤ D*(∫ z, v z^(p.val-1) ∂μ) := by
    simpa only [show p.val-2+1=p.val-1 by ring,show (1:ℝ)-1/2=1/2 by norm_num,
      one_div_one,Real.rpow_one,hμeq,D] using hm
  have h := hm'.trans (mul_le_mul_of_nonneg_left hbound hD.le)
  exact h.trans_eq (by ring)


private theorem map_time_affine_restrict {n : ℕ} (s : ℝ) {L : ℝ} (hL : 0 < L)
    (U : Set (PParabolic.Space n × ℝ)) :
    Measure.map (fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2))
      (volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U)) =
      ENNReal.ofReal L⁻¹ • volume.restrict U := by
  have hg := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict (0 : PParabolic.Space n) s zero_lt_one hL univ univ
  simp only [preimage_univ,Measure.restrict_univ,one_pow,one_mul,
    ← Measure.volume_eq_prod] at hg
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s 1 L =
      fun z => (z.1,s+L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,one_smul,zero_add]
  rw [he] at hg
  have hr := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) s zero_lt_one hL).restrict_map volume U
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv,he] at hr
  rw [← hr,hg,Measure.restrict_smul]

private theorem ae_time_affine_iff {n : ℕ} (s : ℝ) {L : ℝ} (hL : 0 < L)
    (U : Set (PParabolic.Space n × ℝ)) (P : PParabolic.Space n × ℝ → Prop) :
    (∀ᵐ z ∂volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U),
      P (z.1,s+L*z.2)) ↔ ∀ᵐ z ∂volume.restrict U, P z := by
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s 1 L =
      fun z => (z.1,s+L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,one_smul,zero_add]
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) s zero_lt_one hL).measurableEmbedding.ae_map_iff
    (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U)) (p := P)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv,he] at hm
  rw [map_time_affine_restrict s hL U,Measure.ae_ennreal_smul_measure_iff (by positivity)] at hm
  exact hm.symm

private theorem aestronglyMeasurable_time_affine {n : ℕ} {E : Type*} [TopologicalSpace E]
    (s : ℝ) {L : ℝ} (hL : 0 < L) (U : Set (PParabolic.Space n × ℝ))
    (f : PParabolic.Space n × ℝ → E) (hf : AEStronglyMeasurable f (volume.restrict U)) :
    AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => f (z.1,s+L*z.2))
      (volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U)) := by
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s 1 L =
      fun z => (z.1,s+L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,one_smul,zero_add]
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) s zero_lt_one hL).measurableEmbedding.aestronglyMeasurable_map_iff
    (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U)) (g := f)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv,he] at hm
  rw [map_time_affine_restrict s hL U] at hm
  exact hm.mp (hf.smul_measure _)

private theorem raw_energy_time_affine {n : ℕ} (p : PParabolic.Exponent) (s K L : ℝ)
    (hK : 0 < K) (hL : 0 < L) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U)
      (fun z => K⁻¹*u (z.1,s+L*z.2)) (fun z => K⁻¹ • G (z.1,s+L*z.2)) := by
  have hv := aestronglyMeasurable_time_affine s hL U u hu.1
  have hg := aestronglyMeasurable_time_affine s hL U G hu.2.1
  refine ⟨hv.const_mul _,hg.const_smul (K⁻¹),?_⟩
  intro D hD hc a b hab hDU
  have hDU' : closure D ×ˢ Icc (s+L*a) (s+L*b) ⊆ U := by
    intro y hy
    have ht : (y.2-s)/L ∈ Icc a b := by
      constructor
      · apply (le_div_iff₀ hL).mpr
        linarith only [hy.2.1]
      · apply (div_le_iff₀ hL).mpr
        linarith only [hy.2.2]
    have hz := hDU (show (y.1,(y.2-s)/L) ∈ closure D ×ˢ Icc a b from ⟨hy.1,ht⟩)
    change (y.1,s+L*((y.2-s)/L)) ∈ U at hz
    simpa only [mul_div_cancel₀ _ hL.ne',add_sub_cancel] using hz
  have hE := hu.2.2 D hD hc (s+L*a) (s+L*b)
    (add_lt_add_right (mul_lt_mul_of_pos_left hab hL) s) hDU'
  have hs := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hE (0 : PParabolic.Space n) s zero_lt_one hL hK
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 = id := by
    funext x
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,one_smul,zero_add,id_eq]
  have hv : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) s 1 L K u =
      fun z => K⁻¹*u (z.1,s+L*z.2) := by
    funext z
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,one_smul,zero_add]
  have hg : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) s 1 L K G =
      fun z => K⁻¹ • G (z.1,s+L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient,one_smul,zero_add,one_div]
  rw [hv,hg,he,Set.preimage_id] at hs
  simpa only [add_sub_cancel_left,mul_div_cancel_left₀ _ hL.ne'] using hs

private theorem raw_supersolution_time_affine {n : ℕ} (p : PParabolic.Exponent) (s K L : ℝ)
    (hK : 0 < K) (hL : 0 < L) (hscale : L*K^(p.val-2)=1)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hu : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U)
      (fun z => K⁻¹*u (z.1,s+L*z.2)) (fun z => K⁻¹ • G (z.1,s+L*z.2)) := by
  refine ⟨raw_energy_time_affine p s K L hK hL U u G hu.1,?_⟩
  intro φ hφ
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) s zero_lt_one hL
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s 1 L =
      fun z => (z.1,s+L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,one_smul,zero_add]
  have htest : PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) s 1 L φ = φ.val ∘ e.symm := by
    funext z
    rw [Function.comp_apply,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
    rfl
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) s 1 L φ,by
    refine ⟨?_,?_,?_⟩
    · unfold PParabolic.Equation.LocalEnergy.Scaling.pushedTest
      apply φ.property.1.comp
      fun_prop
    · rw [htest]
      exact φ.property.2.1.comp_homeomorph e.symm
    · rw [htest,tsupport_comp_eq_preimage]
      intro z hz
      have hm := φ.property.2.2 hz
      change (fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) (e.symm z) ∈ U at hm
      rw [← he] at hm
      change e (e.symm z) ∈ U at hm
      simpa only [e.apply_symm_apply] using hm⟩
  have hbal : L*K^(p.val-2)/(1:ℝ)^p.val=1 := by
    simpa only [Real.one_rpow,div_one] using hscale
  have hi (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => K⁻¹*u (z.1,s+L*z.2))
        (fun z => K⁻¹ • G (z.1,s+L*z.2)) φ.val z =
      (L/K)*PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val (z.1,s+L*z.2) := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p (0 : PParabolic.Space n) s zero_lt_one hL hK hbal
      u G φ.property.1 z
    have hv : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) s 1 L K u =
        fun z => K⁻¹*u (z.1,s+L*z.2) := by
      funext y
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,one_smul,zero_add]
    have hg : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) s 1 L K G =
        fun z => K⁻¹ • G (z.1,s+L*z.2) := by
      funext y
      simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient,one_smul,zero_add,one_div]
    rw [hv,hg,he] at h
    exact h
  have hm := integral_map_equiv
    (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U))
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) s zero_lt_one hL)
    (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv,he] at hm
  have hint : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val (z.1,s+L*z.2)
      ∂volume.restrict ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' U)) =
      L⁻¹*∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U := by
    rw [← hm,map_time_affine_restrict s hL U,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.mpr hL).le,smul_eq_mul]
  simp_rw [hi]
  rw [integral_const_mul,hint]
  exact mul_nonneg (div_pos hL hK).le
    (mul_nonneg (inv_pos.mpr hL).le (hu.2 ψ (fun z => hφ _)))

private theorem terminal_normalization {n : ℕ} (p : PParabolic.Exponent) {k : ℝ} (hk : 0 < k)
    (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.euclideanBall 3 ×ˢ Ioo (2*k^(2-p.val)) (7*(2*k^(2-p.val))/2)) W G)
    (hnon : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall 3 ×ˢ Ioo (2*k^(2-p.val)) (7*(2*k^(2-p.val))/2)), 0 ≤ W z) :
    let T := 2*k^(2-p.val)
    let Z := fun z : PParabolic.Space n × ℝ => k⁻¹*W (z.1,T+k^(2-p.val)*z.2)
    let GZ := fun z : PParabolic.Space n × ℝ => k⁻¹ • G (z.1,T+k^(2-p.val)*z.2)
    PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 3 ×ˢ Ioo (0:ℝ) 5) Z GZ ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 3 ×ˢ Ioo (0:ℝ) 5), 0 ≤ Z z) ∧
    (∀ z : PParabolic.Space n × ℝ, z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo (0:ℝ) 5 ↔
      (z.1,T+k^(2-p.val)*z.2) ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2)) := by
  intro T Z GZ
  have hL : 0 < k^(2-p.val) := Real.rpow_pos_of_pos hk _
  have hpre : (fun z : PParabolic.Space n × ℝ => (z.1,T+k^(2-p.val)*z.2)) ⁻¹'
      (PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2)) = PParabolic.euclideanBall 3 ×ˢ Ioo (0:ℝ) 5 := by
    ext z
    change (z.1 ∈ PParabolic.euclideanBall 3 ∧ T < T+k^(2-p.val)*z.2 ∧
      T+k^(2-p.val)*z.2 < 7*T/2) ↔ _
    have ht0 : T < T+k^(2-p.val)*z.2 ↔ 0 < z.2 := by
      simpa only [lt_add_iff_pos_right] using (mul_pos_iff_of_pos_left hL)
    have ht5 : T+k^(2-p.val)*z.2 < 7*T/2 ↔ z.2 < 5 := by
      dsimp only [T]
      constructor <;> intro h
      · apply (mul_lt_mul_iff_right₀ hL).mp
        nlinarith only [h]
      · have hm := mul_lt_mul_of_pos_left h hL
        nlinarith only [hm]
    exact and_congr_right (fun _ => and_congr ht0 ht5)
  have hs := raw_supersolution_time_affine p T k (k^(2-p.val)) hk hL
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance p.val k hk) _ W G hraw
  rw [hpre] at hs
  refine ⟨hs,?_,?_⟩
  · have h := (ae_time_affine_iff T hL _ (fun z => 0 ≤ W z)).mpr hnon
    rw [hpre] at h
    exact h.mono (fun z hz => mul_nonneg (inv_pos.mpr hk).le hz)
  · intro z
    exact (Set.ext_iff.mp hpre z).symm

private theorem volume_preimage_time_affine {n : ℕ} (s : ℝ) {L : ℝ} (hL : 0 < L)
    (A : Set (PParabolic.Space n × ℝ)) :
    volume ((fun z : PParabolic.Space n × ℝ => (z.1,s+L*z.2)) ⁻¹' A) =
      ENNReal.ofReal L⁻¹*volume A := by
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s 1 L =
      fun z => (z.1,s+L*z.2) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,one_smul,zero_add]
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) s zero_lt_one hL).measurableEmbedding.map_apply volume A
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv,he] at hm
  have hmap := map_time_affine_restrict (n := n) s hL univ
  simp only [preimage_univ,Measure.restrict_univ] at hmap
  rw [← hm,hmap]
  rfl

private theorem terminal_low_set_jacobian {n : ℕ} (p : PParabolic.Exponent) {k : ℝ} (hk : 0 < k)
    (W : PParabolic.Space n × ℝ → ℝ) :
    let L := k^(2-p.val)
    let T := 2*L
    let Z := fun z : PParabolic.Space n × ℝ => k⁻¹*W (z.1,T+L*z.2)
    volume ((PParabolic.euclideanBall 3 ×ˢ Ioo (0:ℝ) 5) ∩ {z | Z z ≤ 1}) =
      ENNReal.ofReal L⁻¹*volume {z | z ∈ PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2) ∧ W z ≤ k} ∧
    volume (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0:ℝ) 5) =
      ENNReal.ofReal L⁻¹*volume (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2)) := by
  intro L T Z
  have hL : 0 < L := Real.rpow_pos_of_pos hk _
  have hgeom (z : PParabolic.Space n × ℝ) :
      (z.1,T+L*z.2) ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2) ↔
        z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo (0:ℝ) 5 := by
    change (_ ∧ T < T+L*z.2 ∧ T+L*z.2 < 7*T/2) ↔ _
    constructor
    · rintro ⟨hx,ht0,ht5⟩
      refine ⟨hx,?_,?_⟩
      · exact (mul_pos_iff_of_pos_left hL).mp ((lt_add_iff_pos_right T).mp ht0)
      · apply (mul_lt_mul_iff_right₀ hL).mp
        dsimp only [T] at ht5
        linarith only [ht5]
    · rintro ⟨hx,ht0,ht5⟩
      refine ⟨hx,lt_add_of_pos_right T (mul_pos hL ht0),?_⟩
      have hm := mul_lt_mul_of_pos_left ht5 hL
      dsimp only [T]
      linarith only [hm]
  have hval (z : PParabolic.Space n × ℝ) : Z z ≤ 1 ↔ W (z.1,T+L*z.2) ≤ k := by
    dsimp only [Z]
    rw [inv_mul_le_iff₀ hk,mul_one]
  constructor
  · rw [← volume_preimage_time_affine T hL]
    congr 1
    ext z
    exact and_congr (hgeom z).symm (hval z)
  · rw [← volume_preimage_time_affine T hL]
    congr 1
    ext z
    exact (hgeom z).symm

private theorem terminal_low_set_relative {n : ℕ} (p : PParabolic.Exponent) {k : ℝ} (hk : 0 < k)
    (W : PParabolic.Space n × ℝ → ℝ) {ε : ℝ}
    (hsmall : volume {z | z ∈ PParabolic.euclideanBall (n := n) 3 ×ˢ
        Ioo (2*k^(2-p.val)) (7*(2*k^(2-p.val))/2) ∧ W z ≤ k} ≤
      ENNReal.ofReal ε*volume (PParabolic.euclideanBall (n := n) 3 ×ˢ
        Ioo (2*k^(2-p.val)) (7*(2*k^(2-p.val))/2))) :
    volume ((PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0:ℝ) 5) ∩
      {z | k⁻¹*W (z.1,2*k^(2-p.val)+k^(2-p.val)*z.2) ≤ 1}) ≤
      ENNReal.ofReal ε*volume (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0:ℝ) 5) := by
  obtain ⟨hA,hQ⟩ := terminal_low_set_jacobian p hk W
  dsimp only at hA hQ
  rw [hA,hQ]
  exact (mul_le_mul' le_rfl hsmall).trans_eq (by ring)

private theorem terminal_receiver_order {n : ℕ} (p : PParabolic.Exponent) {k : ℝ} (hk : 0 < k)
    (D : Set (PParabolic.Space n)) (W : PParabolic.Space n × ℝ → ℝ) :
    let T := 2*k^(2-p.val)
    (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (4:ℝ) 5),
      1/2 ≤ k⁻¹*W (z.1,T+k^(2-p.val)*z.2)) ↔
    ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (3*T) (7*T/2)), k/2 ≤ W z := by
  intro T
  have hL : 0 < k^(2-p.val) := Real.rpow_pos_of_pos hk _
  have hgeom : (fun z : PParabolic.Space n × ℝ => (z.1,T+k^(2-p.val)*z.2)) ⁻¹'
      (D ×ˢ Ioo (3*T) (7*T/2)) = D ×ˢ Ioo (4:ℝ) 5 := by
    ext z
    change (_ ∧ 3*T < T+k^(2-p.val)*z.2 ∧
      T+k^(2-p.val)*z.2 < 7*T/2) ↔ _
    have hlo : 3*T < T+k^(2-p.val)*z.2 ↔ 4 < z.2 := by
      dsimp only [T]
      constructor <;> intro h
      · apply (mul_lt_mul_iff_right₀ hL).mp
        linarith only [h]
      · have hm := mul_lt_mul_of_pos_left h hL
        linarith only [hm]
    have hhi : T+k^(2-p.val)*z.2 < 7*T/2 ↔ z.2 < 5 := by
      dsimp only [T]
      constructor <;> intro h
      · apply (mul_lt_mul_iff_right₀ hL).mp
        linarith only [h]
      · have hm := mul_lt_mul_of_pos_left h hL
        linarith only [hm]
    exact and_congr_right (fun _ => and_congr hlo hhi)
  have h := ae_time_affine_iff T hL (D ×ˢ Ioo (3*T) (7*T/2)) (fun z => k/2 ≤ W z)
  rw [hgeom] at h
  simpa only [le_inv_mul_iff₀ hk,mul_one_div] using h

private theorem volume_image_differentiable_null (q q' : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hinj : Function.Injective q)
    {A : Set ℝ} (hA : volume A=0) : volume (q '' A)=0 := by
  let B := toMeasurable volume A
  have hB : MeasurableSet B := measurableSet_toMeasurable volume A
  have hB0 : volume B=0 := (measure_toMeasurable A).trans hA
  have hi := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun t _ => (hq t).hasDerivWithinAt) hinj.injOn (fun _ => (1:ℝ≥0∞))
  have hrestrict : volume.restrict B=0 := Measure.restrict_eq_zero.mpr hB0
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul,hrestrict,
    lintegral_zero_measure] at hi
  exact measure_mono_null (image_mono (subset_toMeasurable volume A)) hi

private theorem volume_spacetime_clock_image_null {n : ℕ} (q q' : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hinj : Function.Injective q)
    {A : Set (PParabolic.Space n × ℝ)} (hA : volume A=0) :
    volume ((fun z : PParabolic.Space n × ℝ => (z.1,q z.2)) '' A)=0 := by
  let B := toMeasurable volume A
  let F := fun z : PParabolic.Space n × ℝ => (z.1,q z.2)
  have hB : MeasurableSet B := measurableSet_toMeasurable volume A
  have hB0 : volume B=0 := (measure_toMeasurable A).trans hA
  have hcont : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)
  have hF : MeasurableEmbedding F := by
    change MeasurableEmbedding (Prod.map id q)
    exact MeasurableEmbedding.id.prodMap (hcont.measurableEmbedding hinj)
  have hFB : MeasurableSet (F '' B) := hF.measurableSet_image.mpr hB
  have hBae : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ∀ᵐ t ∂(volume : Measure ℝ),
      (x,t) ∉ B := by
    have hb : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), z ∉ B :=
      measure_eq_zero_iff_ae_notMem.mp hB0
    rw [Measure.volume_eq_prod] at hb
    exact Measure.ae_ae_of_ae_prod (p := fun z => z ∉ B) hb
  have hFB0 : volume (F '' B)=0 := by
    rw [Measure.volume_eq_prod,Measure.prod_apply hFB]
    have hzero : (fun x : PParabolic.Space n => volume (Prod.mk x ⁻¹' (F '' B))) =ᵐ[volume]
        fun _ => (0:ℝ≥0∞) := by
      filter_upwards [hBae] with x hx
      have hs : Prod.mk x ⁻¹' (F '' B)=q '' (Prod.mk x ⁻¹' B) := by
        ext t
        constructor
        · rintro ⟨z,hz,heq⟩
          have hfst : z.1=x := congrArg Prod.fst heq
          have hsnd : q z.2=t := congrArg Prod.snd heq
          have hz' : (z.1,z.2) ∈ B := hz
          rw [hfst] at hz'
          exact ⟨z.2,hz',hsnd⟩
        · rintro ⟨s,hs,hst⟩
          exact ⟨(x,s),hs,Prod.ext rfl hst⟩
      rw [hs]
      exact volume_image_differentiable_null q q' hq hinj
        (measure_eq_zero_iff_ae_notMem.mpr hx)
    rw [lintegral_congr_ae hzero,lintegral_zero]
  exact measure_mono_null (image_mono (subset_toMeasurable volume A)) hFB0

private theorem ae_clock_forward {n : ℕ} (D : Set (PParabolic.Space n)) (hD : MeasurableSet D)
    (q q' : ℝ → ℝ) (hq : ∀ t, HasDerivAt q (q' t) t) (hmono : StrictMono q)
    (a b : ℝ) (P : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), P (z.1,q z.2)) :
    ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (q a) (q b)), P z := by
  let E := {z : PParabolic.Space n × ℝ | z ∈ D ×ˢ Ioo a b ∧ ¬ P (z.1,q z.2)}
  have hE0 : volume E=0 := by
    have h := (ae_restrict_iff' (hD.prod measurableSet_Ioo)).mp hP
    have hz := ae_iff.mp h
    have heq : E={z | ¬ (z ∈ D ×ˢ Ioo a b → P (z.1,q z.2))} := by
      ext z
      simp only [E,mem_ofPred_eq,Classical.not_imp]
    rw [heq]
    exact hz
  have hImage0 := volume_spacetime_clock_image_null q q' hq hmono.injective hE0
  have hcont : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)
  have htime := hcont.image_Ioo_of_strictMono hmono (a := a) (b := b)
  apply (ae_restrict_iff' (hD.prod measurableSet_Ioo)).mpr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hImage0] with z hz hzD
  by_contra hnot
  obtain ⟨s,hs,hsz⟩ := (Set.ext_iff.mp htime z.2).mpr hzD.2
  apply hz
  exact ⟨(z.1,s),⟨⟨hzD.1,hs⟩,by simpa only [hsz] using hnot⟩,Prod.ext rfl hsz⟩

private theorem exponential_terminal_ae_transfer {n : ℕ} {p : PParabolic.Exponent}
    {N c κ S T ℓ : ℝ} (hN : 0 < N) (hc : 0 < c) (hκ : 0 < κ)
    (hp : 2 < p.val) (hℓ : 0 ≤ ℓ) (D : Set (PParabolic.Space n)) (hD : MeasurableSet D)
    (u W : PParabolic.Space n × ℝ → ℝ)
    (hid : ∀ x σ, u (x,S+N^(2-p.val)*br2Clock (κ*(p.val-2)) (c^(2-p.val)*σ)) =
      N*c*Real.exp (-κ*c^(2-p.val)*σ)*W (x,σ))
    (hW : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (3*T) (7*T/2)), ℓ ≤ W z) :
    ∀ᵐ z ∂volume.restrict (D ×ˢ
      Ioo (S+N^(2-p.val)*br2Clock (κ*(p.val-2)) (c^(2-p.val)*3*T))
        (S+N^(2-p.val)*br2Clock (κ*(p.val-2)) (c^(2-p.val)*7*T/2))),
      N*c*ℓ*Real.exp (-κ*c^(2-p.val)*7*T/2) ≤ u z := by
  let q := fun σ => S+N^(2-p.val)*br2Clock (κ*(p.val-2)) (c^(2-p.val)*σ)
  let q' := fun σ => (c⁻¹*N⁻¹*Real.exp (κ*c^(2-p.val)*σ))^(p.val-2)
  have hq : ∀ σ, HasDerivAt q (q' σ) σ := fun σ =>
    (br2_intrinsic_q_hasDerivAt hN hc hκ hp).const_add S
  have hmono : StrictMono q := by
    intro a b hab
    dsimp only [q]
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hN _)
    apply br2Clock_strictMono (mul_pos hκ (sub_pos.mpr hp))
    exact mul_lt_mul_of_pos_left hab (Real.rpow_pos_of_pos hc _)
  have hP : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (3*T) (7*T/2)),
      N*c*ℓ*Real.exp (-κ*c^(2-p.val)*7*T/2) ≤ u (z.1,q z.2) := by
    filter_upwards [hW,ae_restrict_mem (hD.prod measurableSet_Ioo)] with z hz hzD
    rw [show u (z.1,q z.2)=N*c*Real.exp (-κ*c^(2-p.val)*z.2)*W z from hid z.1 z.2]
    have hcoef : 0 < N*c*Real.exp (-κ*c^(2-p.val)*z.2) := by positivity
    have hexp : Real.exp (-κ*c^(2-p.val)*7*T/2) ≤ Real.exp (-κ*c^(2-p.val)*z.2) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hzD.2.2.le
        (mul_nonneg hκ.le (Real.rpow_pos_of_pos hc (2-p.val)).le)
      linarith only [hh]
    have hbound := mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (mul_pos hN hc).le hℓ)
    calc
      _ ≤ N*c*ℓ*Real.exp (-κ*c^(2-p.val)*z.2) := hbound
      _ = (N*c*Real.exp (-κ*c^(2-p.val)*z.2))*ℓ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz hcoef.le
  have h := ae_clock_forward D hD q q' hq hmono (3*T) (7*T/2)
    (fun z => N*c*ℓ*Real.exp (-κ*c^(2-p.val)*7*T/2) ≤ u z) hP
  simpa only [q,mul_assoc,mul_div_assoc] using h

private theorem dyadic_intrinsic_time_identity (p : PParabolic.Exponent) (M : ℕ) :
    2*((2:ℝ)^(-(M:ℝ)))^(2-p.val)=(2:ℝ)^(1+(M:ℝ)*(p.val-2)) := by
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : -(M:ℝ)*(2-p.val)=(M:ℝ)*(p.val-2) := by ring
  rw [he,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]

private theorem exponential_clock_separation {a d S0 T : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hS : 0 ≤ S0)
    (hT : 2*Real.log (8+4*a*S0+2*a)/(a*d) ≤ T) :
    2 ≤ S0+br2Clock a (d*7*T/2) ∧
    S0+br2Clock a (d*3*T) ≤ (S0+br2Clock a (d*7*T/2))/4 := by
  let x := a*d*T/2
  let R := 8+4*a*S0+2*a
  have hR : 0 < R := by dsimp only [R]; positivity
  have hlog : Real.log R ≤ x := by
    have h := (div_le_iff₀ (mul_pos ha hd)).mp hT
    dsimp only [R,x]
    linarith only [h]
  have he : R ≤ Real.exp x := by
    rw [← Real.exp_log hR]
    exact Real.exp_le_exp.mpr hlog
  have hR1 : 1 ≤ R := by dsimp only [R]; nlinarith only [ha,hS,mul_nonneg ha.le hS]
  have hx : 0 ≤ x := by
    have hh : 1 ≤ Real.exp x := hR1.trans he
    rwa [Real.one_le_exp_iff] at hh
  have h6 : 1 ≤ Real.exp (6*x) := Real.one_le_exp_iff.mpr (by linarith only [hx])
  have h7 : Real.exp (7*x)=Real.exp (6*x)*Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdom : R*Real.exp (6*x) ≤ Real.exp (7*x) := by
    rw [h7,mul_comm R]
    exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
  have hR6 : R ≤ R*Real.exp (6*x) := le_mul_of_one_le_right hR.le h6
  have hexp7 : R ≤ Real.exp (7*x) := hR6.trans hdom
  have hargs : a*(d*7*T/2)=7*x ∧ a*(d*3*T)=6*x := by
    dsimp only [x]
    constructor <;> ring
  dsimp only [br2Clock]
  rw [hargs.1,hargs.2]
  constructor
  · have hdiff : (2-S0)*a ≤ Real.exp (7*x)-1 := by
      dsimp only [R] at hexp7
      nlinarith only [hexp7,ha,hS,mul_nonneg ha.le hS]
    have hdiv := (le_div_iff₀ ha).mpr hdiff
    linarith only [hdiv]
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have hextra : 4*a*S0 ≤ 4*a*S0*Real.exp (6*x) :=
      le_mul_of_one_le_right (by positivity) h6
    dsimp only [R] at hdom
    apply (mul_le_mul_iff_left₀ ha).mp
    field_simp [ha.ne']
    simp only [mul_comm x 7]
    nlinarith only [hdom,hextra,h6,ha,hS,mul_nonneg ha.le hS,
      mul_nonneg ha.le (Real.exp_pos (6*x)).le]

private theorem choose_band_depth {p : PParabolic.Exponent} (hp : 2 < p.val)
    {c κ S0 C Cvol η : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hS : 0 ≤ S0) (hη : 0 < η) :
    ∃ M0 : ℕ, 0 < M0 ∧ ∀ M : ℕ, M0 ≤ M →
      let k := (2:ℝ)^(-(M:ℝ))
      let T := 2*k^(2-p.val)
      let TD := S0+br2Clock (κ*(p.val-2)) (c^(2-p.val)*7*T/2)
      let μ := c*(2:ℝ)^(-(M:ℝ)-1)*Real.exp (-κ*c^(2-p.val)*7*T/2)
      T=(2:ℝ)^(1+(M:ℝ)*(p.val-2)) ∧ 2 ≤ TD ∧ 0 < μ ∧
      S0+br2Clock (κ*(p.val-2)) (c^(2-p.val)*3*T) ≤ TD/4 ∧
      S0+br2Clock (κ*(p.val-2)) (c^(2-p.val)*3*T) ≤ TD/2 ∧
      C*(M:ℝ)^(-(p.val-1)/p.val)*Cvol ≤ η := by
  let a := κ*(p.val-2)
  let d := c^(2-p.val)
  have ha : 0 < a := mul_pos hκ (sub_pos.mpr hp)
  have hd : 0 < d := Real.rpow_pos_of_pos hc _
  obtain ⟨Msmall,hMsmall⟩ := br3_choose_M0 (C := C) (Cvol := Cvol) hp hη
  have ht : Tendsto (fun M : ℕ => (2:ℝ)^(1+(M:ℝ)*(p.val-2))) atTop atTop := by
    apply (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
    exact tendsto_atTop_add_const_left atTop 1
      (Filter.Tendsto.atTop_mul_const (sub_pos.mpr hp) tendsto_natCast_atTop_atTop)
  obtain ⟨Mlarge,hMlarge⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (2*Real.log (8+4*a*S0+2*a)/(a*d))))
  refine ⟨max 1 (max Msmall Mlarge),by omega,?_⟩
  intro M hM k T TD μ
  have hid : T=(2:ℝ)^(1+(M:ℝ)*(p.val-2)) := dyadic_intrinsic_time_identity p M
  have hlarge : 2*Real.log (8+4*a*S0+2*a)/(a*d) ≤ T := by
    rw [hid]
    exact hMlarge M (by omega)
  obtain ⟨hTD,hsep⟩ := exponential_clock_separation ha hd hS hlarge
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  have hTD0 : 0 ≤ TD := (by norm_num : (0:ℝ)≤2).trans hTD
  refine ⟨hid,hTD,hμ,hsep,?_,hMsmall M (by omega)⟩
  exact hsep.trans (by linarith only [hTD0])

private theorem exists_physical_threshold_receiver (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ D : ℝ, 0 < D ∧ ∀ K : ℝ, 0 < K →
      K*D*(volume (PParabolic.euclideanBall (n := n) 2)).toReal ≤ 1/4 →
    ∃ η : ℝ, η ∈ Ioo 0 1 ∧ ∀ (x0 : PParabolic.Space n) (t0 R τ : ℝ),
      0 < R → 0 < τ → τ*K^(p.val-2)/R^p.val=1 →
      ∀ (Z : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R) ×ˢ Ioo t0 (t0+τ)) Z G →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R) ×ˢ Ioo t0 (t0+τ)), 0 ≤ Z z) →
      volume ((PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R) ×ˢ Ioo t0 (t0+τ)) ∩ {z | Z z ≤ 1}) ≤
        ENNReal.ofReal η*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R) ×ˢ Ioo t0 (t0+τ)) →
      ∀ᵐ z ∂volume.restrict
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (3*R/2) ×ˢ Ioo (t0+τ/4) (t0+τ)), 1/2 ≤ Z z := by
  obtain ⟨D,hD,hmoser⟩ := exists_moser_exceptional_set_bound n hn p hp
  refine ⟨D,hD,?_⟩
  intro K hK hbase
  let V := (volume (PParabolic.euclideanBall (n := n) 2)).toReal
  let M := K⁻¹+1
  let A := K*D*M^(p.val-1)*(V+1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hM : 0 < M := by dsimp only [M]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  let η := min (1/2:ℝ) (1/(4*A))
  have hη : η ∈ Ioo 0 1 := by
    refine ⟨lt_min (by norm_num) (by positivity),?_⟩
    exact (min_le_left _ _).trans_lt (by norm_num)
  have hηA : A*η ≤ 1/4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*A)).mp (min_le_right (1/2:ℝ) (1/(4*A)))
    dsimp only [η]
    nlinarith only [hh]
  refine ⟨η,hη,?_⟩
  intro x0 t0 R τ hR hτ hscale Z G hraw hnon hsmall
  let B := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 2) 0 1
  let ν := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B t0 (t0+τ)
  let w := fun z => 1-min (Z z) 1
  let g := fun z => if Z z<1 then -G z else 0
  obtain ⟨Hw,hrange,_hzero⟩ := raw_product_deficit_subsolution
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (2*R)) hraw hnon
  have Hscaled := PParabolic.Equation.Internal.LocalEnergy.Scaling.isLocalWeakSubsolution_scaled
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (2*R)) Hw x0 t0 hR hτ hK hscale
  have hgeom : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' B=PParabolic.euclideanBall 2 := by
    simpa only [B,mul_comm R 2] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 2
  have htgeom : PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 τ ⁻¹' Ioo t0 (t0+τ)=Ioo (0:ℝ) 1 := by
    simpa only [mul_zero,add_zero,mul_one] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hτ 0 1
  change PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' B)
    ((t0-t0)/τ) ((t0+τ-t0)/τ)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K w) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R τ K g) at Hscaled
  rw [hgeom] at Hscaled
  simp only [sub_self,zero_div,add_sub_cancel_left,div_self hτ.ne'] at Hscaled
  let v := fun z => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K w z+1
  let gv := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R τ K g
  have Hv : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v gv := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const (h := Hscaled) 1)
  have htransport := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR hτ B
    (Ioo t0 (t0+τ)) (fun z => 0 ≤ w z ∧ w z ≤ 1)).mpr hrange
  rw [hgeom,htgeom] at htransport
  have hv : ∀ᵐ z ∂μ, 1 ≤ v z ∧ v z ≤ M := by
    filter_upwards [htransport] with z hz
    have hlo := mul_nonneg (inv_pos.mpr hK).le hz.1
    have hhi := mul_le_mul_of_nonneg_left hz.2 (inv_pos.mpr hK).le
    constructor
    · change 1 ≤ K⁻¹*w (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z)+1
      linarith only [hlo]
    · change K⁻¹*w (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z)+1 ≤ K⁻¹+1
      linarith only [hhi]
  have hμfin : μ univ ≠ ⊤ := by
    dsimp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne measure_Ioo_lt_top.ne
  have hμV : (μ univ).toReal=V := by
    dsimp only [μ,V,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
      Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num
  have hmap : Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ) μ =
      ENNReal.ofReal ((R^n*τ)⁻¹) • ν := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineSpaceTime_cylinder x0 t0 hR hτ 2 0 1
    simpa only [mul_zero,add_zero,mul_one,mul_comm R 2,μ,ν,B] using hh
  have hemb := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv x0 t0 hR hτ).measurableEmbedding
  have hmapbad := hemb.map_apply μ {z | Z z ≤ 1}
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hmapbad
  rw [hmap,Measure.smul_apply,smul_eq_mul] at hmapbad
  have hmapall := hemb.map_apply μ univ
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv,preimage_univ] at hmapall
  rw [hmap,Measure.smul_apply,smul_eq_mul] at hmapall
  have hsmallν : ν {z | Z z ≤ 1} ≤ ENNReal.ofReal η*ν univ := by
    simpa only [ν,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod,
      Measure.restrict_apply' ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (2*R)).measurableSet.prod measurableSet_Ioo),
      Measure.restrict_apply_univ,B,inter_comm,inter_univ] using hsmall
  have hEsub : {z | 1 < v z} ⊆
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ ⁻¹' {z | Z z ≤ 1} := by
    intro z hz
    change Z (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z) ≤ 1
    by_contra hnot
    have hmin : min (Z (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z)) 1=1 :=
      min_eq_right (le_of_not_ge hnot)
    change 1 < K⁻¹*(1-min (Z (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z)) 1)+1 at hz
    rw [hmin,sub_self,mul_zero,zero_add] at hz
    exact (lt_irrefl (1:ℝ)) hz
  have hENN : μ {z | 1 < v z} ≤ ENNReal.ofReal η*μ univ := by
    calc
      _ ≤ μ (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ ⁻¹' {z | Z z ≤ 1}) := measure_mono hEsub
      _ = ENNReal.ofReal ((R^n*τ)⁻¹)*ν {z | Z z ≤ 1} := hmapbad.symm
      _ ≤ ENNReal.ofReal ((R^n*τ)⁻¹)*(ENNReal.ofReal η*ν univ) := mul_le_mul' le_rfl hsmallν
      _ = ENNReal.ofReal η*μ univ := by rw [← hmapall]; ring
  have hbad : (μ {z | 1 < v z}).toReal ≤ η*V := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin) hENN
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hη.1.le,hμV] using hh
  have hnum : K*(D*V+D*M^(p.val-1)*(μ {z | 1 < v z}).toReal) ≤ 1/2 := by
    have hcoef : 0 ≤ K*D*M^(p.val-1) := by positivity
    have hbad' := mul_le_mul_of_nonneg_left hbad hcoef
    have hV' : η*V ≤ η*(V+1) := by nlinarith only [hη.1]
    have hterm := hbad'.trans (mul_le_mul_of_nonneg_left hV' hcoef)
    have hterm' : K*D*M^(p.val-1)*(μ {z | 1 < v z}).toReal ≤ 1/4 := by
      apply hterm.trans
      calc
        _ = A*η := by dsimp only [A]; ring
        _ ≤ 1/4 := hηA
    nlinarith only [hbase,hterm']
  have hsup := hmoser v gv Hv M hv
  rw [hμV] at hsup
  have hvsmall : ∀ᵐ z ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) (1/2), v z ≤
      D*V+D*M^(p.val-1)*(μ {z | 1 < v z}).toReal := by
    have hr : ∀ᵐ z ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) (1/2), 1 ≤ v z ∧ v z ≤ M :=
      ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source (by norm_num : (1/2:ℝ)≤1)) hv
    have hs := ae_le_essSup (isBoundedUnder_of_eventually_le (hr.mono fun _ hz => hz.2))
    exact hs.mono (fun _ hz => hz.trans hsup)
  have hZnorm : ∀ᵐ z ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) (1/2),
      1/2 ≤ Z (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z) := by
    filter_upwards [hvsmall] with z hz
    have hh := mul_le_mul_of_nonneg_left hz hK.le
    change K*(K⁻¹*(1-min (Z (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z)) 1)+1) ≤ _ at hh
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul] at hh
    have hm := min_le_left (Z (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z)) 1
    linarith only [hh,hnum,hm,hK]
  have hsgeom : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (3*R/2)=
      PParabolic.euclideanBall (1+(1/2:ℝ)) := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR (1+(1/2:ℝ))
    have hrad : R*(1+(1/2:ℝ))=3*R/2 := by ring
    rw [hrad] at hh
    exact hh
  have htgeom' : PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 τ ⁻¹' Ioo (t0+τ/4) (t0+τ)=Ioo ((1-(1/2:ℝ))/2) 1 := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hτ ((1-(1/2:ℝ))/2) 1
    simpa only [show (1-(1/2:ℝ))/2=1/4 by norm_num,mul_one,mul_one_div] using hh
  have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR hτ
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (3*R/2)) (Ioo (t0+τ/4) (t0+τ)) (fun z => 1/2 ≤ Z z)
  rw [hsgeom,htgeom'] at hh
  have hout := hh.mp hZnorm
  simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hout

private theorem raw_supersolution_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p V u G := by
  refine ⟨⟨hu.1.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hu.1.2.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩,?_⟩
  · intro D hD hc a b hab hslab
    exact hu.1.2.2 D hD hc a b hab (hslab.trans hVU)
  · intro φ hφ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hVU⟩
    have hiV : (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z)=
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hs => hz (φ.property.2.2 hs))
    have hiU : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z)=
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hs => hz (hVU (φ.property.2.2 hs)))
    rw [hiV,← hiU]
    exact hu.2 ψ hφ

private theorem coordinate_cube_eq_ball {n : ℕ} (y : PParabolic.Space n) {r : ℝ} (hr : 0 < r) :
    {x : PParabolic.Space n | ∀ i, |x i-y i| < r}=Metric.ball y r := by
  ext x
  simp only [Metric.mem_ball,dist_pi_lt_iff hr,Real.dist_eq,mem_ofPred_eq]

private theorem coordinate_cube_volume {n : ℕ} (y : PParabolic.Space n) {r : ℝ} (hr : 0 < r) :
    volume {x : PParabolic.Space n | ∀ i, |x i-y i| < r}=ENNReal.ofReal ((2*r)^n) := by
  rw [coordinate_cube_eq_ball y hr]
  simpa only [Fintype.card_fin] using Real.volume_pi_ball y hr

private theorem physical_ball_volume_scale {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))=
      ENNReal.ofReal (R^n)*volume (PParabolic.euclideanBall (n := n) 2) := by
  have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace x0 hR (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*2))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 2] at hh
  have hm := congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal (R^n)*a) hh
  rw [← mul_assoc,← ENNReal.ofReal_mul (pow_pos hR n).le,
    mul_inv_cancel₀ (pow_pos hR n).ne',ENNReal.ofReal_one,one_mul,mul_comm R 2] at hm
  exact hm.symm

private theorem choose_receiver_patch {n : ℕ} {p : PParabolic.Exponent} (hp : 2 < p.val)
    {D : ℝ} (hD : 0 < D) :
    ∃ ε K : ℝ, 0 < ε ∧ ε ≤ 1/16 ∧ 0 < K ∧
      (3/4:ℝ)*K^(p.val-2)/ε^p.val=1 ∧
      K*D*(volume (PParabolic.euclideanBall (n := n) 2)).toReal ≤ 1/4 := by
  let V := (volume (PParabolic.euclideanBall (n := n) 2)).toReal
  let K0 := 1/(4*D*(V+1))
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hK0 : 0 < K0 := by dsimp only [K0]; positivity
  let s := ((3/4:ℝ)*K0^(p.val-2))^(1/p.val)
  have hs : 0 < s := by dsimp only [s]; positivity
  let ε := min (1/16:ℝ) s
  have hε : 0 < ε := lt_min (by norm_num) hs
  let K := (ε^p.val/(3/4:ℝ))^(1/(p.val-2))
  have hK : 0 < K := by dsimp only [K]; positivity
  have hspow : s^p.val=(3/4:ℝ)*K0^(p.val-2) := by
    dsimp only [s]
    rw [← Real.rpow_mul (by positivity : 0 ≤ (3/4:ℝ)*K0^(p.val-2)),
      one_div_mul_cancel p.pos.ne',Real.rpow_one]
  have hεpow : ε^p.val ≤ (3/4:ℝ)*K0^(p.val-2) := by
    rw [← hspow]
    exact Real.rpow_le_rpow hε.le (min_le_right _ _) p.pos.le
  have hKle : K ≤ K0 := by
    have hh : ε^p.val/(3/4:ℝ) ≤ K0^(p.val-2) := (div_le_iff₀ (by norm_num)).mpr (by nlinarith only [hεpow])
    have hm := Real.rpow_le_rpow (by positivity : 0 ≤ ε^p.val/(3/4:ℝ)) hh
      (one_div_pos.mpr (sub_pos.mpr hp)).le
    rw [← Real.rpow_mul hK0.le,mul_one_div_cancel (sub_pos.mpr hp).ne',Real.rpow_one] at hm
    exact hm
  have hKpow : K^(p.val-2)=ε^p.val/(3/4:ℝ) := by
    dsimp only [K]
    rw [← Real.rpow_mul (by positivity : 0 ≤ ε^p.val/(3/4:ℝ)),
      one_div_mul_cancel (sub_pos.mpr hp).ne',Real.rpow_one]
  refine ⟨ε,K,hε,min_le_left _ _,hK,?_,?_⟩
  · rw [hKpow]
    field_simp [(Real.rpow_pos_of_pos hε p.val).ne']
  · have hm := mul_le_mul_of_nonneg_right hKle (mul_nonneg hD.le hV)
    have hK0bound : K0*(D*V) ≤ 1/4 := by
      dsimp only [K0]
      apply (div_mul_eq_mul_div ..).trans_le
      apply (div_le_iff₀ (by positivity : 0 < 4*D*(V+1))).mpr
      nlinarith only [hD]
    have hm' : K*D*V ≤ K0*(D*V) := by simpa only [mul_assoc] using hm
    exact hm'.trans hK0bound

private theorem exists_coordinate_threshold_receiver (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ η : ℝ, η ∈ Ioo 0 1 ∧ ∀ (y : PParabolic.Space n) (r b : ℝ), 0 < r →
      let Q := fun s : ℝ => {z : PParabolic.Space n × ℝ |
        (∀ i, |z.1 i-y i| < s) ∧ b-s^p.val < z.2 ∧ z.2 < b}
      ∀ (Z : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (Q r) Z G →
      (∀ᵐ z ∂volume.restrict (Q r), 0 ≤ Z z) →
      volume (Q r ∩ {z | Z z ≤ 1}) ≤ ENNReal.ofReal η*volume (Q r) →
      ∀ᵐ z ∂volume.restrict (Q (3*r/4)), 1/2 ≤ Z z := by
  obtain ⟨D,hD,hphysical⟩ := exists_physical_threshold_receiver n hn p hp
  obtain ⟨ε,K,hε,hε16,hK,hscale,hbase⟩ := choose_receiver_patch (n := n) hp hD
  obtain ⟨η0,hη0,hrecv⟩ := hphysical K hK hbase
  let V := (volume (PParabolic.euclideanBall (n := n) 2)).toReal
  have hV : 0 < V := ENNReal.toReal_pos (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num)).ne'
    (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne
  let a := ε^n*V*(3/4:ℝ)
  have ha : 0 < a := by dsimp only [a]; positivity
  let η := min (1/2:ℝ) (η0*a/(2:ℝ)^n)
  have hη : η ∈ Ioo 0 1 :=
    ⟨lt_min (by norm_num) (div_pos (mul_pos hη0.1 ha) (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  have hηratio : η*(2:ℝ)^n ≤ η0*a :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  intro y r b hr Q Z G hraw hnon hsmall
  let R := ε*r
  let τ := (3/4:ℝ)*r^p.val
  let t0 := b-τ
  let E := {x : PParabolic.Space n | ∀ i, |x i-y i| < 3*r/4}
  have hR : 0 < R := mul_pos hε hr
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have htime : t0+τ=b := by dsimp only [t0]; ring
  have hscale' : τ*K^(p.val-2)/R^p.val=1 := by
    dsimp only [τ,R]
    rw [Real.mul_rpow hε.le hr.le]
    have hεpow : ε^p.val ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have hrpow : r^p.val ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hεpow] at hscale
    field_simp [hεpow,hrpow]
    nlinarith only [hscale]
  have hvolQ : volume (Q r)=ENNReal.ofReal ((2:ℝ)^n*(r^n*r^p.val)) := by
    change volume ({x : PParabolic.Space n | ∀ i, |x i-y i| < r} ×ˢ Ioo (b-r^p.val) b)=_
    rw [Measure.volume_eq_prod,Measure.prod_prod,coordinate_cube_volume y hr,
      Real.volume_Ioo,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    ring
  have hpatchsub (x : E) :
      PParabolic.FunctionSpaces.quantitativePhysicalBall x.val (2*R) ×ˢ Ioo t0 b ⊆ Q r := by
    rintro z ⟨hz,hzt⟩
    have hcoord := PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball x.val (2*R) hz
    rw [Metric.mem_ball,dist_pi_lt_iff (by positivity : 0 < 2*R)] at hcoord
    refine ⟨?_,?_,hzt.2⟩
    · intro i
      have htri : |z.1 i-y i| ≤ |z.1 i-x.val i|+|x.val i-y i| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (z.1 i-x.val i) (x.val i-y i)
      have hi : |z.1 i-x.val i| < 2*R := by simpa only [Real.dist_eq] using hcoord i
      have hx := x.property i
      dsimp only [R] at hi
      nlinarith only [htri,hi,hx,hε16,hr]
    · dsimp only [t0,τ] at hzt
      have hrp : 0 < r^p.val := Real.rpow_pos_of_pos hr _
      linarith only [hzt.1,hrp]
  have hvolpatch (x : E) :
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x.val (2*R) ×ˢ Ioo t0 b)=
        ENNReal.ofReal (a*(r^n*r^p.val)) := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,physical_ball_volume_scale x.val hR,
      Real.volume_Ioo]
    have hBfin : volume (PParabolic.euclideanBall (n := n) 2) ≠ ⊤ :=
      (PParabolic.Analysis.isBounded_euclideanBall 2).measure_lt_top.ne
    conv_lhs => rw [← ENNReal.ofReal_toReal hBfin]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [a,R,t0,τ,V]
    rw [mul_pow]
    ring
  have hsmallpatch (x : E) :
      volume ((PParabolic.FunctionSpaces.quantitativePhysicalBall x.val (2*R) ×ˢ Ioo t0 b) ∩ {z | Z z ≤ 1}) ≤
        ENNReal.ofReal η0*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x.val (2*R) ×ˢ Ioo t0 b) := by
    calc
      _ ≤ volume (Q r ∩ {z | Z z ≤ 1}) := measure_mono (inter_subset_inter_left _ (hpatchsub x))
      _ ≤ ENNReal.ofReal η*volume (Q r) := hsmall
      _ ≤ ENNReal.ofReal η0*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x.val (2*R) ×ˢ Ioo t0 b) := by
        rw [hvolQ,hvolpatch,← ENNReal.ofReal_mul hη.1.le,← ENNReal.ofReal_mul hη0.1.le]
        apply ENNReal.ofReal_le_ofReal
        have hm := mul_le_mul_of_nonneg_right hηratio (by positivity : 0 ≤ r^n*r^p.val)
        nlinarith only [hm]
  let U : E → Set (PParabolic.Space n × ℝ) := fun x =>
    PParabolic.FunctionSpaces.quantitativePhysicalBall x.val (3*R/2) ×ˢ Ioo (t0+τ/4) b
  have hU : ∀ x, IsOpen (U x) := fun x =>
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x.val (3*R/2)).prod isOpen_Ioo
  have hlocal : ∀ x, ∀ᵐ z ∂volume.restrict (U x), 1/2 ≤ Z z := by
    intro x
    have hrx := raw_supersolution_restrict (hpatchsub x) hraw
    have hnx := ae_mono (Measure.restrict_mono (hpatchsub x) le_rfl) hnon
    have hh := hrecv x.val t0 R τ hR hτ hscale' Z G
    rw [htime] at hh
    exact hh hrx hnx (hsmallpatch x)
  have hcover : Q (3*r/4) ⊆ ⋃ x, U x := by
    intro z hz
    apply mem_iUnion.mpr
    refine ⟨⟨z.1,hz.1⟩,?_,?_,hz.2.2⟩
    · change PParabolic.spatialLength (z.1-z.1) < 3*R/2
      rw [sub_self,PParabolic.Analysis.spatialLength_eq_norm]
      change ‖(0 : PParabolic.HilbertVec n)‖ < 3*R/2
      rw [norm_zero]
      positivity
    · have hpow : (3*r/4)^p.val ≤ (9/16:ℝ)*r^p.val := by
        have hc := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<3/4)
          (by norm_num : (3/4:ℝ)≤1) hp.le
        rw [Real.rpow_two] at hc
        have heq : 3*r/4=(3/4:ℝ)*r := by ring
        rw [heq,Real.mul_rpow (by norm_num) hr.le]
        nlinarith only [mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr.le p.val)]
      dsimp only [t0,τ]
      linarith only [hz.2.1,hpow]
  obtain ⟨S,hS,hcov⟩ := (HereditarilyLindelofSpace.isLindelof (Q (3*r/4))).elim_countable_subcover
    U hU hcover
  have hall := (ae_restrict_biUnion_iff (μ := volume) U hS (fun z => 1/2 ≤ Z z)).mpr
    (fun x _ => hlocal x)
  exact ae_mono (Measure.restrict_mono hcov le_rfl) hall

private theorem exists_terminal_coordinate_cover (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (J : ℕ) (centers : Fin J → PParabolic.Space n) (radii tops : Fin J → ℝ) (Cvol : ℝ),
      0 < J ∧ 0 < Cvol ∧
      let Q := fun (y : PParabolic.Space n) (r b : ℝ) => {z : PParabolic.Space n × ℝ |
        (∀ i, |z.1 i-y i| < r) ∧ b-r^p.val < z.2 ∧ z.2 < b}
      (∀ i, 0 < radii i ∧ tops i ≤ 5 ∧
        Q (centers i) (radii i) (tops i) ⊆ PParabolic.euclideanBall 3 ×ˢ Ioo (0:ℝ) 5 ∧
        volume (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0:ℝ) 5) ≤
          ENNReal.ofReal Cvol*volume (Q (centers i) (radii i) (tops i))) ∧
      (∃ i, tops i=5) ∧
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (4:ℝ) 5 ⊆
        ⋃ i, Q (centers i) (3*radii i/4) (tops i)) := by
  classical
  have hzero : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall (1/2:ℝ) := by
    change PParabolic.spatialLength (0 : PParabolic.Space n)<1/2
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(0 : PParabolic.HilbertVec n)‖ < 1/2
    norm_num
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp (PParabolic.Analysis.isOpen_euclideanBall (1/2:ℝ)) 0 hzero
  let r := min ε (1/2:ℝ)
  have hr : 0 < r := lt_min hε (by norm_num)
  have hrε : r ≤ ε := min_le_left _ _
  have hrhalf : r ≤ 1/2 := min_le_right _ _
  have hrp : 0 < r^p.val := Real.rpow_pos_of_pos hr _
  have hrp1 : r^p.val ≤ 1 := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hr (hrhalf.trans (by norm_num)) hp.le
    rw [Real.rpow_two] at hh
    nlinarith only [hh,hrhalf,hr]
  let ρ := (3*r/4)^p.val
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    apply (Real.rpow_le_rpow (by positivity : (0:ℝ)≤3*r/4) (by linarith only [hr]) p.pos.le).trans hrp1
  let K := closure (PParabolic.euclideanBall (n := n) 2)
  have hK : IsCompact K := (PParabolic.Analysis.isBounded_euclideanBall 2).isCompact_closure
  have hKsub : K ⊆ PParabolic.euclideanBall (5/2:ℝ) := closure_band_ball_subset (by norm_num)
  have h0K : (0 : PParabolic.Space n) ∈ K := by
    apply subset_closure
    change PParabolic.spatialLength (0 : PParabolic.Space n)<2
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(0 : PParabolic.HilbertVec n)‖<2
    norm_num
  let O : K → Set (PParabolic.Space n) := fun x => Metric.ball x.val (3*r/4)
  have hspace : K ⊆ ⋃ x, O x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s,hscov⟩ := hK.elim_finite_subcover O (fun _ => Metric.isOpen_ball) hspace
  let L := Icc (4:ℝ) (5-ρ/2)
  let I : L → Set ℝ := fun t => Ioo (t.val-ρ/2) (t.val+ρ/2)
  have htime : L ⊆ ⋃ t, I t := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,by dsimp only [I]; constructor <;> linarith only [hρ]⟩
  obtain ⟨t,htcov⟩ := (isCompact_Icc : IsCompact L).elim_finite_subcover I (fun _ => isOpen_Ioo) htime
  let ι := Option ↥s × Option ↥t
  let center : ι → PParabolic.Space n := fun i => i.1.elim 0 (fun x => x.val.val)
  let top : ι → ℝ := fun i => i.2.elim 5 (fun t => t.val.val+ρ/2)
  let J := Fintype.card ι
  let e : Fin J ≃ ι := (Fintype.equivFin ι).symm
  let centers : Fin J → PParabolic.Space n := fun i => center (e i)
  let tops : Fin J → ℝ := fun i => top (e i)
  let radii : Fin J → ℝ := fun _ => r
  let V := (2*r)^n*r^p.val
  let Cvol := (5*(volume (PParabolic.euclideanBall (n := n) 3)).toReal+1)/V
  have hV : 0 < V := by dsimp only [V]; positivity
  have hCvol : 0 < Cvol := by dsimp only [Cvol]; positivity
  have hJ : 0 < J := Fintype.card_pos_iff.mpr ⟨(none,none)⟩
  have hcK : ∀ i : ι, center i ∈ K := by
    intro i
    rcases i with ⟨x,t⟩
    cases x with
    | none => exact h0K
    | some x => exact x.val.property
  have htbound : ∀ i : ι, 4 ≤ top i ∧ top i ≤ 5 := by
    intro i
    rcases i with ⟨x,t⟩
    cases t with
    | none => norm_num [top]
    | some t =>
      have ht := t.val.property
      change 4 ≤ t.val.val+ρ/2 ∧ t.val.val+ρ/2 ≤ 5
      constructor <;> linarith only [ht.1,ht.2,hρ]
  refine ⟨J,centers,radii,tops,Cvol,hJ,hCvol,?_⟩
  intro Q
  have hboxvol (i : Fin J) : volume (Q (centers i) (radii i) (tops i))=ENNReal.ofReal V := by
    change volume ({x : PParabolic.Space n | ∀ j, |x j-centers i j| < r} ×ˢ Ioo (tops i-r^p.val) (tops i))=_
    rw [Measure.volume_eq_prod,Measure.prod_prod,coordinate_cube_volume _ hr,
      Real.volume_Ioo,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [V]
    ring
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨hr,(htbound (e i)).2,?_,?_⟩
    · intro z hz
      refine ⟨?_,?_,hz.2.2.trans_le (htbound (e i)).2⟩
      · have hdist : z.1-centers i ∈ Metric.ball 0 ε := by
          have hh := (Set.ext_iff.mp (coordinate_cube_eq_ball (centers i) hr) z.1).mp hz.1
          rw [Metric.mem_ball,dist_eq_norm] at hh
          change ‖z.1-centers i-0‖ < ε
          simpa only [sub_zero] using hh.trans_le hrε
        have hsmall := hεsub hdist
        have hc := hKsub (hcK (e i))
        have htri : PParabolic.spatialLength z.1 ≤ PParabolic.spatialLength (z.1-centers i)+PParabolic.spatialLength (centers i) := by
          simp only [PParabolic.Analysis.spatialLength_eq_norm]
          have heq : PParabolic.HilbertVec.ofVec z.1=PParabolic.HilbertVec.ofVec (z.1-centers i)+PParabolic.HilbertVec.ofVec (centers i) := by
            apply PiLp.ext
            intro j
            change z.1 j=(z.1 j-centers i j)+centers i j
            ring
          rw [heq]
          exact norm_add_le _ _
        change PParabolic.spatialLength z.1<3
        change PParabolic.spatialLength (z.1-centers i)<1/2 at hsmall
        change PParabolic.spatialLength (centers i)<5/2 at hc
        linarith only [hsmall,hc,htri]
      · have hb := (htbound (e i)).1
        have hztime := hz.2.1
        linarith only [hb,hrp1,hztime]
    · rw [hboxvol,← ENNReal.ofReal_mul hCvol.le]
      have hBfin : volume (PParabolic.euclideanBall (n := n) 3) ≠ ⊤ :=
        (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top.ne
      rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
      conv_lhs => rw [← ENNReal.ofReal_toReal hBfin]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [Cvol]
      rw [div_mul_cancel₀ _ hV.ne']
      linarith
  · refine ⟨e.symm (none,none),?_⟩
    simp only [tops,top,e.apply_symm_apply,Option.elim_none]
  · intro z hz
    have hzK : z.1 ∈ K := subset_closure hz.1
    obtain ⟨x,hxs,hx⟩ := mem_iUnion₂.mp (hscov hzK)
    let sx : Option ↥s := some ⟨x,hxs⟩
    have hx' : ∀ j, |z.1 j-x.val j| < 3*r/4 := by
      exact (Set.ext_iff.mp (coordinate_cube_eq_ball x.val (by positivity)) z.1).mpr hx
    by_cases ht : z.2 ≤ 5-ρ/2
    · obtain ⟨v,hvt,hv⟩ := mem_iUnion₂.mp (htcov ⟨hz.2.1.le,ht⟩)
      let st : Option ↥t := some ⟨v,hvt⟩
      apply mem_iUnion.mpr
      refine ⟨e.symm (sx,st),?_⟩
      change (∀ j, |z.1 j-center (e (e.symm (sx,st))) j| < 3*r/4) ∧
        top (e (e.symm (sx,st)))-ρ < z.2 ∧ z.2 < top (e (e.symm (sx,st)))
      rw [e.apply_symm_apply]
      change (∀ j, |z.1 j-x.val j| < 3*r/4) ∧ v.val+ρ/2-ρ < z.2 ∧ z.2 < v.val+ρ/2
      exact ⟨hx',by linarith only [hv.1],hv.2⟩
    · apply mem_iUnion.mpr
      refine ⟨e.symm (sx,none),?_⟩
      change (∀ j, |z.1 j-center (e (e.symm (sx,none))) j| < 3*r/4) ∧
        top (e (e.symm (sx,none)))-ρ < z.2 ∧ z.2 < top (e (e.symm (sx,none)))
      rw [e.apply_symm_apply]
      exact ⟨hx',by change 5-ρ < z.2; linarith only [ht,hρ],hz.2.2⟩

private theorem exists_band_joint_cutoff (n : ℕ) :
    ∃ Ccut : ℝ, 0 < Ccut ∧ ∀ T : ℝ, 0 < T →
      ∃ χ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        tsupport χ ⊆ PParabolic.euclideanBall 4 ×ˢ Ioi (0:ℝ) ∧
        (∀ z, 0 ≤ χ z ∧ χ z ≤ 1 ∧ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z‖ ≤ Ccut ∧
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z| ≤ Ccut/T) ∧
        (∀ z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2), χ z=1) := by
  let K := closure (PParabolic.euclideanBall (n := n) 3) ×ˢ Icc (1:ℝ) (7/2)
  have hK : IsCompact K := (PParabolic.Analysis.isBounded_euclideanBall 3).isCompact_closure.prod isCompact_Icc
  have hKU : K ⊆ PParabolic.euclideanBall 4 ×ˢ Ioi (0:ℝ) := by
    intro z hz
    exact ⟨closure_band_ball_subset (by norm_num : (3:ℝ)<4) hz.1,lt_of_lt_of_le zero_lt_one hz.2.1⟩
  obtain ⟨φ,hφ,hcφ,hsφ,hφ01,hφone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK
    ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioi) hKU
  obtain ⟨Bs,hBs⟩ := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ).exists_bound_of_continuous
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 (hφ.of_le (by simp)))
  have hdtcont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdtcompact : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := hcφ.fderiv_apply ℝ (0,1)
  obtain ⟨Bt,hBt⟩ := hdtcompact.exists_bound_of_continuous hdtcont
  let Ccut := |Bs|+|Bt|+1
  have hC : 0 < Ccut := by dsimp only [Ccut]; positivity
  have hBsC : Bs ≤ Ccut := by dsimp only [Ccut]; linarith only [le_abs_self Bs,abs_nonneg Bt]
  have hBtC : Bt ≤ Ccut := by dsimp only [Ccut]; linarith only [le_abs_self Bt,abs_nonneg Bs]
  refine ⟨Ccut,hC,?_⟩
  intro T hT
  let χ := PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) 0 1 T φ
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) 0 zero_lt_one hT
  have hχeq : χ=φ ∘ e.symm := by
    funext z
    rw [Function.comp_apply,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
    rfl
  have hχpoint (z : PParabolic.Space n × ℝ) : χ z=φ (z.1,z.2/T) := by
    simp only [χ,PParabolic.Equation.LocalEnergy.Scaling.pushedTest,inv_one,one_smul,sub_zero]
  have hgrad (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z=
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (z.1,z.2/T) := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest (0 : PParabolic.Space n) 0 1 T hφ z
    simpa only [χ,inv_one,one_smul,sub_zero] using hh
  have htime (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z=
      T⁻¹*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1,z.2/T) := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest (0 : PParabolic.Space n) 0 1 T hφ z
    simpa only [χ,inv_one,one_smul,sub_zero] using hh
  refine ⟨χ,?_,?_,?_,?_⟩
  · unfold χ PParabolic.Equation.LocalEnergy.Scaling.pushedTest
    apply hφ.comp
    fun_prop
  · rw [hχeq,tsupport_comp_eq_preimage]
    intro z hz
    have hh := hsφ hz
    change (e.symm z).1 ∈ PParabolic.euclideanBall 4 ∧ 0 < (e.symm z).2 at hh
    rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply] at hh
    simp only [inv_one,one_smul,sub_zero] at hh
    exact ⟨hh.1,(div_pos_iff_of_pos_right hT).mp hh.2⟩
  · intro z
    refine ⟨(hχpoint z).symm ▸ (hφ01 _).1,(hχpoint z).symm ▸ (hφ01 _).2,?_,?_⟩
    · rw [hgrad]
      exact (hBs _).trans hBsC
    · rw [htime,abs_mul,abs_of_pos (inv_pos.mpr hT)]
      have hh := (hBt (z.1,z.2/T)).trans hBtC
      rw [Real.norm_eq_abs] at hh
      simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left hh (inv_pos.mpr hT).le
  · intro z hz
    rw [hχpoint]
    apply hφone.self_of_nhdsSet
    refine ⟨subset_closure hz.1,?_,?_⟩
    · exact (le_div_iff₀ hT).mpr (by linarith only [hz.2.1])
    · exact (div_le_iff₀ hT).mpr (by linarith only [hz.2.2])

private theorem exists_terminal_band_package (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (ν : ℝ) (hν : ν ∈ Ioo 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M →
      let k := fun j : ℕ => (2:ℝ)^(-(j:ℝ))
      let T := 2*(k M)^(2-p.val)
      ∀ (W : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)) W G →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)), 0 ≤ W z) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 (7*T/2)), ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,t)}) →
      let A := {z | z ∈ PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2) ∧ W z ≤ k M}
      let bands := fun j : ℕ => {z | z ∈ PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2) ∧
        k (j+1) < W z ∧ W z < k j}
      (∀ j < M, ∀ᵐ t ∂volume.restrict (Ioo T (7*T/2)),
        let f := fun x : PParabolic.Space n => min (max (k j-W (x,t)) 0) (k j-k (j+1))
        let g := fun x : PParabolic.Space n => if k (j+1)<W (x,t) ∧ W (x,t)<k j then -G (x,t) else 0
        MemLp f 1 (volume.restrict (PParabolic.euclideanBall 3)) ∧
        MemLp g 1 (volume.restrict (PParabolic.euclideanBall 3)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) f (fun x => (g x).toVec) ∧
        (∀ x, 1 ≤ W (x,t) → f x=0) ∧ (∀ x, W (x,t) ≤ k (j+1) → f x=k j-k (j+1)) ∧
        ENNReal.ofReal (k j-k (j+1))*volume {x | x ∈ PParabolic.euclideanBall 3 ∧ W (x,t) ≤ k (j+1)} ≤
          ENNReal.ofReal C*(∫⁻ x in {x | x ∈ PParabolic.euclideanBall 3 ∧ k (j+1)<W (x,t) ∧ W (x,t)<k j},
            ENNReal.ofReal ‖G (x,t)‖)) ∧
      (∀ j < M, volume A ≤ ENNReal.ofReal (C*T^(1/p.val))*(volume (bands j))^(1-1/p.val)) ∧
      (Pairwise fun i j : Fin M => Disjoint (bands i.val) (bands j.val)) ∧
      ENNReal.ofReal (M:ℝ)*(volume A)^(p.val/(p.val-1)) ≤
        ENNReal.ofReal (C*T^(1/(p.val-1)))*(∑ j ∈ Finset.range M, volume (bands j)) ∧
      ENNReal.ofReal (C*T^(1/(p.val-1)))*(∑ j ∈ Finset.range M, volume (bands j)) ≤
        ENNReal.ofReal (C^2*T^(p.val/(p.val-1))) ∧
      volume A ≤ ENNReal.ofReal (C*T*(M:ℝ)^(-(p.val-1)/p.val)) ∧
      volume ((PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0:ℝ) 5) ∩
        {z | (k M)⁻¹*W (z.1,T+(k M)^(2-p.val)*z.2) ≤ 1}) ≤
        ENNReal.ofReal (C*(M:ℝ)^(-(p.val-1)/p.val))*volume (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0:ℝ) 5) := by
  obtain ⟨Ca,hCa,hcap⟩ := exists_capped_band_raw_poincare n hn
  obtain ⟨Cb,hCb,hband⟩ := exists_dyadic_band_measure_estimate n hn p hp ν hν.1 hν.2.le
  obtain ⟨Cd,hCd,hdecay⟩ := exists_dyadic_band_decay n hn p hp ν hν.1 hν.2.le
  let V := (5/2:ℝ)*(volume (PParabolic.euclideanBall (n := n) 3)).toReal
  have hV : 0 < V := mul_pos (by norm_num) (ENNReal.toReal_pos
    (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num)).ne' (PParabolic.Analysis.isBounded_euclideanBall 3).measure_lt_top.ne)
  let q := p.val/(p.val-1)
  have hq : 0 < q := div_pos p.pos (sub_pos.mpr p.one_lt)
  let C := Ca/ν+Cb+Cb^q+V+Cd+Cd/V+1
  have hCaν : 0 < Ca/ν := div_pos hCa hν.1
  have hCbq : 0 < Cb^q := Real.rpow_pos_of_pos hCb _
  have hCddiv : 0 < Cd/V := div_pos hCd hV
  have hC : 0 < C := by dsimp only [C]; linarith only [hCaν,hCb,hCbq,hV,hCd,hCddiv]
  have hCaC : Ca/ν ≤ C := by dsimp only [C]; linarith only [hCaν,hCb,hCbq,hV,hCd,hCddiv]
  have hCbC : Cb ≤ C := by dsimp only [C]; linarith only [hCaν,hCb,hCbq,hV,hCd,hCddiv]
  have hCqC : Cb^q ≤ C := by dsimp only [C]; linarith only [hCaν,hCb,hCbq,hV,hCd,hCddiv]
  have hVC : V ≤ C := by dsimp only [C]; linarith only [hCaν,hCb,hCbq,hV,hCd,hCddiv]
  have hCdC : Cd ≤ C := by dsimp only [C]; linarith only [hCaν,hCb,hCbq,hV,hCd,hCddiv]
  have hCdV : Cd ≤ C*V := by
    apply (div_le_iff₀ hV).mp
    dsimp only [C]
    linarith only [hCaν,hCb,hCbq,hV,hCd,hCddiv]
  refine ⟨C,hC,?_⟩
  intro M hM k T W G hraw hnon hhigh A bands
  have hT : 0 < T := by dsimp only [T,k]; positivity
  let Q := PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2)
  have hQm : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall 3).measurableSet.prod measurableSet_Ioo
  have hQsub : Q ⊆ PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2) := by
    intro z hz
    exact ⟨hz.1.trans (by norm_num : (3:ℝ)<4),hT.trans hz.2.1,hz.2.2⟩
  have hWQ := hraw.1.1.mono_measure (Measure.restrict_mono hQsub le_rfl)
  have hdisj := brDyadic_bands_pairwise Q W M
  have hsum : (∑ j ∈ Finset.range M, volume (bands j)) ≤ volume Q :=
    disjoint_band_sum_le_volume volume Q bands M
      (fun j _ => restricted_band_nullmeasurable hQm hWQ (k (j+1)) (k j))
      (fun _ _ _ hz => hz.1) hdisj
  have hvolQ : volume Q=ENNReal.ofReal (V*T) := by
    dsimp only [Q]
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
    conv_lhs => rw [← ENNReal.ofReal_toReal (PParabolic.Analysis.isBounded_euclideanBall (n := n) 3).measure_lt_top.ne]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    dsimp only [V]
    ring
  have hbands := hband M W G hraw hnon hhigh
  have hdec := hdecay M hM W G hraw hnon hhigh
  refine ⟨?_,?_,hdisj,?_,?_,?_,?_⟩
  · intro j hj
    have hkpos : 0 < k j := by dsimp only [k]; positivity
    have hksucc : k (j+1)=k j/2 := dyadic_band_level_succ j
    have hkj1 : k j ≤ 1 := by
      have hh := brDyadicLevel_antitone (i := 0) (j := j) (Nat.zero_le j)
      simpa only [brDyadicLevel,Nat.cast_zero,neg_zero,Real.rpow_zero,k] using hh
    have hh := hcap p (7*T/2) ν (k (j+1)) (k j) W G hraw hν.1 hν.2.le
      (by rw [hksucc]; linarith only [hkpos]) hkj1 hhigh
    have ht : Ioo T (7*T/2) ⊆ Ioo 0 (7*T/2) := fun _ ht => ⟨hT.trans ht.1,ht.2⟩
    filter_upwards [ae_mono (Measure.restrict_mono ht le_rfl) hh] with t h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      h.2.2.2.2.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCaC) le_rfl)⟩
  · intro j hj
    exact (hbands j hj).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCbC (by positivity))) le_rfl)
  · have hh := band_power_sum p.one_lt M (fun i : Fin M => volume (bands i.val))
      (fun i => hbands i.val i.isLt)
    rw [Fin.sum_univ_eq_sum_range (fun j => volume (bands j)) M] at hh
    have hcoef : (ENNReal.ofReal (Cb*T^(1/p.val)))^q=
        ENNReal.ofReal (Cb^q*T^(1/(p.val-1))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
        Real.mul_rpow hCb.le (by positivity),← Real.rpow_mul hT.le]
      congr 2
      dsimp only [q]
      field_simp [p.pos.ne',(sub_pos.mpr p.one_lt).ne']
    rw [hcoef] at hh
    simpa only [ENNReal.ofReal_natCast] using hh.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCqC (by positivity))) le_rfl)
  · have hs := mul_le_mul' (le_refl (ENNReal.ofReal (C*T^(1/(p.val-1))))) hsum
    rw [hvolQ,← ENNReal.ofReal_mul (by positivity)] at hs
    have hpow : T^(1/(p.val-1))*T=T^q := by
      conv_lhs => rhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT]
      congr 1
      dsimp only [q]
      field_simp [(sub_pos.mpr p.one_lt).ne']
      ring
    have hco : C*T^(1/(p.val-1))*(V*T) ≤ C^2*T^q := by
      have hm := mul_le_mul_of_nonneg_left hVC (by positivity : 0 ≤ C*T^q)
      calc
        _ = C*V*(T^(1/(p.val-1))*T) := by ring
        _ = C*V*T^q := by rw [hpow]
        _ = C*T^q*V := by ring
        _ ≤ C*T^q*C := hm
        _ = _ := by ring
    exact hs.trans (ENNReal.ofReal_le_ofReal hco)
  · exact hdec.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCdC hT.le) (Real.rpow_nonneg (Nat.cast_nonneg M) _)))
  · apply terminal_low_set_relative p (by dsimp only [k]; positivity) W
    apply hdec.trans
    rw [hvolQ,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hm := mul_le_mul_of_nonneg_right hCdV
      (mul_nonneg hT.le (Real.rpow_nonneg (Nat.cast_nonneg M) (-(p.val-1)/p.val)))
    nlinarith only [hm]
/-- Original-data band energies, actual W11 slices, terminal cover and inverse clock. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_band_receiver_and_inverse_clock_chain {n : ℕ} (_hn : 2 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (p : PParabolic.Exponent), 2 < p.val →
    ∃ (J : ℕ) (centers : Fin J → PParabolic.Space n) (radii tops : Fin J → ℝ)
      (η Cvol cp Ccut Cenergy : ℝ), 0 < J ∧ η ∈ Ioo 0 1 ∧ 0 < Cvol ∧ 0 < cp ∧
      0 < Ccut ∧ 0 < Cenergy ∧
    let Q := fun (y : PParabolic.Space n) (r b : ℝ) =>
      {z : PParabolic.Space n × ℝ | (∀ i, |z.1 i-y i| < r) ∧ b-r^p.val < z.2 ∧ z.2 < b}
    (∀ i, 0 < radii i ∧ tops i ≤ 5 ∧
      Q (centers i) (radii i) (tops i) ⊆ PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0 : ℝ) 5 ∧
      volume (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0 : ℝ) 5) ≤
        ENNReal.ofReal Cvol*volume (Q (centers i) (radii i) (tops i))) ∧
    (∃ i, tops i=5) ∧
    (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (4 : ℝ) 5 ⊆
      ⋃ i, Q (centers i) (3*radii i/4) (tops i)) ∧
    (∀ i, ∀ (Z : PParabolic.Space n × ℝ → ℝ) (GZ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (Q (centers i) (radii i) (tops i)) Z GZ →
      (∀ᵐ z ∂volume.restrict (Q (centers i) (radii i) (tops i)), 0 ≤ Z z) →
      volume (Q (centers i) (radii i) (tops i) ∩ {z | Z z ≤ 1}) ≤
        ENNReal.ofReal η*volume (Q (centers i) (radii i) (tops i)) →
      ∀ᵐ z ∂volume.restrict (Q (centers i) (3*radii i/4) (tops i)), 1/2 ≤ Z z) ∧
    ∀ δ : ℝ, δ ∈ Ioo 0 1 →
    ∃ (C c c1 ν κ : ℝ) (M0 : ℕ), 0 < C ∧ 0 < c ∧ 0 < c1 ∧
      ν ∈ Ioo 0 1 ∧ 0 < κ ∧ κ*(p.val-2)=c1 ∧ 0 < M0 ∧
    let S0 := cp*δ^(p.val+1)
    (∀ (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n),
      MemLp f 1 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) →
      MemLp g 1 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) →
      PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) f (fun x => (g x).toVec) →
      ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ f x=0} →
      (∫⁻ x in PParabolic.euclideanBall (n := n) 3, ENNReal.ofReal |f x|) ≤
        ENNReal.ofReal (Cn/ν)*(∫⁻ x in PParabolic.euclideanBall (n := n) 3, ENNReal.ofReal ‖g x‖)) ∧
    ∀ M : ℕ, M0 ≤ M →
    let k := fun j : ℕ => (2:ℝ)^(-(j:ℝ))
    let T := 2*(k M)^(2-p.val)
    let Qκ := fun r : ℝ => (Real.exp (κ*(p.val-2)*r)-1)/(κ*(p.val-2))
    let TD := S0+Qκ (c^(2-p.val)*7*T/2)
    let μ := c*(2:ℝ)^(-(M:ℝ)-1)*Real.exp (-κ*c^(2-p.val)*7*T/2)
    T=(2:ℝ)^(1+(M:ℝ)*(p.val-2)) ∧ 2 ≤ TD ∧ 0 < μ ∧
    S0+Qκ (c^(2-p.val)*3*T) ≤ TD/4 ∧
    S0+Qκ (c^(2-p.val)*3*T) ≤ TD/2 ∧
    C*(M:ℝ)^(-(p.val-1)/p.val)*Cvol ≤ η ∧
    ∀ N : ℝ, 0 < N →
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
    PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (N^(2-p.val)*TD) ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
    ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
    let S := N^(2-p.val)*S0
    let q := fun s : ℝ => N^(2-p.val)*Qκ s
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    let W := fun z : PParabolic.Space n × ℝ => c⁻¹*V (z.1,c^(2-p.val)*z.2)
    let GW := fun z : PParabolic.Space n × ℝ => c⁻¹ • GV (z.1,c^(2-p.val)*z.2)
    let A := {z : PParabolic.Space n × ℝ | z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2) ∧ W z ≤ k M}
    let bands := fun j : ℕ => {z : PParabolic.Space n × ℝ |
      z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2) ∧ k (j+1) < W z ∧ W z < k j}
    PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (7*T/2)) W GW ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 (7*T/2)), ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,t)}) ∧
    (∃ χ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ ⊆ PParabolic.euclideanBall 4 ×ˢ Ioi 0 ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1 ∧ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z‖ ≤ Ccut ∧
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z| ≤ Ccut/T) ∧
      (∀ z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2), χ z=1)) ∧
    (∀ j ≤ M, (k j)^(2-p.val) ≤ T ∧
      (∫⁻ z in PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2),
        ENNReal.ofReal (‖if W z < k j then -GW z else 0‖^p.val)) ≤
          ENNReal.ofReal (Cenergy*((k j)^p.val*T+(k j)^2)) ∧
      (∫⁻ z in PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2),
        ENNReal.ofReal (‖if W z < k j then -GW z else 0‖^p.val)) ≤
          ENNReal.ofReal (Cenergy*(k j)^p.val*T)) ∧
    (∀ j < M, ∀ᵐ t ∂volume.restrict (Ioo T (7*T/2)),
      let f := fun x : PParabolic.Space n => min (max (k j-W (x,t)) 0) (k j-k (j+1))
      let g := fun x : PParabolic.Space n => if k (j+1) < W (x,t) ∧ W (x,t) < k j then -GW (x,t) else 0
      MemLp f 1 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) ∧
      MemLp g 1 (volume.restrict (PParabolic.euclideanBall (n := n) 3)) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall 3) f (fun x => (g x).toVec) ∧
      (∀ x, 1 ≤ W (x,t) → f x=0) ∧
      (∀ x, W (x,t) ≤ k (j+1) → f x=k j-k (j+1)) ∧
      ENNReal.ofReal (k j-k (j+1))*volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ W (x,t) ≤ k (j+1)} ≤
        ENNReal.ofReal C*(∫⁻ x in {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ k (j+1) < W (x,t) ∧ W (x,t) < k j},
          ENNReal.ofReal ‖GW (x,t)‖)) ∧
    (∀ j < M, volume A ≤ ENNReal.ofReal (C*T^(1/p.val))*(volume (bands j))^(1-1/p.val)) ∧
    (Pairwise fun i j : Fin M => Disjoint (bands i.val) (bands j.val)) ∧
    ENNReal.ofReal (M:ℝ)*(volume A)^(p.val/(p.val-1)) ≤
      ENNReal.ofReal (C*T^(1/(p.val-1)))*(∑ j ∈ Finset.range M, volume (bands j)) ∧
    ENNReal.ofReal (C*T^(1/(p.val-1)))*(∑ j ∈ Finset.range M, volume (bands j)) ≤
      ENNReal.ofReal (C^2*T^(p.val/(p.val-1))) ∧
    volume A ≤ ENNReal.ofReal (C*T*(M:ℝ)^(-(p.val-1)/p.val)) ∧
    let Z := fun z : PParabolic.Space n × ℝ => (k M)⁻¹*W (z.1,T+(k M)^(2-p.val)*z.2)
    let GZ := fun z : PParabolic.Space n × ℝ => (k M)⁻¹ • GW (z.1,T+(k M)^(2-p.val)*z.2)
    PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0 : ℝ) 5) Z GZ ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0 : ℝ) 5), 0 ≤ Z z) ∧
    (∀ z : PParabolic.Space n × ℝ, z ∈ PParabolic.euclideanBall 3 ×ˢ Ioo (0 : ℝ) 5 ↔
      (z.1,T+(k M)^(2-p.val)*z.2) ∈ PParabolic.euclideanBall 3 ×ˢ Ioo T (7*T/2)) ∧
    volume ((PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0 : ℝ) 5) ∩ {z | Z z ≤ 1}) ≤
      ENNReal.ofReal (C*(M:ℝ)^(-(p.val-1)/p.val))*volume (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0 : ℝ) 5) ∧
    (∀ i, volume (Q (centers i) (radii i) (tops i) ∩ {z | Z z ≤ 1}) ≤
      ENNReal.ofReal η*volume (Q (centers i) (radii i) (tops i))) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (4 : ℝ) 5), 1/2 ≤ Z z) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (3*T) (7*T/2)),
      (2:ℝ)^(-(M:ℝ)-1) ≤ W z) ∧
    (∀ (x : PParabolic.Space n) (σ : ℝ),
      u (x,S+N^(2-p.val)*Qκ (c^(2-p.val)*σ)) =
        N*c*Real.exp (-κ*c^(2-p.val)*σ)*W (x,σ)) ∧
    Ioo (N^(2-p.val)*TD/2) (N^(2-p.val)*TD) ⊆
      Ioo (S+N^(2-p.val)*Qκ (c^(2-p.val)*3*T))
        (S+N^(2-p.val)*Qκ (c^(2-p.val)*7*T/2)) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ
      Ioo (N^(2-p.val)*TD/2) (N^(2-p.val)*TD)), μ*N ≤ u z) ∧
    Ioo (N^(2-p.val)*TD/4) (N^(2-p.val)*TD) ⊆
      Ioo (S+N^(2-p.val)*Qκ (c^(2-p.val)*3*T))
        (S+N^(2-p.val)*Qκ (c^(2-p.val)*7*T/2)) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ
      Ioo (N^(2-p.val)*TD/4) (N^(2-p.val)*TD)), μ*N ≤ u z) := by
  obtain ⟨Cn,hCn,hPoincare⟩ := Wiener.LocalEnergy.Degenerate.exists_literal_zero_set_poincare n _hn
  refine ⟨Cn,hCn,?_⟩
  intro p hp
  have hTransport :
    ∃ cp : ℝ, 0 < cp ∧ ∀ δ : ℝ, δ ∈ Ioo 0 1 →
    ∃ c c1 ν κ : ℝ, 0 < c ∧ 0 < c1 ∧ ν ∈ Ioo 0 1 ∧ 0 < κ ∧ κ*(p.val-2)=c1 ∧
    let S0 := cp*δ^(p.val+1)
    ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
    let S := N^(2-p.val)*S0
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
    ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let b := Θ (H-S)
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 b
    let W := fun z : PParabolic.Space n × ℝ => c⁻¹*V (z.1,c^(2-p.val)*z.2)
    let GW := fun z : PParabolic.Space n × ℝ => c⁻¹ • GV (z.1,c^(2-p.val)*z.2)
    let UW := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (c^(p.val-2)*b)
    0 < b ∧
    (∀ s : ℝ, HasDerivAt q (N^(2-p.val)*Real.exp (κ*(p.val-2)*s)) s ∧ Θ (q s)=s ∧
      N⁻¹*Real.exp (κ*s)*(N^(2-p.val)*Real.exp (κ*(p.val-2)*s)) =
        (N⁻¹*Real.exp (κ*s))^(p.val-1) ∧
      1+c1*N^(p.val-2)*q s=Real.exp (κ*(p.val-2)*s)) ∧
    (∀ t : ℝ, 0 < t → q (Θ t)=t) ∧
    PParabolic.IsWeakSupersolutionWith p UV V GV ∧
    PParabolic.IsWeakSupersolutionWith p UW W GW ∧
    (∀ᵐ z ∂volume.restrict UV, 0 ≤ V z) ∧
    (∀ᵐ z ∂volume.restrict UW, 0 ≤ W z) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule UV,
      ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∀ z, ψ.val z = if S < z.2 then
          N⁻¹*Real.exp (κ*Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) else 0) ∧
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ) (volume.restrict U) ∧
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ) (volume.restrict UV) ∧
        Integrable (fun z => V z*φ.val z) (volume.restrict UV) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ z ∂volume.restrict UV) =
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z ∂volume.restrict U) +
            κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
        ((∀ z, 0 ≤ φ.val z) → (∀ z, 0 ≤ ψ.val z) ∧
          0 ≤ κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
          κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ≤
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ z ∂volume.restrict UV)) ∧
    (∀ᵐ s ∂volume.restrict (Ioo 0 b), ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ c < V (x,s)}) ∧
    (∀ᵐ σ ∂volume.restrict (Ioo 0 (c^(p.val-2)*b)),
      ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,σ)}) := by
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_exponential_supersolution_transport (n := n) _hn p hp
  obtain ⟨cp,hcp,htransport⟩ := hTransport
  obtain ⟨J,centers,radii,tops,Cvol,hJ,hCvol,hgeo,htop,hcover⟩ :=
    Wiener.LocalEnergy.Degenerate.exists_terminal_coordinate_cover n p hp
  obtain ⟨η,hη,hreceiver⟩ := Wiener.LocalEnergy.Degenerate.exists_coordinate_threshold_receiver n _hn p hp
  obtain ⟨Ccut,hCcut,hcut⟩ := Wiener.LocalEnergy.Degenerate.exists_band_joint_cutoff n
  obtain ⟨Cenergy,hCenergy,henergy⟩ := Wiener.LocalEnergy.Degenerate.exists_uniform_dyadic_band_energy n p hp
  refine ⟨J,centers,radii,tops,η,Cvol,cp,Ccut,Cenergy,hJ,hη,hCvol,hcp,hCcut,hCenergy,?_⟩
  intro Q
  refine ⟨hgeo,htop,hcover,?_,?_⟩
  · intro i Z GZ hZ hnZ hsmall
    exact hreceiver (centers i) (radii i) (tops i) (hgeo i).1 Z GZ hZ hnZ hsmall
  · intro δ hδ
    obtain ⟨c,c1,ν,κ,hc,hc1,hν,hκ,hκeq,htransportδ⟩ := htransport δ hδ
    obtain ⟨C,hC,hpackage⟩ := Wiener.LocalEnergy.Degenerate.exists_terminal_band_package n _hn p hp ν hν
    obtain ⟨M0,hM0,hdepth⟩ := Wiener.LocalEnergy.Degenerate.choose_band_depth (C := C) (Cvol := Cvol) hp hc hκ
      (mul_nonneg hcp.le (Real.rpow_nonneg hδ.1.le (p.val+1))) hη.1
    refine ⟨C,c,c1,ν,κ,M0,hC,hc,hc1,hν,hκ,hκeq,hM0,?_⟩
    intro S0
    refine ⟨hPoincare ν hν.1 hν.2.le,?_⟩
    intro M hM k T Qκ TD μ
    have hMpos : 0 < M := hM0.trans_le hM
    have hk : 0 < k M := by dsimp only [k]; positivity
    have hT : 0 < T := by dsimp only [T]; positivity
    obtain ⟨hTid,hTD,hμ,hsep4,hsep2,hsmallDepth⟩ := hdepth M hM
    refine ⟨hTid,hTD,hμ,hsep4,hsep2,hsmallDepth,?_⟩
    intro N hN U hU hdom u G hraw hnon hbound hslice hdonor S q V GV W GW A bands
    have hmargin : N^(2-p.val)*S0 < N^(2-p.val)*TD :=
      Wiener.LocalEnergy.Degenerate.br3_transport_source_margin hN hc hκ hT hp
    have htransported := htransportδ N (N^(2-p.val)*TD) hN hmargin
      U hU hdom u G hraw hnon hbound hslice hdonor
    obtain ⟨hb,hclock,hinverse,hVraw,hWraw,hVnon,hWnon,hpullback,hVhigh,hWhigh⟩ := htransported
    have hAlign := Wiener.LocalEnergy.Degenerate.br3_transport_window_alignment (cp := cp) (δ := δ) (T := T)
      hN hc hκ hp (fun s => (hclock s).2.1)
    have hWindow : c^(p.val-2)*(Real.log
        (1+κ*(p.val-2)*N^(p.val-2)*(N^(2-p.val)*TD-N^(2-p.val)*(cp*δ^(p.val+1))))/
          (κ*(p.val-2)))=7*T/2 := hAlign.2
    have hqformula (s : ℝ) :
        (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2)) =
          N^(2-p.val)*Qκ s := by
      have hNpow : N^(2-p.val)=(N^(p.val-2))⁻¹ := by
        rw [show 2-p.val=-(p.val-2) by ring,Real.rpow_neg hN.le]
      dsimp only [Qκ]
      rw [hNpow]
      field_simp [(mul_pos hκ (sub_pos.mpr hp)).ne',(Real.rpow_pos_of_pos hN (p.val-2)).ne']
    have hWraw' : PParabolic.IsWeakSupersolutionWith p
        (PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2)) W GW := by
      dsimp only at hWraw
      simpa only [hqformula,hWindow,W,GW,V,GV,q,S,S0] using hWraw
    have hWnon' : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (7*T/2)),
        0 ≤ W z := by
      dsimp only at hWnon
      simpa only [hqformula,hWindow,W,V,q,S,S0] using hWnon
    have hWhigh' : ∀ᵐ t ∂volume.restrict (Ioo 0 (7*T/2)),
        ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
          volume {x | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,t)} := by
      dsimp only at hWhigh
      simpa only [hqformula,hWindow,W,V,q,S,S0] using hWhigh
    have hχ := hcut T hT
    have hEnergy := henergy M W GW hWraw' hWnon'
    obtain ⟨hcap,hbands,hdisj,hpow1,hpow2,hdec,hsmallZ⟩ :=
      hpackage M hMpos W GW hWraw' hWnon' hWhigh'
    let Z := fun z : PParabolic.Space n × ℝ => (k M)⁻¹*W (z.1,T+(k M)^(2-p.val)*z.2)
    let GZ := fun z : PParabolic.Space n × ℝ => (k M)⁻¹ • GW (z.1,T+(k M)^(2-p.val)*z.2)
    have hbandSub : PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo T (7*T/2) ⊆
        PParabolic.euclideanBall 4 ×ˢ Ioo 0 (7*T/2) := by
      intro z hz
      exact ⟨hz.1.trans (by norm_num : (3:ℝ)<4),hT.trans hz.2.1,hz.2.2⟩
    obtain ⟨hZraw,hZnon,hZgeom⟩ := Wiener.LocalEnergy.Degenerate.terminal_normalization p hk W GW
      (Wiener.LocalEnergy.Degenerate.raw_supersolution_restrict hbandSub hWraw')
      (ae_mono (Measure.restrict_mono hbandSub le_rfl) hWnon')
    have hBoxSmall : ∀ i, volume (Q (centers i) (radii i) (tops i) ∩ {z | Z z ≤ 1}) ≤
        ENNReal.ofReal η*volume (Q (centers i) (radii i) (tops i)) := by
      intro i
      calc
        _ ≤ volume ((PParabolic.euclideanBall 3 ×ˢ Ioo (0:ℝ) 5) ∩ {z | Z z ≤ 1}) :=
          measure_mono (inter_subset_inter_left _ (hgeo i).2.2.1)
        _ ≤ ENNReal.ofReal (C*(M:ℝ)^(-(p.val-1)/p.val))*
            volume (PParabolic.euclideanBall (n := n) 3 ×ˢ Ioo (0:ℝ) 5) := hsmallZ
        _ ≤ ENNReal.ofReal (C*(M:ℝ)^(-(p.val-1)/p.val))*
            (ENNReal.ofReal Cvol*volume (Q (centers i) (radii i) (tops i))) :=
          mul_le_mul' le_rfl (hgeo i).2.2.2
        _ = ENNReal.ofReal (C*(M:ℝ)^(-(p.val-1)/p.val)*Cvol)*
            volume (Q (centers i) (radii i) (tops i)) := by
          rw [← mul_assoc,← ENNReal.ofReal_mul
            (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg M) (-(p.val-1)/p.val)))]
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hsmallDepth) le_rfl
    have hinner : ∀ i, ∀ᵐ z ∂volume.restrict (Q (centers i) (3*radii i/4) (tops i)),
        1/2 ≤ Z z := by
      intro i
      exact hreceiver (centers i) (radii i) (tops i) (hgeo i).1 Z GZ
        (Wiener.LocalEnergy.Degenerate.raw_supersolution_restrict (hgeo i).2.2.1 hZraw)
        (ae_mono (Measure.restrict_mono (hgeo i).2.2.1 le_rfl) hZnon) (hBoxSmall i)
    have hZrecv : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (4:ℝ) 5),
        1/2 ≤ Z z := by
      have hall : ∀ᵐ z ∂volume.restrict (⋃ i, Q (centers i) (3*radii i/4) (tops i)),
          1/2 ≤ Z z := by
        rw [ae_restrict_iUnion_iff]
        exact hinner
      exact ae_mono (Measure.restrict_mono hcover le_rfl) hall
    have hkh : k M/2=(2:ℝ)^(-(M:ℝ)-1) := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
    have hWlower : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (3*T) (7*T/2)),
        (2:ℝ)^(-(M:ℝ)-1) ≤ W z := by
      have hh := (Wiener.LocalEnergy.Degenerate.terminal_receiver_order p hk (PParabolic.euclideanBall (n := n) 2) W).mp hZrecv
      rwa [hkh] at hh
    have hpoint : ∀ x σ, u (x,S+N^(2-p.val)*Qκ (c^(2-p.val)*σ)) =
        N*c*Real.exp (-κ*c^(2-p.val)*σ)*W (x,σ) := by
      intro x σ
      exact Wiener.LocalEnergy.Degenerate.br3_terminal_pointwise_transfer hN hc u x σ
    obtain ⟨hplace2,hplace4⟩ := Wiener.LocalEnergy.Degenerate.br3_inverse_clock_interval_placement hN rfl hsep2 hsep4
    have hAE := Wiener.LocalEnergy.Degenerate.exponential_terminal_ae_transfer hN hc hκ hp
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-(M:ℝ)-1)).le
      (PParabolic.euclideanBall (n := n) 2) (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet u W hpoint hWlower
    have hcoef : N*c*(2:ℝ)^(-(M:ℝ)-1)*Real.exp (-κ*c^(2-p.val)*7*T/2)=μ*N := by
      dsimp only [μ]
      ring
    rw [hcoef] at hAE
    have hhalf : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ
        Ioo (N^(2-p.val)*TD/2) (N^(2-p.val)*TD)), μ*N ≤ u z :=
      ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl hplace2) le_rfl) hAE
    have hquarter : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ
        Ioo (N^(2-p.val)*TD/4) (N^(2-p.val)*TD)), μ*N ≤ u z :=
      ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl hplace4) le_rfl) hAE
    exact ⟨hWraw',hWhigh',hχ,hEnergy,hcap,hbands,hdisj,hpow1,hpow2,hdec,
      hZraw,hZnon,hZgeom,hsmallZ,hBoxSmall,hZrecv,hWlower,hpoint,hplace2,hhalf,hplace4,hquarter⟩
end Wiener.LocalEnergy.Degenerate
