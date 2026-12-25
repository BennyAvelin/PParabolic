/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import PParabolic.Equation.Scaling.Measure
import Mathlib.MeasureTheory.Group.Measure
import PParabolic.Regularity.Moser.Cutoff.Product
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.CellReaction
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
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

/-- Elementary upper bound complementary to Bernoulli's inequality. -/
private theorem one_add_pow_mul_one_sub_le (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1+x)^m*(1-(m : ℝ)*x) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hfactor : (1+x)*(1-((m : ℝ)+1)*x) ≤ 1-(m : ℝ)*x := by
      have h := mul_nonneg (by positivity : 0 ≤ (m : ℝ)+1) (sq_nonneg x)
      nlinarith only [h]
    calc
      (1+x)^(m+1)*(1-((m+1 : ℕ) : ℝ)*x) =
          (1+x)^m*((1+x)*(1-((m : ℝ)+1)*x)) := by rw [pow_succ, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ (1+x)^m*(1-(m : ℝ)*x) :=
        mul_le_mul_of_nonneg_left hfactor (pow_nonneg (by linarith only [hx]) m)
      _ ≤ 1 := ih

/-- The exact epsilon=gamma/(5*n) Euclidean shell coefficient from the source. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_shell_coefficient (n : ℕ) (hn : 0 < n) (gamma : ℝ)
    (hg : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    (1+gamma/(5*(n : ℝ)))^n ≤ 1+gamma/4 := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx : 0 ≤ gamma/(5*(n : ℝ)) := div_nonneg hg (by positivity)
  have h := Wiener.LocalEnergy.Degenerate.one_add_pow_mul_one_sub_le n (gamma/(5*(n : ℝ))) hx
  have heq : (n : ℝ)*(gamma/(5*(n : ℝ))) = gamma/5 := by field_simp
  rw [heq] at h
  have hden : 0 < 1-gamma/5 := by linarith only [hg1]
  have hprod : 1 ≤ (1+gamma/4)*(1-gamma/5) := by
    have hh := mul_nonneg hg (by linarith only [hg1] : 0 ≤ 1-gamma)
    nlinarith only [hh]
  exact (mul_le_mul_iff_left₀ hden).mp (h.trans hprod)

/-- The numerical endpoint comparison yields exactly the source gamma/8
fraction, retaining its strict positive-level threshold. -/
private theorem positive_level_bad_fraction {gamma k E M : ℝ}
    (hg : 0 < gamma) (hg1 : gamma ≤ 1) (hk : 0 < k) (hM : 0 ≤ M)
    (henergy : (1-gamma/8)^2*k^2*E ≤ (1-gamma/2)*k^2*M) :
    E ≤ (1-gamma/8)*M := by
  have hg2 : gamma^3 ≤ gamma^2 := by
    have h := mul_nonneg (sq_nonneg gamma) (by linarith only [hg1] : 0 ≤ 1-gamma)
    nlinarith only [h]
  have hc : 1-gamma/2 ≤ (1-gamma/8)^3 := by
    nlinarith only [hg2, sq_nonneg gamma, hg]
  have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg k) hM)
  have hbound : (1-gamma/8)^2*k^2*E ≤
      ((1-gamma/8)^2*k^2)*((1-gamma/8)*M) := by
    nlinarith only [henergy, hmul]
  exact (mul_le_mul_iff_right₀ (mul_pos (sq_pos_of_pos (by linarith only [hg1]))
    (sq_pos_of_pos hk))).mp hbound

/-- Euclidean-ball homothety at the exact source center and radii. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety {n : ℕ} (y : PParabolic.Space n) (r a : ℝ) (ha : 0 < a) :
    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (a*r)) =
      ENNReal.ofReal (a^n)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) := by
  have ht := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace y zero_lt_one (PParabolic.FunctionSpaces.quantitativePhysicalBall y (1*r))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y zero_lt_one] at ht
  simp only [one_mul, one_pow, inv_one, ENNReal.ofReal_one, one_mul] at ht
  have hs := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace y ha (PParabolic.FunctionSpaces.quantitativePhysicalBall y (a*r))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y ha, ht] at hs
  have hh := congrArg (fun v : ℝ≥0∞ => ENNReal.ofReal (a^n)*v) hs
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos ha n).le,
    mul_inv_cancel₀ (pow_pos ha n).ne', ENNReal.ofReal_one, one_mul] at hh
  exact hh.symm

/-- The source shell costs at most gamma/4 of the original Euclidean ball,
without substituting a coordinate cube or changing either radius. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_euclidean_shell {n : ℕ} (hn : 0 < n)
    (y : PParabolic.Space n) (r gamma : ℝ) (hr : 0 < r) (hg : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r) \
      PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤ ENNReal.ofReal (gamma/4)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : 0 ≤ gamma/(5*(n : ℝ)) := div_nonneg hg (by positivity)
  have ha : 0 < 1+gamma/(5*(n : ℝ)) := by linarith only [he]
  have hsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y r ⊆
      PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r) := by
    intro x hx
    change PParabolic.spatialLength (x-y) < r at hx
    change PParabolic.spatialLength (x-y) < _
    exact lt_of_lt_of_le hx (by nlinarith only [he, hr])
  have hs := measure_sdiff_add_inter (μ := (volume : Measure (PParabolic.Space n)))
    (PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r))
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
  rw [inter_eq_right.mpr hsub] at hs
  have hV : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≠ ∞ :=
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top.ne
  apply (ENNReal.add_le_add_iff_right hV).mp
  rw [hs, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety y r _ ha]
  calc
    ENNReal.ofReal ((1+gamma/(5*(n : ℝ)))^n)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        ENNReal.ofReal (1+gamma/4)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_shell_coefficient n hn gamma hg hg1)) _
    _ = _ := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul, add_comm]

/-- A genuine terminal quadratic energy estimate implies the exact strict
positive-set fraction. The square is proved integrable from the slice data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_measure_of_quadratic_energy {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsFiniteMeasure mu] (f : α → ℝ) (gamma k : ℝ)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1) (hk : 0 < k)
    (hf : AEStronglyMeasurable f mu) (hn : ∀ᵐ x ∂mu, 0 ≤ f x)
    (he : (∫ x, (max (k-f x) 0)^2 ∂mu) ≤ (1-gamma/2)*k^2*(mu univ).toReal) :
    ENNReal.ofReal (gamma/8)*mu univ ≤ mu {x | gamma*k/8 < f x} := by
  let E := {x | f x ≤ gamma*k/8}
  let w := fun x => (max (k-f x) 0)^2
  have hEm : NullMeasurableSet E mu := nullMeasurableSet_le hf.aemeasurable aemeasurable_const
  have hc : Continuous (fun v : ℝ => (max (k-v) 0)^2) := by fun_prop
  have hwm : AEStronglyMeasurable w mu := hc.comp_aestronglyMeasurable hf
  have hwi : Integrable w mu := by
    apply (integrable_const (k^2)).mono' hwm
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbound : max (k-f x) 0 ≤ k := max_le (by linarith only [hx]) hk.le
    exact pow_le_pow_left₀ (le_max_right _ _) hbound 2
  have hlow : (1-gamma/8)^2*k^2*(mu E).toReal ≤ ∫ x, w x ∂mu := by
    calc
      _ = ∫ x in E, (1-gamma/8)^2*k^2 ∂mu := by
        rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
        ring
      _ ≤ ∫ x in E, w x ∂mu := by
        apply setIntegral_mono_on₀ (integrable_const _) hwi.integrableOn hEm
        intro x hx
        have hx' : f x ≤ gamma*k/8 := hx
        have hnon : 0 ≤ (1-gamma/8)*k := mul_nonneg (by linarith only [hg1]) hk.le
        have hleft : (1-gamma/8)*k ≤ k-f x := by linarith only [hx']
        have hlt : (1-gamma/8)*k ≤ max (k-f x) 0 := hleft.trans (le_max_left _ _)
        have h := pow_le_pow_left₀ hnon hlt 2
        nlinarith only [h]
      _ ≤ ∫ x, w x ∂mu := setIntegral_le_integral hwi (Eventually.of_forall (fun _ => sq_nonneg _))
  have hbad := Wiener.LocalEnergy.Degenerate.positive_level_bad_fraction hg hg1 hk ENNReal.toReal_nonneg (hlow.trans he)
  have hsum := congrArg ENNReal.toReal (measure_add_measure_compl₀ hEm)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsum
  have hgood : {x | gamma*k/8 < f x} = Eᶜ := by
    ext x
    simp only [E, mem_compl_iff, mem_ofPred_eq, not_le]
  rw [hgood]
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ gamma/8)]
  linarith only [hbad, hsum]

/-- An averaged strong L2 trace of nonnegative time slices is nonnegative.
The argument uses extended norms, without any assumed real integral value. -/
private theorem nonneg_of_averaged_l2_trace {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (f0 : α → ℝ) (f : α × ℝ → ℝ) (delta : ℝ) (hd : 0 < delta)
    (hm : AEStronglyMeasurable f0 mu)
    (hn : ∀ᵐ t ∂volume.restrict (Ioo 0 delta), ∀ᵐ x ∂mu, 0 ≤ f (x,t))
    (ht : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ t in Ioo 0 h, eLpNorm (fun x => f (x,t)-f0 x) 2 mu) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x ∂mu, 0 ≤ f0 x := by
  let v := fun x => min (f0 x) 0
  let E := eLpNorm v 2 mu
  have hvm : AEStronglyMeasurable v mu :=
    (continuous_id.min continuous_const).comp_aestronglyMeasurable hm
  have hbound (h : ℝ) (hh : 0 < h) (hhd : h ≤ delta) :
      E ≤ ENNReal.ofReal h⁻¹*∫⁻ t in Ioo 0 h, eLpNorm (fun x => f (x,t)-f0 x) 2 mu := by
    have hgood := ae_restrict_of_ae_restrict_of_subset
      (show Ioo (0 : ℝ) h ⊆ Ioo 0 delta from fun _ hy => ⟨hy.1,hy.2.trans_le hhd⟩) hn
    have hmono : (∫⁻ t in Ioo 0 h, E) ≤ ∫⁻ t in Ioo 0 h, eLpNorm (fun x => f (x,t)-f0 x) 2 mu := by
      apply lintegral_mono_ae
      filter_upwards [hgood] with t hnon
      apply eLpNorm_mono_ae hvm
      filter_upwards [hnon] with x hx
      change ‖min (f0 x) 0‖ ≤ ‖f (x,t)-f0 x‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h0 : 0 ≤ f0 x
      · rw [min_eq_right h0, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left (le_of_not_ge h0), abs_of_neg (lt_of_not_ge h0)]
        exact (by linarith only [hx] : -f0 x ≤ f (x,t)-f0 x).trans (le_abs_self _)
    have hmul := mul_le_mul_right hmono (ENNReal.ofReal h⁻¹)
    have heq : ENNReal.ofReal h⁻¹*(∫⁻ t in Ioo 0 h, E) = E := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      calc
        ENNReal.ofReal h⁻¹*(E*ENNReal.ofReal h) = (ENNReal.ofReal h⁻¹*ENNReal.ofReal h)*E := by ac_rfl
        _ = E := by rw [← ENNReal.ofReal_mul (inv_pos.mpr hh).le,
          inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul]
    rw [heq] at hmul
    exact hmul
  have hdelta : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < delta :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hd)
  have hE : E ≤ 0 := ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin, hdelta] with h hh hhd
    exact hbound h hh hhd.le)
  have hzero : eLpNorm v 2 mu = 0 := le_antisymm hE bot_le
  have hv := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hzero
  filter_upwards [hv] with x hx
  change min (f0 x) 0 = 0 at hx
  exact le_of_not_gt (fun h => by rw [min_eq_left h.le] at hx; exact h.ne hx)

/-- A prescribed left strong L2 Lebesgue slice of a nonnegative raw field
has the same nonnegative order, without excluding that time slice. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice {n : ℕ} (D : Set (PParabolic.Space n)) (s tau : ℝ) (hst : s < tau)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hn : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s tau), 0 ≤ u z)
    (hm : MemLp (fun x => u (x,tau)) 2 (volume.restrict D))
    (ht : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,tau-a)-u (x,tau)) 2 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,tau) := by
  have hj : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo s tau)), 0 ≤ u z := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hn
  have hslices := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hj)
  have hmaps : MapsTo (fun a : ℝ => tau-a) (Ioo 0 (tau-s)) (Ioo s tau) := by
    intro a ha
    constructor <;> linarith only [ha.1,ha.2]
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) tau).quasiMeasurePreserving.restrict hmaps
  have hgood : ∀ᵐ a ∂volume.restrict (Ioo 0 (tau-s)), ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,tau-a) :=
    hmp.ae hslices
  exact Wiener.LocalEnergy.Degenerate.nonneg_of_averaged_l2_trace (volume.restrict D) (fun x => u (x,tau))
    (fun z => u (z.1,tau-z.2)) (tau-s) (sub_pos.mpr hst) hm.aestronglyMeasurable hgood ht

/-- The source's specified terminal Lebesgue time has genuine measurable,
nonnegative slices on the receiving ball. No future energy estimate is used. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_terminal_slice {n : ℕ} (r s tau top : ℝ) (y : PParabolic.Space n)
    (hr : 0 < r) (hst : s < tau) (htt : tau < top)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hcover : PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s top ⊆ U)
    (hn : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hm : MemLp (fun x => u (x,tau)) 2 (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))))
    (ht : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,tau-a)-u (x,tau)) 2
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)))) (𝓝[>] 0) (𝓝 0)) :
    AEStronglyMeasurable (fun x => u (x,tau)) (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r), 0 ≤ u (x,tau)) := by
  have hsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y r ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2) := by
    intro x hx
    change PParabolic.spatialLength (x-y) < r at hx
    change PParabolic.spatialLength (x-y) < _
    exact hx.trans (by linarith only [hr])
  have hlarge : PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2) ×ˢ Ioo s tau ⊆ U := by
    intro z hz
    apply hcover
    constructor
    · have hh : PParabolic.spatialLength (z.1-y) < 3*r/2 := hz.1
      exact hh.trans (by linarith only [hr])
    · exact ⟨hz.2.1,hz.2.2.trans htt⟩
  have hnlarge := hn.filter_mono (ae_mono (Measure.restrict_mono hlarge le_rfl))
  have hnon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) s tau hst u hnlarge hm ht
  exact ⟨hm.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl),
    hnon.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))⟩
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Degenerate

/-- One-sided strong L2 Lebesgue slice on the indicated spatial set. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice {n : ℕ} (D : Set (PParabolic.Space n))
    (u : PParabolic.Space n × ℝ → ℝ) (t direction : ℝ) : Prop :=
  MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
  Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
    ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,t+direction*a)-u (x,t)) 2
      (volume.restrict D)) (𝓝[>] 0) (𝓝 0)

/-- For a nonnegative almost-everywhere strongly measurable slice on a finite measure space, the
deficit from a positive level vanishes on the strict superlevel set, giving integrability and
the stated quadratic deficit bound from the superlevel measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_donor_quadratic_bound {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsFiniteMeasure mu] (f : α → ℝ) (A : ℝ≥0∞) (hA : A ≠ ∞) {gamma k : ℝ}
    (hk : 0 < k) (hg : 0 ≤ gamma)
    (hf : AEStronglyMeasurable f mu) (hn : ∀ᵐ x ∂mu, 0 ≤ f x)
    (hdonor : ENNReal.ofReal gamma*A ≤ mu {x | k < f x}) :
    Integrable (fun x => (max (k-f x) 0)^2) mu ∧
      (∫ x, (max (k-f x) 0)^2 ∂mu) ≤ k^2*((mu univ).toReal-gamma*A.toReal) := by
  let E := {x | f x ≤ k}
  let w := fun x => (max (k-f x) 0)^2
  have hEm : NullMeasurableSet E mu := nullMeasurableSet_le hf.aemeasurable aemeasurable_const
  have hwm : AEStronglyMeasurable w mu :=
    (show Continuous (fun v : ℝ => (max (k-v) 0)^2) by fun_prop).comp_aestronglyMeasurable hf
  have hwi : Integrable w mu := by
    apply (integrable_const (k^2)).mono' hwm
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hx]) hk.le) 2
  have hdom : ∀ᵐ x ∂mu, w x ≤ E.indicator (fun _ => k^2) x := by
    filter_upwards [hn] with x hx
    by_cases he : x ∈ E
    · rw [indicator_of_mem he]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hx]) hk.le) 2
    · rw [indicator_of_notMem he]
      have hxk : k ≤ f x := by exact (not_le.mp he).le
      dsimp only [w]
      rw [max_eq_right (sub_nonpos.mpr hxk),zero_pow (by decide : 2 ≠ 0)]
  have hi : (∫ x, w x ∂mu) ≤ k^2*(mu E).toReal := by
    have hh := integral_mono_ae hwi ((integrable_const (k^2)).indicator₀ hEm) hdom
    rw [integral_indicator₀ hEm,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ] at hh
    exact hh.trans_eq (mul_comm _ _)
  have hsum := congrArg ENNReal.toReal (measure_add_measure_compl₀ hEm)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsum
  have hEcomp : {x | k < f x} = Eᶜ := by
    ext x
    simp only [E,mem_compl_iff,mem_ofPred_eq,not_le]
  rw [hEcomp] at hdonor
  have hd := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) (measure_ne_top _ _)).mpr hdonor
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hg] at hd
  refine ⟨hwi,hi.trans ?_⟩
  have hm : (mu E).toReal ≤ (mu univ).toReal-gamma*A.toReal := by linarith only [hsum,hd]
  nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg k)]
/-- Nonnegativity passes to the prescribed right L2 Lebesgue slice. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice {n : ℕ} (D : Set (PParabolic.Space n)) (s top : ℝ) (hst : s < top)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hn : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s top), 0 ≤ u z)
    (hm : MemLp (fun x => u (x,s)) 2 (volume.restrict D))
    (ht : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-u (x,s)) 2 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0)) : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,s) := by
  have hj : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo s top)), 0 ≤ u z := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hn
  have hslices := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hj)
  have hmaps : MapsTo (fun a : ℝ => s+a) (Ioo 0 (top-s)) (Ioo s top) := by
    intro a ha
    constructor <;> linarith only [ha.1,ha.2]
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.restrict hmaps
  have hgood : ∀ᵐ a ∂volume.restrict (Ioo 0 (top-s)), ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,s+a) :=
    hmp.ae hslices
  exact Wiener.LocalEnergy.Degenerate.nonneg_of_averaged_l2_trace (volume.restrict D) (fun x => u (x,s))
    (fun z => u (z.1,s+z.2)) (top-s) (sub_pos.mpr hst) hm.aestronglyMeasurable hgood ht

/-- In dimension at least two, a nonnegative value on the buffered region with a right L² initial
slice and the prescribed superlevel fraction has an integrable squared deficit on the enlarged
ball, bounded by the superlevel measure and Euclidean shell volume. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_initial_shell_energy {n : ℕ} (hn : 2 ≤ n)
    (r k gamma s top : ℝ) (y : PParabolic.Space n) (hr : 0 < r) (hk : 0 < k)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1) (hst : s < top)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hcover : PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s top ⊆ U)
    (hnon : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1)
    (hdonor : ENNReal.ofReal gamma*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)}) :
    Integrable (fun x => (max (k-u (x,s)) 0)^2)
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r))) ∧
    (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r), (max (k-u (x,s)) 0)^2) ≤
      (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he0 : 0 < gamma/(5*(n : ℝ)) := div_pos hg (by positivity)
  have he1 : gamma/(5*(n : ℝ)) ≤ 1/10 := by
    apply (div_le_iff₀ (by positivity : 0 < 5*(n : ℝ))).mpr
    linarith only [hg1,hn2]
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r)
  let A := PParabolic.FunctionSpaces.quantitativePhysicalBall y r
  let L := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
  have hDL : D ⊆ L := by
    intro x hx
    change PParabolic.spatialLength (x-y) < _ at hx ⊢
    exact hx.trans (by nlinarith only [he1,hr])
  have hAD : A ⊆ D := by
    intro x hx
    change PParabolic.spatialLength (x-y) < _ at hx ⊢
    exact hx.trans (by nlinarith only [he0,hr])
  have hLU : L ×ˢ Ioo s top ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨?_,hz.2⟩
    have hzx : PParabolic.spatialLength (z.1-y) < 3*r/2 := hz.1
    exact hzx.trans (by linarith only [hr])
  have havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-u (x,s)) 2
        (volume.restrict L)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [one_mul] using hs.2
  have hnL := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice L s top hst u
    (hnon.filter_mono (ae_mono (Measure.restrict_mono hLU le_rfl))) hs.1 havg
  let mu : Measure (PParabolic.Space n) := volume.restrict D
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y _).measure_lt_top.ne
  have hdon : ENNReal.ofReal gamma*volume A ≤ mu {x | k < u (x,s)} := by
    apply hdonor.trans
    rw [Measure.restrict_apply' (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y _).measurableSet]
    apply measure_mono
    intro x hx
    exact ⟨hx.2,hAD hx.1⟩
  have hvA : volume A ≠ ∞ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top.ne
  obtain ⟨hwi,hi⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_donor_quadratic_bound mu (fun x => u (x,s)) (volume A) hvA hk hg.le
    (hs.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hDL le_rfl))
    (hnL.filter_mono (ae_mono (Measure.restrict_mono hDL le_rfl))) hdon
  have hvol := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety y r (1+gamma/(5*(n : ℝ))) (by linarith only [he0])
  have hvr : (volume D).toReal = (1+gamma/(5*(n : ℝ)))^n*(volume A).toReal := by
    dsimp only [D,A]
    rw [hvol,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos (by linarith only [he0]) n).le]
  have hbnd := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_shell_coefficient n hnpos gamma hg.le hg1
  have hreal : (mu univ).toReal-gamma*(volume A).toReal ≤
      (1-3*gamma/4)*(volume A).toReal := by
    rw [show mu univ = volume D by exact Measure.restrict_apply_univ D, hvr]
    nlinarith only [mul_le_mul_of_nonneg_right hbnd (ENNReal.toReal_nonneg (a := volume A))]
  refine ⟨hwi,hi.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hreal (sq_nonneg k)]
/-- Exact cancellation of the source intrinsic powers with epsilon=gamma/(5n).
The constant is structural and independent of every solution datum. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_intrinsic_error {n : ℕ} (hn : 0 < n) (p A r k gamma h : ℝ)
    (hA : 0 < A) (hr : 0 < r) (hk : 0 < k) (hg : 0 < gamma)
    (hclock : h ≤ k^(2-p)*gamma^(p+1)*r^p/(4*A*(5*(n : ℝ))^p)) :
    A*k^p*h/((gamma/(5*(n : ℝ)))*r)^p ≤ gamma/4*k^2 := by
  have hn0 : 0 < 5*(n : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hn)
  have hden : 0 < ((gamma/(5*(n : ℝ)))*r)^p :=
    Real.rpow_pos_of_pos (mul_pos (div_pos hg hn0) hr) p
  have heq : A*k^p*(k^(2-p)*gamma^(p+1)*r^p/(4*A*(5*(n : ℝ))^p))/
      ((gamma/(5*(n : ℝ)))*r)^p = gamma/4*k^2 := by
    rw [Real.mul_rpow (div_pos hg hn0).le hr.le,Real.div_rpow hg.le hn0.le,
      Real.rpow_sub hk,Real.rpow_add hg,Real.rpow_two,Real.rpow_one]
    field_simp
  calc
    _ ≤ A*k^p*(k^(2-p)*gamma^(p+1)*r^p/(4*A*(5*(n : ℝ))^p))/
        ((gamma/(5*(n : ℝ)))*r)^p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hclock
        (mul_nonneg hA.le (Real.rpow_nonneg hk.le _))) hden.le
    _ = _ := heq
/-- Genuine negative-truncation distribution on an arbitrary compact interior
cylinder. The original Raw PDE produces the tested inequality. The bottom
cutoff need not vanish, and no coordinate cube replaces the spatial domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_interior_constant (p : PParabolic.Exponent) :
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
      Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      0 ≤ (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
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
  have hA0 : 0 ≤ ∫ y, A y ∂mu := integral_nonneg (fun y => by
    dsimp only [A]
    exact mul_nonneg (by split_ifs <;> positivity) (hη01 y).1)
  have hcore : 0 ≤ (∫ y, P y ∂mu)+(∫ y, T y ∂mu)+C*(∫ y, S y ∂mu) := by
    linarith only [hsign',hint,hA0]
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
  refine ⟨(hP.const_mul 2).congr hP2.symm,(hT.const_mul 2).congr hT2.symm,hS,?_⟩
  change 0 ≤ (∫ y, P2 y ∂mu)+(∫ y, T2 y ∂mu)+(2*C)*(∫ y, S y ∂mu)
  rw [integral_congr_ae hP2,integral_congr_ae hT2,integral_const_mul,integral_const_mul]
  linarith only [hcore]
/-- The bounded quadratic deficit is globally Lipschitz; no sign condition
on the scalar input is needed for this trace estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_quadratic_deficit_lipschitz {k : ℝ} (hk : 0 ≤ k) :
    LipschitzWith (Real.toNNReal (2*k)) (fun v : ℝ => (min k (max (k-v) 0))^2) := by
  have hlin : LipschitzWith 1 (fun v : ℝ => k-v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul]
    rw [show k-x-(k-y) = -(x-y) by ring,abs_neg]
  have hw : LipschitzWith 1 (fun v : ℝ => min k (max (k-v) 0)) := by
    simpa only [one_mul,Function.comp_apply,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart] using!
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).comp hlin
  have h0 (v : ℝ) : 0 ≤ min k (max (k-v) 0) := le_min hk (le_max_right _ _)
  have h1 (v : ℝ) : min k (max (k-v) 0) ≤ k := min_le_left _ _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.toNNReal_of_nonneg (mul_nonneg (by norm_num) hk)]
  rw [Real.dist_eq,show (min k (max (k-x) 0))^2-(min k (max (k-y) 0))^2 =
      (min k (max (k-x) 0)-min k (max (k-y) 0))*(min k (max (k-x) 0)+min k (max (k-y) 0)) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (h0 x) (h0 y))]
  have hd : |min k (max (k-x) 0)-min k (max (k-y) 0)| ≤ dist x y := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hw.dist_le_mul x y
  calc
    _ ≤ dist x y*(2*k) := mul_le_mul hd (by linarith only [h1 x,h1 y])
      (add_nonneg (h0 x) (h0 y)) (dist_nonneg)
    _ = _ := mul_comm _ _

/-- Weighted bounded quadratic energies depend Lipschitz continuously on
strong L2 data, with a genuine finite-measure factor. -/
private theorem capped_quadratic_integral_l2_bound {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsFiniteMeasure mu] (f g w : α → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hf : AEStronglyMeasurable f mu) (hg : AEStronglyMeasurable g mu)
    (hw : AEStronglyMeasurable w mu) (hw01 : ∀ᵐ x ∂mu, 0 ≤ w x ∧ w x ≤ 1) :
    ENNReal.ofReal |(∫ x, (min k (max (k-f x) 0))^2*w x ∂mu)-
      (∫ x, (min k (max (k-g x) 0))^2*w x ∂mu)| ≤
      ENNReal.ofReal (2*k)*(mu univ)^((1 : ℝ)/2)*eLpNorm (fun x => f x-g x) 2 mu := by
  let c := fun v : ℝ => (min k (max (k-v) 0))^2
  have hc := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_quadratic_deficit_lipschitz hk
  have hi (v : α → ℝ) (hv : AEStronglyMeasurable v mu) : Integrable (fun x => c (v x)*w x) mu := by
    apply (integrable_const (k^2)).mono' ((hc.continuous.comp_aestronglyMeasurable hv).mul hw)
    filter_upwards [hw01] with x hx
    change ‖c (v x)*w x‖ ≤ k^2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hx.1)]
    have h0 : 0 ≤ min k (max (k-v x) 0) := le_min hk (le_max_right _ _)
    have h1 := min_le_left k (max (k-v x) 0)
    exact (mul_le_of_le_one_right (sq_nonneg _) hx.2).trans (pow_le_pow_left₀ h0 h1 2)
  have hd : ∀ᵐ x ∂mu, ‖c (f x)*w x-c (g x)*w x‖ₑ ≤ ENNReal.ofReal (2*k)*‖f x-g x‖ₑ := by
    filter_upwards [hw01] with x hx
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hk)]
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hx.1]
    have hh := hc.dist_le_mul (f x) (g x)
    rw [Real.toNNReal_of_nonneg (mul_nonneg (by norm_num) hk),Real.dist_eq,Real.dist_eq] at hh
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hh
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf.sub hg)
  have hpowers : (1 : ℝ)/ENNReal.toReal 1-1/ENNReal.toReal 2 = (1 : ℝ)/2 := by norm_num
  rw [hpowers] at hcomp
  change eLpNorm (fun x => f x-g x) 1 mu ≤ eLpNorm (fun x => f x-g x) 2 mu*(mu univ)^((1 : ℝ)/2) at hcomp
  change ENNReal.ofReal |(∫ x, c (f x)*w x ∂mu)-(∫ x, c (g x)*w x ∂mu)| ≤ _
  rw [← integral_sub (hi f hf) (hi g hg),← Real.norm_eq_abs,ofReal_norm]
  calc
    _ ≤ ∫⁻ x, ‖c (f x)*w x-c (g x)*w x‖ₑ ∂mu := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ENNReal.ofReal (2*k)*‖f x-g x‖ₑ ∂mu := lintegral_mono_ae hd
    _ = ENNReal.ofReal (2*k)*eLpNorm (fun x => f x-g x) 1 mu := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact congrArg (ENNReal.ofReal (2*k) * ·) (eLpNorm_one_eq_lintegral_eNorm (hf.sub hg)).symm
    _ ≤ ENNReal.ofReal (2*k)*(eLpNorm (fun x => f x-g x) 2 mu*(mu univ)^((1 : ℝ)/2)) :=
      by
        calc
          _ = eLpNorm (fun x => f x-g x) 1 mu*ENNReal.ofReal (2*k) := mul_comm _ _
          _ ≤ (eLpNorm (fun x => f x-g x) 2 mu*(mu univ)^((1 : ℝ)/2))*ENNReal.ofReal (2*k) :=
            mul_le_mul_left hcomp _
          _ = _ := mul_comm _ _
    _ = _ := by ac_rfl
/-- The exact averaged strong L2 trace controls the corresponding weighted
bounded quadratic energy, with extended norms and no undefined real energy. -/
private theorem capped_quadratic_averaged_trace {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsFiniteMeasure mu] (f : α × ℝ → ℝ) (g w : α → ℝ)
    {k delta : ℝ} (hk : 0 ≤ k) (hdelta : 0 < delta)
    (hg : AEStronglyMeasurable g mu) (hw : AEStronglyMeasurable w mu)
    (hw01 : ∀ᵐ x ∂mu, 0 ≤ w x ∧ w x ≤ 1)
    (hf : ∀ᵐ a ∂volume.restrict (Ioo 0 delta), AEStronglyMeasurable (fun x => f (x,a)) mu)
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => f (x,a)-g x) 2 mu) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x, (min k (max (k-f (x,a)) 0))^2*w x ∂mu)-
        (∫ x, (min k (max (k-g x) 0))^2*w x ∂mu)|) (𝓝[>] 0) (𝓝 0) := by
  let C := ENNReal.ofReal (2*k)*(mu univ)^((1 : ℝ)/2)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hlim := ENNReal.Tendsto.const_mul (a := C) htrace (Or.inr hC)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le))
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < delta :=
    (eventually_lt_nhds hdelta).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall] with h hh
  have hfm : ∀ᵐ a ∂volume.restrict (Ioo 0 h), AEStronglyMeasurable (fun x => f (x,a)) mu :=
    hf.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hh.le) le_rfl))
  have hb : (∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x, (min k (max (k-f (x,a)) 0))^2*w x ∂mu)-
        (∫ x, (min k (max (k-g x) 0))^2*w x ∂mu)|) ≤
      ∫⁻ a in Ioo 0 h, C*eLpNorm (fun x => f (x,a)-g x) 2 mu := by
    apply lintegral_mono_ae
    filter_upwards [hfm] with a ha
    exact capped_quadratic_integral_l2_bound mu (fun x => f (x,a)) g w hk ha hg hw hw01
  calc
    _ ≤ ENNReal.ofReal h⁻¹*(∫⁻ a in Ioo 0 h, C*eLpNorm (fun x => f (x,a)-g x) 2 mu) :=
      mul_le_mul' le_rfl hb
    _ = C*(ENNReal.ofReal h⁻¹*(∫⁻ a in Ioo 0 h, eLpNorm (fun x => f (x,a)-g x) 2 mu)) := by
      rw [lintegral_const_mul' _ _ hC]
      ac_rfl
/-- The actual right source slice has the weighted quadratic energy trace
needed by the negative-truncation endpoint argument. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_energy_right_trace_on_source {n : ℕ} (D : Set (PParabolic.Space n))
    (_hD : MeasurableSet D) (hDf : volume D ≠ ∞) {s top k : ℝ}
    (hst : s < top) (hk : 0 ≤ k) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s top)))
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1) (w : PParabolic.Space n → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict D))
    (hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D, (min k (max (k-u (x,s+a)) 0))^2*w x)-
        (∫ x in D, (min k (max (k-u (x,s)) 0))^2*w x)|) (𝓝[>] 0) (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hp : AEStronglyMeasurable u ((volume.restrict D).prod (volume.restrict (Ioo s top))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hu
  have hfamily := hp.prodMk_right
  have hmaps : MapsTo (fun a : ℝ => s+a) (Ioo 0 (top-s)) (Ioo s top) := by
    intro a ha
    constructor <;> linarith only [ha.1,ha.2]
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.restrict hmaps
  have hmeas : ∀ᵐ a ∂volume.restrict (Ioo 0 (top-s)),
      AEStronglyMeasurable (fun x => u (x,s+a)) (volume.restrict D) := hmp.ae hfamily
  apply Wiener.LocalEnergy.Degenerate.capped_quadratic_averaged_trace (volume.restrict D) (fun z => u (z.1,s+z.2))
    (fun x => u (x,s)) w hk (sub_pos.mpr hst) hs.1.aestronglyMeasurable hw hw01 hmeas
  simpa only [one_mul] using hs.2

/-- The prescribed left source slice has the same genuine weighted quadratic
trace, obtained by time reflection on the original interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_energy_left_trace_on_source {n : ℕ} (D : Set (PParabolic.Space n))
    (_hD : MeasurableSet D) (hDf : volume D ≠ ∞) {s tau k : ℝ}
    (hst : s < tau) (hk : 0 ≤ k) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s tau)))
    (ht : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u tau (-1)) (w : PParabolic.Space n → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict D))
    (hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D, (min k (max (k-u (x,tau-a)) 0))^2*w x)-
        (∫ x in D, (min k (max (k-u (x,tau)) 0))^2*w x)|) (𝓝[>] 0) (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hp : AEStronglyMeasurable u ((volume.restrict D).prod (volume.restrict (Ioo s tau))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hu
  have hfamily := hp.prodMk_right
  have hmaps : MapsTo (fun a : ℝ => tau-a) (Ioo 0 (tau-s)) (Ioo s tau) := by
    intro a ha
    constructor <;> linarith only [ha.1,ha.2]
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) tau).quasiMeasurePreserving.restrict hmaps
  have hmeas : ∀ᵐ a ∂volume.restrict (Ioo 0 (tau-s)),
      AEStronglyMeasurable (fun x => u (x,tau-a)) (volume.restrict D) := hmp.ae hfamily
  apply Wiener.LocalEnergy.Degenerate.capped_quadratic_averaged_trace (volume.restrict D) (fun z => u (z.1,tau-z.2))
    (fun x => u (x,tau)) w hk (sub_pos.mpr hst) ht.1.aestronglyMeasurable hw hw01 hmeas
  simpa only [neg_one_mul,← sub_eq_add_neg] using ht.2

/-- Translation preserves the actual physical gradient of a smooth scalar. -/
private theorem smoothSpatialGradient_translate {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : Differentiable ℝ f) (y x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun z => f (z-y)) x = PParabolic.FunctionSpaces.smoothSpatialGradient f (x-y) := by
  have hd := fderiv_comp x (hf (x-y)) (differentiableAt_id.sub_const y)
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun z => f (z-y)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  change fderiv ℝ (fun z => f (z-y)) x = _ at hd
  rw [hd]
  simp only [fderiv_sub_const, fderiv_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  rfl

/-- A stationary smooth scalar has exactly its spatial gradient and zero
actual time derivative on the joint carrier. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => f y.1) z = PParabolic.FunctionSpaces.smoothSpatialGradient f z.1 ∧
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => f y.1) z = 0 := by
  have heq : (fun y : PParabolic.Space n × ℝ => f y.1) = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest f (fun _ => 1) := by
    funext y
    exact (mul_one _).symm
  rw [heq]
  constructor
  · simpa only [one_smul] using PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hf (contDiff_const (c := (1 : ℝ))) z
  · simpa only [deriv_const,mul_zero] using PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hf (contDiff_const (c := (1 : ℝ))) z

/-- A Euclidean smooth cutoff supplies the source spatial test,
including its actual gradient bound and a strict support margin. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y : PParabolic.Space n) (r R : ℝ), 0 < r → r < R →
      ∃ (f : PParabolic.Space n → ℝ) (L : NNReal),
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ LipschitzWith L f ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        (∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r, f x = 1) ∧
        tsupport f ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y R ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ K/(R-r)) := by
  obtain ⟨K,hK,hbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  refine ⟨8*K+1,by linarith only [hK],?_⟩
  intro y r R hr hR
  let f := fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R (x-y)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R).comp (contDiff_id.sub contDiff_const)
  have hc : HasCompactSupport f :=
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff hr.le hR).comp_homeomorph (Homeomorph.subRight y)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  refine ⟨f,L,hf,hc,hL,fun x => PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R (x-y),?_,?_,?_⟩
  · intro x hx
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one hr.le hR hx.le
  · intro x hx
    have hpre : tsupport f ⊆ (fun z : PParabolic.Space n => z-y) ⁻¹' tsupport (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) :=
      tsupport_comp_subset_preimage (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) (continuous_id.sub continuous_const)
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset hr.le hR (hpre hx)
  · intro x
    rw [Wiener.LocalEnergy.Degenerate.smoothSpatialGradient_translate ((PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R).differentiable (by simp)) (y := y)]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le hK hbound hr.le hR (x-y)).trans
      (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hR).le)

/-- Unit-mass kernel pairings have their actual integral error bounded by
the extended integral of the scalar oscillation. -/
private theorem integral_unit_kernel_error_enorm_le {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (f K : α → ℝ) (c : ℝ)
    (hf : Integrable f mu) (hK : Integrable K mu) (hKtop : MemLp K ∞ mu)
    (hmass : (∫ x, K x ∂mu) = 1) :
    ‖(∫ x, f x*K x ∂mu)-c‖ₑ ≤ ∫⁻ x, ‖f x-c‖ₑ*‖K x‖ₑ ∂mu := by
  have hprod : Integrable (fun x => f x*K x) mu := by
    apply (hf.smul_of_top_right hKtop).congr
    filter_upwards with x
    exact mul_comm _ _
  have heq : (∫ x, f x*K x ∂mu)-c = ∫ x, (f x-c)*K x ∂mu := by
    simp_rw [sub_mul]
    rw [integral_sub hprod (hK.const_mul c),integral_const_mul,hmass,mul_one]
  rw [heq]
  simpa only [enorm_mul] using enorm_integral_le_lintegral_enorm (fun x => (f x-c)*K x)

/-- A bounded kernel supported in a shrinking right collar transfers the
exact normalized extended oscillation trace to its unit-mass pairing. -/
private theorem tendsto_unit_kernel_of_averaged_trace {delta C c : ℝ} (_hdelta : 0 < delta)
    (hC : 0 ≤ C) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hf : Integrable f (volume.restrict (Ioo 0 delta)))
    (hK : ∀ᶠ e : ℝ in 𝓝[>] 0,
      Integrable (K e) (volume.restrict (Ioo 0 delta)) ∧
      MemLp (K e) ∞ (volume.restrict (Ioo 0 delta)) ∧
      (∫ a in Ioo 0 delta, K e a) = 1 ∧
      (∀ a, 0 ≤ K e a) ∧
      Function.support (K e) ⊆ Ioo 0 (3*e) ∧
      (∀ a, K e a ≤ C/e))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |f a-c|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e : ℝ => ∫ a in Ioo 0 delta, f a*K e a) (𝓝[>] 0) (𝓝 c) := by
  have hscale : Tendsto (fun e : ℝ => 3*e) (𝓝[>] 0) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hid : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
    refine ⟨by simpa only [mul_zero] using hid.const_mul (3:ℝ),?_⟩
    filter_upwards [self_mem_nhdsWithin] with e he
    exact mul_pos (by norm_num : (0:ℝ)<3) he
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3*C)) (htrace.comp hscale)
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hlim
  apply (tendsto_iff_enorm_sub_tendsto_zero).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hK,self_mem_nhdsWithin] with e he he0
  have hb := integral_unit_kernel_error_enorm_le (volume.restrict (Ioo 0 delta)) f (K e) c hf
    he.1 he.2.1 he.2.2.1
  have hpoint : ∀ a, ‖f a-c‖ₑ*‖K e a‖ₑ ≤
      ENNReal.ofReal (C/e)*((Ioo 0 (3*e)).indicator (fun a => ENNReal.ofReal |f a-c|) a) := by
    intro a
    by_cases ha : a ∈ Ioo 0 (3*e)
    · rw [Set.indicator_of_mem ha,← ofReal_norm (K e a),Real.norm_of_nonneg (he.2.2.2.1 a)]
      rw [← ofReal_norm,Real.norm_eq_abs]
      exact (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (he.2.2.2.2.2 a))).trans_eq (mul_comm _ _)
    · have hz : K e a = 0 := by
        by_contra hn
        exact ha (he.2.2.2.2.1 hn)
      rw [hz,enorm_zero,mul_zero,Set.indicator_of_notMem ha,mul_zero]
  calc
    _ ≤ ∫⁻ a in Ioo 0 delta, ‖f a-c‖ₑ*‖K e a‖ₑ := by
      simpa only [enorm_sub_rev] using hb
    _ ≤ ∫⁻ a in Ioo 0 delta, ENNReal.ofReal (C/e)*
        (Ioo 0 (3*e)).indicator (fun a => ENNReal.ofReal |f a-c|) a := lintegral_mono hpoint
    _ ≤ ENNReal.ofReal (C/e)*(∫⁻ a in Ioo 0 (3*e), ENNReal.ofReal |f a-c|) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator measurableSet_Ioo]
      exact mul_le_mul' le_rfl (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) (fun _ => le_rfl))
    _ = ENNReal.ofReal (3*C)*(ENNReal.ofReal (3*e)⁻¹*
        ∫⁻ a in Ioo 0 (3*e), ENNReal.ofReal |f a-c|) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*C)]
      congr 1
      congr 1
      field_simp
/-- Both actual endpoint kernels lie strictly inside the same shrinking
collar; their full mass is preserved by reflection and translation. -/
private theorem endpoint_kernel_data {e delta : ℝ} (he : 0 < e) (hsmall : 3*e < delta) :
    let Kright := fun a => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (e-a)
    let Kleft := fun a => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (a-2*e)
    ∀ K ∈ ({Kright,Kleft} : Set (ℝ → ℝ)),
      Integrable K (volume.restrict (Ioo 0 delta)) ∧
      MemLp K ∞ (volume.restrict (Ioo 0 delta)) ∧
      (∫ a in Ioo 0 delta, K a) = 1 ∧
      (∀ a, 0 ≤ K a) ∧ Function.support K ⊆ Ioo 0 (3*e) := by
  dsimp only
  intro K hK
  have hcont : Continuous K := by
    rcases Set.mem_insert_iff.mp hK with hK | hK
    · subst K
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff e).continuous.comp (continuous_const.sub continuous_id)
    · rw [Set.mem_singleton_iff] at hK
      subst K
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff e).continuous.comp (continuous_id.sub continuous_const)
  have hs : Function.support K ⊆ Ioo 0 (3*e) := by
    intro a ha
    rcases Set.mem_insert_iff.mp hK with hK | hK
    · subst K
      have h := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support he ha
      constructor <;> linarith only [h.1,h.2,he]
    · rw [Set.mem_singleton_iff] at hK
      subst K
      have h := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support he ha
      constructor <;> linarith only [h.1,h.2,he]
  have hc : HasCompactSupport K := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (hs.trans Ioo_subset_Icc_self)
  have hi : Integrable K volume := hcont.integrable_of_hasCompactSupport hc
  obtain ⟨B,hB,hbound⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound
  have hn : ∀ a, 0 ≤ K a := by
    intro a
    rcases Set.mem_insert_iff.mp hK with hK | hK
    · subst K
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg he _
    · rw [Set.mem_singleton_iff] at hK
      subst K
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg he _
  have hb : ∀ a, K a ≤ B/e := by
    intro a
    rcases Set.mem_insert_iff.mp hK with hK | hK
    · subst K
      exact hbound e he _
    · rw [Set.mem_singleton_iff] at hK
      subst K
      exact hbound e he _
  have hm : (∫ a, K a) = 1 := by
    rcases Set.mem_insert_iff.mp hK with hK | hK
    · subst K
      rw [integral_sub_left_eq_self (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e) volume e,
        PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeKernel he]
    · rw [Set.mem_singleton_iff] at hK
      subst K
      rw [integral_sub_right_eq_self (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e) (2*e),
        PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeKernel he]
  refine ⟨hi.integrableOn,?_,?_,hn,hs⟩
  · apply memLp_top_of_bound hcont.aestronglyMeasurable (B/e)
    filter_upwards with a
    rw [Real.norm_of_nonneg (hn a)]
    exact hb a
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero,hm]
    intro a ha
    by_contra hn
    have hm := hs hn
    exact ha ⟨hm.1,hm.2.trans hsmall⟩

/-- Actual smooth kernel pairings converge to the prescribed averaged right
trace; no pointwise temporal continuity is required. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_right_endpoint_kernel {delta c : ℝ} (hdelta : 0 < delta)
    (f : ℝ → ℝ) (hf : Integrable f (volume.restrict (Ioo 0 delta)))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |f a-c|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e : ℝ => ∫ a in Ioo 0 delta,
      f a*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (e-a)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨B,hB,hbound⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound
  apply Wiener.LocalEnergy.Degenerate.tendsto_unit_kernel_of_averaged_trace hdelta hB.le f _ hf _ htrace
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < delta/3 :=
    (eventually_lt_nhds (by positivity : (0:ℝ) < delta/3)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with e he hs
  have hdata := Wiener.LocalEnergy.Degenerate.endpoint_kernel_data (delta := delta) he (by linarith only [hs]) _ (Set.mem_insert _ _)
  exact ⟨hdata.1,hdata.2.1,hdata.2.2.1,hdata.2.2.2.1,hdata.2.2.2.2,fun _ => hbound e he _⟩

/-- Reflecting the actual smooth kernel approaches a prescribed averaged
left trace while keeping the kernel strictly before the terminal time. -/
private theorem tendsto_left_endpoint_kernel {delta c : ℝ} (hdelta : 0 < delta)
    (f : ℝ → ℝ) (hf : Integrable f (volume.restrict (Ioo 0 delta)))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |f a-c|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e : ℝ => ∫ a in Ioo 0 delta,
      f a*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (a-2*e)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨B,hB,hbound⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound
  apply tendsto_unit_kernel_of_averaged_trace hdelta hB.le f _ hf _ htrace
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < delta/3 :=
    (eventually_lt_nhds (by positivity : (0:ℝ) < delta/3)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with e he hs
  have hdata := endpoint_kernel_data (delta := delta) he (by linarith only [hs]) _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact ⟨hdata.1,hdata.2.1,hdata.2.2.1,hdata.2.2.2.1,hdata.2.2.2.2,fun _ => hbound e he _⟩
/-- Right collar coordinates preserve the actual restricted time measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_right_collar (s tau : ℝ) :
    MeasurePreserving (fun a : ℝ => s+a) (volume.restrict (Ioo 0 (tau-s)))
      (volume.restrict (Ioo s tau)) := by
  have heq : (fun a : ℝ => s+a) ⁻¹' Ioo s tau = Ioo 0 (tau-s) := by
    ext a
    constructor <;> intro ha <;> constructor <;> linarith only [ha.1,ha.2]
  simpa only [heq] using (measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage (s := Ioo s tau) measurableSet_Ioo

/-- Left collar reflection preserves the actual restricted time measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_left_collar (s tau : ℝ) :
    MeasurePreserving (fun a : ℝ => tau-a) (volume.restrict (Ioo 0 (tau-s)))
      (volume.restrict (Ioo s tau)) := by
  have heq : (fun a : ℝ => tau-a) ⁻¹' Ioo s tau = Ioo 0 (tau-s) := by
    ext a
    constructor <;> intro ha <;> constructor <;> linarith only [ha.1,ha.2]
  simpa only [heq] using (Measure.measurePreserving_sub_left (volume : Measure ℝ) tau).restrict_preimage (s := Ioo s tau) measurableSet_Ioo

/-- The two genuine endpoint trace limits identify the actual lower and
upper smooth-window pairings on the original open interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_source_endpoint_kernels {s tau c₀ c₁ : ℝ} (hst : s < tau)
    (F : ℝ → ℝ) (hF : Integrable F (volume.restrict (Ioo s tau)))
    (hright : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (s+a)-c₀|) (𝓝[>] 0) (𝓝 0))
    (hleft : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (tau-a)-c₁|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e : ℝ => ∫ t in Ioo s tau,
      F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (s+e-t)) (𝓝[>] 0) (𝓝 c₀) ∧
    Tendsto (fun e : ℝ => ∫ t in Ioo s tau,
      F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-t)) (𝓝[>] 0) (𝓝 c₁) := by
  have hmR := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_right_collar s tau
  have hmL := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_left_collar s tau
  have hR := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_right_endpoint_kernel (sub_pos.mpr hst) (fun a => F (s+a))
    (hmR.integrable_comp_of_integrable hF) hright
  have hL := Wiener.LocalEnergy.Degenerate.tendsto_left_endpoint_kernel (sub_pos.mpr hst) (fun a => F (tau-a))
    (hmL.integrable_comp_of_integrable hF) hleft
  have heqR (e : ℝ) : (∫ a in Ioo 0 (tau-s), F (s+a)*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (e-a)) =
      ∫ t in Ioo s tau, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (s+e-t) := by
    have hh := hmR.integral_comp (Homeomorph.addLeft s).measurableEmbedding
      (fun t => F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (s+e-t))
    simpa only [show ∀ a : ℝ, s+e-(s+a)=e-a by intro a; ring] using hh
  have heqL (e : ℝ) : (∫ a in Ioo 0 (tau-s), F (tau-a)*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (a-2*e)) =
      ∫ t in Ioo s tau, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-t) := by
    have hh := hmL.integral_comp (Homeomorph.subLeft tau).measurableEmbedding
      (fun t => F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-t))
    simpa only [show ∀ a : ℝ, tau-2*e-(tau-a)=a-2*e by intro a; ring] using hh
  exact ⟨hR.congr heqR,hL.congr heqL⟩
/-- A scalar tested distribution and its two genuine averaged traces give
the endpoint comparison with coefficient one on the initial value. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_tested_distribution {s tau c₀ c₁ H : ℝ}
    (hst : s < tau) (hH : 0 ≤ H) (F : ℝ → ℝ)
    (hF : Integrable F (volume.restrict (Ioo s tau)))
    (hright : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (s+a)-c₀|) (𝓝[>] 0) (𝓝 0))
    (hleft : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (tau-a)-c₁|) (𝓝[>] 0) (𝓝 0))
    (hweak : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo s tau → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      0 ≤ (∫ t in Ioo s tau, F t*deriv θ t)+H*(∫ t in Ioo s tau, θ t)) :
    c₁ ≤ c₀+H*(tau-s) := by
  obtain ⟨hR,hL⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_source_endpoint_kernels hst F hF hright hleft
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < (tau-s)/4 :=
    (eventually_lt_nhds (by linarith only [hst] : (0:ℝ) < (tau-s)/4)).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∫ t in Ioo s tau, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-t)) ≤
      (∫ t in Ioo s tau, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (s+e-t))+H*(tau-s) := by
    filter_upwards [hsmall,self_mem_nhdsWithin] with e hs he
    have he0 : 0 < e := he
    have hg : s+e ≤ tau-2*e := by linarith only [hs,he0]
    have hu : tau-2*e+e < tau := by linarith only [he0]
    obtain ⟨hθ,hcθ,hsθ,hθ01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible he hg hu
    have hw := hweak (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (tau-2*e) e) hθ hcθ hsθ hθ01
    rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv he hF).2.2] at hw
    have hint : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (tau-2*e) e) (volume.restrict (Ioo s tau)) :=
      (hθ.continuous.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hbound : (∫ t in Ioo s tau, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (tau-2*e) e t) ≤ tau-s := by
      calc
        _ ≤ ∫ _t in Ioo s tau, (1:ℝ) := integral_mono_ae hint (integrable_const 1)
          (Eventually.of_forall fun t => (hθ01 t).2)
        _ = tau-s := by simp only [integral_const,Measure.real,Measure.restrict_apply_univ,
          Real.volume_Ioo,ENNReal.toReal_ofReal (sub_pos.mpr hst).le,smul_eq_mul,mul_one]
    have hmul := mul_le_mul_of_nonneg_left hbound hH
    linarith only [hw,hmul]
  exact le_of_tendsto_of_tendsto hL (hR.add_const (H*(tau-s))) hi
/-- Interior smooth windows alone suffice for the same endpoint comparison.
The tested inequalities may be local to a different compact cylinder at
each scale. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows {s tau c₀ c₁ E : ℝ}
    (hst : s < tau) (F : ℝ → ℝ)
    (hF : Integrable F (volume.restrict (Ioo s tau)))
    (hright : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (s+a)-c₀|) (𝓝[>] 0) (𝓝 0))
    (hleft : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (tau-a)-c₁|) (𝓝[>] 0) (𝓝 0))
    (hweak : ∀ e : ℝ, 0 < e → 4*e < tau-s →
      0 ≤ (∫ t in Ioo s tau, F t*deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (tau-2*e) e) t)+E) :
    c₁ ≤ c₀+E := by
  obtain ⟨hR,hL⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_source_endpoint_kernels hst F hF hright hleft
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < (tau-s)/4 :=
    (eventually_lt_nhds (by linarith only [hst] : (0:ℝ) < (tau-s)/4)).filter_mono nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hL (hR.add_const E)
  filter_upwards [hsmall,self_mem_nhdsWithin] with e hs he
  have hw := hweak e he (by linarith only [hs])
  rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv he hF).2.2] at hw
  linarith only [hw]

/-- A compactly supported temporal derivative has the same scalar pairing
on every interval containing its support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization {a b s tau : ℝ}
    (F θ : ℝ → ℝ) (hs : tsupport θ ⊆ Ioo a b) (hs' : tsupport θ ⊆ Ioo s tau) :
    (∫ t in Ioo a b, F t*deriv θ t) = ∫ t in Ioo s tau, F t*deriv θ t := by
  have hz {v w : ℝ} (h : tsupport θ ⊆ Ioo v w) :
      (∫ t in Ioo v w, F t*deriv θ t) = ∫ t, F t*deriv θ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [deriv_of_notMem_tsupport (fun hh => ht (h hh)),mul_zero]
  exact (hz hs).trans (hz hs').symm

/-- Bounded capped spatial energy has a genuinely integrable time profile
on the whole open source interval, even when the original solution has
only local energy there. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic_profile {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDf : volume D ≠ ∞) {s tau k q : ℝ} (hk : 0 ≤ k) (hq : 0 ≤ q)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau))
    (f : PParabolic.Space n → ℝ) (hf : Continuous f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (fun t => ∫ x in D, (min k (max (k-u (x,t)) 0))^2*(f x)^q)
      (volume.restrict (Ioo s tau)) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo s tau)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau
  let : IsFiniteMeasure mu := inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo s tau))))
  have hm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ =>
      (min k (max (k-u y) 0))^2*(f y.1)^q) mu :=
    ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_quadratic_deficit_lipschitz hk).continuous.comp_aestronglyMeasurable hu).mul
      ((hf.rpow_const (fun _ => Or.inr hq)).comp continuous_fst).aestronglyMeasurable
  have hi : Integrable (fun y : PParabolic.Space n × ℝ =>
      (min k (max (k-u y) 0))^2*(f y.1)^q) mu := by
    apply (integrable_const (k^2)).mono' hm
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hf01 y.1).1 _))]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      (Real.rpow_le_one (hf01 y.1).1 (hf01 y.1).2 hq)).trans
        (pow_le_pow_left₀ (le_min hk (le_max_right _ _)) (min_le_left _ _) 2)
  exact hi.integral_prod_right

/-- The actual Raw PDE gives the bounded weighted quadratic endpoint
comparison on a compact spatial set and an open source time interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_endpoint_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ (s tau : ℝ), s < tau → closure D ×ˢ Ioo s tau ⊆ U →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau, 0 ≤ u y) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → tsupport f ⊆ D →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ B) →
      ∀ k : ℝ, 0 < k → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u tau (-1) →
      (∫ x in D, (min k (max (k-u (x,tau)) 0))^2*(f x)^p.val) ≤
      (∫ x in D, (min k (max (k-u (x,s)) 0))^2*(f x)^p.val)+
        C*k^p.val*B^p.val*(volume D).toReal*(tau-s) := by
  obtain ⟨C,hC,hinterior⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_interior_constant p
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc s tau hst hQ hnon f L hf hL hf01 hsf B hB hgrad k hk hs ht
  have hDf : volume D ≠ ∞ := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  have hDU : D ×ˢ Ioo s tau ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s tau)) :=
    hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
  have humeas' : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,
      ← Measure.volume_eq_prod] using humeas
  let F := fun t => ∫ x in D, (min k (max (k-u (x,t)) 0))^2*(f x)^p.val
  have hF : Integrable F (volume.restrict (Ioo s tau)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic_profile hDf hk.le p.pos.le u humeas' f hf.continuous hf01
  have hw : AEStronglyMeasurable (fun x => (f x)^p.val) (volume.restrict D) :=
    (hf.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ (f x)^p.val ∧ (f x)^p.val ≤ 1 :=
    Eventually.of_forall fun x => ⟨Real.rpow_nonneg (hf01 x).1 _,
      Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le⟩
  have hright := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_energy_right_trace_on_source D hD.measurableSet hDf hst hk.le u humeas hs _ hw hw01
  have hleft := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_energy_left_trace_on_source D hD.measurableSet hDf hst hk.le u humeas ht _ hw hw01
  apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows hst F hF hright hleft
  intro e he hgap
  let a := s+e/2
  let b := tau-e/2
  let c := tau-3*e/4
  let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (tau-2*e) e
  have hab : a < b := by dsimp only [a,b]; linarith only [he,hgap]
  have hcb : c < b := by dsimp only [c,b]; linarith only [he]
  have hθgap : s+e ≤ tau-2*e := by linarith only [he,hgap]
  have hθ : ContDiff ℝ 1 θ := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s (tau-2*e) e).of_le (by simp)
  have hsθ : tsupport θ ⊆ Icc (s+e) (tau-e) := by
    simpa only [show tau-2*e+e=tau-e by ring] using PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hθgap
  have hsθ' : tsupport θ ⊆ Ioo a c := by
    intro t ht
    have hh := hsθ ht
    dsimp only [a,c]
    constructor <;> linarith only [hh.1,hh.2,he]
  have hcθ : HasCompactSupport θ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsθ
  have hθ01 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he hθgap
  have hlocal : closure D ×ˢ Icc a b ⊆ U := by
    intro z hz
    apply hQ
    refine ⟨hz.1,?_⟩
    dsimp only [a,b] at hz
    constructor <;> linarith only [hz.2.1,hz.2.2,he]
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau := by
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono _ le_rfl
    intro t ht
    dsimp only [a,b] at ht
    constructor <;> linarith only [ht.1,ht.2,he]
  let zeta := fun z : PParabolic.Space n × ℝ => f z.1
  have hζ : LipschitzWith L zeta := by
    change LipschitzWith L (f ∘ Prod.fst)
    exact (mul_one L) ▸ hL.comp LipschitzWith.prod_fst
  have hsprod : tsupport (fun z => zeta z^p.val*θ z.2) ⊆ PParabolic.spaceTimeCylinder D a c := by
    apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport θ)) |>.trans
      (Set.prod_mono hsf hsθ')
    intro z hz
    have hfz : f z.1 ≠ 0 := by
      intro hzero
      exact hz (by dsimp only [zeta]; rw [hzero,Real.zero_rpow p.pos.ne',zero_mul])
    exact ⟨subset_tsupport _ hfz,subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  obtain ⟨hP,hT,hS,hsign⟩ := hinterior n U u G hu D hD hc a b c hab hcb hlocal
    (hnon.filter_mono (ae_mono hmu)) zeta L hζ (fun z => hf01 z.1) θ hθ hcθ hθ01 hsprod k hk
  have hTzero : (∫ z, (max (k-u z) 0)^2*(θ z.2*p.val*zeta z^(p.val-1))*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf z).2,mul_zero]
    rfl
  rw [hTzero,add_zero] at hsign
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hcap : (fun z => (max (k-u z) 0)^2*zeta z^p.val*deriv θ z.2) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => (min k (max (k-u z) 0))^2*zeta z^p.val*deriv θ z.2) := by
    filter_upwards [hnon.filter_mono (ae_mono hmu)] with z hz
    rw [min_eq_right (max_le (by linarith only [hz]) hk.le)]
  have hPc := hP.congr hcap
  have hPeq : (∫ z, (max (k-u z) 0)^2*zeta z^p.val*deriv θ z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ t in Ioo s tau, F t*deriv θ t := by
    rw [integral_congr_ae hcap]
    change (∫ z, (min k (max (k-u z) 0))^2*zeta z^p.val*deriv θ z.2
      ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
    rw [integral_prod_symm _ hPc]
    change (∫ t in Ioo a b, ∫ x in D, (min k (max (k-u (x,t)) 0))^2*(f x)^p.val*deriv θ t) = _
    simp_rw [integral_mul_const]
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization F θ
    · exact hsθ'.trans (Ioo_subset_Ioo le_rfl (by dsimp only [b,c]; linarith only [he]))
    · exact hsθ.trans (by intro t ht; constructor <;> linarith only [ht.1,ht.2,he])
  have hSbound : (∫ z, (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*θ z.2
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ k^p.val*B^p.val*(volume D).toReal*(tau-s) := by
    have hpoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
        (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*θ z.2 ≤ k^p.val*B^p.val := by
      filter_upwards [hnon.filter_mono (ae_mono hmu)] with z hz
      have hwk : max (k-u z) 0 ≤ k := max_le (by linarith only [hz]) hk.le
      have hg : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖ ≤ B := by
        rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf z).1]
        exact hgrad z.1
      exact (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (hθ01 z.2).2).trans
          (mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hwk p.pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) hg p.pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hk.le _))
    have hh := integral_mono_ae hS (integrable_const (k^p.val*B^p.val)) hpoint
    have heq : (∫ _z : PParabolic.Space n × ℝ, k^p.val*B^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
        k^p.val*B^p.val*(volume D).toReal*(b-a) := by
      simp only [integral_const,Measure.real,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,← Set.univ_prod_univ,
        Measure.prod_prod,Measure.restrict_apply_univ,ENNReal.toReal_mul,Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr hab).le,smul_eq_mul]
      ring
    rw [heq] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hk.le _) (Real.rpow_nonneg hB _)) ENNReal.toReal_nonneg)
    dsimp only [a,b]
    linarith only [he]
  rw [hPeq] at hsign
  have hh := mul_le_mul_of_nonneg_left hSbound hC.le
  change 0 ≤ (∫ t in Ioo s tau, F t*deriv θ t)+C*k^p.val*B^p.val*(volume D).toReal*(tau-s)
  have heq : C*(k^p.val*B^p.val*(volume D).toReal*(tau-s)) =
      C*k^p.val*B^p.val*(volume D).toReal*(tau-s) := by ring
  rw [heq] at hh
  linarith only [hsign,hh]
/-- Capped scalar quadratic deficits are truly integrable on a finite
measure space, including the prescribed endpoint sections. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsFiniteMeasure mu] {k : ℝ} (hk : 0 ≤ k)
    (v : α → ℝ) (hv : AEStronglyMeasurable v mu) :
    Integrable (fun x => (min k (max (k-v x) 0))^2) mu := by
  apply (integrable_const (k^2)).mono'
    ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_quadratic_deficit_lipschitz hk).continuous.comp_aestronglyMeasurable hv)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_min hk (le_max_right _ _)) (min_le_left _ _) 2

/-- A genuine cutoff sandwiches the weighted energy between its inner and
outer spatial integrals, with coefficient exactly one on both sides. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (A B : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (v f : α → ℝ) {q : ℝ} (hq : 0 < q)
    (hv : Integrable v mu) (hv0 : ∀ᵐ x ∂mu, 0 ≤ v x)
    (hf : AEStronglyMeasurable f mu) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfone : ∀ x ∈ A, f x = 1) (hfzero : ∀ x ∉ B, f x = 0) :
    (∫ x in A, v x ∂mu) ≤ (∫ x, v x*(f x)^q ∂mu) ∧
    (∫ x, v x*(f x)^q ∂mu) ≤ ∫ x in B, v x ∂mu := by
  have hpow : AEStronglyMeasurable (fun x => (f x)^q) mu := (continuous_id.rpow_const (fun _ : ℝ => Or.inr hq.le)).comp_aestronglyMeasurable hf
  have hbound (x : α) : 0 ≤ (f x)^q ∧ (f x)^q ≤ 1 :=
    ⟨Real.rpow_nonneg (hf01 x).1 _,Real.rpow_le_one (hf01 x).1 (hf01 x).2 hq.le⟩
  have hprod : Integrable (fun x => v x*(f x)^q) mu :=
    hv.mul_bdd hpow (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hbound x).1]; exact (hbound x).2)
  constructor
  · rw [← integral_indicator hA]
    apply integral_mono_ae (hv.indicator hA) hprod
    filter_upwards [hv0] with x hx
    by_cases ha : x ∈ A
    · rw [Set.indicator_of_mem ha,hfone x ha,Real.one_rpow,mul_one]
    · rw [Set.indicator_of_notMem ha]
      exact mul_nonneg hx (hbound x).1
  · rw [← integral_indicator hB]
    apply integral_mono_ae hprod (hv.indicator hB)
    filter_upwards [hv0] with x hx
    by_cases hb : x ∈ B
    · rw [Set.indicator_of_mem hb]
      exact mul_le_of_le_one_right hx (hbound x).2
    · rw [Set.indicator_of_notMem hb,hfzero x hb,Real.zero_rpow hq.ne',mul_zero]


/-- Final PDE-to-measure composition of the entire positive-level paragraph. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_persistence_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r k gamma s : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      ENNReal.ofReal (gamma/8) * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
  have hppos : 0 < p.val := lt_trans (by norm_num : (0:ℝ) < 2) hp
  have hendpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ (r k gamma s : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
        (1-gamma/2)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
    have hcomparison :
      ∃ A : ℝ, 0 < A ∧ ∀ (r k gamma s : ℝ) (y : PParabolic.Space n),
        0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
        ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
          (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
        (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ
          Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val))) ⊆ U →
        PParabolic.IsWeakSupersolutionWith p U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
        ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val)) →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
        (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r), (max (k-u (x,s)) 0)^2) +
            A*k^p.val*(tau-s)/((gamma/(5*(n : ℝ)))*r)^p.val*
              (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
      obtain ⟨Ctest,hCtest,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_endpoint_constant p
      obtain ⟨K,hK,hcutoff⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
      let A := (Ctest+1)*(K+1)^p.val*((2 : ℝ)^n+1)
      have hA : 0 < A := by dsimp only [A]; positivity
      refine ⟨A,hA,?_⟩
      intro r k gamma s y hr hk hg hg1 U u G _hU hcover hu hnon hs tau ht hgood
      let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
      let eps := gamma/(5*(n : ℝ))
      let R := (1+eps)*r
      have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : 0 < 5*(n : ℝ) := by linarith only [hnR]
      have heps : 0 < eps := div_pos hg hn0
      have heps_small : eps < 1/2 := by
        apply (div_lt_iff₀ hn0).mpr
        linarith only [hg1,hnR]
      have hR : r < R := by dsimp only [R]; nlinarith only [heps,hr]
      have hRD : R < 3*r/2 := by dsimp only [R]; nlinarith only [heps_small,hr]
      have hBsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y r ⊆ D := by
        intro x hx
        exact (show PParabolic.spatialLength (x-y) < r from hx).trans (by linarith only [hr])
      have hRsub : PParabolic.FunctionSpaces.quantitativePhysicalBall y R ⊆ D := by
        intro x hx
        exact (show PParabolic.spatialLength (x-y) < R from hx).trans hRD
      have hcl : closure D ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) := by
        have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
          simp only [PParabolic.Analysis.spatialLength_eq_norm]
          exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
        have hclosed : closure D ⊆ {x | PParabolic.spatialLength (x-y) ≤ 3*r/2} :=
          closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < 3*r/2 from hx).le)
            (isClosed_le hlen continuous_const)
        exact fun x hx => (hclosed hx).trans_lt (by linarith only [hr] : 3*r/2 < 2*r)
      have hQ : closure D ×ˢ Ioo s tau ⊆ U :=
        (Set.prod_mono hcl (Ioo_subset_Ioo le_rfl ht.2.le)).trans hcover
      have hDU : D ×ˢ Ioo s tau ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
      have hnsource : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s tau), 0 ≤ u z :=
        hnon.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
      have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s tau, 0 ≤ u z := by
        simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnsource
      obtain ⟨f,L,hf,_hcf,hL,hf01,hfone,hsf,hgrad⟩ := hcutoff y r R hr hR
      have hB : 0 ≤ K/(R-r) := div_nonneg hK.le (sub_pos.mpr hR).le
      have hcompact : IsCompact (closure D) :=
        (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).isCompact_closure
      have henergy' := henergy n U u G hu D (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (3*r/2))
        hcompact s tau ht.1 hQ hnon' f L hf hL hf01 (hsf.trans hRsub)
          (K/(R-r)) hB hgrad k hk hs hgood
      have hDf : volume D ≠ ∞ := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).measure_lt_top.ne
      let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
      have hcS := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,s)) hs.1.aestronglyMeasurable
      have hcT := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,tau)) hgood.1.aestronglyMeasurable
      have hfzero : ∀ x ∉ PParabolic.FunctionSpaces.quantitativePhysicalBall y R, f x = 0 := by
        intro x hx
        exact image_eq_zero_of_notMem_tsupport (fun ht => hx (hsf ht))
      have hsandT := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
        (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) (PParabolic.FunctionSpaces.quantitativePhysicalBall y R)
        (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
        (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
        (fun x => (min k (max (k-u (x,tau)) 0))^2) f hppos hcT
        (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).1
      have hsandS := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
        (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) (PParabolic.FunctionSpaces.quantitativePhysicalBall y R)
        (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
        (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
        (fun x => (min k (max (k-u (x,s)) 0))^2) f p.pos hcS
        (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).2
      rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet,
        inter_eq_left.mpr hBsub] at hsandT
      rw [Measure.restrict_restrict (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet,
        inter_eq_left.mpr hRsub] at hsandS
      have hrightOrder : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,s) := by
        apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s tau ht.1 u hnsource hs.1
        simpa only [one_mul] using hs.2
      have hleftOrder : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,tau) := by
        apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s tau ht.1 u hnsource hgood.1
        simpa only [neg_one_mul,← sub_eq_add_neg] using hgood.2
      have htermEq : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (min k (max (k-u (x,tau)) 0))^2) =
          ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2 := by
        apply integral_congr_ae
        filter_upwards [hleftOrder.filter_mono (ae_mono (Measure.restrict_mono hBsub le_rfl))] with x hx
        rw [min_eq_right (max_le (by linarith only [hx]) hk.le)]
      have hbotEq : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (min k (max (k-u (x,s)) 0))^2) =
          ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2 := by
        apply integral_congr_ae
        filter_upwards [hrightOrder.filter_mono (ae_mono (Measure.restrict_mono hRsub le_rfl))] with x hx
        rw [min_eq_right (max_le (by linarith only [hx]) hk.le)]
      rw [htermEq] at hsandT
      rw [hbotEq] at hsandS
      have hcompare : (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2)+
            Ctest*k^p.val*(K/(R-r))^p.val*(volume D).toReal*(tau-s) := by
        linarith only [hsandT,hsandS,henergy']
      have herror : Ctest*k^p.val*(K/(R-r))^p.val*(volume D).toReal*(tau-s) ≤
          A*k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
        have hd : R-r = eps*r := by dsimp only [R]; ring
        have hVol : (volume D).toReal ≤ (2:ℝ)^n*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
          calc
            _ ≤ (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))).toReal := ENNReal.toReal_mono
              (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (2*r)).measure_lt_top.ne
                (measure_mono (subset_closure.trans hcl))
            _ = _ := by
              rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety y r (2:ℝ) (by norm_num),ENNReal.toReal_mul,
                ENNReal.toReal_ofReal (pow_nonneg (by norm_num) n)]
        have hcoeff : Ctest*K^p.val*(2:ℝ)^n ≤ A := by
          apply mul_le_mul
          · exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (Real.rpow_le_rpow hK.le (le_add_of_nonneg_right zero_le_one) p.pos.le)
                (Real.rpow_nonneg hK.le _) (by linarith only [hCtest])
          · exact le_add_of_nonneg_right zero_le_one
          · exact pow_nonneg (by norm_num) n
          · exact mul_nonneg (by linarith only [hCtest]) (Real.rpow_nonneg (by linarith only [hK]) _)
        have hfactor : 0 ≤ k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
          exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hk.le _)
            (sub_pos.mpr ht.1).le) (Real.rpow_nonneg (mul_pos heps hr).le _)) ENNReal.toReal_nonneg
        rw [hd,Real.div_rpow hK.le (mul_pos heps hr).le]
        calc
          _ ≤ Ctest*k^p.val*(K^p.val/(eps*r)^p.val)*
              ((2:ℝ)^n*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal)*(tau-s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hVol (mul_nonneg
                (mul_nonneg hCtest.le (Real.rpow_nonneg hk.le _))
                  (div_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (mul_pos heps hr).le _))))
              (sub_pos.mpr ht.1).le
          _ = (Ctest*K^p.val*(2:ℝ)^n)*(k^p.val*(tau-s)/(eps*r)^p.val*
              (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal) := by ring
          _ ≤ A*(k^p.val*(tau-s)/(eps*r)^p.val*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal) :=
            mul_le_mul_of_nonneg_right hcoeff hfactor
          _ = _ := by ring
      exact hcompare.trans (add_le_add le_rfl herror)
    obtain ⟨A,hA,hcomp⟩ := hcomparison
    let C := 4*A*(5*(n : ℝ))^p.val
    have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have hC : 0 < C := mul_pos (mul_pos (by norm_num) hA)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn0)) _)
    refine ⟨C,hC,?_⟩
    intro r k gamma s y hr hk hg hg1 U u G hU hcover hu hnon hs hdonor tau ht hgood
    have he := hcomp r k gamma s y hr hk hg hg1 U u G hU hcover hu hnon hs tau ht hgood
    obtain ⟨_hi,hinit⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_initial_shell_energy hn r k gamma s
      (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) y hr hk hg hg1
      (ht.1.trans ht.2) U u hcover hnon hs hdonor
    have htime : tau-s ≤ k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val) := by
      have hh : tau < s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val) := ht.2
      linarith only [hh]
    have herror := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_intrinsic_error hn0 p.val A r k gamma (tau-s) hA hr hk hg htime
    have herr := mul_le_mul_of_nonneg_right herror
      (ENNReal.toReal_nonneg (a := volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)))
    linarith only [he,hinit,herr]
  obtain ⟨C,hC,hterminal⟩ := hendpoint
  refine ⟨C,hC,?_⟩
  intro r k gamma s y hr hk hg hg1 U u G hU hcover hu hnon hs hdonor tau ht hgood
  have he := hterminal r k gamma s y hr hk hg hg1 U u G hU hcover
    hu hnon hs hdonor tau ht hgood
  have havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,tau-a)-u (x,tau)) 2
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hgood.2
  obtain ⟨hm,hnon_tau⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_terminal_slice r s tau _ y hr ht.1 ht.2 U u
    hcover hnon hgood.1 havg
  let mu : Measure (PParabolic.Space n) := volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top.ne
  have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_measure_of_quadratic_energy mu (fun x => u (x,tau)) gamma k
    hg hg1 hk hm hnon_tau (by simpa only [mu, Measure.restrict_apply_univ] using he)
  have hmu : mu {x | gamma*k/8 < u (x,tau)} =
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
    dsimp only [mu]
    rw [Measure.restrict_apply' (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet]
    congr 1
    ext x
    exact and_comm
  simpa only [hmu, mu, Measure.restrict_apply_univ] using h
end Wiener.LocalEnergy.Degenerate
