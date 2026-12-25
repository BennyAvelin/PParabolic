/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Regularity.Degenerate.ForcedFlux.CapDistribution
public import PParabolic.Regularity.Degenerate.ForcedFlux.LowDistribution
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundCritical
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundHighExponentParabolic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.Necessity

/-- The finite capped moment itself makes its positive level sets finite;
there is no finite-volume assumption on the ambient measure. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.high_level_measure_le_capped_moment_allMeasures {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) (k q : ℝ) (hk : 0 < k)
    (hi : Integrable (fun x => |min (w x) k|^q) μ) :
    μ {x | k < w x} < ⊤ ∧
    μ.real {x | k < w x} ≤ (∫ x, |min (w x) k|^q ∂μ)/(k^q) := by
  have hs : {x | k < w x} ⊆ {x | k^q ≤ |min (w x) k|^q} := by
    intro x hx
    change k^q ≤ |min (w x) k|^q
    rw [min_eq_right hx.le,abs_of_pos hk]
  have hfinite := hi.measure_ge_lt_top (Real.rpow_pos_of_pos hk q)
  refine ⟨(measure_mono hs).trans_lt hfinite,?_⟩
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hk q)).mpr
  calc
    _ = k^q*μ.real {x | k < w x} := mul_comm _ _
    _ ≤ k^q*μ.real {x | k^q ≤ |min (w x) k|^q} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hs hfinite.ne) (Real.rpow_nonneg hk.le _)
    _ ≤ _ := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hi _

/-- Fubini and Markov for an arbitrary sigma-finite spatial measure. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.low_level_distribution_of_slice_mass_allDomains {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {b T : ℝ} (hbt : b < T)
    (w : α × ℝ → ℝ) (hi : Integrable w (μ.prod (volume.restrict (Ioo b T))))
    (hn : ∀ᵐ y ∂μ.prod (volume.restrict (Ioo b T)), 0 ≤ w y)
    (M : ℝ) (hm : ∀ᵐ t ∂volume.restrict (Ioo b T), (∫ x, w (x,t) ∂μ) ≤ M) :
    (∫ y, w y ∂μ.prod (volume.restrict (Ioo b T))) ≤ (T-b)*M ∧
    ∀ k : ℝ, 0 < k →
      (μ.prod (volume.restrict (Ioo b T))) {y | k < w y} < ⊤ ∧
      (μ.prod (volume.restrict (Ioo b T))).real {y | k < w y} ≤ (T-b)*M/k := by
  have hbound : (∫ y, w y ∂μ.prod (volume.restrict (Ioo b T))) ≤ (T-b)*M := by
    rw [integral_prod_symm _ hi]
    have hh := integral_mono_ae hi.integral_prod_right (integrableOn_const measure_Ioo_lt_top.ne) hm
    have hmeasure : (volume.restrict (Ioo b T)).real univ = T-b := by
      rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hbt.le)]
    simpa only [integral_const,hmeasure,smul_eq_mul] using hh
  refine ⟨hbound,?_⟩
  intro k hk
  have hs : {y | k < w y} ⊆ {y | k ≤ w y} := by
    intro y hy
    change k ≤ w y
    exact le_of_lt hy
  have hfinite := hi.measure_ge_lt_top hk
  refine ⟨(measure_mono hs).trans_lt hfinite,?_⟩
  apply (le_div_iff₀ hk).mpr
  calc
    _ = k*(μ.prod (volume.restrict (Ioo b T))).real {y | k < w y} := mul_comm _ _
    _ ≤ k*(μ.prod (volume.restrict (Ioo b T))).real {y | k ≤ w y} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hs hfinite.ne) hk.le
    _ ≤ _ := (mul_meas_ge_le_integral_of_nonneg hn hi k).trans hbound

/-- Uniform parabolic interpolation at the truncation exponent on every open
spatial domain, with finite physical gradient energy and slice mass. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_zeroTrace_mass_parabolic_constant_allDomains
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ (ν : Measure ℝ) (w : ℝ → PParabolic.Space n → ℝ) (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n)
      (M : ℝ≥0∞), M ≠ ⊤ →
      (∀ᵐ t ∂ν, ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        w t =ᵐ[volume.restrict D] z.toFun ∧
        g t =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (z.grad x)) →
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D ∂ν) ≠ ⊤ →
      (∀ᵐ t ∂ν, (∫⁻ x, ‖w t x‖ₑ ∂volume.restrict D) ≤ M) →
      (∫⁻ t, ∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D ∂ν) < ⊤ ∧
      (∫⁻ t, ∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        (C:ℝ≥0∞)*M^(p.val/(n:ℝ))*(∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D ∂ν) := by
  have H : ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ (ν : Measure ℝ) (w : ℝ → PParabolic.Space n → ℝ) (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
      (∀ᵐ t ∂ν, ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
        w t =ᵐ[volume.restrict D] z.toFun ∧
        g t =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (z.grad x)) →
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D ∂ν) ≠ ⊤ →
      essSup (fun t => ∫⁻ x, ‖w t x‖ₑ ∂volume.restrict D) ν ≠ ⊤ →
      (∫⁻ t, ∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D ∂ν) < ⊤ ∧
      (∫⁻ t, ∫⁻ x, ‖w t x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        (C:ℝ≥0∞)*(∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D ∂ν)*
          (essSup (fun t => ∫⁻ x, ‖w t x‖ₑ ∂volume.restrict D) ν)^(p.val/(n:ℝ)) := by
    by_cases hpn : p.val < (n:ℝ)
    · obtain ⟨C,hC,HC⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_critical_parabolic_constant hn p hpn
      refine ⟨C,hC,?_⟩
      intro D hD ν w g htr hE hM
      simpa only [mul_one,ENNReal.rpow_one] using HC D hD 1 zero_lt_one ν w g htr hE (by simpa only [ENNReal.rpow_one] using hM)
    · obtain ⟨C,hC,HC⟩ := PParabolic.FunctionSpaces.Internal.exists_zeroTrace_highExponent_parabolic_constant hn p (le_of_not_gt hpn)
      refine ⟨C,hC,?_⟩
      intro D hD ν w g htr hE hM
      simpa only [mul_one,ENNReal.rpow_one] using HC D hD 1 le_rfl p.one_lt.le ν w g htr hE (by simpa only [ENNReal.rpow_one] using hM)
  obtain ⟨C,hC,HC⟩ := H
  refine ⟨C,hC,?_⟩
  intro D hD ν w g M hM htr hE hmass
  have hs : essSup (fun t => ∫⁻ x, ‖w t x‖ₑ ∂volume.restrict D) ν ≤ M := essSup_le_of_ae_le M hmass
  obtain ⟨hfin,hineq⟩ := HC D hD ν w g htr hE (ne_top_of_le_ne_top hM hs)
  refine ⟨hfin,hineq.trans ?_⟩
  calc
    _ ≤ (C:ℝ≥0∞)*(∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D ∂ν)*M^(p.val/(n:ℝ)) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hs (div_nonneg p.pos.le (Nat.cast_nonneg n)))
    _ = _ := by ac_rfl

end Wiener.Necessity

namespace Wiener.Necessity

/-- Genuine L2 membership supplies every capped source moment on an infinite
spatial cylinder; no constant-function integrability is invoked. -/
private theorem integrable_capped_norm_rpow_allDomains {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) (hw : MemLp w 2 μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ w x) (k q : ℝ) (hk : 0 ≤ k) (hq : 2 ≤ q) :
    Integrable (fun x => |min (w x) k|^q) μ := by
  have hcap : MemLp (fun x => min (w x) k) 2 μ := by
    apply hw.mono' ((continuous_id.min continuous_const).comp_aestronglyMeasurable hw.aestronglyMeasurable)
    filter_upwards [hn] with x hx
    simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (le_min hx hk)]
    exact min_le_left _ _
  have hnn : ∀ᵐ x ∂μ, 0 ≤ min (w x) k ∧ min (w x) k ≤ k :=
    hn.mono fun x hx => ⟨le_min hx hk,min_le_right _ _⟩
  have hi := PParabolic.Comparison.Internal.Necessity.integrable_bounded_nonneg_power μ (fun x => min (w x) k) hcap k q hq hnn
  apply hi.congr
  filter_upwards [hn] with x hx
  rw [abs_of_nonneg (le_min hx hk)]

end Wiener.Necessity
