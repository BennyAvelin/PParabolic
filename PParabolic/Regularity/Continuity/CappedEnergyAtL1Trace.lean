/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Equation.Weak.TruncatedEnergy
public import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy

namespace Wiener.Resolutivity.Regularity

/-- The bounded capped quadratic energy is Lipschitz in the original data
with the sharp source coefficient `2*k` in the L1 norm. -/
private theorem capped_quadratic_integral_l1_bound {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsFiniteMeasure mu] (f g w : α → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hf : AEStronglyMeasurable f mu) (hg : AEStronglyMeasurable g mu)
    (hw : AEStronglyMeasurable w mu) (hw01 : ∀ᵐ x ∂mu, 0 ≤ w x ∧ w x ≤ 1) :
    ENNReal.ofReal |(∫ x, (min k (max (k-f x) 0))^2*w x ∂mu)-
      (∫ x, (min k (max (k-g x) 0))^2*w x ∂mu)| ≤
      ENNReal.ofReal (2*k)*eLpNorm (fun x => f x-g x) 1 mu := by
  let c := fun v : ℝ => (min k (max (k-v) 0))^2
  have hc := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_quadratic_deficit_lipschitz hk
  have hi (v : α → ℝ) (hv : AEStronglyMeasurable v mu) :
      Integrable (fun x => c (v x)*w x) mu := by
    apply (integrable_const (k^2)).mono'
      ((hc.continuous.comp_aestronglyMeasurable hv).mul hw)
    filter_upwards [hw01] with x hx
    change ‖c (v x)*w x‖ ≤ k^2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hx.1)]
    have h0 : 0 ≤ min k (max (k-v x) 0) := le_min hk (le_max_right _ _)
    have h1 : min k (max (k-v x) 0) ≤ k := min_le_left _ _
    have hsq : (min k (max (k-v x) 0))^2 ≤ k^2 := by nlinarith only [hk,h0,h1]
    exact (mul_le_of_le_one_right (sq_nonneg _) hx.2).trans hsq
  have hd : ∀ᵐ x ∂mu,
      ‖c (f x)*w x-c (g x)*w x‖ₑ ≤ ENNReal.ofReal (2*k)*‖f x-g x‖ₑ := by
    filter_upwards [hw01] with x hx
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hk)]
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hx.1]
    have hh := hc.dist_le_mul (f x) (g x)
    rw [Real.toNNReal_of_nonneg (mul_nonneg (by norm_num) hk),Real.dist_eq,Real.dist_eq] at hh
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hh
  change ENNReal.ofReal |(∫ x, c (f x)*w x ∂mu)-(∫ x, c (g x)*w x ∂mu)| ≤ _
  rw [← integral_sub (hi f hf) (hi g hg),← Real.norm_eq_abs,ofReal_norm]
  calc
    _ ≤ ∫⁻ x, ‖c (f x)*w x-c (g x)*w x‖ₑ ∂mu := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ENNReal.ofReal (2*k)*‖f x-g x‖ₑ ∂mu := lintegral_mono_ae hd
    _ = ENNReal.ofReal (2*k)*eLpNorm (fun x => f x-g x) 1 mu := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact congrArg (ENNReal.ofReal (2*k) * ·) (eLpNorm_one_eq_lintegral_eNorm (hf.sub hg)).symm

/-- The scalar deficit energy has the source's `2*k` Lipschitz constant. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_quadratic_deficit_squared_lipschitz {k : ℝ} (hk : 0 ≤ k) :
    LipschitzWith (Real.toNNReal (2*k))
      (fun r : ℝ => (min k (max (k-r) 0))^2) :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.capped_quadratic_deficit_lipschitz hk

/-- Strong averaged L1 convergence of slices passes through the bounded
quadratic cutoff, with the source's `2*k` constant. -/
private theorem capped_quadratic_averaged_l1_trace {α : Type*} [MeasurableSpace α]
    (mu : Measure α) [IsFiniteMeasure mu] (f : α × ℝ → ℝ) (g w : α → ℝ)
    {k delta : ℝ} (hk : 0 ≤ k) (hdelta : 0 < delta)
    (hg : MemLp g 1 mu) (hw : AEStronglyMeasurable w mu)
    (hw01 : ∀ᵐ x ∂mu, 0 ≤ w x ∧ w x ≤ 1)
    (hf : ∀ᵐ a ∂volume.restrict (Ioo 0 delta), AEStronglyMeasurable (fun x => f (x,a)) mu)
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => f (x,a)-g x) 1 mu) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x, (min k (max (k-f (x,a)) 0))^2*w x ∂mu)-
        (∫ x, (min k (max (k-g x) 0))^2*w x ∂mu)|) (𝓝[>] 0) (𝓝 0) := by
  let C := ENNReal.ofReal (2*k)
  have hC : C ≠ ∞ := ENNReal.ofReal_ne_top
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
      ∫⁻ a in Ioo 0 h, C*eLpNorm (fun x => f (x,a)-g x) 1 mu := by
    apply lintegral_mono_ae
    filter_upwards [hfm] with a ha
    simpa only [C] using capped_quadratic_integral_l1_bound mu (fun x => f (x,a)) g w hk ha hg.aestronglyMeasurable hw hw01
  calc
    _ ≤ ENNReal.ofReal h⁻¹*(∫⁻ a in Ioo 0 h, C*eLpNorm (fun x => f (x,a)-g x) 1 mu) :=
      mul_le_mul' le_rfl hb
    _ = C*(ENNReal.ofReal h⁻¹*(∫⁻ a in Ioo 0 h, eLpNorm (fun x => f (x,a)-g x) 1 mu)) := by
      rw [lintegral_const_mul' _ _ hC]
      ac_rfl

/-- A right L1 time trace yields the actual weighted capped-energy trace. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_energy_right_l1_trace_on_source {n : ℕ} (D : Set (PParabolic.Space n))
    (hDf : volume D ≠ ∞) {s top k : ℝ} (hst : s < top) (hk : 0 ≤ k)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s top)))
    (f0 : PParabolic.Space n → ℝ) (hf0 : MemLp f0 1 (volume.restrict D))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-f0 x) 1 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0))
    (w : PParabolic.Space n → ℝ) (hw : AEStronglyMeasurable w (volume.restrict D))
    (hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D, (min k (max (k-u (x,s+a)) 0))^2*w x)-
        (∫ x in D, (min k (max (k-f0 x) 0))^2*w x)|) (𝓝[>] 0) (𝓝 0) := by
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
  apply Wiener.Resolutivity.Regularity.capped_quadratic_averaged_l1_trace (volume.restrict D) (fun z => u (z.1,s+z.2))
    f0 w hk (sub_pos.mpr hst) hf0 hw hw01 hmeas
  simpa only [one_mul] using htrace

/-- A left L1 time trace yields the actual weighted capped-energy trace. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_energy_left_l1_trace_on_source {n : ℕ} (D : Set (PParabolic.Space n))
    (hDf : volume D ≠ ∞) {s tau k : ℝ} (hst : s < tau) (hk : 0 ≤ k)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s tau)))
    (f0 : PParabolic.Space n → ℝ) (hf0 : MemLp f0 1 (volume.restrict D))
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,tau-a)-f0 x) 1 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0))
    (w : PParabolic.Space n → ℝ) (hw : AEStronglyMeasurable w (volume.restrict D))
    (hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D, (min k (max (k-u (x,tau-a)) 0))^2*w x)-
        (∫ x in D, (min k (max (k-f0 x) 0))^2*w x)|) (𝓝[>] 0) (𝓝 0) := by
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
  apply Wiener.Resolutivity.Regularity.capped_quadratic_averaged_l1_trace (volume.restrict D) (fun z => u (z.1,tau-z.2))
    f0 w hk (sub_pos.mpr hst) hf0 hw hw01 hmeas
  simpa only [neg_one_mul,← sub_eq_add_neg] using htrace

/-- The scalar profile, its bound, and both endpoint trace limits for the
endpoint estimate. -/
private theorem DR812_step1_claim1 (p : PParabolic.Exponent) :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (s t k : ℝ), s < t → 0 < k →
      ∀ (phi : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) phi →
        (∃ L : NNReal, LipschitzWith L phi) → HasCompactSupport phi → tsupport phi ⊆ D →
        (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) →
      closure D ×ˢ Icc s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u z) →
      ∀ (fs ft : PParabolic.Space n → ℝ), MemLp fs 1 (volume.restrict D) →
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-fs x) 1 (volume.restrict D))
          (𝓝[>] 0) (𝓝 0) →
        MemLp ft 1 (volume.restrict D) →
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,t-a)-ft x) 1 (volume.restrict D))
          (𝓝[>] 0) (𝓝 0) →
        let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
        let Fs := ∫ x in D, (min k (max (k-fs x) 0))^2*(phi x)^p.val
        let Ft := ∫ x in D, (min k (max (k-ft x) 0))^2*(phi x)^p.val
        AEStronglyMeasurable F (volume.restrict (Ioo s t)) ∧
        Integrable F (volume.restrict (Ioo s t)) ∧
        (∀ x, 0 ≤ (phi x)^p.val ∧ (phi x)^p.val ≤ 1) ∧
        LipschitzWith (Real.toNNReal (2*k))
          (fun r : ℝ => (min k (max (k-r) 0))^2) ∧
        (∀ᵐ r ∂volume.restrict (Ioo s t), 0 ≤ F r ∧ F r ≤ k^2*(volume D).toReal) ∧
        (∀ᵐ a ∂volume.restrict (Ioo 0 (t-s)),
          ENNReal.ofReal |F (s+a)-Fs| ≤ ENNReal.ofReal (2*k)*
            eLpNorm (fun x => u (x,s+a)-fs x) 1 (volume.restrict D)) ∧
        (∀ᵐ a ∂volume.restrict (Ioo 0 (t-s)),
          ENNReal.ofReal |F (t-a)-Ft| ≤ ENNReal.ofReal (2*k)*
            eLpNorm (fun x => u (x,t-a)-ft x) 1 (volume.restrict D)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
          ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (s+a)-Fs|) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
          ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (t-a)-Ft|) (𝓝[>] 0) (𝓝 0) := by
  intro n hn U u G hU hu D hD hDb s t k hst hk phi hphi hL hcompact hsupp hphi01 hcover hnon
    fs ft hfs hfsTrace hft hftTrace
  have hDf : volume D ≠ ∞ := hDb.measure_lt_top.ne
  have hDU : D ×ˢ Ioo s t ⊆ U := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hcover
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)) :=
    hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
  have humeas' : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using humeas
  let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
  let Fs := ∫ x in D, (min k (max (k-fs x) 0))^2*(phi x)^p.val
  let Ft := ∫ x in D, (min k (max (k-ft x) 0))^2*(phi x)^p.val
  have hF : Integrable F (volume.restrict (Ioo s t)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic_profile hDf hk.le p.pos.le
      u humeas' phi hphi.continuous hphi01
  have hw : AEStronglyMeasurable (fun x => (phi x)^p.val) (volume.restrict D) :=
    (hphi.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ (phi x)^p.val ∧ (phi x)^p.val ≤ 1 :=
    Eventually.of_forall fun x => ⟨Real.rpow_nonneg (hphi01 x).1 _,
      Real.rpow_le_one (hphi01 x).1 (hphi01 x).2 p.pos.le⟩
  have hphiPow : ∀ x, 0 ≤ (phi x)^p.val ∧ (phi x)^p.val ≤ 1 := by
    intro x
    exact ⟨Real.rpow_nonneg (hphi01 x).1 _,
      Real.rpow_le_one (hphi01 x).1 (hphi01 x).2 p.pos.le⟩
  have hdeficitLipschitz := PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_quadratic_deficit_squared_lipschitz hk.le
  let mu := volume.restrict D
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hDf
  have hfamily := humeas'.prodMk_right
  have hboundF : ∀ᵐ r ∂volume.restrict (Ioo s t),
      0 ≤ F r ∧ F r ≤ k^2*(volume D).toReal := by
    filter_upwards [hfamily] with r hr
    have hcap := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic mu hk.le
      (fun x => u (x,r)) hr
    have hprod : Integrable (fun x => (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val) mu :=
      hcap.mul_bdd hw (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hphi01 x).1 _)]
        exact Real.rpow_le_one (hphi01 x).1 (hphi01 x).2 p.pos.le)
    have hlow : 0 ≤ F r := integral_nonneg fun x => mul_nonneg
      (sq_nonneg _) (Real.rpow_nonneg (hphi01 x).1 _)
    have hpoint : ∀ᵐ x ∂mu,
        (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val ≤ k^2 := by
      filter_upwards [Eventually.of_forall (fun x => hphi01 x)] with x hx
      have hv0 : 0 ≤ min k (max (k-u (x,r)) 0) := le_min hk.le (le_max_right _ _)
      have hv1 : min k (max (k-u (x,r)) 0) ≤ k := min_le_left _ _
      have hsquare : (min k (max (k-u (x,r)) 0))^2 ≤ k^2 := by nlinarith only [hk.le,hv0,hv1]
      exact (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one hx.1 hx.2 p.pos.le)).trans hsquare
    have hup : F r ≤ k^2*(volume D).toReal := by
      calc
        F r ≤ ∫ _x in D, (k^2:ℝ) := integral_mono_ae hprod (integrable_const _ ) hpoint
        _ = k^2*(volume D).toReal := by
          simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
          ring
    exact ⟨hlow,hup⟩
  have hmapsR : MapsTo (fun a : ℝ => s+a) (Ioo 0 (t-s)) (Ioo s t) := by
    intro a ha
    constructor <;> linarith only [ha.1,ha.2]
  have hmpR := (measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.restrict hmapsR
  have hmeasR : ∀ᵐ a ∂volume.restrict (Ioo 0 (t-s)),
      AEStronglyMeasurable (fun x => u (x,s+a)) mu := hmpR.ae hfamily
  have hmapsL : MapsTo (fun a : ℝ => t-a) (Ioo 0 (t-s)) (Ioo s t) := by
    intro a ha
    constructor <;> linarith only [ha.1,ha.2]
  have hmpL := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.restrict hmapsL
  have hmeasL : ∀ᵐ a ∂volume.restrict (Ioo 0 (t-s)),
      AEStronglyMeasurable (fun x => u (x,t-a)) mu := hmpL.ae hfamily
  have hboundR : ∀ᵐ a ∂volume.restrict (Ioo 0 (t-s)),
      ENNReal.ofReal |F (s+a)-Fs| ≤ ENNReal.ofReal (2*k)*eLpNorm
        (fun x => u (x,s+a)-fs x) 1 mu := by
    filter_upwards [hmeasR] with a ha
    dsimp only [F,Fs]
    exact capped_quadratic_integral_l1_bound mu (fun x => u (x,s+a)) fs
      (fun x => (phi x)^p.val) hk.le ha hfs.aestronglyMeasurable hw hw01
  have hboundL : ∀ᵐ a ∂volume.restrict (Ioo 0 (t-s)),
      ENNReal.ofReal |F (t-a)-Ft| ≤ ENNReal.ofReal (2*k)*eLpNorm
        (fun x => u (x,t-a)-ft x) 1 mu := by
    filter_upwards [hmeasL] with a ha
    dsimp only [F,Ft]
    exact capped_quadratic_integral_l1_bound mu (fun x => u (x,t-a)) ft
      (fun x => (phi x)^p.val) hk.le ha hft.aestronglyMeasurable hw hw01
  have hright := PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_energy_right_l1_trace_on_source D hDf hst hk.le u humeas fs hfs hfsTrace
    (fun x => (phi x)^p.val) hw hw01
  have hleft := PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_energy_left_l1_trace_on_source D hDf hst hk.le u humeas ft hft hftTrace
    (fun x => (phi x)^p.val) hw hw01
  exact ⟨hF.1,hF,hphiPow,hdeficitLipschitz,hboundF,hboundR,hboundL,hright,hleft⟩

/-- The scalar profile and endpoint trace assertions. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812_step1 := DR812_step1_claim1

/-- The constant from the source's interior estimate, fixed once for each p. -/
noncomputable def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant (p : PParabolic.Exponent) : ℝ :=
  Classical.choose (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_interior_constant p)

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec (p : PParabolic.Exponent) :
    0 < PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p ∧
      ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p U u G →
        ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
        ∀ a b c : ℝ, a < b → c < b → closure D ×ˢ Icc a b ⊆ U →
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y) →
        ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : NNReal), LipschitzWith L zeta →
        (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
        ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
        (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
        tsupport (fun y => zeta y^p.val*θ y.2) ⊆ PParabolic.spaceTimeCylinder D a c →
        ∀ k : ℝ, 0 < k →
        let P := fun y => (max (k-u y) 0)^2*zeta y^p.val*deriv θ y.2
        let T := fun y => (max (k-u y) 0)^2*(θ y.2*p.val*zeta y^(p.val-1))*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
        let S := fun y => (max (k-u y) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2
        Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        0 ≤ (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
          PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p*(∫ y, S y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  exact Classical.choose_spec
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_interior_constant p)

abbrev _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812InteriorEstimate (p : PParabolic.Exponent) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
    ∀ a b c : ℝ, a < b → c < b → closure D ×ˢ Icc a b ⊆ U →
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y) →
    ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : NNReal), LipschitzWith L zeta →
    (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
    ∀ theta : ℝ → ℝ, ContDiff ℝ 1 theta → HasCompactSupport theta →
    (∀ r, 0 ≤ theta r ∧ theta r ≤ 1) →
    tsupport (fun y => zeta y^p.val*theta y.2) ⊆ PParabolic.spaceTimeCylinder D a c →
    ∀ k : ℝ, 0 < k →
    let P := fun y => (max (k-u y) 0)^2*zeta y^p.val*deriv theta y.2
    let T := fun y => (max (k-u y) 0)^2*(theta y.2*p.val*zeta y^(p.val-1))*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
    let S := fun y => (max (k-u y) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*theta y.2
    Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      0 ≤ (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) +
        (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) +
        C*(∫ y, S y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)

/-- The terminal-window geometry and inner-cylinder hypotheses for the
endpoint estimate. -/
private theorem DR812_step2_claim1 (p : PParabolic.Exponent) :
    ∃ Cp : ℝ, 0 < Cp ∧ PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812InteriorEstimate p Cp ∧
      ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (s t : ℝ), s < t → closure D ×ˢ Icc s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u z) →
      ∀ e : ℝ, 0 < e → 4*e < t-s →
        let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
        let a := s+e/2
        let b := t-e/2
        let c := t-3*e/4
        ContDiff ℝ 1 theta ∧ HasCompactSupport theta ∧
        (∀ r, 0 ≤ theta r ∧ theta r ≤ 1) ∧
        tsupport theta ⊆ Icc (s+e) (t-e) ∧
        a < s+e ∧ s+e ≤ t-e ∧ t-e < c ∧ c < b ∧ a < b ∧
        IsCompact (closure D) ∧
        closure D ×ˢ Icc a b ⊆ closure D ×ˢ Icc s t ∧
        closure D ×ˢ Icc a b ⊆ U ∧
        (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 0 ≤ u z) := by
  let Cp := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p
  obtain ⟨hCp,hinterior⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p
  refine ⟨Cp,hCp,hinterior,?_⟩
  intro n U u G hu D hD hDb s t hst hcover hnon e he h4e
  let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
  let a := s+e/2
  let b := t-e/2
  let c := t-3*e/4
  have hgap : s+e ≤ t-2*e := by linarith only [he,h4e]
  have hupper : t-2*e+e < t := by linarith only [he]
  have hwindow := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible he hgap hupper
  have hsupport : tsupport theta ⊆ Icc (s+e) (t-e) := by
    simpa only [show t-2*e+e=t-e by ring] using PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hgap
  have hineq : a < s+e ∧ s+e ≤ t-e ∧ t-e < c ∧ c < b ∧ a < b := by
    constructor
    · change s+e/2 < s+e
      linarith
    constructor
    · linarith
    constructor
    · change t-e < t-3*e/4
      linarith
    constructor
    · change t-3*e/4 < t-e/2
      linarith
    · change s+e/2 < t-e/2
      linarith
  have hDbc : Bornology.IsBounded (closure D) := hDb.closure
  have hc : IsCompact (closure D) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure,hDbc⟩
  have htime : Icc a b ⊆ Icc s t := by
    intro r hr
    dsimp only [a,b] at hr
    constructor <;> linarith only [hr.1,hr.2,he]
  have htimeProduct : closure D ×ˢ Icc a b ⊆ closure D ×ˢ Icc s t :=
    Set.prod_mono subset_rfl htime
  have hlocal : closure D ×ˢ Icc a b ⊆ U :=
    (Set.prod_mono subset_rfl htime).trans hcover
  have hinner : D ×ˢ Ioo a b ⊆ D ×ˢ Ioo s t := by
    apply Set.prod_mono subset_rfl
    intro r hr
    dsimp only [a,b] at hr
    constructor <;> linarith only [hr.1,hr.2,he]
  have hnon' : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 0 ≤ u z :=
    hnon.filter_mono (ae_mono (Measure.restrict_mono hinner le_rfl))
  exact ⟨hwindow.1,hwindow.2.1,hwindow.2.2.2,hsupport,hineq.1,hineq.2.1,
    hineq.2.2.1,hineq.2.2.2.1,hineq.2.2.2.2,hc,htimeProduct,hlocal,hnon'⟩

/-- The terminal-window construction and inner space-time cylinder hypotheses. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812_step2 := DR812_step2_claim1

/-- The test functions, support conditions, and data hypotheses for the
interior distribution estimate. -/
private theorem DR812_step3_claim1 (p : PParabolic.Exponent) :
    ∃ Cp : ℝ, 0 < Cp ∧ PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812InteriorEstimate p Cp ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (s t k B : ℝ), s < t → 0 < k →
      ∀ (phi : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) phi →
        (∃ L : NNReal, LipschitzWith L phi) → HasCompactSupport phi → tsupport phi ⊆ D →
        (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ B) →
      closure D ×ˢ Icc s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u z) →
      ∀ e : ℝ, 0 < e → 4*e < t-s →
        let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
        let a := s+e/2
        let b := t-e/2
        let c := t-3*e/4
        let zeta := fun z : PParabolic.Space n × ℝ => phi z.1
        let test := fun z => zeta z^p.val*theta z.2
        ∃ L : NNReal, LipschitzWith L phi ∧ LipschitzWith L zeta ∧
          (∀ (x : PParabolic.Space n) (r : ℝ) (x' : PParabolic.Space n) (r' : ℝ),
            |zeta (x,r)-zeta (x',r')| ≤ (L : ℝ)*dist x x' ∧
            (L : ℝ)*dist x x' ≤ (L : ℝ)*dist (x,r) (x',r')) ∧
          (∀ z, 0 ≤ zeta z ∧ zeta z ≤ 1) ∧ 0 ≤ B ∧
          (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z = 0) ∧
          (∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z = PParabolic.FunctionSpaces.smoothSpatialGradient phi z.1) ∧
          ContDiff ℝ 1 theta ∧ HasCompactSupport theta ∧
          (∀ r, 0 ≤ theta r ∧ theta r ≤ 1) ∧
          tsupport test ⊆ tsupport phi ×ˢ Icc (s+e) (t-e) ∧
          IsCompact (tsupport phi ×ˢ Icc (s+e) (t-e)) ∧
          tsupport phi ×ˢ Icc (s+e) (t-e) ⊆ D ×ˢ Ioo a c ∧
          HasCompactSupport test ∧ tsupport test ⊆ PParabolic.spaceTimeCylinder D a c ∧
          (IsOpen D ∧ IsCompact (closure D) ∧ a < b ∧ c < b ∧
            closure D ×ˢ Icc a b ⊆ U ∧
            (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u z) ∧
            PParabolic.IsWeakSupersolutionWith p U u G ∧ 0 < k) := by
  obtain ⟨Cp,hCp,hinterior,hgeomAll⟩ := DR812_step2_claim1 p
  refine ⟨Cp,hCp,hinterior,?_⟩
  intro n hn U u G hU hu D hD hDb s t k B hst hk phi hphi hL hcompact hsupp hphi01 hgrad hcover hnon e he h4e
  let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
  let a := s+e/2
  let b := t-e/2
  let c := t-3*e/4
  let zeta := fun z : PParabolic.Space n × ℝ => phi z.1
  let test := fun z => zeta z^p.val*theta z.2
  obtain ⟨L,hLphi⟩ := hL
  have hgeom := hgeomAll n U u G hu D hD hDb s t hst hcover hnon e he h4e
  rcases hgeom with ⟨hθcont,hθcompact,hθ01,hsθ,hineq1,hineq2,hineq3,hineq4,hab,hc,
    _htimeProduct,hlocal,hnonInner⟩
  have hB : 0 ≤ B := (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient phi 0)).trans (hgrad 0)
  have hzeta : LipschitzWith L zeta := by
    change LipschitzWith L (phi ∘ Prod.fst)
    exact (mul_one L) ▸ hLphi.comp LipschitzWith.prod_fst
  have hLipschitzChain : ∀ (x : PParabolic.Space n) (r : ℝ) (x' : PParabolic.Space n) (r' : ℝ),
      |zeta (x,r)-zeta (x',r')| ≤ (L : ℝ)*dist x x' ∧
      (L : ℝ)*dist x x' ≤ (L : ℝ)*dist (x,r) (x',r') := by
    intro x r x' r'
    constructor
    · have hdist := hLphi.dist_le_mul x x'
      simpa [zeta, Real.dist_eq] using hdist
    · have hproj := LipschitzWith.prod_fst.dist_le_mul (x,r) (x',r')
      have hspatial : dist x x' ≤ dist (x,r) (x',r') := by
        simpa only [NNReal.coe_one, one_mul] using hproj
      exact mul_le_mul_of_nonneg_left hspatial L.2
  have hrange : ∀ z, 0 ≤ zeta z ∧ zeta z ≤ 1 := fun z => hphi01 z.1
  have hsθ' : tsupport theta ⊆ Ioo a c := by
    intro r hr
    have hh := hsθ hr
    constructor
    · change s+e/2 < r
      linarith only [hh.1,hineq1]
    · change r < t-3*e/4
      linarith only [hh.2,hineq3]
  have hderivs (z : PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hphi z
  have hsuppProd : Function.support test ⊆ tsupport phi ×ˢ tsupport theta := by
    intro z hz
    change zeta z^p.val*theta z.2 ≠ 0 at hz
    have hphiNe : phi z.1 ≠ 0 := by
      intro hz0
      exact hz (by dsimp only [zeta]; rw [hz0,Real.zero_rpow p.pos.ne',zero_mul])
    exact ⟨subset_tsupport _ hphiNe,subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hdisplaySupportRaw : Function.support test ⊆ tsupport phi ×ˢ Icc (s+e) (t-e) := by
    intro z hz
    exact ⟨(hsuppProd hz).1,hsθ (hsuppProd hz).2⟩
  have hdisplaySupport : tsupport test ⊆ tsupport phi ×ˢ Icc (s+e) (t-e) :=
    closure_minimal hdisplaySupportRaw ((isClosed_tsupport phi).prod isClosed_Icc)
  have hintervalInside : Icc (s+e) (t-e) ⊆ Ioo a c := by
    intro r hr
    exact ⟨lt_of_lt_of_le hineq1 hr.1,lt_of_le_of_lt hr.2 hineq3⟩
  have hphiTimeCompact : IsCompact (tsupport phi ×ˢ Icc (s+e) (t-e)) :=
    hcompact.isCompact.prod isCompact_Icc
  have hphiTimeInside : tsupport phi ×ˢ Icc (s+e) (t-e) ⊆ D ×ˢ Ioo a c :=
    Set.prod_mono hsupp hintervalInside
  have hsuppTest : tsupport test ⊆ PParabolic.spaceTimeCylinder D a c := by
    calc
      tsupport test ⊆ tsupport phi ×ˢ tsupport theta :=
        closure_minimal hsuppProd ((isClosed_tsupport phi).prod (isClosed_tsupport theta))
      _ ⊆ D ×ˢ Ioo a c := Set.prod_mono hsupp hsθ'
  have htestCompact : HasCompactSupport test :=
    HasCompactSupport.of_support_subset_isCompact
      (hcompact.isCompact.prod hθcompact.isCompact) hsuppProd
  have hnonCylinder : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u z := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnonInner
  exact ⟨L,hLphi,hzeta,hLipschitzChain,hrange,hB,
    fun z => (hderivs z).2,fun z => (hderivs z).1,
    hθcont,hθcompact,hθ01,hdisplaySupport,hphiTimeCompact,hphiTimeInside,
    htestCompact,hsuppTest,
    hD,hc,hab,hineq4,hlocal,hnonCylinder,hu,hk⟩

/-- The test-function hypotheses for the interior distribution estimate. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812_step3 := DR812_step3_claim1

/-- The capped endpoint estimate for one-sided `L1` traces. -/
private theorem exists_capped_endpoint_estimate_l1 (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (s t k B : ℝ), s < t → 0 < k →
      ∀ (phi : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) phi →
        (∃ L : NNReal, LipschitzWith L phi) → HasCompactSupport phi → tsupport phi ⊆ D →
        (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) →
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ B) →
      closure D ×ˢ Icc s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u z) →
      ∀ (fs ft : PParabolic.Space n → ℝ), MemLp fs 1 (volume.restrict D) →
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-fs x) 1 (volume.restrict D))
          (𝓝[>] 0) (𝓝 0) →
        MemLp ft 1 (volume.restrict D) →
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,t-a)-ft x) 1 (volume.restrict D))
          (𝓝[>] 0) (𝓝 0) →
        (∫ x in D, (min k (max (k-ft x) 0))^2*(phi x)^p.val) ≤
          (∫ x in D, (min k (max (k-fs x) 0))^2*(phi x)^p.val) +
            C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
  let C := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p
  obtain ⟨hC,hinterior⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p
  refine ⟨C,hC,?_⟩
  intro n hn U u G hU hu D hD hDb s t k B hst hk phi hphi hL hcompact hsupp hphi01 hgrad hcover hnon fs ft hfs hfsTrace hft hftTrace
  have hDf : volume D ≠ ∞ := hDb.measure_lt_top.ne
  have hDbc : Bornology.IsBounded (closure D) := hDb.closure
  have hc : IsCompact (closure D) := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hDbc⟩
  have hB : 0 ≤ B := (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient phi 0)).trans (hgrad 0)
  have hDU : D ×ˢ Ioo s t ⊆ U := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hcover
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)) :=
    hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
  have humeas' : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using humeas
  have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u z := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnon
  let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
  have hF : Integrable F (volume.restrict (Ioo s t)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic_profile hDf hk.le p.pos.le
      u humeas' phi hphi.continuous hphi01
  have hw : AEStronglyMeasurable (fun x => (phi x)^p.val) (volume.restrict D) :=
    (hphi.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ (phi x)^p.val ∧ (phi x)^p.val ≤ 1 :=
    Eventually.of_forall fun x => ⟨Real.rpow_nonneg (hphi01 x).1 _,
      Real.rpow_le_one (hphi01 x).1 (hphi01 x).2 p.pos.le⟩
  have hright := PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_energy_right_l1_trace_on_source D hDf hst hk.le u humeas fs hfs hfsTrace _ hw hw01
  have hleft := PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_energy_left_l1_trace_on_source D hDf hst hk.le u humeas ft hft hftTrace _ hw hw01
  apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows hst F hF hright hleft
  intro e he hgap
  let a := s+e/2
  let b := t-e/2
  let c := t-3*e/4
  let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
  have hab : a < b := by dsimp only [a,b]; linarith only [he,hgap]
  have hcb : c < b := by dsimp only [c,b]; linarith only [he]
  have hthetagap : s+e ≤ t-2*e := by linarith only [he,hgap]
  have htheta : ContDiff ℝ 1 theta := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s (t-2*e) e).of_le (by simp)
  have hstheta : tsupport theta ⊆ Icc (s+e) (t-e) := by
    simpa only [show t-2*e+e=t-e by ring] using PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hthetagap
  have hstheta' : tsupport theta ⊆ Ioo a c := by
    intro r hr
    have hh := hstheta hr
    dsimp only [a,c]
    constructor <;> linarith only [hh.1,hh.2,he]
  have hctheta : HasCompactSupport theta := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hstheta
  have htheta01 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he hthetagap
  have hlocal : closure D ×ˢ Icc a b ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨hz.1,?_⟩
    dsimp only [a,b] at hz
    constructor <;> linarith only [hz.2.1,hz.2.2,he]
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t := by
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono _ le_rfl
    intro r hr
    dsimp only [a,b] at hr
    constructor <;> linarith only [hr.1,hr.2,he]
  let zeta := fun z : PParabolic.Space n × ℝ => phi z.1
  obtain ⟨L,hLphi⟩ := hL
  have hzeta : LipschitzWith L zeta := by
    change LipschitzWith L (phi ∘ Prod.fst)
    exact (mul_one L) ▸ hLphi.comp LipschitzWith.prod_fst
  have hsprod : tsupport (fun z => zeta z^p.val*theta z.2) ⊆ PParabolic.spaceTimeCylinder D a c := by
    apply closure_minimal _ ((isClosed_tsupport phi).prod (isClosed_tsupport theta)) |>.trans
      (Set.prod_mono hsupp hstheta')
    intro z hz
    have hphi_ne : phi z.1 ≠ 0 := by
      intro hzero
      exact hz (by dsimp only [zeta]; rw [hzero,Real.zero_rpow p.pos.ne',zero_mul])
    exact ⟨subset_tsupport _ hphi_ne,subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  obtain ⟨hP,hT,hS,hsign⟩ := hinterior n U u G hu D hD
    hc a b c hab hcb hlocal
    (hnon'.filter_mono (ae_mono hmu)) zeta L hzeta (fun z => hphi01 z.1)
    theta htheta hctheta htheta01 hsprod k hk
  have hTzero : (∫ z, (max (k-u z) 0)^2*(theta z.2*p.val*zeta z^(p.val-1))*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    have hd := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hphi z
    rw [hd.2,mul_zero]
    rfl
  rw [hTzero,add_zero] at hsign
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hcap : (fun z => (max (k-u z) 0)^2*zeta z^p.val*deriv theta z.2) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => (min k (max (k-u z) 0))^2*zeta z^p.val*deriv theta z.2) := by
    filter_upwards [hnon'.filter_mono (ae_mono hmu)] with z hz
    rw [min_eq_right (max_le (by linarith only [hz]) hk.le)]
  have hPc := hP.congr hcap
  have hPeq : (∫ z, (max (k-u z) 0)^2*zeta z^p.val*deriv theta z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ r in Ioo s t, F r*deriv theta r := by
    rw [integral_congr_ae hcap]
    change (∫ z, (min k (max (k-u z) 0))^2*zeta z^p.val*deriv theta z.2
      ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
    rw [integral_prod_symm _ hPc]
    change (∫ r in Ioo a b, ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val*deriv theta r) = _
    simp_rw [integral_mul_const]
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization F theta
    · exact hstheta'.trans (Ioo_subset_Ioo le_rfl (by dsimp only [b,c]; linarith only [he]))
    · exact hstheta.trans (by intro r hr; constructor <;> linarith only [hr.1,hr.2,he])
  have hSbound : (∫ z, (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*theta z.2
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ k^p.val*B^p.val*(volume D).toReal*(t-s) := by
    have hpoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
        (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*theta z.2 ≤ k^p.val*B^p.val := by
      filter_upwards [hnon'.filter_mono (ae_mono hmu)] with z hz
      have hwk : max (k-u z) 0 ≤ k := max_le (by linarith only [hz]) hk.le
      have hg : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖ ≤ B := by
        rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hphi z).1]
        exact hgrad z.1
      exact (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (htheta01 z.2).2).trans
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
  have hbound := mul_le_mul_of_nonneg_left hSbound hC.le
  have hfinal : 0 ≤ (∫ r in Ioo s t, F r*deriv theta r)+
      C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
    have heq : C*(k^p.val*B^p.val*(volume D).toReal*(t-s)) =
        C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by ring
    rw [heq] at hbound
    linarith only [hsign,hbound]
  exact hfinal

/-- The assertions on each terminal window. -/
private theorem DR812_step4_window (p : PParabolic.Exponent) :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (s t k B : ℝ), s < t → 0 < k →
      ∀ (phi : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) phi →
        (∃ L : NNReal, LipschitzWith L phi) → HasCompactSupport phi →
        tsupport phi ⊆ D → (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) →
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ B) →
      closure D ×ˢ Icc s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u z) →
      ∀ e : ℝ, 0 < e → 4*e < t-s →
        let a := s+e/2
        let b := t-e/2
        let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
        let zeta := fun z : PParabolic.Space n × ℝ => phi z.1
        let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
        let P := fun z => (max (k-u z) 0)^2*zeta z^p.val*deriv theta z.2
        let Q := fun z => (max (k-u z) 0)^2*(theta z.2*p.val*zeta z^(p.val-1))*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z
        let S := fun z => (max (k-u z) 0)^p.val*
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*theta z.2
        Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        Integrable Q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u z) ∧
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
          0 ≤ max (k-u z) 0 ∧ max (k-u z) 0 ≤ k) ∧
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
          max (k-u z) 0 = min k (max (k-u z) 0)) ∧
        (∀ r, r ∉ tsupport theta → deriv theta r = 0) ∧
        (∀ z, Q z = 0) ∧
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
          0 ≤ S z ∧ S z ≤ k^p.val*B^p.val*theta z.2) ∧
        0 ≤ ∫ z, S z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ∧
        (∫ z, S z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
          k^p.val*B^p.val*(volume D).toReal*
            (∫ r in Ioo a b, theta r) ∧
        k^p.val*B^p.val*(volume D).toReal*(∫ r in Ioo a b, theta r) ≤
          k^p.val*B^p.val*(volume D).toReal*(t-s) ∧
        (∫ z, P z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
          ∫ r in Ioo a b, F r*deriv theta r ∧
        (∫ r in Ioo a b, F r*deriv theta r) =
          ∫ r in Ioo s t, F r*deriv theta r ∧
        0 ≤ (∫ r in Ioo s t, F r*deriv theta r) +
          PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
  intro n hn U u G hU hu D hD hDb s t k B hst hk phi hphi hL hcompact hsupp
    hphi01 hgrad hcover hnon e he h4e
  let a := s+e/2
  let b := t-e/2
  let c := t-3*e/4
  let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
  let zeta := fun z : PParabolic.Space n × ℝ => phi z.1
  let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
  let P := fun z => (max (k-u z) 0)^2*zeta z^p.val*deriv theta z.2
  let Q := fun z => (max (k-u z) 0)^2*(theta z.2*p.val*zeta z^(p.val-1))*
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z
  let S := fun z => (max (k-u z) 0)^p.val*
    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*theta z.2
  obtain ⟨_Cp3,_hCp3,_hinterior3,hstep3all⟩ := DR812_step3_claim1 p
  have hstep3 := hstep3all n hn U u G hU hu D hD hDb s t k B hst hk
    phi hphi hL hcompact hsupp hphi01 hgrad hcover hnon e he h4e
  rcases hstep3 with ⟨L,hLphi,hLzeta,_hLipschitzChain,hzeta01,hB,hdt,hgradZ,
    hthetaCont,hthetaCompact,htheta01,hdisplaySupport,_hphiTimeCompact,_hphiTimeInside,
    htestCompact,htestSupport,hD,hc,hab,hcb,hlocal,hnonCylinder,hraw,hk⟩
  have hDf : volume D ≠ ∞ := hDb.measure_lt_top.ne
  have hDU : D ×ˢ Ioo s t ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hcover
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)) :=
    hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
  have humeas' : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using humeas
  have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u z := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnon
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t := by
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono _ le_rfl
    intro r hr
    dsimp only [a,b] at hr
    constructor <;> linarith only [hr.1,hr.2,he]
  have hnonInner : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u z :=
    hnon'.filter_mono (ae_mono hmu)
  have htruncAE : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      0 ≤ max (k-u z) 0 ∧ max (k-u z) 0 ≤ k := by
    filter_upwards [hnonInner] with z hz
    exact ⟨le_max_right _ _,max_le (by linarith only [hz]) hk.le⟩
  have htruncEq : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      max (k-u z) 0 = min k (max (k-u z) 0) := by
    filter_upwards [hnonInner] with z hz
    exact (min_eq_right (max_le (by linarith only [hz]) hk.le)).symm
  have hderivZeroOutside : ∀ r, r ∉ tsupport theta → deriv theta r = 0 := by
    intro r hr
    exact deriv_of_notMem_tsupport hr
  have hInteriorSpec := (PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p).2
  obtain ⟨hP,hQ,hS,hsign⟩ := hInteriorSpec n U u G hu D hD hc a b c hab hcb
    hlocal hnonInner zeta L hLzeta hzeta01 theta hthetaCont hthetaCompact
    htheta01 htestSupport k hk
  have hQzero : ∀ z, Q z = 0 := by
    intro z
    dsimp only [Q]
    rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hphi z).2,mul_zero]
  have hcap : (fun z => (max (k-u z) 0)^2*zeta z^p.val*deriv theta z.2) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => (min k (max (k-u z) 0))^2*zeta z^p.val*deriv theta z.2) := by
    filter_upwards [hnonInner] with z hz
    rw [min_eq_right (max_le (by linarith only [hz]) hk.le)]
  have hPc := hP.congr hcap
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hPeq : (∫ z, P z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ r in Ioo a b, F r*deriv theta r := by
    rw [integral_congr_ae hcap]
    change (∫ z, (min k (max (k-u z) 0))^2*zeta z^p.val*deriv theta z.2
      ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
    rw [integral_prod_symm _ hPc]
    change (∫ r in Ioo a b, ∫ x in D,
      (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val*deriv theta r) = _
    simp_rw [integral_mul_const]
    simp only [F]
  have hthetaSupport : tsupport theta ⊆ Ioo a b := by
    intro r hr
    have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he (by linarith only [he,h4e]) hr
    change s+e/2 < r ∧ r<t-e/2
    constructor <;> linarith only [hh.1,hh.2,he]
  have hthetaSource : tsupport theta ⊆ Ioo s t := by
    intro r hr
    have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he (by linarith only [he,h4e]) hr
    constructor <;> linarith only [hh.1,hh.2,he]
  have hPeq' : (∫ r in Ioo a b, F r*deriv theta r) =
      ∫ r in Ioo s t, F r*deriv theta r := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization F theta
    · exact hthetaSupport
    · exact hthetaSource
  have hSpoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      0 ≤ S z ∧ S z ≤ k^p.val*B^p.val*theta z.2 := by
    filter_upwards [htruncAE] with z hz
    have hgradz : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖ ≤ B := by
      rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hphi z).1]
      exact hgrad z.1
    dsimp only [S]
    constructor
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hz.1 _) (Real.rpow_nonneg (norm_nonneg _) _))
        (htheta01 z.2).1
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul (Real.rpow_le_rpow hz.1 hz.2 p.pos.le)
          (Real.rpow_le_rpow (norm_nonneg _) hgradz p.pos.le)
          (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hk.le _))
        (htheta01 z.2).1
  have hSnonneg : 0 ≤ ∫ z, S z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b :=
    integral_nonneg_of_ae (hSpoint.mono fun _ h => h.1)
  have hthetaInt : Integrable theta (volume.restrict (Ioo a b)) :=
    (hthetaCont.continuous.integrable_of_hasCompactSupport hthetaCompact).mono_measure
      Measure.restrict_le_self
  have hthetaLe : (∫ r in Ioo a b, theta r) ≤ t-s := by
    have hle := integral_mono_ae hthetaInt (integrable_const (1 : ℝ))
      (Eventually.of_forall fun r => (htheta01 r).2)
    have heq : (∫ r in Ioo a b, (1 : ℝ)) = b-a := by
      simp only [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,
        smul_eq_mul]
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      ring
    rw [heq] at hle
    dsimp only [a,b] at hle ⊢
    linarith only [hle,he]
  have hthetaCylinder : Integrable (fun z : PParabolic.Space n × ℝ => theta z.2)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply Integrable.of_bound ((hthetaCont.continuous.comp continuous_snd).aestronglyMeasurable) 1
    filter_upwards with z
    change ‖theta z.2‖ ≤ 1
    rw [Real.norm_of_nonneg (htheta01 z.2).1]
    exact (htheta01 z.2).2
  have hcapNonneg : 0 ≤ k^p.val*B^p.val := mul_nonneg
    (Real.rpow_nonneg hk.le _) (Real.rpow_nonneg hB _)
  have hSupper : (∫ z, S z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      ∫ z, (k^p.val*B^p.val)*theta z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    apply integral_mono_ae hS (hthetaCylinder.const_mul (k^p.val*B^p.val))
    filter_upwards [hSpoint] with z hz
    exact hz.2
  have hSprod : (∫ z, (k^p.val*B^p.val)*theta z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      k^p.val*B^p.val*(volume D).toReal*(∫ r in Ioo a b, theta r) := by
    change (∫ z, (k^p.val*B^p.val)*theta z.2 ∂
      (volume.restrict D).prod (volume.restrict (Ioo a b))) = _
    rw [integral_const_mul,integral_prod_symm _ hthetaCylinder]
    simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
    rw [integral_const_mul]
    ring
  have hSbound : (∫ z, S z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      k^p.val*B^p.val*(volume D).toReal*(t-s) := by
    rw [hSprod] at hSupper
    exact hSupper.trans (mul_le_mul_of_nonneg_left hthetaLe
      (mul_nonneg hcapNonneg ENNReal.toReal_nonneg))
  have hsign' : 0 ≤ (∫ z, P z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) +
      PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p*(∫ z, S z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    have hTzero : (∫ z, (max (k-u z) 0)^2*(theta z.2*p.val*zeta z^(p.val-1))*
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with z
      exact hQzero z
    rw [hTzero,add_zero] at hsign
    exact hsign
  have hfinal : 0 ≤ (∫ r in Ioo s t, F r*deriv theta r) +
      PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
    rw [hPeq,hPeq'] at hsign'
    have hbound := mul_le_mul_of_nonneg_left hSbound (PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p).1.le
    nlinarith only [hsign',hbound]
  refine ⟨hP,hQ,hS,hnonInner,htruncAE,htruncEq,hderivZeroOutside,hQzero,
    hSpoint,hSnonneg,?_,?_,hPeq,hPeq',hfinal⟩
  · exact hSupper.trans_eq hSprod
  · exact mul_le_mul_of_nonneg_left hthetaLe
      (mul_nonneg hcapNonneg ENNReal.toReal_nonneg)

/-- The terminal-window integrals and endpoint comparison for the original
trace data. -/
private theorem DR812_step4_claim1 (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812InteriorEstimate p C ∧
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (hU : IsOpen U) → (hu : PParabolic.IsWeakSupersolutionWith p U u G) →
      ∀ (D : Set (PParabolic.Space n)), (hD : IsOpen D) → (hDb : Bornology.IsBounded D) →
      ∀ (s t k B : ℝ), (hst : s < t) → (hk : 0 < k) →
      ∀ (phi : PParabolic.Space n → ℝ), (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) →
        (hL : ∃ L : NNReal, LipschitzWith L phi) → (hcompact : HasCompactSupport phi) →
        (hsupp : tsupport phi ⊆ D) → (hphi01 : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1) →
        (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ B) →
      (hcover : closure D ×ˢ Icc s t ⊆ U) →
      (hnon : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u z) →
      ∀ (fs ft : PParabolic.Space n → ℝ), (hfs : MemLp fs 1 (volume.restrict D)) →
        (hfsTrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-fs x) 1 (volume.restrict D))
          (𝓝[>] 0) (𝓝 0)) →
        (hft : MemLp ft 1 (volume.restrict D)) →
        (hftTrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,t-a)-ft x) 1 (volume.restrict D))
          (𝓝[>] 0) (𝓝 0)) →
        let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
        let Fs := ∫ x in D, (min k (max (k-fs x) 0))^2*(phi x)^p.val
        let Ft := ∫ x in D, (min k (max (k-ft x) 0))^2*(phi x)^p.val
        Integrable F (volume.restrict (Ioo s t)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (s+a)-Fs|) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, ENNReal.ofReal |F (t-a)-Ft|) (𝓝[>] 0) (𝓝 0) ∧
        (∀ (e : ℝ), 0 < e → 4*e < t-s →
          let a := s+e/2
          let b := t-e/2
          let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
          let zeta := fun z : PParabolic.Space n × ℝ => phi z.1
          let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
          let P := fun z => (max (k-u z) 0)^2*zeta z^p.val*deriv theta z.2
          let Q := fun z => (max (k-u z) 0)^2*(theta z.2*p.val*zeta z^(p.val-1))*
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z
          let S := fun z => (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*theta z.2
          Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
          Integrable Q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
          Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
          (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u z) ∧
          (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
            0 ≤ max (k-u z) 0 ∧ max (k-u z) 0 ≤ k) ∧
          (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
            max (k-u z) 0 = min k (max (k-u z) 0)) ∧
          (∀ r, r ∉ tsupport theta → deriv theta r = 0) ∧
          (∀ z, Q z = 0) ∧
          (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
            0 ≤ S z ∧ S z ≤ k^p.val*B^p.val*theta z.2) ∧
          0 ≤ ∫ z, S z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ∧
          (∫ z, S z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
            k^p.val*B^p.val*(volume D).toReal*(∫ r in Ioo a b, theta r) ∧
          k^p.val*B^p.val*(volume D).toReal*(∫ r in Ioo a b, theta r) ≤
            k^p.val*B^p.val*(volume D).toReal*(t-s) ∧
          (∫ z, P z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
            ∫ r in Ioo a b, F r*deriv theta r ∧
          (∫ r in Ioo a b, F r*deriv theta r) =
            ∫ r in Ioo s t, F r*deriv theta r ∧
          0 ≤ (∫ r in Ioo s t, F r*deriv theta r) +
            C*k^p.val*B^p.val*(volume D).toReal*(t-s)) ∧
        Ft ≤ Fs + C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
  let C := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p
  obtain ⟨hC,hInteriorSpec⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p
  refine ⟨C,hC,hInteriorSpec,?_⟩
  intro n hn U u G hU hu D hD hDb s t k B hst hk phi hphi hL hcompact hsupp
    hphi01 hgrad hcover hnon fs ft hfs hfsTrace hft hftTrace
  let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
  let Fs := ∫ x in D, (min k (max (k-fs x) 0))^2*(phi x)^p.val
  let Ft := ∫ x in D, (min k (max (k-ft x) 0))^2*(phi x)^p.val
  obtain ⟨_hFmeas,hF,_hphiPow,_hdeficitLipschitz,_hFbound,_hFR,_hFL,hRtrace,hLtrace⟩ :=
    DR812_step1_claim1 p n hn U u G hU hu D hD hDb s t k hst hk phi hphi hL hcompact hsupp
      hphi01 hcover hnon fs ft hfs hfsTrace hft hftTrace
  have hwindow := fun (e : ℝ) (he : 0 < e) (h4e : 4*e < t-s) =>
    DR812_step4_window p n hn U u G hU hu D hD hDb s t k B hst hk phi hphi hL hcompact
      hsupp hphi01 hgrad hcover hnon e he h4e
  let E := C*k^p.val*B^p.val*(volume D).toReal*(t-s)
  have hweak : ∀ e : ℝ, 0 < e → 4*e < t-s →
      0 ≤ (∫ r in Ioo s t, F r*deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e) r)+E := by
    intro e he h4e
    have hw := hwindow e he h4e
    rcases hw with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfinal⟩
    simpa only [F,E] using hfinal
  have hendpoint := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows
    hst F hF hRtrace hLtrace hweak
  refine ⟨hF,hRtrace,hLtrace,hwindow,?_⟩
  simpa only [E] using hendpoint

alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812_step4 := DR812_step4_claim1
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812_step4_claim2 := DR812_step4_claim1
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812_parent := exists_capped_endpoint_estimate_l1

end Wiener.Resolutivity.Regularity
