/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Calculus.Scalar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy


/-! Sublinear entropy ODE integration for absolutely continuous scalar paths. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Wiener.LocalEnergy.Entropy

/-- A Lipschitz scalar composition preserves absolute continuity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.absolutelyContinuous_comp_lipschitzOn {f g : ℝ → ℝ} {s t : ℝ}
    {S : Set ℝ} {K : ℝ≥0} (hf : AbsolutelyContinuousOnInterval f s t)
    (hS : ∀ r ∈ uIcc s t, f r ∈ S) (hg : LipschitzOnWith K g S) :
    AbsolutelyContinuousOnInterval (fun r => g (f r)) s t := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hf (ε/(K+1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  calc
    ∑ i ∈ Finset.range E.1, dist (g (f (E.2 i).1)) (g (f (E.2 i).2)) ≤
        (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact hg.dist_le_mul _ (hS _ (hE.1 i hi).1) _ (hS _ (hE.1 i hi).2)
    _ ≤ K*(ε/(K+1)) := mul_le_mul_of_nonneg_left (hsmall E hE hlen).le K.coe_nonneg
    _ < ε := by
      calc
        (K : ℝ)*(ε/(K+1)) < (K+1)*(ε/(K+1)) := by
          apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity : (K : ℝ)+1 ≠ 0)

/-- The power transform has a finite Lipschitz bound on the entire nonnegative half-line. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.lipschitzOn_shift_rpow {a C : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hC : 0 < C) :
    LipschitzOnWith ⟨(1-a)*C^(-a), by positivity⟩
      (fun y : ℝ => (y+C)^(1-a)) (Ici 0) := by
  apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun y => (1-a)*(y+C)^(-a))
  · intro y hy
    change 0 ≤ y at hy
    have hbase : 0 < y+C := by linarith
    have hd := (((hasDerivAt_id y).add_const C).rpow_const (p := 1-a) (Or.inl hbase.ne')).hasDerivWithinAt (s := Ici 0)
    simpa only [show 1-a-1 = -a by ring, one_mul, id_eq] using hd
  · intro y hy
    change 0 ≤ y at hy
    change ‖(1-a)*(y+C)^(-a)‖ ≤ (1-a)*C^(-a)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hC (by linarith) (by linarith)) (sub_pos.mpr ha1).le

/-- Integrate the actual almost-everywhere differential inequality. Absolute continuity,
rather than pointwise differentiability, allows the source entropy energy path. -/
private theorem sublinear_ode_power_bound {Y : ℝ → ℝ} {s t a C D : ℝ}
    (hst : s ≤ t) (hY : AbsolutelyContinuousOnInterval Y s t)
    (hY0 : ∀ r ∈ Icc s t, 0 ≤ Y r)
    (ha : 0 ≤ a) (ha1 : a < 1) (hC : 0 < C)
    (hineq : ∀ᵐ r : ℝ, r ∈ Icc s t → deriv Y r ≤ D*(Y r+C)^a) :
    (Y t+C)^(1-a) ≤ (Y s+C)^(1-a)+(1-a)*D*(t-s) := by
  let F : ℝ → ℝ := fun r => (Y r+C)^(1-a)
  have hS : ∀ r ∈ uIcc s t, Y r ∈ Ici 0 := by
    intro r hr
    exact hY0 r (by simpa only [uIcc_of_le hst] using hr)
  have hF : AbsolutelyContinuousOnInterval F s t :=
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.absolutelyContinuous_comp_lipschitzOn (g := fun y : ℝ => (y+C)^(1-a))
      hY hS (PParabolic.Regularity.Internal.LocalEnergy.Entropy.lipschitzOn_shift_rpow ha ha1 hC)
  have hder : ∀ᵐ r : ℝ, r ∈ Icc s t → deriv F r ≤ (1-a)*D := by
    filter_upwards [hY.ae_differentiableAt, hineq] with r hr hineqr hrmem
    have hb : 0 < Y r+C := by linarith only [hY0 r hrmem, hC]
    have hd := ((hr (uIcc_of_le hst ▸ hrmem)).hasDerivAt.add_const C).rpow_const
      (p := 1-a) (Or.inl hb.ne')
    rw [show 1-a-1 = -a by ring] at hd
    have hdF : deriv F r = (1-a)*(Y r+C)^(-a)*deriv Y r := by
      calc
        deriv F r = deriv Y r*(1-a)*(Y r+C)^(-a) := hd.deriv
        _ = _ := by ring
    rw [hdF]
    calc
      (1-a)*(Y r+C)^(-a)*deriv Y r ≤
          (1-a)*(Y r+C)^(-a)*(D*(Y r+C)^a) :=
        mul_le_mul_of_nonneg_left (hineqr hrmem) (by positivity)
      _ = (1-a)*D := by
        have hcancel : (Y r+C)^(-a)*(Y r+C)^a = 1 := by
          rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
        calc
          _ = (1-a)*D*((Y r+C)^(-a)*(Y r+C)^a) := by ring
          _ = _ := by rw [hcancel, mul_one]
  have hint := intervalIntegral.integral_mono_ae_restrict (μ := volume) hst
    hF.intervalIntegrable_deriv
    ((continuous_const : Continuous (fun _ : ℝ => (1-a)*D)).intervalIntegrable s t)
    ((ae_restrict_iff' measurableSet_Icc).mpr hder)
  rw [hF.integral_deriv_eq_sub, intervalIntegral.integral_const] at hint
  dsimp [F] at hint
  linarith only [hint]

/-- Pass the integrated inequality to a genuine lower-time trace. This uses the full
right-hand limit, with no entropy endpoint value imposed on the interior path. -/
private theorem sublinear_ode_power_bound_initial {Y : ℝ → ℝ} {Y0 t a C D : ℝ}
    (ht : 0 < t)
    (hY : ∀ s : ℝ, 0 < s → s ≤ t → AbsolutelyContinuousOnInterval Y s t)
    (hY0 : ∀ r ∈ Ioc 0 t, 0 ≤ Y r)
    (ha : 0 ≤ a) (ha1 : a < 1) (hC : 0 < C)
    (hinit : 0 ≤ Y0) (htrace : Tendsto Y (𝓝[>] 0) (𝓝 Y0))
    (hineq : ∀ᵐ r : ℝ, r ∈ Ioc 0 t → deriv Y r ≤ D*(Y r+C)^a) :
    (Y t+C)^(1-a) ≤ (Y0+C)^(1-a)+(1-a)*D*t := by
  have hlim : Tendsto (fun s : ℝ => (Y s+C)^(1-a)+(1-a)*D*(t-s))
      (𝓝[>] 0) (𝓝 ((Y0+C)^(1-a)+(1-a)*D*t)) := by
    have hp := (htrace.add_const C).rpow_const (p := 1-a) (Or.inl (by linarith : Y0+C ≠ 0))
    simpa only [sub_zero] using hp.add
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub nhdsWithin_le_nhds))
  apply ge_of_tendsto hlim
  have hlt : ∀ᶠ s : ℝ in 𝓝[>] 0, s < t := nhdsWithin_le_nhds (Iio_mem_nhds ht)
  filter_upwards [self_mem_nhdsWithin, hlt] with s hs hst
  apply sublinear_ode_power_bound hst.le (hY s hs hst.le)
    (fun r hr => hY0 r ⟨hs.trans_le hr.1, hr.2⟩) ha ha1 hC
  filter_upwards [hineq] with r hr hmem
  exact hr ⟨hs.trans_le hmem.1, hmem.2⟩

/-- The same passage along any nontrivial family of positive trace times. This
allows an initial L1 trace specified only at the coherent energy times. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.sublinear_ode_power_bound_initial_filter {ι : Type*} {l : Filter ι} [NeBot l]
    {τ : ι → ℝ} {Y : ℝ → ℝ} {Y0 t a C D : ℝ}
    (ht : 0 < t)
    (hY : ∀ s : ℝ, 0 < s → s ≤ t → AbsolutelyContinuousOnInterval Y s t)
    (hY0 : ∀ r ∈ Ioc 0 t, 0 ≤ Y r)
    (ha : 0 ≤ a) (ha1 : a < 1) (hC : 0 < C) (hinit : 0 ≤ Y0)
    (hτ : Tendsto τ l (𝓝[>] 0))
    (htrace : Tendsto (fun i => Y (τ i)) l (𝓝 Y0))
    (hineq : ∀ᵐ r : ℝ, r ∈ Ioc 0 t → deriv Y r ≤ D*(Y r+C)^a) :
    (Y t+C)^(1-a) ≤ (Y0+C)^(1-a)+(1-a)*D*t := by
  have hτ0 : Tendsto τ l (𝓝 0) := hτ.mono_right nhdsWithin_le_nhds
  have hlim : Tendsto (fun i => (Y (τ i)+C)^(1-a)+(1-a)*D*(t-τ i)) l
      (𝓝 ((Y0+C)^(1-a)+(1-a)*D*t)) := by
    have hpow := (htrace.add_const C).rpow_const (p := 1-a)
      (Or.inl (by linarith : Y0+C ≠ 0))
    simpa only [sub_zero] using hpow.add
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hτ0))
  apply ge_of_tendsto hlim
  have hpos : ∀ᶠ i in l, 0 < τ i := hτ.eventually self_mem_nhdsWithin
  have hlt : ∀ᶠ i in l, τ i < t := hτ0.eventually (Iio_mem_nhds ht)
  filter_upwards [hpos, hlt] with i hi hit
  apply Wiener.LocalEnergy.Entropy.sublinear_ode_power_bound hit.le (hY (τ i) hi hit.le)
    (fun r hr => hY0 r ⟨hi.trans_le hr.1, hr.2⟩) ha ha1 hC
  filter_upwards [hineq] with r hr hmem
  exact hr ⟨hi.trans_le hmem.1, hmem.2⟩

/-- A finite-time sublinear power bound gives a linear initial-mass bound. The
coefficient is explicit and independent of the path and its initial value. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.sublinear_power_to_linear {x y a C B : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_ha : 0 ≤ a) (ha1 : a < 1)
    (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hpow : (x+C)^(1-a) ≤ (y+C)^(1-a)+B) :
    x ≤ (1+B)^(1/(1-a))*C*(1+y) := by
  have hb : 0 < 1-a := sub_pos.mpr ha1
  have hbase : 1 ≤ y+C := by linarith
  have hbasepow : 1 ≤ (y+C)^(1-a) := Real.one_le_rpow hbase hb.le
  have hpow' : (x+C)^(1-a) ≤ (1+B)*(y+C)^(1-a) := by
    calc
      _ ≤ (y+C)^(1-a)+B := hpow
      _ ≤ (y+C)^(1-a)+B*(y+C)^(1-a) :=
        add_le_add_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbasepow hB) _
      _ = _ := by ring
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith : 0 ≤ x+C) _) hpow'
    (le_of_lt (one_div_pos.mpr hb))
  rw [← Real.rpow_mul (by linarith : 0 ≤ x+C), mul_one_div_cancel hb.ne', Real.rpow_one,
    Real.mul_rpow (by linarith : 0 ≤ 1+B) (Real.rpow_nonneg (by linarith : 0 ≤ y+C) _),
    ← Real.rpow_mul (by linarith : 0 ≤ y+C), mul_one_div_cancel hb.ne', Real.rpow_one] at hroot
  have hscale : y+C ≤ C*(1+y) := by nlinarith only [hy, hC]
  have hK : 0 ≤ (1+B)^(1/(1-a)) := Real.rpow_nonneg (by linarith) _
  calc
    x ≤ x+C := by linarith
    _ ≤ (1+B)^(1/(1-a))*(y+C) := hroot
    _ ≤ (1+B)^(1/(1-a))*(C*(1+y)) := mul_le_mul_of_nonneg_left hscale hK
    _ = _ := by ring

/-- The complete scalar initial-trace comparison on a unit time interval. Its
constant precedes every path and every initial value in the statement. -/
private theorem exists_sublinear_ode_linear_bound {a C D : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hC : 1 ≤ C) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y : ℝ → ℝ) (Y0 : ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Y t) → 0 ≤ Y0 →
      (∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → AbsolutelyContinuousOnInterval Y s t) →
      Tendsto Y (𝓝[>] 0) (𝓝 Y0) →
      (∀ᵐ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → deriv Y r ≤ D*(Y r+C)^a) →
      ∀ t ∈ Ioo (0 : ℝ) 1, Y t ≤ K*(1+Y0) := by
  refine ⟨(1+(1-a)*D)^(1/(1-a))*C, by positivity, ?_⟩
  intro Y Y0 hY0 hinit hY htrace hineq t ht
  apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.sublinear_power_to_linear (hY0 t ht) hinit ha ha1 hC
    (mul_nonneg (sub_pos.mpr ha1).le hD)
  have h := sublinear_ode_power_bound_initial (Y := Y) (Y0 := Y0) (a := a) (C := C) (D := D) ht.1
    (fun s hs hst => hY s t hs hst ht.2)
    (fun r hr => hY0 r ⟨hr.1, hr.2.trans_lt ht.2⟩)
    ha ha1 (by linarith) hinit htrace (by
      filter_upwards [hineq] with r hr hrt
      exact hr ⟨hrt.1, hrt.2.trans_lt ht.2⟩)
  calc
    (Y t+C)^(1-a) ≤ (Y0+C)^(1-a)+(1-a)*D*t := h
    _ ≤ (Y0+C)^(1-a)+(1-a)*D := by
      apply add_le_add_right
      exact mul_le_of_le_one_right (mul_nonneg (sub_pos.mpr ha1).le hD) ht.2.le

/-- Unit-time comparison with the initial trace taken along an arbitrary
nontrivial family of coherent energy times. -/
private theorem exists_sublinear_ode_linear_bound_filter {a C D : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hC : 1 ≤ C) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y : ℝ → ℝ) (Y0 : ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Y t) → 0 ≤ Y0 →
      (∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → AbsolutelyContinuousOnInterval Y s t) →
      (∀ᵐ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → deriv Y r ≤ D*(Y r+C)^a) →
      ∀ (ι : Type*) (l : Filter ι) [NeBot l] (τ : ι → ℝ),
      Tendsto τ l (𝓝[>] 0) → Tendsto (fun i => Y (τ i)) l (𝓝 Y0) →
      ∀ t ∈ Ioo (0 : ℝ) 1, Y t ≤ K*(1+Y0) := by
  refine ⟨(1+(1-a)*D)^(1/(1-a))*C, by positivity, ?_⟩
  intro Y Y0 hY0 hinit hY hineq ι l hl τ hτ htrace t ht
  apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.sublinear_power_to_linear (hY0 t ht) hinit ha ha1 hC
    (mul_nonneg (sub_pos.mpr ha1).le hD)
  have h := PParabolic.Regularity.Internal.LocalEnergy.Entropy.sublinear_ode_power_bound_initial_filter (Y := Y) (Y0 := Y0)
    (a := a) (C := C) (D := D) ht.1
    (fun s hs hst => hY s t hs hst ht.2)
    (fun r hr => hY0 r ⟨hr.1, hr.2.trans_lt ht.2⟩)
    ha ha1 (by linarith) hinit hτ htrace (by
      filter_upwards [hineq] with r hr hrt
      exact hr ⟨hrt.1, hrt.2.trans_lt ht.2⟩)
  calc
    (Y t+C)^(1-a) ≤ (Y0+C)^(1-a)+(1-a)*D*t := h
    _ ≤ (Y0+C)^(1-a)+(1-a)*D := by
      apply add_le_add_right
      exact mul_le_of_le_one_right (mul_nonneg (sub_pos.mpr ha1).le hD) ht.2.le

end Wiener.LocalEnergy.Entropy
end
