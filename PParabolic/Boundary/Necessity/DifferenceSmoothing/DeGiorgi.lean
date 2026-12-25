/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.DifferenceSmoothing.LevelDecay
public import PParabolic.Analysis.Iteration.DeGiorgiRecurrence

/-! The excess step, the De Giorgi iteration and the almost-everywhere smoothing bound for the difference of two solutions (proof of `lem:difference-smoothing`). -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.Necessity

open PParabolic.Boundary.Internal.Necessity (exists_level_L2_decay_constant)

/-- The excess step `F_(k+d)(t) ≤ (C/d) (t - s)^(-n/λ) F_k(s)^(1 + p/λ)` for `d > 0` and almost
every `s < t` (`eq:difference-excess-step` (forthcoming revision of arXiv:2610.26466) in the proof
of `lem:difference-smoothing`). -/
private theorem exists_difference_excess_step_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M) →
      ∀ k : ℝ, 0 ≤ k → ∀ d : ℝ, 0 < d →
      ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo s T),
        (∫ x in D, max (v (x,t)-u (x,t)-(k+d)) 0) ≤
          C/d*(t-s)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*(∫ x in D, max (v (x,s)-u (x,s)-k) 0)^(1+p.val/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨C, hC, hdecay⟩ := exists_level_L2_decay_constant hn p hp
  refine ⟨C, hC, ?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass k hk d hd
  let μ := volume.restrict D
  let ν := (volume : Measure ℝ).restrict (Ioo b T)
  let w := fun (t : ℝ) (x : PParabolic.Space n) => v (x,t) - u (x,t)
  let F := fun l t => ∫ x, max (w t x - l) 0 ∂μ
  let I := fun t => ∫ x, (max (w t x - k) 0)^2 ∂μ
  have hpoint (a : ℝ) : max (a - (k + d)) 0 ≤ (max (a - k) 0)^2 / d := by
    rw [le_div_iff₀ hd]
    rcases le_total (a - (k + d)) 0 with h | h
    · rw [max_eq_right h, zero_mul]
      exact sq_nonneg _
    · have hdk : d ≤ a - k := by linarith only [h]
      rw [max_eq_left h, max_eq_left (hd.le.trans hdk), pow_two]
      exact mul_le_mul (by linarith only [hd]) hdk hd.le (hd.le.trans hdk)
  have hstep : ∀ᵐ t ∂ν, F (k + d) t ≤ I t / d := by
    filter_upwards [hL2.choose_spec] with t ht
    have hw : MemLp (w t) 2 μ := ht.2.1.sub ht.1
    have hcont : Continuous (fun a : ℝ => (max (a - k) 0)^2) :=
      ((continuous_id.sub continuous_const).max continuous_const).pow 2
    have hsq : Integrable (fun x => (max (w t x - k) 0)^2) μ := by
      refine hw.integrable_sq.mono_nonneg (hcont.comp_aestronglyMeasurable hw.aestronglyMeasurable)
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun x => ?_)
      rw [← sq_abs (w t x)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)) 2
    dsimp only [F, I]
    rw [← integral_div]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _)
      (hsq.div_const d) (Eventually.of_forall fun x => hpoint (w t x))
  have hlevel := hdecay D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass k hk
  filter_upwards [hlevel, ae_restrict_mem measurableSet_Ioo] with s hs hsI
  have hsub : Ioo s T ⊆ Ioo b T := Ioo_subset_Ioo_left hsI.1.le
  filter_upwards [hs, ae_mono (Measure.restrict_mono hsub le_rfl) hstep] with t ht htd
  exact (htd.trans (div_le_div_of_nonneg_right ht hd.le)).trans_eq (by ring)

open scoped Topology in
/-- The De Giorgi iteration: for `M > 0` and `0 < τ < T - b`, the difference satisfies
`w ≤ C M^(p/λ) τ^(-n/λ)` almost everywhere on `D × (b + τ/2, T)`; proof of `lem:difference-smoothing`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_difference_level_extinction_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M) →
      0 < M → ∀ tau : ℝ, 0 < tau → tau < T-b →
      ∀ᵐ σ ∂volume.restrict (Ioo (b+tau/2) T), ∀ᵐ x ∂volume.restrict D,
        v (x,σ)-u (x,σ) ≤ C*M^(p.val/((n:ℝ)*(p.val-2)+p.val))*tau^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨Ce, hCe, hexcess⟩ := exists_difference_excess_step_constant hn p hp
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let α : ℝ := p.val / lam
  let β : ℝ := (n : ℝ) / lam
  let C : ℝ := Ce * (2 : ℝ) ^ (1 + 3 * β)
  let C₀ : ℝ := (2 : ℝ) ^ (n + 1) * C
  have hp_pos : 0 < p.val := lt_trans (by norm_num) hp
  have hlam : 0 < lam :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp.le)) hp_pos
  have hα : 0 < α := div_pos hp_pos hlam
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg n) hlam.le
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hC : 0 < C := mul_pos hCe (Real.rpow_pos_of_pos htwo _)
  have hC₀ : 0 < C₀ := mul_pos (pow_pos htwo _) hC
  refine ⟨C₀, hC₀, ?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass hM_pos tau htau htauT
  let μ := volume.restrict D
  let ν := fun a : ℝ => (volume : Measure ℝ).restrict (Ioo a T)
  let K := C₀ * M ^ α * tau ^ (-β)
  have hK : 0 < K :=
    mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hM_pos _)) (Real.rpow_pos_of_pos htau _)
  let q := fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ))
  have hq_pos (j : ℕ) : 0 < q j := Real.rpow_pos_of_pos htwo _
  have hq_le (j : ℕ) : q j ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg j))
  have hq_succ (j : ℕ) : q (j+1) = q j / 2 := by
    dsimp only [q]
    rw [Nat.cast_succ, neg_add, Real.rpow_add htwo, Real.rpow_neg_one, div_eq_mul_inv]
  let time := fun j => b + tau / 2 * (1 - q j)
  let level := fun j => K * (1 - q j)
  let d := fun j => K * q (j+1)
  have htime_ge (j : ℕ) : b ≤ time j :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (hq_le j)))
  have htime_le (j : ℕ) : time j ≤ b + tau / 2 := by
    dsimp only [time]
    linarith only [mul_nonneg (show 0 ≤ tau / 2 by positivity) (hq_pos j).le]
  have htime_lt (j : ℕ) : time j < T := by
    linarith only [htime_le j, htau, htauT]
  have htime_gap (j : ℕ) : time (j+1) - time j = tau * q j / 4 := by
    dsimp only [time]
    rw [hq_succ]
    ring
  have hlevel_nonneg (j : ℕ) : 0 ≤ level j := mul_nonneg hK.le (sub_nonneg.mpr (hq_le j))
  have hlevel_le (j : ℕ) : level j ≤ K := by
    dsimp only [level]
    exact mul_le_of_le_one_right hK.le (sub_le_self _ (hq_pos j).le)
  have hd (j : ℕ) : 0 < d j := mul_pos hK (hq_pos (j+1))
  have hlevel_succ (j : ℕ) : level (j+1) = level j + d j := by
    dsimp only [level, d]
    rw [hq_succ]
    ring
  let w := fun (t : ℝ) (x : PParabolic.Space n) => v (x,t) - u (x,t)
  let g := fun l t x => max (w t x - l) 0
  let F := fun l t => ∫ x, g l t x ∂μ
  have hg_nonneg (l t : ℝ) : 0 ≤ᵐ[μ] g l t := Eventually.of_forall fun _ => le_max_right _ _
  have hF_nonneg (l t : ℝ) : 0 ≤ F l t := integral_nonneg_of_ae (hg_nonneg l t)
  -- The mass bound gives integrability on the same good slices for every nonnegative level.
  have hslice : ∀ᵐ t ∂ν b, ∀ l, 0 ≤ l →
      Integrable (g l t) μ ∧ ENNReal.ofReal (F l t) ≤ ENNReal.ofReal M := by
    filter_upwards [hL2.choose_spec, hmass] with t ht ht_mass
    have hw : AEStronglyMeasurable (w t) μ := ht.2.1.aestronglyMeasurable.sub ht.1.aestronglyMeasurable
    intro l hl
    have hg : AEStronglyMeasurable (g l t) μ :=
      ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hw
    have hmass_le : (∫⁻ x, ENNReal.ofReal (g l t x) ∂μ) ≤ ENNReal.ofReal M := by
      refine (lintegral_mono fun x => ?_).trans ht_mass
      rw [show g l t x = max (w t x - l) 0 from rfl, ENNReal.ofReal_max, ENNReal.ofReal_zero]
      exact max_le (ENNReal.ofReal_le_ofReal (sub_le_self _ hl)) zero_le
    have hInt : Integrable (g l t) μ :=
      (lintegral_ofReal_ne_top_iff_integrable hg (hg_nonneg l t)).mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass_le)
    exact ⟨hInt, (ofReal_integral_eq_lintegral_ofReal hInt (hg_nonneg l t)).trans_le hmass_le⟩
  let S := fun j => essSup (fun t => ENNReal.ofReal (F (level j) t)) (ν (time j))
  let Y := fun j => (S j).toReal
  have hS (j : ℕ) : S j ≤ ENNReal.ofReal M := by
    refine essSup_le_of_ae_le (ENNReal.ofReal M) ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (htime_ge j)) le_rfl)
      hslice] with t ht
    exact (ht (level j) (hlevel_nonneg j)).2
  have hY (j : ℕ) : 0 ≤ Y j := ENNReal.toReal_nonneg
  have hY0 : Y 0 ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hS 0)).trans_eq (ENNReal.toReal_ofReal hM)
  have hFa (j : ℕ) : ∀ᵐ t ∂ν (time j), F (level j) t ≤ Y j := by
    filter_upwards [ENNReal.ae_le_essSup (μ := ν (time j))
      (fun t => ENNReal.ofReal (F (level j) t))] with t ht
    have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hS j)
    exact (ENNReal.toReal_ofReal (hF_nonneg _ _)).symm.trans_le (ENNReal.toReal_mono hfinite ht)
  let gap := fun j : ℕ => tau * (2 : ℝ) ^ (-((j : ℝ) + 3))
  have hgap_eq (j : ℕ) : gap j = tau * q j / 8 := by
    dsimp only [gap, q]
    rw [neg_add, Real.rpow_add htwo, Real.rpow_neg htwo.le]
    norm_num [Real.rpow_ofNat, div_eq_mul_inv, mul_assoc]
  have hgap_pos (j : ℕ) : 0 < gap j := mul_pos htau (Real.rpow_pos_of_pos htwo _)
  let rate := fun j : ℕ => C * (2 : ℝ) ^ ((j : ℝ) * (1 + β)) / (K * tau ^ β)
  have hrate (j : ℕ) : Ce / d j * (gap j) ^ (-β) = rate j := by
    have hlevel_factor : Ce / d j = Ce / K * (2 : ℝ) ^ ((j : ℝ) + 1) := by
      dsimp only [d, q]
      rw [Nat.cast_succ, Real.rpow_neg htwo.le, div_mul_eq_div_div, div_inv_eq_mul]
    have htime_factor : (gap j) ^ (-β) = (2 : ℝ) ^ (((j : ℝ) + 3) * β) / tau ^ β := by
      dsimp only [gap]
      rw [Real.mul_rpow htau.le (Real.rpow_nonneg htwo.le _), ← Real.rpow_mul htwo.le,
        neg_mul_neg, Real.rpow_neg htau.le, div_eq_mul_inv, mul_comm]
    have hpowers : (2 : ℝ) ^ ((j : ℝ) + 1) * (2 : ℝ) ^ (((j : ℝ) + 3) * β) =
        (2 : ℝ) ^ (1 + 3 * β) * (2 : ℝ) ^ ((j : ℝ) * (1 + β)) := by
      rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
      congr 1
      ring
    calc
      _ = Ce * ((2 : ℝ) ^ ((j : ℝ) + 1) * (2 : ℝ) ^ (((j : ℝ) + 3) * β)) /
          (K * tau ^ β) := by
        rw [hlevel_factor, htime_factor]
        ring
      _ = _ := by
        rw [hpowers]
        dsimp only [rate, C]
        ring
  have hrec (j : ℕ) : Y (j+1) ≤ rate j * (Y j) ^ (1 + α) := by
    let mid := (time j + time (j+1)) / 2
    have hmid_left : time j < mid := by
      dsimp only [mid]
      linarith only [htime_gap j, mul_pos htau (hq_pos j)]
    have hmid_right : mid < time (j+1) := by
      dsimp only [mid] at hmid_left ⊢
      linarith only [hmid_left]
    have hvol : (volume : Measure ℝ) (Ioo (time j) mid) ≠ 0 := by
      rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
      exact sub_pos.mpr hmid_left
    have hsub : Ioo (time j) mid ⊆ Ioo (time j) T :=
      Ioo_subset_Ioo_right (hmid_right.trans (htime_lt (j+1))).le
    have hstep : ∀ᵐ s ∂ν b, ∀ᵐ t ∂ν s,
        F (level j + d j) t ≤ Ce / d j * (t - s) ^ (-β) * (F (level j) s) ^ (1 + α) := by
      simpa only [neg_div] using
        hexcess D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass
          (level j) (hlevel_nonneg j) (d j) (hd j)
    -- Choose a time in the first half of the interval where both estimates hold.
    have hgood : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo (time j) mid),
        F (level j) s ≤ Y j ∧ ∀ᵐ t ∂ν s,
          F (level j + d j) t ≤ Ce / d j * (t - s) ^ (-β) * (F (level j) s) ^ (1 + α) := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hFa j),
        ae_mono (Measure.restrict_mono
          (hsub.trans (Ioo_subset_Ioo_left (htime_ge j))) le_rfl) hstep] with s hsF hs_step
      exact ⟨hsF, hs_step⟩
    obtain ⟨s, hs, hsF, hs_step⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol hgood
    have hsub_next : Ioo (time (j+1)) T ⊆ Ioo s T :=
      Ioo_subset_Ioo_left (hs.2.trans hmid_right).le
    have hnext : ∀ᵐ t ∂ν (time (j+1)), F (level (j+1)) t ≤ rate j * (Y j) ^ (1 + α) := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_next le_rfl) hs_step,
        ae_restrict_mem (μ := (volume : Measure ℝ))
          (measurableSet_Ioo (a := time (j+1)) (b := T))] with t ht htI
      have hgap : gap j ≤ t - s := by
        rw [hgap_eq]
        have hs_mid : s < (time j + time (j+1)) / 2 := hs.2
        linarith only [htI.1, hs_mid, htime_gap j]
      have htime_decay : (t - s) ^ (-β) ≤ (gap j) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (hgap_pos j) hgap (neg_nonpos.mpr hβ)
      have hmass_growth : (F (level j) s) ^ (1 + α) ≤ (Y j) ^ (1 + α) :=
        Real.rpow_le_rpow (hF_nonneg _ _) hsF (by positivity)
      rw [hlevel_succ, ← hrate]
      exact ht.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left htime_decay (div_nonneg hCe.le (hd j).le)) hmass_growth
        (Real.rpow_nonneg (hF_nonneg _ _) _) (by positivity))
    have hbound := essSup_le_of_ae_le (ENNReal.ofReal (rate j * (Y j) ^ (1 + α)))
      (hnext.mono fun _ ht => ENNReal.ofReal_le_ofReal ht)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal (by dsimp only [rate]; positivity))
  have hgeometric := PParabolic.Analysis.Internal.deGiorgi_sequence_le_geometric p hp
    hC (C0 := C₀) (le_refl C₀) hM_pos htau Y hY hY0 (by simpa only [neg_div] using hrec)
  let ratio := (2 : ℝ) ^ (-((n : ℝ) + 1))
  have hratio_lt : ratio < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  have hmajorant_limit :
      Tendsto (fun j : ℕ => M * (2 : ℝ) ^ (-(((n : ℝ) + 1) * (j : ℝ)))) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (x := (2 : ℝ)) htwo.le _) hratio_lt
    rw [← mul_zero M]
    refine (hpow.const_mul M).congr fun j => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul htwo.le, neg_mul]
  have hY_limit : Tendsto Y atTop (𝓝 0) := squeeze_zero hY hgeometric hmajorant_limit
  have hfinal (j : ℕ) : ∀ᵐ t ∂ν (b + tau / 2), F (level j) t ≤ Y j :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (htime_le j)) le_rfl) (hFa j)
  change ∀ᵐ t ∂ν (b + tau / 2), ∀ᵐ x ∂μ, w t x ≤ C₀ * M ^ α * tau ^ (-(n : ℝ) / lam)
  rw [neg_div]
  filter_upwards [ae_all_iff.mpr hfinal,
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (show b ≤ b + tau / 2 by linarith)) le_rfl)
      hslice] with t ht ht_slice
  -- At the limiting level, the mass on this slice is bounded by every term of the sequence.
  have hF_zero : F K t = 0 := by
    apply le_antisymm _ (hF_nonneg _ _)
    apply ge_of_tendsto' hY_limit
    intro j
    refine (integral_mono_of_nonneg (hg_nonneg K t) (ht_slice _ (hlevel_nonneg j)).1
      (Eventually.of_forall fun x => ?_)).trans (ht j)
    exact max_le_max_right _ (sub_le_sub_left (hlevel_le j) _)
  have hg_zero : g K t =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hg_nonneg K t) (ht_slice K hK.le).1).mp hF_zero
  filter_upwards [hg_zero] with x hx
  exact sub_nonpos.mp ((le_max_left (w t x - K) 0).trans_eq hx)

open scoped Topology in
/-- The almost-everywhere clause of `eq:difference-smoothing`:
`w(x,t) ≤ C M^(p/λ) (t - b)^(-n/λ)` for almost every `(x,t)` in `D × (b,T)`, with `C = C(n, p)`
independent of the domain and of the solutions (`lem:difference-smoothing`). -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_difference_smoothing_ae_bound_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M) →
      ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
        v (x,t)-u (x,t) ≤
          C*M^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨C, hC, hlevel⟩ :=
    PParabolic.Boundary.Internal.Necessity.exists_difference_level_extinction_constant hn p hp
  refine ⟨C, hC, ?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hM hmass
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  have hp_pos : 0 < p.val := lt_trans (by norm_num) hp
  have hlam : 0 < lam :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp.le)) hp_pos
  rcases hM.eq_or_lt with rfl | hM_pos
  · obtain ⟨B, hB⟩ := hbounded
    have hnonneg : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
        0 ≤ v (x,t) - u (x,t) :=
      (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hB)).mono
        fun _ ht => ht.mono fun _ hx => hx.1
    filter_upwards [hL2.choose_spec, hmass, hnonneg] with t ht ht_mass ht_nonneg
    have hw := (ht.2.1.aestronglyMeasurable.sub ht.1.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hzero : (∫⁻ x in D, ENNReal.ofReal (v (x,t) - u (x,t))) = 0 := by
      simpa only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] using ht_mass
    have hw_zero := (lintegral_eq_zero_iff' hw).mp hzero
    filter_upwards [hw_zero, ht_nonneg] with x hx hx_nonneg
    have hw_eq : v (x,t) - u (x,t) = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) hx_nonneg
    rw [hw_eq, Real.zero_rpow (ne_of_gt (div_pos hp_pos hlam)), mul_zero, zero_mul]
  have hband (τ : ℝ) (hτ : 0 < τ) (hτT : τ < T - b) :
      ∀ᵐ t : ℝ ∂volume, t ∈ Ioc (b + τ / 2) (b + τ) →
        ∀ᵐ x ∂volume.restrict D,
          v (x,t) - u (x,t) ≤ C * M ^ (p.val / lam) * (t - b) ^ (-(n : ℝ) / lam) := by
    have hestimate := hlevel D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres
      M hM_pos.le hmass hM_pos τ hτ hτT
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hestimate] with t ht htime
    have htT : t < T := htime.2.trans_lt (by linarith only [hτT])
    have hscale := Real.rpow_le_rpow_of_nonpos
      (show 0 < t - b by linarith only [htime.1, hτ])
      (show t - b ≤ τ by linarith only [htime.2])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hlam.le)
    filter_upwards [ht ⟨htime.1, htT⟩] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left hscale (by positivity))
  -- The lower family tends to zero and the complementary family approaches the full time span.
  let d : ℕ → ℝ := fun k => (T - b) * (1 / 2 : ℝ) ^ k
  have hspan : 0 < T - b := sub_pos.mpr hbt
  have hd_pos (k : ℕ) : 0 < d k := mul_pos hspan (by positivity)
  have hd_le (k : ℕ) : d k ≤ T - b :=
    mul_le_of_le_one_right hspan.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hd_succ (k : ℕ) : d (k + 1) = d k / 2 := by
    simp only [d, pow_succ]
    ring
  have hd_lt (k : ℕ) : d (k + 1) < T - b := by
    rw [hd_succ]
    linarith only [hd_le k, hspan]
  have hd_limit : Tendsto d atTop (𝓝 0) := by
    simpa only [d, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (by norm_num)).const_mul (T - b)
  have hnear_zero (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, d k < ε :=
    eventually_atTop.mp (hd_limit.eventually_lt_const hε)
  have hlower := ae_all_iff.mpr fun k : ℕ => hband (d (k + 1)) (hd_pos (k + 1)) (hd_lt k)
  have hupper := ae_all_iff.mpr fun k : ℕ =>
    hband (T - b - d (k + 1)) (sub_pos.mpr (hd_lt k)) (sub_lt_self _ (hd_pos (k + 1)))
  filter_upwards [ae_restrict_of_ae hlower, ae_restrict_of_ae hupper,
    ae_restrict_mem measurableSet_Ioo] with t ht_lower ht_upper ht
  by_cases hmid : t - b ≤ (T - b) / 2
  · obtain ⟨K, hK⟩ := hnear_zero (t - b) (sub_pos.mpr ht.1)
    have hex : ∃ k : ℕ, d (k + 2) < t - b := ⟨K, hK _ (by omega)⟩
    let k := Nat.find hex
    have ht_half : d (k + 1) / 2 < t - b := by
      rw [← hd_succ (k + 1)]
      exact Nat.find_spec hex
    have ht_le : t - b ≤ d (k + 1) := by
      cases hk : k with
      | zero =>
        rw [hd_succ]
        simpa only [d, pow_zero, mul_one] using hmid
      | succ j =>
        have hj : j < Nat.find hex := by change j < k; omega
        have hprev : t - b ≤ d (j + 2) := le_of_not_gt (Nat.find_min hex hj)
        simpa only [hk, Nat.succ_eq_add_one, Nat.add_assoc] using hprev
    exact ht_lower k ⟨by linarith only [ht_half], by linarith only [ht_le]⟩
  · obtain ⟨K, hK⟩ := hnear_zero (T - t) (sub_pos.mpr ht.2)
    have hgap := hK (K + 1) (Nat.le_succ K)
    exact ht_upper K ⟨by linarith only [hmid, hd_pos (K + 1)], by linarith only [hgap]⟩

end Wiener.Necessity
