/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.PlateauComplement
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

/-- The source deficit premise suffices; no trace of the untruncated v is assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_deficit_complement {n : ℕ} (p : PParabolic.Exponent)
    (R b s S : ℝ) (hR : 0 < R) (hb : 0 < b) (hsS : s < S)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (hnonneg : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S), 0 ≤ v y)
    (hdeficit : ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => max 0 (b-v (x,t))) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.euclideanBall R ×ˢ Ioo s S)
      (fun y => b-min (v y) b) (fun y => -(if v y < b then G y else 0)) ∧
    (∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo s S),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => b-min (v y) b)
        (fun y => -(if v y < b then G y else 0)) phi.val y
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S)) ≤ 0) ∧
    (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
      0 ≤ b-min (v y) b ∧ b-min (v y) b ≤ b) ∧
    ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => b-min (v (x,t)) b) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
  have hU : IsOpen (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hm := hv.min_const hU b
  have hn : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
      0 ≤ min (v y) b := hnonneg.mono (fun _ h => le_min h hb.le)
  have ht : ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => min (v (x,t)) b-b) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
    intro r hr hrR
    convert hdeficit r hr hrR using 1
    funext t
    rw [show (fun x => min (v (x,t)) b-b) = -(fun x => max 0 (b-v (x,t))) by
      funext x
      simp only [Pi.neg_apply]
      rcases le_total (v (x,t)) b with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
        ring
      · simp [min_eq_right h, max_eq_left (sub_nonpos.mpr h)]]
    exact eLpNorm_neg _ _ _
  have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_complement_and_trace p R b s S hR hb hsS
    (fun y => min (v y) b) (fun y => if v y < b then G y else 0)
    hm hn (fun _ => b) ht (fun _ _ _ => Eventually.of_forall (fun _ => le_rfl))
  have hgrad : (fun y => -(if min (v y) b < b then
        (if v y < b then G y else 0) else 0)) =
      (fun y => -(if v y < b then G y else 0)) := by
    funext y
    by_cases hh : v y < b <;> simp [hh]
  simpa only [min_assoc, min_self, hgrad] using h

/-- AE right limits use the same admissible-time filter as the deficit command. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_ae_right_limit_deficit {n : ℕ} (R b s S : ℝ)
    (_hR : 0 < R) (hb : 0 < b) (_hsS : s < S)
    (v : PParabolic.Space n × ℝ → ℝ) (v0 : PParabolic.Space n → ℝ)
    (A : Set ℝ) (hA : volume Aᶜ = 0)
    (hmeas : ∀ t ∈ A ∩ Ioo s S,
      AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict (PParabolic.euclideanBall R)))
    (hnonneg : ∀ t ∈ A ∩ Ioo s S,
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), 0 ≤ v (x,t))
    (hlimit : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R),
      Tendsto (fun t => v (x,t)) (𝓝[A ∩ Ioo s S] s) (𝓝 (v0 x)))
    (horder : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), b ≤ v0 x) :
    ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => max 0 (b-v (x,t))) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
  intro r _hr hrR
  let μ := volume.restrict (PParabolic.euclideanBall (n := n) r)
  let l := 𝓝[A ∩ Ioo s S] s
  have hsub : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall R := fun _ hx => lt_trans hx hrR
  have hμ : μ ≤ volume.restrict (PParabolic.euclideanBall (n := n) R) := Measure.restrict_mono hsub le_rfl
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).measure_lt_top.ne
  let F := fun t (x : PParabolic.Space n) => ‖max 0 (b-v (x,t))‖ₑ ^ (2 : ℝ)
  have hm : ∀ᶠ t in l, AEStronglyMeasurable (fun x => max 0 (b-v (x,t))) μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (continuous_const.max (continuous_const.sub continuous_id)).comp_aestronglyMeasurable
      ((hmeas t ht).mono_measure hμ)
  have hbound : ∀ᶠ t in l, ∀ᵐ x ∂μ, F t x ≤ (ENNReal.ofReal b)^(2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_mono hμ (hnonneg t ht)] with x hx
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [Real.enorm_eq_ofReal (le_max_left _ _)]
    exact ENNReal.ofReal_le_ofReal (max_le hb.le (sub_le_self _ hx))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) l (𝓝 0) := by
    filter_upwards [ae_mono hμ hlimit, ae_mono hμ horder] with x hx ho
    have hd : Tendsto (fun t => max 0 (b-v (x,t))) l (𝓝 0) := by
      have hh : Tendsto (fun t => max 0 (b-v (x,t))) l (𝓝 (max 0 (b-v0 x))) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0)).max
          ((tendsto_const_nhds : Tendsto (fun _ : ℝ => b) l (𝓝 b)).sub hx)
      simpa only [max_eq_left (sub_nonpos.mpr ho)] using hh
    have hen : Tendsto (fun t => ‖max 0 (b-v (x,t))‖ₑ) l (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [enorm_zero, Function.comp_def] using (continuous_enorm.tendsto (0 : ℝ)).comp hd
    have he := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto (0 : ℝ≥0∞)
    simpa only [F, Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using he.comp hen
  have hfin : (∫⁻ _ : PParabolic.Space n, (ENNReal.ofReal b)^(2 : ℝ) ∂μ) ≠ ∞ := by
    simp [lintegral_const, ENNReal.mul_ne_top, measure_ne_top]
  have hi := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := μ) (f := fun _ => 0) (fun _ => (ENNReal.ofReal b)^(2 : ℝ)) (hm.mono fun _ ht => ht.enorm.pow_const _) hbound hfin hlim
  have hn : Tendsto (fun t => eLpNorm (fun x => max 0 (b-v (x,t))) 2 μ) l (𝓝 0) := by
    simp only [lintegral_zero] at hi
    have hh := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto (0 : ℝ≥0∞) |>.comp hi
    apply (show Tendsto (fun t => (∫⁻ x, F t x ∂μ)^(1/2 : ℝ)) l (𝓝 0) by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)]
        using hh).congr'
    filter_upwards [hm] with t ht
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ht, ENNReal.toReal_ofNat]
  apply hn.mono_left
  change PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S ≤ 𝓝[A ∩ Ioo s S] s
  rw [nhdsWithin_inter]
  apply le_inf
  · rw [nhdsWithin, le_inf_iff]
    exact ⟨le_trans inf_le_left nhdsWithin_le_nhds,
      Filter.le_principal_iff.mpr (mem_of_superset
        (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s S (mem_ae_iff.mpr hA)) (fun _ h => h))⟩
  · exact PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S

/-- L2 right limits on the same common set imply the source deficit trace. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_l2_right_limit_deficit {n : ℕ} (R b s S : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (v0 : PParabolic.Space n → ℝ)
    (htrace : ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => v (x,t)-v0 x) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0))
    (hvmeas : ∀ r : ℝ, 0 < r → r < R →
      ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
        AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict (PParabolic.euclideanBall (n := n) r)))
    (horder : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), b ≤ v0 x) :
    ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => max 0 (b-v (x,t))) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
  intro r hr hrR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htrace r hr hrR)
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [hvmeas r hr hrR] with t ht
    apply eLpNorm_mono_ae
      ((continuous_const.max (continuous_const.sub continuous_id)).comp_aestronglyMeasurable ht)
    filter_upwards [horder r hr hrR] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    apply max_le (abs_nonneg _)
    calc b-v (x,t) ≤ v0 x-v (x,t) := sub_le_sub_right hx _
         _ ≤ |v (x,t)-v0 x| := by rw [← neg_sub]; exact neg_le_abs _
end Wiener.LocalEnergy.Degenerate
