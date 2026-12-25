/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.DifferenceSmoothing.LevelMass
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.LevelEnergy
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.LevelInterpolation
import all PParabolic.Boundary.Necessity.DifferenceSmoothing.L2Decay
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
import PParabolic.Comparison.DifferenceEnergy.TimeGraph
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Time decay of the level L² quantity of the difference of two solutions (proof of `lem:difference-smoothing`). -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Necessity

open PParabolic.Boundary.Internal.Necessity
  (difference_level_mass_antitone difference_level_energy exists_level_mass_interpolation_constant)
open PParabolic.Comparison.Internal (difference_uniform_slice_square_bound)
open PParabolic.Comparison.Internal.Necessity (difference_originals_memLp_two)
open PParabolic.FunctionSpaces.Internal (exists_w10p_positivePart)

/-- The level decay `I_k(t) ≤ C (t - s)^(-n/λ) F_k(s)^(1 + p/λ)` for almost every `b < s < t < T`,
obtained by integrating the level energy inequality; proof of `lem:difference-smoothing`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_level_L2_decay_constant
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
      ∀ k : ℝ, 0 ≤ k →
      ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo s T),
        (∫ x in D, (max (v (x,t)-u (x,t)-k) 0)^2) ≤
          C*(t-s)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*(∫ x in D, max (v (x,s)-u (x,s)-k) 0)^(1+p.val/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨K, hK, hinterp⟩ := exists_level_mass_interpolation_constant hn p hp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  have hlam : 0 < lam := add_pos (mul_pos hn0 (sub_pos.mpr hp)) p.pos
  let a := lam / (n : ℝ)
  let m := (lam + p.val) / (n : ℝ)
  have ha : 0 < a := div_pos hlam hn0
  let d := 2 * (2 : ℝ)^(2 - p.val)
  have hd : 0 < d := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  let c := d / K
  have hc : 0 < c := div_pos hd hK
  let C := (c * a)^(-1 / a)
  have hC : 0 < C := Real.rpow_pos_of_pos (mul_pos hc ha) _
  refine ⟨C, hC, ?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M _hM hmass k hk
  let μ := volume.restrict D
  let ν := (volume : Measure ℝ).restrict (Ioo b T)
  let w := fun y => v y - u y
  let g := fun t x => max (w (x,t) - k) 0
  let G := fun t x => if k < w (x,t) then Gv (x,t) - Gu (x,t) else 0
  let F := fun t => ∫ x, g t x ∂μ
  let I := fun t => ∫ x, (g t x)^2 ∂μ
  let E := fun t => ∫ x, ‖G t x‖^p.val ∂μ
  change ∀ᵐ s ∂ν, ∀ᵐ t ∂volume.restrict (Ioo s T),
    I t ≤ C * (t - s)^(-(n : ℝ) / lam) * (F s)^(1 + p.val / lam)
  have hg0 (t : ℝ) (x : PParabolic.Space n) : 0 ≤ g t x := le_max_right _ _
  have hF0 (t : ℝ) : 0 ≤ F t := integral_nonneg (hg0 t)
  have hI0 (t : ℝ) : 0 ≤ I t := integral_nonneg fun _ => sq_nonneg _
  have hmono : ∀ᵐ s ∂ν, ∀ᵐ t ∂ν, s < t → F t ≤ F s :=
    difference_level_mass_antitone p hp D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres M hmass k hk
  have henergy (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hetaC : HasCompactSupport eta)
      (hetaS : tsupport eta ⊆ Ioo b T) (heta0 : ∀ t, 0 ≤ eta t) :
      IntegrableOn I (Ioo b T) ∧ IntegrableOn E (Ioo b T) ∧
      (∫ t in Ioo b T, -I t * deriv eta t + d * eta t * E t) ≤ 0 :=
    difference_level_energy p hp D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres k hk
      eta heta hetaC hetaS heta0
  obtain ⟨hI, hE, _⟩ := henergy 0 contDiff_const HasCompactSupport.zero (by simp) (fun _ => le_rfl)
  obtain ⟨hu₂, hv₂⟩ := difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  have hwm : AEStronglyMeasurable w (μ.prod ν) := (hv₂.sub hu₂).aestronglyMeasurable
  have hw0 : ∀ᵐ y ∂μ.prod ν, 0 ≤ w y := hbounded.choose_spec.mono fun _ hy => hy.1
  have hwnn : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ w (x,t) := by
    rw [← Measure.prod_swap] at hw0
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable hw0)
  have hle (t : ℝ) (x : PParabolic.Space n) (hx : 0 ≤ w (x,t)) : g t x ≤ w (x,t) :=
    max_le (sub_le_self _ hk) hx
  have hgI : ∀ᵐ t ∂ν, Integrable (g t) μ := by
    filter_upwards [hwm.prodMk_right, hwnn, hmass] with t hwt hnt hmt
    have hi := (lintegral_ofReal_ne_top_iff_integrable hwt hnt).mp
      ((hmt.trans_lt ENNReal.ofReal_lt_top).ne)
    have hcont : Continuous (fun r : ℝ => max (r - k) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    refine hi.mono' (hcont.comp_aestronglyMeasurable hwt) ?_
    filter_upwards [hnt] with x hx
    rw [show ‖g t x‖ = g t x from Real.norm_of_nonneg (hg0 t x)]
    exact hle t x hx
  obtain ⟨B, hB⟩ := difference_uniform_slice_square_bound D b T u v hL2
  have hIbound : ∀ᵐ t ∂ν, 0 ≤ I t ∧ I t ≤ B := by
    filter_upwards [hB, hwnn] with t hbtwo hnt
    refine ⟨hI0 t, le_trans ?_ hbtwo.2⟩
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      hbtwo.1.integrable_sq ?_
    filter_upwards [hnt] with x hx
    exact pow_le_pow_left₀ (hg0 t x) (hle t x hx) 2
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hIpow : IntegrableOn (fun t => (I t)^(1 + a)) (Ioo b T) := by
    have hq : 0 ≤ 1 + a := (add_pos zero_lt_one ha).le
    apply (integrable_const ((max B 0)^(1 + a))).mono'
      ((Real.continuous_rpow_const hq).comp_aestronglyMeasurable hI.aestronglyMeasurable)
    filter_upwards [hIbound] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
    exact Real.rpow_le_rpow ht.1 (ht.2.trans (le_max_left _ _)) hq
  filter_upwards [hmono, ae_restrict_mem measurableSet_Ioo] with s hs hsI
  have hsub : Ioo s T ⊆ Ioo b T := Ioo_subset_Ioo_left hsI.1.le
  let νs := (volume : Measure ℝ).restrict (Ioo s T)
  have hae : ae νs ≤ ae ν := ae_mono (Measure.restrict_mono hsub le_rfl)
  have hFle : ∀ᵐ t ∂νs, F t ≤ F s := by
    filter_upwards [hae hs, ae_restrict_mem measurableSet_Ioo] with t ht hts
    exact ht hts.1
  rcases (hF0 s).eq_or_lt with hzero | hpositive
  · -- Zero starting mass forces the later level truncations to vanish.
    filter_upwards [hFle, hae hgI] with t ht hgi
    have hz : F t = 0 := le_antisymm (ht.trans hzero.ge) (hF0 t)
    have hgzero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (hg0 t)) hgi).mp hz
    have hIz : I t = 0 := by
      calc
        I t = ∫ _ : PParabolic.Space n, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hgzero] with x hx
          change g t x = 0 at hx
          simp only [hx, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        _ = 0 := by simp only [integral_zero]
    rw [hIz]
    rw [← hzero, Real.zero_rpow (add_pos zero_lt_one (div_pos p.pos hlam)).ne', mul_zero]
  · have hpoint : ∀ᵐ t ∂νs, (I t)^(1 + a) ≤ K * (F s)^m * E t := by
      filter_upwards [hFle, hae hgI, hae htrace] with t hft hgi ht
      obtain ⟨z, hwt, hGt⟩ := ht
      obtain ⟨zₖ, hzₖ, hGₖ⟩ := exists_w10p_positivePart p z hk
      have htraceₖ : ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
          g t =ᵐ[μ] f.toFun ∧ G t =ᵐ[μ] fun x => PParabolic.HilbertVec.ofVec (f.grad x) := by
        refine ⟨zₖ, ?_, ?_⟩
        · filter_upwards [hwt] with x hx
          change max (w (x,t) - k) 0 = zₖ.toW1pFunction.toFun x
          rw [hzₖ]
          exact congrArg (fun r : ℝ => max (r - k) 0) hx
        · filter_upwards [hwt, hGt] with x hx hGx
          apply PiLp.ext
          intro i
          change (G t x) i = zₖ.toW1pFunction.grad x i
          have he : zₖ.toW1pFunction.grad x i =
              (if k < z.toW1pFunction.toFun x then z.toW1pFunction.grad x i else 0) :=
            congrFun (congrFun hGₖ x) i
          rw [he, ← hx]
          dsimp only [G]
          split_ifs with h
          · exact congrFun hGx i
          · rfl
      have hmassₖ : (∫⁻ x, ENNReal.ofReal (g t x) ∂μ) ≤ ENNReal.ofReal (F s) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall (hg0 t))]
        exact ENNReal.ofReal_le_ofReal hft
      exact (hinterp D hD (g t) (G t) htraceₖ (Eventually.of_forall (hg0 t))
        (F s) hpositive.le hmassₖ).2
    have heff : 0 < c * (F s)^(-m) := mul_pos hc (Real.rpow_pos_of_pos hpositive _)
    have hweak (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
        (hetaC : HasCompactSupport eta) (hetaS : tsupport eta ⊆ Ioo s T)
        (heta0 : ∀ t, 0 ≤ eta t) :
        (∫ t in Ioo s T, -I t * deriv eta t +
          c * (F s)^(-m) * (I t)^(1 + a) * eta t) ≤ 0 := by
      have htest := (henergy eta heta hetaC (hetaS.trans hsub) heta0).2.2
      have hloc : (∫ t in Ioo b T, -I t * deriv eta t + d * eta t * E t) =
          ∫ t in Ioo s T, -I t * deriv eta t + d * eta t * E t := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
        intro t ht
        have hη : eta t = 0 := image_eq_zero_of_notMem_tsupport (fun hm => ht.2 (hetaS hm))
        have hdη : deriv eta t = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => ht.2 (hetaS (tsupport_deriv_subset hm)))
        rw [hη, hdη, mul_zero, mul_zero, zero_mul, add_zero]
      rw [hloc] at htest
      have hetaLp : MemLp eta ∞ νs := (heta.continuous.memLp_of_hasCompactSupport hetaC).restrict _
      have hderivLp : MemLp (deriv eta) ∞ νs :=
        ((heta.continuous_deriv (by simp)).memLp_of_hasCompactSupport hetaC.deriv).restrict _
      have htime := (hI.mono_set hsub).neg.mul_of_top_left hderivLp
      have hspace := (hE.mono_set hsub).mul_of_top_right (hetaLp.const_mul d)
      have hdiss := ((hIpow.mono_set hsub).const_mul (c * (F s)^(-m))).mul_of_top_left hetaLp
      refine le_trans (integral_mono_ae (htime.add hdiss) (htime.add hspace) ?_) htest
      filter_upwards [hpoint] with t ht
      change -I t * deriv eta t + c * (F s)^(-m) * (I t)^(1 + a) * eta t ≤
        -I t * deriv eta t + d * eta t * E t
      apply add_le_add_right
      calc
        c * (F s)^(-m) * (I t)^(1 + a) * eta t ≤
            c * (F s)^(-m) * (K * (F s)^m * E t) * eta t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht heff.le) (heta0 t)
        _ = d * eta t * E t := by
          rw [Real.rpow_neg hpositive.le]
          dsimp only [c]
          field_simp [hK.ne', (Real.rpow_pos_of_pos hpositive m).ne']
    have hdecay := scalar_power_decay_of_distribution heff ha (hI.mono_set hsub)
      (hIpow.mono_set hsub) ⟨B, hae hIbound⟩ hweak
    have halpha : -1 / a = -(n : ℝ) / lam := by
      dsimp only [a]
      field_simp [hn0.ne', hlam.ne']
    have hexp : (-m) * (-1 / a) = 1 + p.val / lam := by
      dsimp only [m, a]
      field_simp [hn0.ne', hlam.ne']
    filter_upwards [hdecay, ae_restrict_mem measurableSet_Ioo] with t ht hts
    refine ht.trans_eq ?_
    calc
      (c * (F s)^(-m) * a * (t - s))^(-1 / a) =
          ((c * a) * (F s)^(-m) * (t - s))^(-1 / a) := by congr 1; ring
      _ = C * (F s)^((-m) * (-1 / a)) * (t - s)^(-1 / a) := by
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg hc.le ha.le) (Real.rpow_nonneg hpositive.le _))
          (sub_nonneg.mpr hts.1.le), Real.mul_rpow (mul_nonneg hc.le ha.le)
          (Real.rpow_nonneg hpositive.le _), ← Real.rpow_mul hpositive.le]
      _ = C * (t - s)^(-(n : ℝ) / lam) * (F s)^(1 + p.val / lam) := by
        rw [hexp, halpha]
        ring

end Wiener.Necessity
