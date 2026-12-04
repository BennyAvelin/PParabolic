/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Degenerate.LinearSlices
public import PParabolic.Regularity.Moser.Degenerate.WindowSummary
public import PParabolic.Regularity.Moser.Cutoff.Measures
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Degenerate
end Wiener.LocalEnergy.Upper.Degenerate


/-! Epsilon-one Caccioppoli controls the literal localized-state gradient. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Degenerate
open Wiener.LocalEnergy.Moser

/-- The product gradient, without any nonlinear state transformation. -/
private theorem linear_gradient_bound {n : ℕ} (p : PParabolic.Exponent)
    {v phi : ℝ} (hv : 0 ≤ v) (hphi : 0 ≤ phi) (g h : PParabolic.HilbertVec n) :
    ‖phi • g + v • h‖^p.val ≤ (2:ℝ)^(p.val-1) *
      (‖g‖^p.val*phi^p.val + v^p.val*‖h‖^p.val) := by
  have hadd : (‖phi • g‖+‖v • h‖)^p.val ≤
      (2:ℝ)^(p.val-1)*(‖phi • g‖^p.val+‖v • h‖^p.val) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖phi • g‖₊ ‖v • h‖₊ p.one_lt.le
  have hsum := (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (phi • g) (v • h)) p.pos.le).trans hadd
  simpa only [norm_smul, Real.norm_of_nonneg hphi, Real.norm_of_nonneg hv,
    Real.mul_rpow hphi (norm_nonneg g), Real.mul_rpow hv (norm_nonneg h),
    mul_comm (phi^p.val)] using hsum

/-- Full original-data control on every interior terminal window; K is only a
cutoff derivative bound and is eliminated by the physical cutoff application. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_linear_energy_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D U : Set (PParabolic.Space n)) (t0 T a c : ℝ)
      (v phi : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D t0 T v g →
      IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      t0 < a → a < c → c < T → ∀ M K : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T, 1 ≤ v y ∧ v y ≤ M) →
      0 ≤ K →
      ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y| ≤ K) →
      (∫⁻ y, ‖PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedGradient v g phi y‖ₑ^p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
      ENNReal.ofReal (C*K*(∫ y, v y^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c)) := by
  obtain ⟨CE, hCE, henergy⟩ := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Power.exists_power_caccioppoli_constant n p hp
  let B : ℝ := (2:ℝ)^(p.val-1)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨B*(CE*2^p.val+1), mul_pos hB (by positivity), ?_⟩
  intro D U t0 T a c v phi g hD H hU hUc hUD hta hac hcT M K hrange hK hphi
    hphi01 hsphi hbottom hderiv
  let mu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    (hUc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure mu := by dsimp only [mu, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]; infer_instance
  have hsub : mu ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hta.trans ht.1, ht.2.trans hcT⟩)
  have hr : ∀ᵐ y ∂mu, 1 ≤ v y ∧ v y ≤ M := ae_mono hsub hrange
  have hv := H.value_aestronglyMeasurable.mono_measure hsub
  have he := H.localEnergy U hU hUc hUD a c hta hac hcT
  have hmem : ∀ᵐ y ∂mu, y ∈ PParabolic.spaceTimeCylinder U a c := by
    rw [show mu = volume.restrict (PParabolic.spaceTimeCylinder U a c) from PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict U a c]
    exact ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet
  have hphiae := hmem.mono (fun y hy => hphi01 y hy)
  obtain ⟨hpm, hdpm, hdtm⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet
    (hphi.of_le (by norm_num))
  let gp : PParabolic.Space n × ℝ → ℝ := fun y => ‖g y‖^p.val*phi y^p.val
  let rp : PParabolic.Space n × ℝ → ℝ := fun y => v y^p.val*
    (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)
  let R := ∫⁻ y, ENNReal.ofReal (rp y) ∂mu
  have hgp : AEStronglyMeasurable gp mu :=
    ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable he.gradient_memLp.aestronglyMeasurable.norm).mul
      ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hpm)
  have hrp : AEStronglyMeasurable rp mu :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hv (hr.mono (fun _ hy => hy.1)) _).mul
      (((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hdpm.norm).add hdtm.norm)
  have hfull := henergy D t0 T v g hD H U hU hUc hUD a c hta hac hcT M hrange
    1 zero_lt_one phi hphi hphi01 hsphi hbottom
  simp only [sub_self, Real.rpow_zero, one_mul, min_self,
    Real.one_rpow, div_one, show p.val-1+1 = p.val by ring, show (1:ℝ)+1 = 2 by norm_num] at hfull
  have hG : (∫⁻ y, ENNReal.ofReal (gp y) ∂mu) ≤ ENNReal.ofReal (CE*2^p.val)*R :=
    le_trans le_add_self hfull
  have hi : Integrable (fun y => v y^p.val) mu :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.integrable_bounded_power hv hr _
  have hR : R ≤ ENNReal.ofReal (K*(∫ y, v y^p.val ∂mu)) := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal K*ENNReal.ofReal (v y^p.val) ∂mu := by
        apply lintegral_mono_ae
        filter_upwards [hderiv, hr] with y hy hry
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hy
          (Real.rpow_nonneg (zero_le_one.trans hry.1) _)).trans_eq (mul_comm _ _))
      _ = ENNReal.ofReal K*(∫⁻ y, ENNReal.ofReal (v y^p.val) ∂mu) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (hr.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _)),
          ← ENNReal.ofReal_mul hK]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal B *
        (ENNReal.ofReal (gp y)+ENNReal.ofReal (rp y)) ∂mu := by
      apply lintegral_mono_ae
      filter_upwards [hr, hphiae] with y hy hpy
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
        ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hpy.1 _))
          (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _) (by positivity)),
        ← ENNReal.ofReal_mul hB.le]
      apply ENNReal.ofReal_le_ofReal
      exact (Wiener.LocalEnergy.Upper.Degenerate.linear_gradient_bound p (zero_le_one.trans hy.1) hpy.1 (g y)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
            (Real.rpow_nonneg (zero_le_one.trans hy.1) _))) hB.le)
    _ = ENNReal.ofReal B*((∫⁻ y, ENNReal.ofReal (gp y) ∂mu)+R) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left' hgp.aemeasurable.ennreal_ofReal]
    _ ≤ ENNReal.ofReal B*(ENNReal.ofReal (CE*2^p.val)*R+R) :=
      mul_le_mul' le_rfl (add_le_add hG le_rfl)
    _ = ENNReal.ofReal (B*(CE*2^p.val+1))*R := by
      rw [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_one]
      ring
    _ ≤ ENNReal.ofReal (B*(CE*2^p.val+1))*ENNReal.ofReal (K*(∫ y, v y^p.val ∂mu)) :=
      mul_le_mul_right hR _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end Wiener.LocalEnergy.Upper.Degenerate
