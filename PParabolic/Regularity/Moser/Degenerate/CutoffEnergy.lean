/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.Integrability
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Original-data power energy with the cutoff RHS finiteness proved internally. -/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- Bounded actual cutoff derivatives discharge the real Caccioppoli finite-RHS
branch. The energy constant precedes all state, height and cutoff data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_bounded_cutoff_energy_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D U : Set (PParabolic.Space n)) (t0 T a c : ℝ)
      (v phi : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D t0 T v g →
      IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      t0 < a → a < c → c < T → ∀ M eps K : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T, 1 ≤ v y ∧ v y ≤ M) →
      1 ≤ eps → 0 ≤ K →
      ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y| ≤ K) →
      Integrable (fun y => v y^(p.val-1+eps)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
      Integrable (fun y => v y^(eps-1)*‖g y‖^p.val*phi y^p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
      essSup (fun t => ∫ x in U, v (x,t)^(1+eps)*phi (x,t)^p.val)
        (volume.restrict (Ioo a c)) +
        (∫ y, v y^(eps-1)*‖g y‖^p.val*phi y^p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
        C*(1+eps)^p.val*K*(∫ y, v y^(p.val-1+eps) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) := by
  obtain ⟨C, hC, henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_caccioppoli_real_constant n hn p hp
  refine ⟨C, hC, ?_⟩
  intro D U t0 T a c v phi g hD H hU hUc hUD hta hac hcT M eps K
    hrange heps _hK hphi hphi01 hsphi hbottom hderiv
  let mu : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    (hUc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure mu := by
    dsimp only [mu, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  have hmu : mu ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hta.trans ht.1, ht.2.trans hcT⟩)
  have hr : ∀ᵐ y ∂mu, 1 ≤ v y ∧ v y ≤ M := ae_mono hmu hrange
  have hv := H.value_aestronglyMeasurable.mono_measure hmu
  have hi := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.integrable_bounded_power (mu := mu) hv hr (p.val-1+eps)
  obtain ⟨_, hdm, hdtm⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet
    (hphi.of_le (by norm_num))
  have hm : AEStronglyMeasurable
      (fun y => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) mu :=
    ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hdm.norm).add hdtm.norm
  have hd0 (y : PParabolic.Space n × ℝ) :
      0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y| :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
  have hbd : ∀ᵐ y ∂mu,
      ‖‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|‖ ≤ K := by
    filter_upwards [hderiv] with y hy
    rwa [Real.norm_of_nonneg (hd0 y)]
  have hri := hi.mul_bdd hm hbd
  have hfin : (∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps)*
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)) ∂mu) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hri.aestronglyMeasurable (by
      filter_upwards [hr] with y hy
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _) (hd0 y))).mpr hri
  obtain ⟨_, hgi, _, hest⟩ := henergy D t0 T v g hD H U hU hUc hUD a c hta hac hcT
    M hrange eps (zero_lt_one.trans_le heps) phi hphi hphi01 hsphi hbottom hfin
  refine ⟨hi, hgi, ?_⟩
  have hInt : (∫ y, v y^(p.val-1+eps)*
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) ∂mu) ≤
      K*∫ y, v y^(p.val-1+eps) ∂mu := by
    rw [← integral_const_mul]
    apply integral_mono_ae hri (hi.const_mul K)
    filter_upwards [hderiv, hr] with y hy hry
    exact (mul_le_mul_of_nonneg_left hy
      (Real.rpow_nonneg (zero_le_one.trans hry.1) _)).trans_eq (mul_comm _ _)
  have hcoef : 0 ≤ C*(1+eps)^p.val :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith only [heps]) _)
  rw [min_eq_left heps, Real.one_rpow, div_one] at hest
  calc
    _ ≤ (C*(1+eps)^p.val) * _ := hest
    _ ≤ (C*(1+eps)^p.val) * (K*∫ y, v y^(p.val-1+eps) ∂mu) :=
      mul_le_mul_of_nonneg_left hInt hcoef
    _ = _ := (mul_assoc _ _ _).symm

end Wiener.LocalEnergy.Moser.Degenerate
