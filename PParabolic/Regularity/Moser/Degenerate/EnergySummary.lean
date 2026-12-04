/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.SourceSlices
public import PParabolic.Regularity.Moser.Degenerate.PolynomialBound
public import PParabolic.Regularity.Power.BallCaccioppoli
public import PParabolic.Regularity.Power.LocalTests
public import PParabolic.Regularity.Power.SteklovPower
public import PParabolic.Regularity.Power.TimeCutoffFamily
public import PParabolic.Regularity.Power.SteklovPassage
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Original-data control of both energy factors in the degenerate Sobolev estimate. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- Literal nonlinear function used in the source parabolic Sobolev step. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower {n : ℕ} (p eps : ℝ)
    (v phi : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  v y^((p-1+eps)/p)*phi y^((p-1+eps)/(1+eps))

/-- Literal physical chain/product gradient of the nonlinear function. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedGradient {n : ℕ} (p eps : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (((p-1+eps)/p)*v y^((p-1+eps)/p-1)*phi y^((p-1+eps)/(1+eps))) • g y +
    (((p-1+eps)/(1+eps))*v y^((p-1+eps)/p)*phi y^((p-1+eps)/(1+eps)-1)) •
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y

private theorem energy_coefficients {p eps C : ℝ} (hp : 0 < p)
    (heps : 1 ≤ eps) (hC : 0 < C) :
    let A := (2:ℝ)^(p-1)*p^p
    C*(1+eps)^p ≤ (A+1)*(C+1)*(1+eps)^(2*p) ∧
    A*(1+eps)^p*(C*(1+eps)^p+1) ≤ (A+1)*(C+1)*(1+eps)^(2*p) := by
  dsimp only
  have hbase : 1 ≤ 1+eps := by linarith only [heps]
  have ht : 1 ≤ (1+eps)^p := Real.one_le_rpow hbase hp.le
  have hA : 0 ≤ (2:ℝ)^(p-1)*p^p :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp.le _)
  have ht2 : (1+eps)^(2*p) = ((1+eps)^p)^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase)]
    congr 1
    ring
  rw [ht2]
  let A : ℝ := (2:ℝ)^(p-1)*p^p
  let t : ℝ := (1+eps)^p
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hC1 : 0 ≤ C+1 := by linarith only [hC]
  have ht_sq : t ≤ t^2 := by nlinarith only [ht]
  constructor
  · calc
      C*t ≤ (C+1)*t := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht0
      _ ≤ (C+1)*t^2 := mul_le_mul_of_nonneg_left ht_sq hC1
      _ ≤ (A+1)*((C+1)*t^2) :=
        le_mul_of_one_le_left (mul_nonneg hC1 (sq_nonneg t)) (by linarith only [hA])
      _ = _ := by ring
  · calc
      A*t*(C*t+1) ≤ A*t*(C*t+t) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (mul_nonneg hA ht0)
      _ = A*((C+1)*t^2) := by ring
      _ ≤ (A+1)*((C+1)*t^2) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hC1 (sq_nonneg t))
      _ = _ := by ring

/-- Both actual nonlinear Sobolev energies follow from the original weak PDE.
No regularity in time, supplied energy estimate, or finite RHS is assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_energy_summary_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (t0 T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D t0 T v g →
      ∀ U : Set (PParabolic.Space n), IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, t0 < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 1 ≤ eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      let R := ∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
      (essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (|PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v phi (x,t)|^(p.val*(1+eps)/(p.val-1+eps))))
        (volume.restrict (Ioo a c)) ≤ ENNReal.ofReal (C*(1+eps)^(2*p.val))*R) ∧
      (∫⁻ y, ENNReal.ofReal (‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedGradient p.val eps v g phi y‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤ ENNReal.ofReal (C*(1+eps)^(2*p.val))*R := by
  obtain ⟨C, hC, hfull⟩ := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Power.exists_power_caccioppoli_constant n p hp
  let A : ℝ := (2:ℝ)^(p.val-1)*p.val^p.val
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg p.pos.le _)
  refine ⟨(A+1)*(C+1), mul_pos (by linarith only [hA]) (by linarith only [hC]), ?_⟩
  intro D t0 T v g hD H U hU hc hUD a c hta hac hcT M hr eps heps phi hphi hphi01 hsphi hbottom
  let mu : Measure (PParabolic.Space n) := volume.restrict U
  let nu : Measure ℝ := volume.restrict (Ioo a c)
  let omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let R := ∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps)*
    (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)) ∂omega
  let E := essSup (fun t => ∫⁻ x, ENNReal.ofReal (v (x,t)^(1+eps)*phi (x,t)^p.val) ∂mu) nu
  let ge : PParabolic.Space n × ℝ → ℝ := fun y => v y^(eps-1)*‖g y‖^p.val*phi y^p.val
  let rg : PParabolic.Space n × ℝ → ℝ := fun y => v y^(p.val-1+eps)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val
  let G := ∫⁻ y, ENNReal.ofReal (ge y) ∂omega
  have heps0 : 0 < eps := zero_lt_one.trans_le heps
  have hest := hfull D t0 T v g hD H U hU hc hUD a c hta hac hcT M hr eps heps0
    phi hphi hphi01 hsphi hbottom
  rw [min_eq_left heps, Real.one_rpow, div_one] at hest
  have hE : E ≤ ENNReal.ofReal (C*(1+eps)^p.val)*R := (le_self_add : E ≤ E+G).trans hest
  have hG : G ≤ ENNReal.ofReal (C*(1+eps)^p.val)*R := (le_add_self : G ≤ E+G).trans hest
  have he := H.toHasLocalEnergy.localEnergy U hU hc hUD a c hta hac hcT
  have hmeasure : omega ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hta.trans ht.1, ht.2.trans hcT⟩)
  have hv1 : ∀ᵐ y ∂omega, 1 ≤ v y :=
    (show ∀ᵐ y ∂omega, 1 ≤ v y ∧ v y ≤ M from ae_mono hmeasure hr).mono (fun _ hy => hy.1)
  have hmem : ∀ᵐ y ∂omega, y ∈ PParabolic.spaceTimeCylinder U a c := by
    dsimp only [omega]
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c = volume.restrict (PParabolic.spaceTimeCylinder U a c) from
      Measure.prod_restrict U (Ioo a c)]
    exact ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet
  have hphi01ae := hmem.mono (fun y hy => hphi01 y hy)
  obtain ⟨hphim, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet (hphi.of_le (by simp))
  have hwg := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le he.value_memLp.aestronglyMeasurable hv1 (eps-1)
  have hgpow := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
    he.gradient_memLp.aestronglyMeasurable.norm
  have hphipow := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hphim
  have hgemeas : AEMeasurable (fun y => ENNReal.ofReal (ge y)) omega :=
    ((hwg.mul hgpow).mul hphipow).aemeasurable.ennreal_ofReal
  have hge0 : ∀ᵐ y ∂omega, 0 ≤ ge y := by
    filter_upwards [hv1, hphi01ae] with y hy hpy
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hpy.1 _)
  have hrg0 : ∀ᵐ y ∂omega, 0 ≤ rg y := hv1.mono (fun y hy =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have ht0 : 0 ≤ (1+eps)^p.val := Real.rpow_nonneg (by linarith only [heps]) _
  obtain ⟨hKC, hKG⟩ := Wiener.LocalEnergy.Moser.Degenerate.energy_coefficients p.pos heps hC
  constructor
  · have ht : essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (|PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v phi (x,t)|^(p.val*(1+eps)/(p.val-1+eps)))) nu = E := by
      apply essSup_congr_ae
      filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hv1, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hphi01ae] with t hvt hpt
      apply lintegral_congr_ae
      filter_upwards [hvt, hpt] with x hvx hpx
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower]
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hvx) _)
        (Real.rpow_nonneg hpx.1 _)), PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_time_power_identity hp heps0 hvx hpx.1]
    rw [ht]
    exact hE.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hKC) R)
  · have hpoint : (fun y => ENNReal.ofReal (‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedGradient p.val eps v g phi y‖^p.val)) ≤ᵐ[omega]
        fun y => ENNReal.ofReal (A*(1+eps)^p.val)*(ENNReal.ofReal (ge y)+ENNReal.ofReal (rg y)) := by
      filter_upwards [hv1, hphi01ae, hge0, hrg0] with y hy hpy hgey hrgy
      have hpw : ‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedGradient p.val eps v g phi y‖^p.val ≤ A*(1+eps)^p.val*(ge y+rg y) :=
        PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_gradient_polynomial_bound p hp heps0 hy hpy.1 hpy.2 (g y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
      have h := ENNReal.ofReal_le_ofReal hpw
      rwa [ENNReal.ofReal_mul (mul_nonneg hA ht0), ENNReal.ofReal_add hgey hrgy] at h
    have hrgR : (∫⁻ y, ENNReal.ofReal (rg y) ∂omega) ≤ R := by
      apply lintegral_mono_ae
      filter_upwards [hv1] with y hy
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (abs_nonneg _)) (Real.rpow_nonneg (zero_le_one.trans hy) _))
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (A*(1+eps)^p.val)*(ENNReal.ofReal (ge y)+ENNReal.ofReal (rg y)) ∂omega :=
        lintegral_mono_ae hpoint
      _ = ENNReal.ofReal (A*(1+eps)^p.val)*(G+∫⁻ y, ENNReal.ofReal (rg y) ∂omega) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hgemeas]
      _ ≤ ENNReal.ofReal (A*(1+eps)^p.val)*(ENNReal.ofReal (C*(1+eps)^p.val)*R+R) :=
        mul_le_mul_right (add_le_add hG hrgR) _
      _ = ENNReal.ofReal (A*(1+eps)^p.val*(C*(1+eps)^p.val+1))*R := by
        rw [ENNReal.ofReal_mul (mul_nonneg hA ht0),
          ENNReal.ofReal_add (mul_nonneg hC.le ht0) zero_le_one, ENNReal.ofReal_one]
        ring
      _ ≤ ENNReal.ofReal (((A+1)*(C+1))*(1+eps)^(2*p.val))*R :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hKG) R

end Wiener.LocalEnergy.Moser.Degenerate
