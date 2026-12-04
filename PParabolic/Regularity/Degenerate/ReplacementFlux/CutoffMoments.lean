/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.ProductSupport
public import PParabolic.Regularity.Power.PowerFamily
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- The actual smooth cutoff transfers both regional energy moments to the
literal ambient correction and spatial-gradient error. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_cutoff_moment_integrals {n : ℕ} (p : PParabolic.Exponent)
    {D B : Set (PParabolic.Space n)} (hB : MeasurableSet B) (hBD : B ⊆ D) (b T : ℝ)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hv : AEStronglyMeasurable v (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hn : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ v y)
    (beta gamma : ℝ) (hb : 0 < beta) (_hg : 0 < gamma)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hs : tsupport chi ⊆ B) (h01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (K : ℝ) (_hK : 0 ≤ K) (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ K)
    (hi1 : Integrable (fun y => (y.2.val-b)^(gamma-1)*(v y)^(1+beta)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (hi2 : Integrable (fun y => (y.2.val-b)^gamma*(v y)^(p.val-1+beta)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T)) :
    (Integrable (fun y => (gamma*(y.2.val-b)^(gamma-1)*(chi y.1)^p.val)*
      ((v y)^(1+beta)/(1+beta))) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
     (∫ y, (gamma*(y.2.val-b)^(gamma-1)*(chi y.1)^p.val)*
      ((v y)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (gamma/(1+beta))*(∫ y, (y.2.val-b)^(gamma-1)*(v y)^(1+beta) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T)) ∧
    (Integrable (fun y => (y.2.val-b)^gamma*beta^(1-p.val)*(v y)^(p.val-1+beta)*
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖^p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
     (∫ y, (y.2.val-b)^gamma*beta^(1-p.val)*(v y)^(p.val-1+beta)*
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖^p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (beta^(1-p.val)*K^p.val)*(∫ y, (y.2.val-b)^gamma*(v y)^(p.val-1+beta) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T)) := by
  have hc0 : ∀ x, x ∉ B → chi x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hd0 : ∀ x, x ∉ B → PParabolic.FunctionSpaces.smoothSpatialGradient chi x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs (PParabolic.Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset chi h)))
  have htime (q : ℝ) : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have ht : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (t.val-b)^q) :=
      (continuous_subtype_val.sub continuous_const).rpow_const (fun t => Or.inl (sub_pos.mpr t.property.1).ne')
    exact ht.aestronglyMeasurable.comp_snd
  have hv1 := (Real.continuous_rpow_const (by linarith : 0 ≤ 1+beta)).comp_aestronglyMeasurable hv
  have hv2 := (Real.continuous_rpow_const (by linarith [p.one_lt] : 0 ≤ p.val-1+beta)).comp_aestronglyMeasurable hv
  have hc : AEStronglyMeasurable (fun x => (chi x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := ((Real.continuous_rpow_const p.pos.le).comp hchi.continuous).aestronglyMeasurable
  have hd : AEStronglyMeasurable (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := ((Real.continuous_rpow_const p.pos.le).comp
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hchi.of_le (by simp) : ContDiff ℝ 1 chi)).norm).aestronglyMeasurable
  have H1 := PParabolic.Regularity.Internal.Necessity.integral_supported_product_bound D B hB hBD b T
    (fun y => (y.2.val-b)^(gamma-1)*(v y)^(1+beta))
    (fun x => (gamma/(1+beta))*(chi x)^p.val) (gamma/(1+beta)) hi1
    (((hc.const_mul (gamma/(1+beta))).comp_fst).mul ((htime (gamma-1)).mul hv1))
    (hn.mono fun y hy => mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr y.2.property.1.le) _) (Real.rpow_nonneg hy _))
    (fun x => ⟨mul_nonneg (by positivity) (Real.rpow_nonneg (h01 x).1 _),
      mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (h01 x).1 (h01 x).2 p.pos.le)⟩)
    (fun x hx => by rw [hc0 x hx,Real.zero_rpow p.pos.ne',mul_zero])
  have H2 := PParabolic.Regularity.Internal.Necessity.integral_supported_product_bound D B hB hBD b T
    (fun y => (y.2.val-b)^gamma*(v y)^(p.val-1+beta))
    (fun x => beta^(1-p.val)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val) (beta^(1-p.val)*K^p.val) hi2
    (((hd.const_mul (beta^(1-p.val))).comp_fst).mul ((htime gamma).mul hv2))
    (hn.mono fun y hy => mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr y.2.property.1.le) _) (Real.rpow_nonneg hy _))
    (fun x => ⟨mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg (norm_nonneg _) _),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hgrad x) p.pos.le) (Real.rpow_nonneg hb.le _)⟩)
    (fun x hx => by rw [hd0 x hx,norm_zero,Real.zero_rpow p.pos.ne',mul_zero])
  have e1 : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (gamma/(1+beta))*(chi y.1)^p.val*((y.2.val-b)^(gamma-1)*(v y)^(1+beta))) =
      (fun y => (gamma*(y.2.val-b)^(gamma-1)*(chi y.1)^p.val)*((v y)^(1+beta)/(1+beta))) := by funext y; ring
  have e2 : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => beta^(1-p.val)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖^p.val*((y.2.val-b)^gamma*(v y)^(p.val-1+beta))) =
      (fun y => (y.2.val-b)^gamma*beta^(1-p.val)*(v y)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖^p.val) := by funext y; ring
  rw [e1] at H1
  rw [e2] at H2
  exact ⟨H1,H2⟩
end Wiener.Necessity
