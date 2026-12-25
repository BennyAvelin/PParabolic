/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeWeights
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawPowerDensities
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution

/-- At fixed positive regularization all literal full-interval source densities
are absolutely integrable, including the singular primitive correction. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integrable_raw_time_power_densities {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ M)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcchi : HasCompactSupport chi) (hchi01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (beta eps gamma : ℝ) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) (heps : 0 < eps) (hgamma : 0 < gamma) :
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^gamma*
      ((V (y.1,y.2.val)+eps)^(beta-1)*‖G (y.1,y.2.val)‖^p.val*(chi y.1)^p.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^gamma*beta^(1-p.val)*
      (V (y.1,y.2.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖^p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (gamma*(y.2.val-b)^(gamma-1)*(chi y.1)^p.val)*
      ((V (y.1,y.2.val)+eps)^(1+beta)/(1+beta))) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.value_memLp
  have hg := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.gradient_memLp
  have hm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^gamma) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    ((Real.continuous_rpow_const hgamma.le).comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).aestronglyMeasurable
  have hab : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖(y.2.val-b)^gamma‖ ≤ (T-b)^gamma := by
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr y.2.property.1.le) _)]
    exact Real.rpow_le_rpow (sub_nonneg.mpr y.2.property.1.le) (by linarith [y.2.property.2]) hgamma.le
  have hcm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => chi y.1) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hchi.continuous.comp continuous_fst).aestronglyMeasurable
  have hcr : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ chi y.1 ∧ chi y.1 ≤ 1 := ae_of_all _ (fun y => hchi01 y.1)
  have hd : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hchi hcchi).comp_fst _
  refine ⟨PParabolic.Regularity.Internal.Necessity.integrable_shifted_weighted_gradient _ p hv.aestronglyMeasurable hg (hr.mono fun _ h => h.1) hcm hcr hm hab hbeta1 heps,
    PParabolic.Regularity.Internal.Necessity.integrable_shifted_power_cutoff_error _ p hv.aestronglyMeasurable hd hM hr hm hab hbeta heps,?_⟩
  have ht := (integrable_const (1 : ℝ) : Integrable (fun _ : PParabolic.Space n => (1 : ℝ)) (PParabolic.FunctionSpaces.spatialMeasure D)).mul_prod
    (PParabolic.Regularity.Internal.Necessity.integrable_source_time_power hbt hgamma)
  have htp : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^(gamma-1)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,one_mul] using ht
  have hp := PParabolic.Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power _ hv.aestronglyMeasurable (hr.mono fun _ h => h.1) heps (1+beta)
  have hpb : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      ‖(V (y.1,y.2.val)+eps)^(1+beta)‖ ≤ (M+eps)^(1+beta) := by
    filter_upwards [hr] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ V (y.1,y.2.val)+eps) _)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hcp := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hcm
  have hcpb : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖(chi y.1)^p.val‖ ≤ 1 := by
    filter_upwards [hcr] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1 _)]
    exact Real.rpow_le_one hy.1 hy.2 p.pos.le
  apply (((htp.bdd_mul hp hpb).bdd_mul hcp hcpb).const_mul (gamma/(1+beta))).congr
  filter_upwards [] with y
  ring
end Wiener.Necessity
