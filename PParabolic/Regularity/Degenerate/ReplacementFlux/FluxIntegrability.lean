/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.CutoffError
public import PParabolic.Equation.Operator.Euler.FluxPairing
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory
namespace Wiener.Necessity

/-- The literal shifted nonlinear flux pairing is absolutely integrable from
raw energy and bounded actual values/cutoffs. Pairing finiteness is derived. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integrable_shifted_power_flux_pairing {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent) {n : ℕ}
    {v chi a : α → ℝ} {g d : α → PParabolic.HilbertVec n}
    (hv : AEStronglyMeasurable v μ) (hg : MemLp g p.q μ) (hd : MemLp d p.q μ)
    {M : ℝ} (hvr : ∀ᵐ y ∂μ, 0 ≤ v y ∧ v y ≤ M)
    (hchi : AEStronglyMeasurable chi μ)
    (hchi01 : ∀ᵐ y ∂μ, 0 ≤ chi y ∧ chi y ≤ 1)
    (ha : AEStronglyMeasurable a μ) {K : ℝ} (haK : ∀ᵐ y ∂μ, ‖a y‖ ≤ K)
    {beta eps : ℝ} (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) (heps : 0 < eps) :
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (g y))
      ((a y*(chi y)^p.val*beta*(v y+eps)^(beta-1)) • g y +
        (v y+eps)^beta • ((a y*p.val*(chi y)^(p.val-1)) • d y))) μ := by
  have hvn := hvr.mono fun _ h => h.1
  have hpneg := PParabolic.Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hv hvn heps (beta-1)
  have hppos := PParabolic.Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hv hvn heps beta
  have hbneg : ∀ᵐ y ∂μ, ‖(v y+eps)^(beta-1)‖ ≤ eps^(beta-1) := by
    filter_upwards [hvr] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ v y+eps) _)]
    exact Real.rpow_le_rpow_of_nonpos heps (by linarith) (by linarith)
  have hbpos : ∀ᵐ y ∂μ, ‖(v y+eps)^beta‖ ≤ (M+eps)^beta := by
    filter_upwards [hvr] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ v y+eps) _)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hbeta.le
  have hcm (r : ℝ) (hr : 0 ≤ r) : AEStronglyMeasurable (fun y => (chi y)^r) μ :=
    (Real.continuous_rpow_const hr).comp_aestronglyMeasurable hchi
  have hcb (r : ℝ) (hr : 0 ≤ r) : ∀ᵐ y ∂μ, ‖(chi y)^r‖ ≤ 1 := by
    filter_upwards [hchi01] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1 _)]
    exact Real.rpow_le_one hy.1 hy.2 hr
  have hbase := (PParabolic.Equation.Internal.integrable_pFlux_inner p hg hg).bdd_mul hpneg hbneg
  have hcross := (PParabolic.Equation.Internal.integrable_pFlux_inner p hg hd).bdd_mul hppos hbpos
  have H1 := ((hbase.const_mul beta).bdd_mul (hcm p.val p.pos.le) (hcb p.val p.pos.le)).bdd_mul ha haK
  have H2 := ((hcross.const_mul p.val).bdd_mul (hcm (p.val-1) (by linarith [p.one_lt]))
    (hcb (p.val-1) (by linarith [p.one_lt]))).bdd_mul ha haK
  apply (H1.add H2).congr
  filter_upwards [] with y
  simp only [Pi.add_apply,inner_add_right,inner_smul_right]
  ring
end Wiener.Necessity
