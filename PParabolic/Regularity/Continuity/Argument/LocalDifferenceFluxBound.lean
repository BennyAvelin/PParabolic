/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Existence.Rothe.Variational.EulerDual
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.Resolutivity

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.local_difference_flux_uniform {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a : Lp (PParabolic.HilbertVec n) p.q μ) (g : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (B : ℝ) (hB : ∀ k, ‖g k‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k l,
      ‖PParabolic.Equation.Internal.pFluxLp p (a + g k) - PParabolic.Equation.Internal.pFluxLp p (a + g l)‖ ≤ C ∧
      (∀ᵐ x ∂μ,
        (PParabolic.Equation.Internal.pFluxLp p (a + g k) - PParabolic.Equation.Internal.pFluxLp p (a + g l)) x =
          PParabolic.Equation.pFlux p (a x + g k x) - PParabolic.Equation.pFlux p (a x + g l x) ∧
        ‖PParabolic.Equation.pFlux p (a x + g k x) - PParabolic.Equation.pFlux p (a x + g l x)‖ ≤
          (p.val - 1) * ‖g k x‖ * (‖a x‖ + ‖g k x‖) ^ (p.val - 2) +
          (p.val - 1) * ‖g l x‖ * (‖a x‖ + ‖g l x‖) ^ (p.val - 2)) := by
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hbase : 0 ≤ ‖a‖ + B := add_nonneg (norm_nonneg a) hB0
  let C : ℝ := 2 * (‖a‖ + B) ^ (p.val - 1)
  refine ⟨C, mul_nonneg (by norm_num) (Real.rpow_nonneg hbase _), ?_⟩
  intro k l
  have hnorm (j : ℕ) : ‖PParabolic.Equation.Internal.pFluxLp p (a + g j)‖ ≤ (‖a‖ + B) ^ (p.val - 1) := by
    have h := (norm_add_le a (g j)).trans (add_le_add le_rfl (hB j))
    have hpow := Real.rpow_le_rpow (norm_nonneg (a + g j)) h (sub_pos.mpr p.one_lt).le
    change ‖(PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp (a + g j))).toLp
      (fun x => PParabolic.Equation.pFlux p ((a + g j) x))‖ ≤ _
    rw [PParabolic.Existence.Internal.norm_pFlux_toLp]
    exact hpow
  constructor
  · calc
      _ ≤ ‖PParabolic.Equation.Internal.pFluxLp p (a + g k)‖ + ‖PParabolic.Equation.Internal.pFluxLp p (a + g l)‖ := norm_sub_le _ _
      _ ≤ C := by
        dsimp [C]
        calc
          _ ≤ (‖a‖ + B) ^ (p.val - 1) + (‖a‖ + B) ^ (p.val - 1) :=
            add_le_add (hnorm k) (hnorm l)
          _ = _ := by ring
  · filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + g k)) (PParabolic.Equation.Internal.pFluxLp p (a + g l)),
      PParabolic.Equation.Internal.coeFn_pFluxLp p (a + g k), PParabolic.Equation.Internal.coeFn_pFluxLp p (a + g l),
      Lp.coeFn_add a (g k), Lp.coeFn_add a (g l)] with x hs hk hl hak hal
    constructor
    · simpa only [Pi.sub_apply, Pi.add_apply, hk, hl, hak, hal] using hs
    · have h1 := PParabolic.Existence.Internal.Resolutivity.pFlux_shifted_growth p hp.le (a x) (g k x)
      have h2 := PParabolic.Existence.Internal.Resolutivity.pFlux_shifted_growth p hp.le (a x) (g l x)
      calc
        _ = ‖(PParabolic.Equation.pFlux p (a x + g k x) - PParabolic.Equation.pFlux p (a x)) -
              (PParabolic.Equation.pFlux p (a x + g l x) - PParabolic.Equation.pFlux p (a x))‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
end Wiener.Resolutivity
