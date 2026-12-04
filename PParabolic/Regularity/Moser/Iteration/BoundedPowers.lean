/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.PowerLimit
public import PParabolic.Regularity.Power.Integrability
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Iteration
end Wiener.LocalEnergy.Moser.Iteration


/-! Actual power integrability and a raw-function consumer of the scalar Moser
iteration. The PDE one-step inequality remains an internal obligation of each
source-facing Moser proof. -/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Moser.Iteration

/-- All real powers are integrable directly from the source's bounded state,
including on restrictions that meet the terminal time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    {f : X → ℝ} {H r : ℝ} (hmeas : AEStronglyMeasurable f mu)
    (hlo : ∀ᵐ x ∂mu, 1 ≤ f x) (hhi : ∀ᵐ x ∂mu, f x ≤ H) :
    Integrable (fun x => (f x)^r) mu := by
  apply (integrable_const (max 1 (H^r))).mono'
    (PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hmeas hlo r)
  filter_upwards [hlo, hhi] with x hxlo hxhi
  exact PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hxlo hxhi

/-- On a nonzero finite measure, a function above one has strictly positive
power integral. Both finiteness and positivity are consequences of raw bounds. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integral_rpow_pos_of_bounded
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    {f : X → ℝ} {H r : ℝ} (hmu : mu ≠ 0)
    (hmeas : AEStronglyMeasurable f mu)
    (hlo : ∀ᵐ x ∂mu, 1 ≤ f x) (hhi : ∀ᵐ x ∂mu, f x ≤ H) :
    0 < ∫ x, (f x)^r ∂mu := by
  have hi := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded hmeas hlo hhi (r := r)
  have hpos : ∀ᵐ x ∂mu, 0 < (f x)^r :=
    hlo.mono fun _ hx => Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  exact (integral_pos_iff_support_of_nonneg_ae
    (hpos.mono fun _ hx => hx.le) hi).2 (by
      have hs : Function.support (fun x => (f x)^r) =ᵐ[mu] (univ : Set X) := by
        filter_upwards [hpos] with x hx
        change ((f x)^r ≠ 0) = True
        exact propext ⟨fun _ => trivial, fun _ => hx.ne'⟩
      rw [measure_congr hs, Measure.measure_univ_pos]
      exact hmu)

/-- The actual bounded-function iteration: it derives every finite positive
integral, derives the logarithmic recurrence, and performs the AE limit. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.ae_moser_of_integral_step
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    {nu : ℕ → Measure X} {f : X → ℝ} {a m0 rstar H : ℝ} {d : ℕ → ℝ}
    (hfinite : ∀ j, IsFiniteMeasure (nu j))
    (hmeas : ∀ j, AEStronglyMeasurable f (nu j))
    (hsub : ∀ j, mu ≤ nu j)
    (hf : ∀ j, ∀ᵐ x ∂nu j, 1 ≤ f x)
    (hheight : ∀ j, ∀ᵐ x ∂nu j, f x ≤ H)
    (ha : 1 < a) (hm : rstar < m0) (hm0 : 0 < m0)
    (hstep : ∀ j,
      (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar (j+1)) ∂nu (j+1)) ≤
        Real.exp (d j) *
          (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu j)^a)
    (hsum : Summable (fun j => d j/a^(j+1))) :
    ∀ᵐ x ∂mu, f x ≤ Real.exp
      ((Real.log (∫ x, (f x)^m0 ∂nu 0)+∑' j, d j/a^(j+1))/(m0-rstar)) := by
  by_cases hmu : mu = 0
  · simp only [hmu, ae_zero, eventually_bot]
  have hnu (j : ℕ) : nu j ≠ 0 := by
    intro hzero
    apply hmu
    exact le_antisymm (by simpa only [hzero] using hsub j) (Measure.zero_le mu)
  have hi (j : ℕ) : Integrable (fun x => (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j)) (nu j) := by
    have := hfinite j
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded (hmeas j) (hf j) (hheight j)
  have hpos (j : ℕ) : 0 < ∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu j := by
    have := hfinite j
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integral_rpow_pos_of_bounded (hnu j) (hmeas j) (hf j) (hheight j)
  have hmpos (j : ℕ) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j :=
    hm0.trans_le (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_ge_initial ha.le hm.le j)
  have hlog (j : ℕ) :
      Real.log (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar (j+1)) ∂nu (j+1)) ≤
        a*Real.log (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu j)+d j := by
    have h := Real.log_le_log (hpos (j+1)) (hstep j)
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (hpos j) _).ne',
      Real.log_exp, Real.log_rpow (hpos j)] at h
    simpa only [add_comm] using h
  obtain ⟨B, hB, hlim⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.log_recurrence_envelope
    (x := fun j => Real.log (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu j))
    ha hm hmpos hlog hsum
  have hresult := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.ae_le_exp_of_log_integral_envelope
    ((hmeas 0).mono_measure (hsub 0)) hsub hf hi hmpos
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.tendsto_affineExponent ha hm) (Eventually.of_forall hB) hlim
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent_zero] using hresult

end Wiener.LocalEnergy.Moser.Iteration
