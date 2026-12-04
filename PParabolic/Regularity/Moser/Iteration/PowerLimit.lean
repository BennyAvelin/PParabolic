/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.LogRecurrence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Iteration
end Wiener.LocalEnergy.Moser.Iteration


/-! Passage from power integrals of an actual function on larger sets to its
almost-everywhere bound. No a priori boundedness of the function is required. -/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Moser.Iteration

/-- Positive-measure superlevel sets force a lower bound on every power
integral. The measures `nu j` may be the restrictions to nested outer sets. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.ae_le_exp_of_log_integral_envelope
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    {nu : ℕ → Measure X} {f : X → ℝ} {m B : ℕ → ℝ} {L : ℝ}
    (hmeas : AEStronglyMeasurable f mu)
    (hsub : ∀ j, mu ≤ nu j)
    (hf : ∀ j, ∀ᵐ x ∂nu j, 1 ≤ f x)
    (hint : ∀ j, Integrable (fun x => (f x)^(m j)) (nu j))
    (hmpos : ∀ j, 0 < m j)
    (hmtop : Tendsto m atTop atTop)
    (hbound : ∀ᶠ j in atTop,
      Real.log (∫ x, (f x)^(m j) ∂nu j)/m j ≤ B j)
    (hB : Tendsto B atTop (𝓝 L)) :
    ∀ᵐ x ∂mu, f x ≤ Real.exp L := by
  apply eventually_le_const_iff_forall_gt_eventually_lt_const.mpr
  intro c hc
  have hcpos : 0 < c := lt_trans (Real.exp_pos L) hc
  rw [ae_iff]
  by_contra hmass
  let E : Set X := {x | c ≤ f x}
  have hE : NullMeasurableSet E mu :=
    nullMeasurableSet_le aemeasurable_const hmeas.aemeasurable
  have hE0 : mu E ≠ 0 := by
    simpa only [E, not_lt] using hmass
  have hmasspos : 0 < mu.real E :=
    ENNReal.toReal_pos hE0 (ne_of_lt (measure_lt_top mu E))
  have hlower (j : ℕ) : c^(m j) * mu.real E ≤ ∫ x, (f x)^(m j) ∂nu j := by
    have hle : (mu.restrict E) ≤ nu j := le_trans Measure.restrict_le_self (hsub j)
    have hi := (hint j).mono_measure hle
    have hconst := integral_mono_ae (integrable_const (c^(m j))) hi
      ((ae_restrict_mem₀ hE).mono fun x hx =>
        Real.rpow_le_rpow hcpos.le hx (hmpos j).le)
    have hnonneg : 0 ≤ᵐ[nu j] (fun x => (f x)^(m j)) :=
      (hf j).mono fun x hx => Real.rpow_nonneg (zero_le_one.trans hx) _
    have hmono := integral_mono_measure hle hnonneg (hint j)
    have hconst' : c^(m j) * mu.real E ≤ ∫ x, (f x)^(m j) ∂mu.restrict E := by
      simpa only [integral_const, Measure.real, Measure.restrict_apply_univ,
        smul_eq_mul, mul_comm] using hconst
    exact hconst'.trans hmono
  have hlog (j : ℕ) : Real.log c + Real.log (mu.real E)/m j ≤
      Real.log (∫ x, (f x)^(m j) ∂nu j)/m j := by
    have h := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hcpos _) hmasspos) (hlower j)
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hcpos _)) hmasspos.ne',
      Real.log_rpow hcpos] at h
    have hd := div_le_div_of_nonneg_right h (hmpos j).le
    have heq : Real.log c + Real.log (mu.real E)/m j =
        (m j*Real.log c + Real.log (mu.real E))/m j := by
      field_simp [(hmpos j).ne']
    rw [heq]
    exact hd
  have hzero : Tendsto (fun j => Real.log (mu.real E)/m j) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hmtop) :
        Tendsto (fun j => Real.log (mu.real E)*(m j)⁻¹) atTop
          (𝓝 (Real.log (mu.real E)*0)))
  have hlim : Real.log c ≤ L := by
    apply le_of_tendsto_of_tendsto
      (show Tendsto (fun j => Real.log c+Real.log (mu.real E)/m j) atTop
        (𝓝 (Real.log c)) by simpa only [add_zero] using hzero.const_add (Real.log c)) hB
    exact hbound.mono fun j hj => (hlog j).trans hj
  have hlt : L < Real.log c := by
    simpa only [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos L) hc)
  exact (not_lt_of_ge hlim) hlt

/-- A complete-lattice essential-supremum bound, also valid for the zero measure. -/
private theorem ennreal_essSup_le_of_ae_le
    {X : Type*} [MeasurableSpace X] {mu : Measure X} {f : X → ℝ} {C : ℝ}
    (h : ∀ᵐ x ∂mu, f x ≤ C) :
    essSup (fun x => ENNReal.ofReal (f x)) mu ≤ ENNReal.ofReal C :=
  essSup_le_of_ae_le _ (h.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

/-- The lower state bound supplies the coboundedness needed by a real-valued
essential supremum; no positivity convention for a zero-measure real supremum
is used. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_le_of_one_le_of_ae_le
    {X : Type*} [MeasurableSpace X] {mu : Measure X} {f : X → ℝ} {C : ℝ}
    (hmu : mu ≠ 0) (hlo : ∀ᵐ x ∂mu, 1 ≤ f x)
    (hhi : ∀ᵐ x ∂mu, f x ≤ C) :
    essSup f mu ≤ C := by
  have : NeZero mu := ⟨hmu⟩
  exact essSup_le_of_ae_le C hhi
    (isCoboundedUnder_le_of_eventually_le (ae mu) hlo)

end Wiener.LocalEnergy.Moser.Iteration
