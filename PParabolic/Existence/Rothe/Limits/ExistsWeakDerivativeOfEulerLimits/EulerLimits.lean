/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.InitialTraceLimit
public import PParabolic.Existence.Rothe.Variational.EulerApproximationBounds

/-! Proof-specific Euler array conversion used by the weak-derivative -/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace
open PParabolic.FunctionSpaces.Internal.Evolution

namespace PParabolic.Internal.TierA

namespace ExistsWeakDerivativeOfEulerLimits

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)

local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V

/-- (manuscript, `supp:sec:derivative`): turn arbitrary uniform Euler node arrays into the canonical
finite affine profiles and their Bochner derivative classes. The five supplied uniform estimates
are retained in the form consumed by the bounded-limits argument. -/
theorem exists_derivative_data_of_euler_estimates
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T)
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → V)
    (hbound : ∃ B : ℝ, ∀ j,
      eLpNorm
        (uniformStepProfile hbt (hK j) (fun k => a j k.succ))
        p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm
        (fun t : Time b T => affineProfile hbt (hK j) (a j) (Time.toClosed t))
        p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm
        (fun t => toValueLp hp
          (uniformStepProfile hbt (hK j) (fun k => a j k.succ) t))
        ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm
        (HPath.interior
          (affinePath hbt (hK j) (fun k => toValueLp hp (a j k))))
        ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      ‖affineDualDerivativeTimeLp (hn := hn) (p := p) (ho := ho) (hb := hb)
        hp hbt (hK j)
        (fun k => toValueLp hp (a j k))‖ ≤ B) :
    let μ := timeMeasure b T
    let i := toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
    let Vbar : ℕ → Lp V p.q μ := fun j =>
      (memLp_uniformStepProfile hbt (hK j) (fun k => a j k.succ) p.q).toLp
        (uniformStepProfile hbt (hK j) (fun k => a j k.succ))
    let Vhat : ℕ → Lp V p.q μ := fun j =>
      (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (hK j)
        (a j) p.q).toLp
        (fun t => affineProfile hbt (hK j) (a j) (Time.toClosed t))
    let Uhat : ℕ → HPath D b T := fun j =>
      affinePath hbt (hK j) (fun k => i (a j k))
    let ds : ℕ → Lp Vstar p.dual.q μ := fun j =>
      affineDualDerivativeTimeLp (hn := hn) (p := p) (ho := ho) (hb := hb)
        hp hbt (hK j) (fun k => i (a j k))
    (∀ j, ∀ᵐ t ∂μ,
      toValueLp hp (Vbar j t) =
        uniformStepProfile hbt (hK j) (fun k => toValueLp hp (a j k.succ)) t) ∧
    (∀ j, ∀ᵐ t ∂μ, toValueLp hp (Vhat j t) = (Uhat j).interior t) ∧
    (∀ j, HasDistributionalTimeDerivative hn p ho hb hp (Uhat j)
      (fun t => ds j t)) ∧
    ∃ B : ℝ, ∀ j,
      ‖Vbar j‖ ≤ B ∧
      ‖Vhat j‖ ≤ B ∧
      eLpNorm (fun t => toValueLp hp (Vbar j t)) ∞ μ ≤ ENNReal.ofReal B ∧
      eLpNorm (HPath.interior (Uhat j)) ∞ μ ≤ ENNReal.ofReal B ∧
      ‖ds j‖ ≤ B := by
  let μ := timeMeasure b T
  let i := toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let Vbar : ℕ → Lp V p.q μ := fun j =>
    (memLp_uniformStepProfile hbt (hK j) (fun k => a j k.succ) p.q).toLp
      (uniformStepProfile hbt (hK j) (fun k => a j k.succ))
  let Vhat : ℕ → Lp V p.q μ := fun j =>
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (hK j)
      (a j) p.q).toLp
      (fun t => affineProfile hbt (hK j) (a j) (Time.toClosed t))
  let Uhat : ℕ → HPath D b T := fun j =>
    affinePath hbt (hK j) (fun k => i (a j k))
  let ds : ℕ → Lp Vstar p.dual.q μ := fun j =>
    affineDualDerivativeTimeLp (hn := hn) (p := p) (ho := ho) (hb := hb)
      hp hbt (hK j) (fun k => i (a j k))
  have hstepAE (j : ℕ) :
      (fun t => toValueLp hp (Vbar j t)) =ᵐ[μ]
        (fun t => uniformStepProfile hbt (hK j)
          (fun k => toValueLp hp (a j k.succ)) t) := by
    filter_upwards
      [(memLp_uniformStepProfile hbt (hK j) (fun k => a j k.succ) p.q).coeFn_toLp]
      with t ht
    change i (Vbar j t) =
      uniformStepProfile hbt (hK j) (fun k => i (a j k.succ)) t
    rw [ht]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    exact hstepAE j
  · intro j
    filter_upwards
      [(PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (hK j)
        (a j) p.q).coeFn_toLp] with t ht
    change i (Vhat j t) =
      affineProfile hbt (hK j) (fun k => i (a j k)) (Time.toClosed t)
    rw [ht]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile]
  · intro j v φ hφ hc hs
    have hraw :=
      PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath
        hn p ho hb hp hbt (hK j) (fun k => i (a j k))
    have hds : (fun t => ds j t) =ᵐ[μ]
        (fun t => affineDualDerivative (hn := hn) (p := p) (ho := ho) (hb := hb)
          hp hbt (hK j)
          (fun k => i (a j k)) t) := by
      simpa only [ds] using
        (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          hp hbt (hK j) (fun k => i (a j k)))
    have hright :
        (∫ t, ds j t v * φ t.val ∂μ) =
          (∫ t, affineDualDerivative (hn := hn) (p := p) (ho := ho) (hb := hb)
            hp hbt (hK j)
            (fun k => i (a j k)) t v * φ t.val ∂μ) := by
      apply integral_congr_ae
      filter_upwards [hds] with t ht
      rw [ht]
    calc
      (∫ t, inner ℝ ((Uhat j).interior t)
          (toValueLp hp v) * deriv φ t.val ∂μ) =
          -(∫ t, affineDualDerivative hn p ho hb hp hbt (hK j)
            (fun k => i (a j k)) t v * φ t.val ∂μ) := by
        exact hraw v φ hφ hc hs
      _ = -(∫ t, ds j t v * φ t.val ∂μ) := by
        rw [← hright]
  · obtain ⟨B, hB⟩ := hbound
    have hBnonneg : 0 ≤ B :=
      (norm_nonneg (ds 0)).trans (hB 0).2.2.2.2
    refine ⟨B, fun j => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ‖(memLp_uniformStepProfile hbt (hK j)
        (fun k => a j k.succ) p.q).toLp
          (uniformStepProfile hbt (hK j) (fun k => a j k.succ))‖ ≤ B
      rw [Lp.norm_toLp]
      calc
        (eLpNorm
            (uniformStepProfile hbt (hK j) (fun k => a j k.succ))
            p.q μ).toReal ≤ (ENNReal.ofReal B).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB j).1
        _ = B := ENNReal.toReal_ofReal hBnonneg
    · change ‖(PParabolic.Existence.Internal.Evolution.memLp_affineProfile
        hbt (hK j) (a j) p.q).toLp
          (fun t => affineProfile hbt (hK j) (a j) (Time.toClosed t))‖ ≤ B
      rw [Lp.norm_toLp]
      calc
        (eLpNorm
            (fun t : Time b T => affineProfile hbt (hK j) (a j) (Time.toClosed t))
            p.q μ).toReal ≤ (ENNReal.ofReal B).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB j).2.1
        _ = B := ENNReal.toReal_ofReal hBnonneg
    · rw [eLpNorm_congr_ae (hstepAE j)]
      exact (hB j).2.2.1
    · exact (hB j).2.2.2.1
    · simpa only [ds, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
        using (hB j).2.2.2.2

end ExistsWeakDerivativeOfEulerLimits

end PParabolic.Internal.TierA

end
