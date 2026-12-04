/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.OpenBalance
public import PParabolic.Regularity.Entropy.Estimate.OpenScalarCalculus
public import PParabolic.Regularity.Entropy.Estimate.InitialTrace
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Actual scalar entropy regularity and raw sharing from the original local source. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_source_entropy_path {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hp2 : p.val < 2)
    {D : Set (PParabolic.Space n)} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D 0 1 V G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, |V y| ≤ M)
    (hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, 0 ≤ V y)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D)
    (ξ : PParabolic.Space n → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ U)
    (hξ01 : ∀ x, ξ x ∈ Icc 0 1)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ U)
    (hφ01 : ∀ x, φ x ∈ Icc 0 1)
    (hplateau : ∀ᶠ x in 𝓝ˢ (tsupport φ), ξ x = 1) :
    ∃ (P : C(PParabolic.FunctionSpaces.Evolution.Time 0 1, PParabolic.FunctionSpaces.ValueLp U)) (Y : ℝ → ℝ),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 1, Y t.val = ∫ x, φ x*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P t x) ∂PParabolic.FunctionSpaces.spatialMeasure U) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ P t x ∧ P t x ≤ M) ∧
      (∀ w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1},
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure w.val.1 w.val.2,
          (P ⟨t.val, w.property.1.trans t.property.1,
            t.property.2.trans w.property.2.2⟩ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
              fun x => ξ x * V (x,t.val)) ∧
      (∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → AbsolutelyContinuousOnInterval Y s t) ∧
      (∀ᵐ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → deriv Y r =
        -(∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r)) * ‖G (x,r)‖ ^ p.val * φ x ∂PParabolic.FunctionSpaces.spatialMeasure U) -
          ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r)) * inner ℝ (PParabolic.Equation.pFlux p (G (x,r)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure U) ∧
      (∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1),
        Y r = ∫ x, φ x*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r)) ∂PParabolic.FunctionSpaces.spatialMeasure U) := by
  obtain ⟨P, hdata⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_open_entropy_balance hn hp hp2 h hM hbound hnonneg
    U hU hcU hUD ξ hξ hcξ hsξ hξ01 φ hφ hcφ hsφ hφ01 hplateau
  let E : PParabolic.FunctionSpaces.Evolution.Time 0 1 → ℝ := fun t => ∫ x, φ x*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P t x) ∂PParabolic.FunctionSpaces.spatialMeasure U
  let pr : ℝ → ℝ := fun r => ∫ x,
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r))*‖G (x,r)‖^p.val*φ x ∂PParabolic.FunctionSpaces.spatialMeasure U
  let cr : ℝ → ℝ := fun r => ∫ x,
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r))*inner ℝ (PParabolic.Equation.pFlux p (G (x,r)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure U
  have hlocal (a c : ℝ) (ha : 0 < a) (hac : a < c) (hc : c < 1) :
      IntegrableOn pr (Ioo a c) ∧ IntegrableOn cr (Ioo a c) := by
    have hw := hdata ⟨(a,c), ha, hac, hc⟩
    have hpr : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => pr t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
      hw.2.2.1.integral_prod_right
    have hcr : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => cr t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
      hw.2.2.2.1.integral_prod_right
    exact ⟨memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp
      (memLp_one_iff_integrable.mpr hpr)),
      memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp
        (memLp_one_iff_integrable.mpr hcr))⟩
  have hf : ∀ a c : ℝ, 0 < a → a < c → c < 1 →
      IntegrableOn (fun r => -pr r-cr r) (Ioo a c) := by
    intro a c ha hac hc
    exact (hlocal a c ha hac hc).1.neg.sub (hlocal a c ha hac hc).2
  have hbal : ∀ s t : PParabolic.FunctionSpaces.Evolution.Time 0 1, s.val ≤ t.val →
      E t-E s = ∫ r in s.val..t.val, -pr r-cr r := by
    intro s t hst
    by_cases heq : s.val = t.val
    · have hst' : s = t := Subtype.ext heq
      subst t
      simp only [sub_self, intervalIntegral.integral_same]
    · have hstlt := lt_of_le_of_ne hst heq
      let w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1} :=
        ⟨(s.val,t.val), s.property.1, hstlt, t.property.2⟩
      have hid := (hdata w).2.2.2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hstlt) (PParabolic.FunctionSpaces.Evolution.terminalTime hstlt) hst
      have hpint : IntervalIntegrable pr volume s.val t.val :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
          (hlocal s.val t.val s.property.1 hstlt t.property.2).1
      have hcint : IntervalIntegrable cr volume s.val t.val :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
          (hlocal s.val t.val s.property.1 hstlt t.property.2).2
      have hpr := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (PParabolic.FunctionSpaces.Evolution.initialTime hstlt) (PParabolic.FunctionSpaces.Evolution.terminalTime hstlt) hst pr
      have hcr := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (PParabolic.FunctionSpaces.Evolution.initialTime hstlt) (PParabolic.FunctionSpaces.Evolution.terminalTime hstlt) hst cr
      change E t-E s = -(∫ τ, pr τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hstlt) (PParabolic.FunctionSpaces.Evolution.terminalTime hstlt)) -
        ∫ τ, cr τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hstlt) (PParabolic.FunctionSpaces.Evolution.terminalTime hstlt) at hid
      rw [hpr, hcr] at hid
      have hsplit := intervalIntegral.integral_sub hpint.neg hcint
      simp only [Pi.neg_apply] at hsplit
      rw [hsplit, intervalIntegral.integral_neg]
      exact hid
  obtain ⟨Y, hYE, hAC, hder⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.scalar_calculus_of_open_balance E (fun r => -pr r-cr r) hf hbal
  refine ⟨P, Y, hYE, ?_, fun w => (hdata w).1, hAC, hder, ?_⟩
  · intro t
    let w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1} :=
      ⟨(t.val/2,(t.val+1)/2), by
        have ht := t.property
        exact ⟨by linarith only [ht.1], by linarith, by linarith only [ht.2]⟩⟩
    have htwin : t.val ∈ Icc w.val.1 w.val.2 := by
      have ht := t.property
      constructor <;> dsimp [w] <;> linarith only [ht.1, ht.2]
    exact (hdata w).2.1 ⟨t.val,htwin⟩
  · apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ae_on_unit_of_time_windows
    intro w
    filter_upwards [(hdata w).1] with t ht
    rw [hYE ⟨t.val, w.property.1.trans t.property.1, t.property.2.trans w.property.2.2⟩]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
    exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.localized_entropy_value_eq hplateau (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,t.val)) x

end Wiener.LocalEnergy.Entropy.Estimate
