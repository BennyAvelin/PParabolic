/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.LocalBalance
public import PParabolic.Regularity.Entropy.Estimate.LocalizationIdentity
public import PParabolic.Regularity.Entropy.Estimate.Integrability
public import PParabolic.Existence.LocalEnergy.Weak.Trace.Range
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! The entropy balance with the auxiliary cutoff removed and separate densities. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_local_entropy_physical_balance {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hp2 : p.val < 2)
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M)
    (hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (a c : ℝ) (hba : b < a) (hac : a < c) (hcT : c < T)
    (ξ : PParabolic.Space n → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ U)
    (hξ01 : ∀ x, ξ x ∈ Icc 0 1)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ U)
    (hφ01 : ∀ x, φ x ∈ Icc 0 1)
    (hplateau : ∀ᶠ x in 𝓝ˢ (tsupport φ), ξ x = 1) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath U a c,
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        fun x => ξ x * V (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ P t x ∧ P t x ≤ M) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c =>
        PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (y.1,y.2.val)) * ‖G (y.1,y.2.val)‖ ^ p.val * φ y.1)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure U a c) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c =>
        PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (y.1,y.2.val)) * inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure U a c) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, s.val ≤ t.val →
        (∫ x, φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P t x) ∂PParabolic.FunctionSpaces.spatialMeasure U) -
          (∫ x, φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P s x) ∂PParabolic.FunctionSpaces.spatialMeasure U) =
        -(∫ τ, (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) *
            ‖G (x,τ.val)‖ ^ p.val * φ x ∂PParabolic.FunctionSpaces.spatialMeasure U) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
          (∫ τ, (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) *
            inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
              ∂PParabolic.FunctionSpaces.spatialMeasure U) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  obtain ⟨P, z, d, w, hP, hPV, hzG, _, hwV, hwG, _, _, hbal⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_local_entropy_balance hn hp hp2 h hM hbound U hU hcU hUD a c hba hac hcT
      ξ hξ hcξ hsξ φ hφ hcφ hsφ (fun x => (hφ01 x).1) (fun x => (hφ01 x).2)
  have hboundU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, 0 ≤ V y ∧ V y ≤ M := by
    apply ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩))
    filter_upwards [hbound, hnonneg] with y hMy hny
    exact ⟨hny, (le_abs_self _).trans hMy⟩
  have hPrange := PParabolic.Existence.Internal.LocalEnergy.Weak.Trace.interval_of_raw hac
    (hcU.isBounded.subset subset_closure) P hPV
    (fun x => (hξ01 x).1) (fun x => (hξ01 x).2) hboundU
  obtain ⟨hpr, hcross⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_entropy_densities_of_local h.toHasLocalEnergy
    hU hcU hUD hba hac hcT (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon_pos p.one_lt hp2).le hnonneg φ hφ hcφ hφ01
  have hmp := (MeasurePreserving.id (PParabolic.FunctionSpaces.spatialMeasure U)).prod
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving a c)
  have hpri := hmp.integrable_comp_of_integrable hpr
  have hcri := hmp.integrable_comp_of_integrable hcross
  have hwork : (fun τ : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
      (ξ x • (w τ).gradientLp x + (w τ).scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x)
        ∂PParabolic.FunctionSpaces.spatialMeasure U) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a c]
      (fun τ => ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) *
        ‖G (x,τ.val)‖ ^ p.val * φ x + PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) *
          inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure U) := by
    filter_upwards [hPV, hzG, hP.2.2.1, hwV] with τ hPv hzg hzv hwv
    apply integral_congr_ae
    filter_upwards [hPv, hzg, hzv, hwv, hwG τ, (w τ).toValueLp_ae hp]
      with x hpx hgx hzvx hwvx hwgx hwscalar
    rw [hwscalar] at hwvx
    rw [hwgx, hzvx, hpx, hgx, hwvx, hpx]
    exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.localized_entropy_flux_eq p hplateau (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) (G (x,τ.val)) x
  refine ⟨P, hPV, hPrange, hpri, hcri, ?_⟩
  intro s t hst
  have hid := hbal s t hst
  have hpint := hpri.integral_prod_right
  have hcint := hcri.integral_prod_right
  have hsplit : (fun τ : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x,
      PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) * ‖G (x,τ.val)‖ ^ p.val * φ x +
        PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) * inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure U) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a c]
      (fun τ => (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) *
          ‖G (x,τ.val)‖ ^ p.val * φ x ∂PParabolic.FunctionSpaces.spatialMeasure U) +
        ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) * inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure U) := by
    filter_upwards [hpri.prod_left_ae, hcri.prod_left_ae] with τ hτp hτc
    exact integral_add hτp hτc
  have heq : (∫ τ, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
      (ξ x • (w τ).gradientLp x + (w τ).scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x)
        ∂PParabolic.FunctionSpaces.spatialMeasure U) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      ∫ τ, ((∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) *
          ‖G (x,τ.val)‖ ^ p.val * φ x ∂PParabolic.FunctionSpaces.spatialMeasure U) +
        ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) * inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure U) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
    integral_congr_ae ((hwork.trans hsplit).filter_mono (ae_mono Measure.restrict_le_self))
  have hps : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x,
      PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) * ‖G (x,τ.val)‖ ^ p.val * φ x
        ∂PParabolic.FunctionSpaces.spatialMeasure U) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hpint.integrableOn
  have hcs : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x,
      PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) * inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure U) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hcint.integrableOn
  rw [hid, heq, integral_add hps hcs]
  ring

end Wiener.LocalEnergy.Entropy.Estimate
