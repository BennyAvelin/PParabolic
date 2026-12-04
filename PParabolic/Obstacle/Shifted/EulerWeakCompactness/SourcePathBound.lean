/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformPenaltyEstimates
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ApproximateEquationTransport
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c11C10DerivativeToC3 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (du : d.XStar)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du := by
  intro v φ hφ hc hs
  have hGiven := hderiv v φ hφ hc hs
  have hInt : (∫ t, inner ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
      deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u] with t ht
    exact congrArg (fun z : d.H => inner ℝ z
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t) ht
  exact hGiven.trans (congrArg Neg.neg hInt)

private theorem c11C10FirstTermLe (a b c d e C : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a + b + c + d + e ≤ C) : a ≤ C := by
  calc
    a ≤ a + b := le_add_of_nonneg_right hb
    _ ≤ a + b + c := le_add_of_nonneg_right hc
    _ ≤ a + b + c + d := le_add_of_nonneg_right hd
    _ ≤ a + b + c + d + e := le_add_of_nonneg_right he
    _ ≤ C := h

/-- Assuming `hPsections` and `hGsections`, one nonnegative constant bounds every
path satisfying the stated source identities, uniformly for `0 < epsilon ≤ 1`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_c10_parent_path_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Pmap : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hPsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Pmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hGsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
      ∀ (u : d.X) (du : d.XStar) (U : ℝ → d.H),
      ContinuousOn U (Set.Icc 0 d.T) → U 0 = 0 →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) →
      (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) →
      (∀ v : d.X,
        (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (Pmap u y - d.psiExtension y) * Pmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, d.q y * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t.val‖ ≤ C := by
  let c11ParentXModule : Module ℝ d.X :=
    @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
  let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  let F := Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  have hC5spec := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  have hFspec := Classical.choose_spec hC5spec.2.2.2
  have hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
    have hres := hC5spec.2.2.1
    change h =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    filter_upwards [hres] with y hy
    exact hy
  have hParent := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_uniform_penalty_estimates d
  let C : ℝ := Classical.choose hParent
  have hC0 : 0 ≤ C := (Classical.choose_spec hParent).1
  have hAll := (Classical.choose_spec hParent).2
  refine ⟨C, hC0, ?_⟩
  intro epsilon he he1 u du U hUcont hUzero hUae hderiv hEquation
  let Uc : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    ⟨fun t => U t.val, (continuousOn_iff_continuous_domRestrict).mp hUcont⟩
  have hUc0 : Uc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := hUzero
  have hUrep : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
      ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun r => if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
        Uc (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0) := by
    filter_upwards [hUae, ae_restrict_mem measurableSet_Ioo] with r hu hr
    have hIf : (if ht : r ∈ Set.Ioo (0 : ℝ) d.T then
        Uc (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, ht⟩) else 0) = U r := dif_pos hr
    exact hu.symm.trans hIf.symm
  have hDerivative : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du :=
    Wiener.Resolutivity.Obstacle.c11C10DerivativeToC3 d u du hderiv
  have hParentEquation := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_c10_equation_to_parent d epsilon he h
    F.toLinearMap.toFun Pmap Gmap
    hFspec.1 hPsections hGsections hcoeff u du hEquation
  have hEstimate := hAll epsilon he he1 u du Uc hUc0 hUrep
    hDerivative hParentEquation
  let mu : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Classical.choose hEstimate
  have hSum := (Classical.choose_spec hEstimate).2
  have hPathBound : ‖Uc‖ ≤ C := Wiener.Resolutivity.Obstacle.c11C10FirstTermLe
    ‖Uc‖ ‖u‖ ‖du‖ ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ‖mu‖ C
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hSum
  intro t
  have heval : ‖Uc t‖ ≤ ‖Uc‖ :=
    (ContinuousMap.norm_le Uc (norm_nonneg Uc)).mp le_rfl t
  exact heval.trans hPathBound

end Wiener.Resolutivity.Obstacle
end
