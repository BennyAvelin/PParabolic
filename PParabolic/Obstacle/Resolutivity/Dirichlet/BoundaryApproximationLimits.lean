/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Dirichlet.BoxUnion.SmoothBoundaryApproximation
import PParabolic.Dirichlet.BoxUnion.SmoothBoundaryApproximation.LinfinityCauchy
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.UniformBoundaryConvergence
import PParabolic.Supersolutions.Classes
import PParabolic.Comparison.Energy.BoxUnion.OrderedLiftComparison
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BarrierLiftComparison
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Unique
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence
public import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.UniformLimit
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.FluxBalance
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Nemytskii
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.FinalJointAE
import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
import PParabolic.FunctionSpaces.TimeDependent.SpaceTimeWeakSubsequence
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open Wiener.LocalEnergy.Weak
open Wiener.Resolutivity.Dirichlet
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

private def dd41_constantLifting {n : ℕ} {D : Set (PParabolic.Space n)}
    {a H : ℝ} (c : ℝ) : PParabolic.Existence.Replacement.SmoothLifting D a (a + H) where
  toFun := fun _ => c
  neighborhood := univ
  isOpen := isOpen_univ
  contains := subset_univ _
  smooth := contDiff_const.contDiffOn

private def dd41_zeroCorrectionSolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (c : ℝ) :
    PParabolic.BoxUnionEnergySolution p hD hDb hH (dd41_constantLifting (a := a) (H := H) c) where
  correction := fun _ => 0
  path := 0
  derivative := fun _ => 0
  correctionMemLp := memLp_const 0
  derivativeMemLp := memLp_const 0
  pathRep := by
    filter_upwards with t
    simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
  pathDerivative := ⟨by
    intro v φ hφ hcφ hsφ
    simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
  ⟩
  weakEquation := {
    graphMemLp := memLp_const 0
    derivativeMemLp := memLp_const 0
    test := by
      intro ψ hψ
      let F₀ := dd41_constantLifting (D := D) (a := a) (H := H) c
      have hgraph : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (0 : PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun _ => 0 := by
        change ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
          PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0
        exact Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      have hlift (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) (x : PParabolic.Space n) :
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F₀ x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0 := by
        change PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ (fun y : PParabolic.Space n => F₀.toFun (y, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)) x
            (Pi.single i 1)) = 0
        apply PiLp.ext
        intro i
        simp [F₀, dd41_constantLifting]
      have hgrad (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F₀ (fun _ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
            (0 : PParabolic.MixedGraph p hD)) t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
        filter_upwards [hgraph] with x hx
        change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (0 : PParabolic.MixedGraph p hD) x +
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F₀ x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0
        rw [hx, hlift t x]
        simp
      have hflux (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F₀ (fun _ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
            (0 : PParabolic.MixedGraph p hD)) t (ψ t) = 0 := by
        unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing
        apply integral_eq_zero_of_ae
        filter_upwards [hgrad t] with x hx
        rw [hx, PParabolic.Equation.Internal.pFlux_zero]
        simp
      have hforce (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F₀ t (ψ t) = 0 := by
        simp [F₀, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative, dd41_constantLifting]
      have hfluxFun : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F₀ (fun _ => (0 : PParabolic.MixedGraph p hD)) t
            (ψ t)) = fun _ => (0 : ℝ) := by
        funext t
        exact hflux t
      have hforceFun : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F₀ t (ψ t)) = fun _ => (0 : ℝ) := by
        funext t
        exact hforce t
      have hfluxInt : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F₀ (fun _ => (0 : PParabolic.MixedGraph p hD)) t
            (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) = 0 := by
        rw [hfluxFun]
        simp
      have hforceInt : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F₀ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) = 0 := by
        rw [hforceFun]
        simp
      refine ⟨by simp, ?_, ?_, ?_⟩
      · rw [hfluxFun]
        exact integrable_const (0 : ℝ)
      · rw [hforceFun]
        exact integrable_const (0 : ℝ)
      · change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            (0 : StrongDual ℝ (PParabolic.MixedGraph p hD)) (ψ t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) +
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F₀ (fun _ => (0 : PParabolic.MixedGraph p hD)) t
              (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F₀ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
        simp only [hfluxInt, hforceInt]
        simp
  }
  initialZero := by simp

private theorem dd41_jointCorrectionValue {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) {F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ,
      StronglyMeasurable U ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (S.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => U (x,t) := by
  let u : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)
  have hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).continuous.comp_aestronglyMeasurable
      S.correctionMemLp.aestronglyMeasurable
  obtain ⟨U, _G, hU, _hG, hsections, _hmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives
      p hD a (a + H) u hu
  refine ⟨U, hU, ?_⟩
  filter_upwards [hsections, S.pathRep] with t ht hpath
  have hgraph : ((u t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (S.correction t) : PParabolic.Space n → ℝ) := by
    change ((S.correction t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (S.correction t).val.snd
    exact (S.correction t).property
  exact (Lp.ext_iff.mp hpath).symm.trans (hgraph.symm.trans ht.1)

private theorem dd41_jointRepresentatives_unique {n : ℕ} {D : Set (PParabolic.Space n)}
    {a H : ℝ} (hDb : Bornology.IsBounded D)
    (U V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ)
    (hU : StronglyMeasurable U) (hV : StronglyMeasurable V)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hWU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (W.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t))
    (hWV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (W.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t)) :
    U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)] V := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U (x,t) = V (x,t) := by
    filter_upwards [hWU, hWV] with t hu hv
    filter_upwards [hu, hv] with x hx hy
    exact hx.symm.trans hy
  have hmeas : MeasurableSet {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) | U z = V z} :=
    measurableSet_eq_fun hU.measurable hV.measurable
  have hprod := (Measure.ae_prod_iff_ae_ae hmeas).2
    ((Measure.ae_ae_comm hmeas).2 hsections)
  exact hprod

private def dd41_smoothLifting {n : ℕ} {D : Set (PParabolic.Space n)}
    {a H : ℝ} (F : PParabolic.Space n × ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    PParabolic.Existence.Replacement.SmoothLifting D a (a + H) where
  toFun := F
  neighborhood := univ
  isOpen := isOpen_univ
  contains := subset_univ _
  smooth := hF.contDiffOn

private theorem dd41_energyOrder_bound {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (T : PParabolic.BoxUnionEnergySolution p hD hDb hH G)
    (U V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ)
    (hUsm : StronglyMeasurable U) (hVsm : StronglyMeasurable V)
    (hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (S.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t))
    (hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (T.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t))
    (k : ℝ)
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      F.toFun (x,t.val) ≤ G.toFun (x,t.val) + k)
    (hinitial : ∀ x ∈ D, F.toFun (x,a) ≤ G.toFun (x,a) + k)
    (hboundaryRev : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      G.toFun (x,t.val) ≤ F.toFun (x,t.val) + k)
    (hinitialRev : ∀ x ∈ D, G.toFun (x,a) ≤ F.toFun (x,a) + k) :
    ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H),
      |U z + F.toFun (z.1,z.2.val) - (V z + G.toFun (z.1,z.2.val))| ≤ k := by
  obtain ⟨U₁,V₁,hU₁sm,hV₁sm,hU₁rep,hV₁rep,hord₁,_hess₁⟩ :=
    PParabolic.energySolution_order hn p hD hDb hH S T k hboundary hinitial
  have hU₁ : U₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)] U :=
    dd41_jointRepresentatives_unique hDb U₁ U hU₁sm hUsm S.path hU₁rep hUrep
  have hV₁ : V₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)] V :=
    dd41_jointRepresentatives_unique hDb V₁ V hV₁sm hVsm T.path hV₁rep hVrep
  have hforward : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H),
      U z + F.toFun (z.1,z.2.val) ≤ V z + G.toFun (z.1,z.2.val) + k := by
    filter_upwards [hord₁,hU₁,hV₁] with z hz hu hv
    change U₁ z + F.toFun (z.1,z.2.val) ≤
      V₁ z + G.toFun (z.1,z.2.val) + k at hz
    rw [hu,hv] at hz
    exact hz
  obtain ⟨U₂,V₂,hU₂sm,hV₂sm,hU₂rep,hV₂rep,hord₂,_hess₂⟩ :=
    PParabolic.energySolution_order hn p hD hDb hH T S k hboundaryRev hinitialRev
  have hU₂ : U₂ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)] V :=
    dd41_jointRepresentatives_unique hDb U₂ V hU₂sm hVsm T.path hU₂rep hVrep
  have hV₂ : V₂ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)] U :=
    dd41_jointRepresentatives_unique hDb V₂ U hV₂sm hUsm S.path hV₂rep hUrep
  have hreverse : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H),
      V z + G.toFun (z.1,z.2.val) ≤ U z + F.toFun (z.1,z.2.val) + k := by
    filter_upwards [hord₂,hU₂,hV₂] with z hz hv hu
    change U₂ z + G.toFun (z.1,z.2.val) ≤
      V₂ z + F.toFun (z.1,z.2.val) + k at hz
    rw [hv,hu] at hz
    exact hz
  filter_upwards [hforward,hreverse] with z h₁ h₂
  rw [abs_le]
  constructor <;> linarith

private theorem dd41_lpnorm_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f ∞ μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, |f x| ≤ C) :
    ‖MemLp.toLp f hf‖ ≤ C := by
  have hnorm : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    filter_upwards [hbound] with x hx
    simpa only [Real.norm_eq_abs] using hx
  have he : eLpNorm f (⊤ : ℝ≥0∞) μ ≤ ENNReal.ofReal C := by
    calc
      eLpNorm f (⊤ : ℝ≥0∞) μ ≤
          μ Set.univ ^ (⊤ : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C :=
        eLpNorm_le_of_ae_bound (p := ⊤) hf.aestronglyMeasurable hnorm
      _ = ENNReal.ofReal C := by
        simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]
  calc
    ‖MemLp.toLp f hf‖ = (eLpNorm f (⊤ : ℝ≥0∞) μ).toReal := Lp.norm_toLp f hf
    _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    _ = C := ENNReal.toReal_ofReal hC

/-- The source-class Lp package for the fixed, qualitatively convergent smooth-approximation family. -/

private theorem rn159h_linf_package
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b δ : ℝ}
    (hab : a < b) (hδ : 0 < δ)
    (E₁ : C(PParabolic.Space n × ℝ, ℝ))
    (F : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (L : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+δ)))
    (hLtoF : ∀ j, (L j).toFun = F j)
    (hDD12 : ∀ j, ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb
        (by nlinarith [hab,hδ]) (L j),
      ∀ S' : PParabolic.BoxUnionEnergySolution p hD hDb
        (by nlinarith [hab,hδ]) (L j),
        S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+δ))] S.correction ∧
          S'.path = S.path)
    (hFuniform : TendstoUniformlyOn F E₁ atTop
      (closure D ×ˢ Icc a (b + δ) : Set (PParabolic.Space n × ℝ))) :
    let Pδ : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b + δ))
    TendstoUniformlyOn F E₁ atTop
      (closure D ×ˢ Icc a (b + δ) : Set (PParabolic.Space n × ℝ)) ∧
    (∃ hPδcompact : IsCompact Pδ,
      letI : CompactSpace Pδ := isCompact_iff_compactSpace.mp hPδcompact
        ∃ (Δ : ℕ → ℕ → C({z : PParabolic.Space n × ℝ // z ∈
          (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b + δ))}, ℝ)),
          (∀ j k z, Δ j k z = F j z - F k z) ∧
          ∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb
              (by nlinarith [hab,hδ]) (L j),
            (∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb
              (by nlinarith [hab,hδ]) (L j)),
              S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+δ))] (S j).correction ∧
                S'.path = (S j).path) ∧
          ∃ (u : ℕ → Lp ℝ (⊤ : ℝ≥0∞)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + ((b-a)+δ)))),
            (∀ j,
              (∃ (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+δ)) → ℝ)
                (_hVsm : StronglyMeasurable V)
                (_hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+δ)),
                  ((S j).path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                    fun x => V (x,t)),
                ∃ hVmem : MemLp
                  (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+δ)) =>
                    V z + F j (z.1,z.2.val))
                  (⊤ : ℝ≥0∞) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + ((b-a)+δ))),
                  u j = MemLp.toLp
                    (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+δ)) =>
                      V z + F j (z.1,z.2.val)) hVmem) ∧
              (∀ (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+δ)) → ℝ)
                (_hVsm : StronglyMeasurable V)
                (_hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+δ)),
                  ((S j).path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                    fun x => V (x,t)),
                ∃ hVmem : MemLp
                  (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+δ)) =>
                    V z + F j (z.1,z.2.val))
                  (⊤ : ℝ≥0∞) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + ((b-a)+δ))),
                  u j = MemLp.toLp
                    (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+δ)) =>
                      V z + F j (z.1,z.2.val)) hVmem)) ∧
            (a + ((b-a)+δ) = b + δ) ∧
            (∀ j, (S j).path (⟨a, ⟨le_rfl, le_of_lt (by nlinarith [hab,hδ])⟩⟩ :
              PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b-a)+δ))) = 0) ∧
            (∀ j k, ‖u j - u k‖ ≤ ‖Δ j k‖) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k, N ≤ j → N ≤ k → ‖Δ j k‖ < ε) ∧
            Tendsto (fun jk : ℕ × ℕ => ‖Δ jk.1 jk.2‖)
              (atTop ×ˢ atTop) (𝓝 0) ∧
            CauchySeq u ∧ ∃ uLimit, Tendsto u atTop (𝓝 uLimit)) := by
  classical
  let Pδ : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b + δ))
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (b + δ)
  let H : ℝ := (b-a)+δ
  have hH : 0 < H := by dsimp [H]; linarith
  have hEndpoint : a + H = b + δ := by dsimp [H]; ring
  have hfront : IsCompact (frontier D) :=
    hDb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hPδcompact : IsCompact Pδ := by
    dsimp [Pδ]
    exact (hDb.isCompact_closure.prod isCompact_singleton).union
      (hfront.prod isCompact_Icc)
  refine ⟨hFuniform, ?_⟩
  refine ⟨hPδcompact, ?_⟩
  let compactSpacePδ : CompactSpace Pδ := isCompact_iff_compactSpace.mp hPδcompact
  have hPδK : Pδ ⊆ K := by
    intro z hz
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨hx,ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [ht']
      exact ⟨le_rfl, le_of_lt (by linarith [hab,hδ])⟩
    · rcases hlateral with ⟨hx,ht⟩
      exact ⟨frontier_subset_closure hx, ht⟩
  let lifts : ∀ j, PParabolic.Existence.Replacement.SmoothLifting D a (a + H) := fun j => L j
  have hL : ∀ j, (lifts j).toFun = F j := hLtoF
  let S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb hH (lifts j) := fun j =>
    Classical.choose (hDD12 j)
  have hSunique : ∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb hH (lifts j)),
      S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)] (S j).correction ∧
        S'.path = (S j).path := by
    intro j S'
    exact Classical.choose_spec (hDD12 j) S'

  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)
  let Δ : ℕ → ℕ → C(Pδ, ℝ) := fun j k =>
    ⟨fun z => F j z - F k z,
      ((hF j).continuous.sub (hF k).continuous).comp continuous_subtype_val⟩
  have hΔpoint (j k : ℕ) (z : Pδ) :
      |F j z - F k z| ≤ ‖Δ j k‖ := by
    have h := ContinuousMap.norm_coe_le_norm (Δ j k) z
    simpa [Δ, Real.norm_eq_abs] using h
  let U : ∀ j, PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ := fun j =>
    Classical.choose (dd41_jointCorrectionValue p hD hDb hH (S j))
  have hUsm : ∀ j, StronglyMeasurable (U j) := by
    intro j
    exact (Classical.choose_spec (dd41_jointCorrectionValue p hD hDb hH (S j))).1
  have hUrep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      ((S j).path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => U j (x,t) := by
    intro j
    exact (Classical.choose_spec (dd41_jointCorrectionValue p hD hDb hH (S j))).2
  let S₀ : PParabolic.BoxUnionEnergySolution p hD hDb hH
      (dd41_constantLifting (D := D) (a := a) (H := H) 0) :=
    dd41_zeroCorrectionSolution p hD hDb hH 0
  let U₀ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ :=
    Classical.choose (dd41_jointCorrectionValue p hD hDb hH S₀)
  have hU₀sm : StronglyMeasurable U₀ :=
    (Classical.choose_spec (dd41_jointCorrectionValue p hD hDb hH S₀)).1
  have hU₀rep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (S₀.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => U₀ (x,t) :=
    (Classical.choose_spec (dd41_jointCorrectionValue p hD hDb hH S₀)).2
  have hzeroRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (S₀.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (0 : ℝ) := by
    filter_upwards with t
    change ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (0 : ℝ)
    exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  have hU₀zero : U₀ =ᵐ[μ] fun _ => (0 : ℝ) :=
    dd41_jointRepresentatives_unique hDb U₀ (fun _ => (0 : ℝ)) hU₀sm
      stronglyMeasurable_const S₀.path hU₀rep hzeroRep
  let Cj (j : ℕ) : C(Pδ, ℝ) :=
    ⟨fun z => F j z, (hF j).continuous.comp continuous_subtype_val⟩
  have hCjpoint (j : ℕ) (z : Pδ) : |F j z| ≤ ‖Cj j‖ := by
    have h := ContinuousMap.norm_coe_le_norm (Cj j) z
    simpa [Cj, Real.norm_eq_abs] using h
  have hboundary (j k : ℕ) : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ x ∈ frontier D, (lifts j).toFun (x,t.val) ≤
        (lifts k).toFun (x,t.val) + ‖Δ j k‖ := by
    intro t x hx
    have ht : t.val ∈ Icc a (b + δ) := by
      constructor
      · exact t.property.1
      · simpa [hEndpoint] using t.property.2
    have hz : (x,t.val) ∈ Pδ := Or.inr ⟨hx,ht⟩
    have h := hΔpoint j k ⟨(x,t.val),hz⟩
    rw [hL j, hL k]
    change F j (x,t.val) ≤ F k (x,t.val) + ‖Δ j k‖
    have habs := le_abs_self (F j (x,t.val) - F k (x,t.val))
    linarith
  have hinitial (j k : ℕ) : ∀ x ∈ D,
      (lifts j).toFun (x,a) ≤ (lifts k).toFun (x,a) + ‖Δ j k‖ := by
    intro x hx
    have hz : (x,a) ∈ Pδ := Or.inl ⟨subset_closure hx, by simp⟩
    have h := hΔpoint j k ⟨(x,a),hz⟩
    rw [hL j, hL k]
    change F j (x,a) ≤ F k (x,a) + ‖Δ j k‖
    have habs := le_abs_self (F j (x,a) - F k (x,a))
    linarith
  have hboundaryRev (j k : ℕ) : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ x ∈ frontier D, (lifts k).toFun (x,t.val) ≤
        (lifts j).toFun (x,t.val) + ‖Δ j k‖ := by
    intro t x hx
    have ht : t.val ∈ Icc a (b + δ) := by
      constructor
      · exact t.property.1
      · simpa [hEndpoint] using t.property.2
    have hz : (x,t.val) ∈ Pδ := Or.inr ⟨hx,ht⟩
    have h := hΔpoint j k ⟨(x,t.val),hz⟩
    rw [hL k, hL j]
    change F k (x,t.val) ≤ F j (x,t.val) + ‖Δ j k‖
    have habs := neg_le_abs (F j (x,t.val) - F k (x,t.val))
    linarith
  have hinitialRev (j k : ℕ) : ∀ x ∈ D,
      (lifts k).toFun (x,a) ≤ (lifts j).toFun (x,a) + ‖Δ j k‖ := by
    intro x hx
    have hz : (x,a) ∈ Pδ := Or.inl ⟨subset_closure hx, by simp⟩
    have h := hΔpoint j k ⟨(x,a),hz⟩
    rw [hL k, hL j]
    change F k (x,a) ≤ F j (x,a) + ‖Δ j k‖
    have habs := neg_le_abs (F j (x,a) - F k (x,a))
    linarith
  have hboundary0 (j : ℕ) : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ x ∈ frontier D, (lifts j).toFun (x,t.val) ≤
        (dd41_constantLifting (D := D) (a := a) (H := H) 0).toFun (x,t.val) +
          ‖Cj j‖ := by
    intro t x hx
    have ht : t.val ∈ Icc a (b + δ) := by
      constructor
      · exact t.property.1
      · simpa [hEndpoint] using t.property.2
    have hz : (x,t.val) ∈ Pδ := Or.inr ⟨hx,ht⟩
    have habs : |F j (x,t.val)| ≤ ‖Cj j‖ := by
      simpa using hCjpoint j ⟨(x,t.val),hz⟩
    rw [hL j]
    change F j (x,t.val) ≤ 0 + ‖Cj j‖
    simpa only [zero_add] using (le_abs_self (F j (x,t.val))).trans habs
  have hinitial0 (j : ℕ) : ∀ x ∈ D,
      (lifts j).toFun (x,a) ≤
        (dd41_constantLifting (D := D) (a := a) (H := H) 0).toFun (x,a) +
          ‖Cj j‖ := by
    intro x hx
    have hz : (x,a) ∈ Pδ := Or.inl ⟨subset_closure hx, by simp⟩
    have habs : |F j (x,a)| ≤ ‖Cj j‖ := by
      simpa using hCjpoint j ⟨(x,a),hz⟩
    rw [hL j]
    change F j (x,a) ≤ 0 + ‖Cj j‖
    simpa only [zero_add] using (le_abs_self (F j (x,a))).trans habs
  have hboundary0Rev (j : ℕ) : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ x ∈ frontier D,
        (dd41_constantLifting (D := D) (a := a) (H := H) 0).toFun (x,t.val) ≤
          (lifts j).toFun (x,t.val) + ‖Cj j‖ := by
    intro t x hx
    have ht : t.val ∈ Icc a (b + δ) := by
      constructor
      · exact t.property.1
      · simpa [hEndpoint] using t.property.2
    have hz : (x,t.val) ∈ Pδ := Or.inr ⟨hx,ht⟩
    have habs := hCjpoint j ⟨(x,t.val),hz⟩
    rw [hL j]
    change 0 ≤ F j (x,t.val) + ‖Cj j‖
    linarith [neg_le_abs (F j (x,t.val))]
  have hinitial0Rev (j : ℕ) : ∀ x ∈ D,
      (dd41_constantLifting (D := D) (a := a) (H := H) 0).toFun (x,a) ≤
        (lifts j).toFun (x,a) + ‖Cj j‖ := by
    intro x hx
    have hz : (x,a) ∈ Pδ := Or.inl ⟨subset_closure hx, by simp⟩
    have habs := hCjpoint j ⟨(x,a),hz⟩
    rw [hL j]
    change 0 ≤ F j (x,a) + ‖Cj j‖
    linarith [neg_le_abs (F j (x,a))]
  have horder (j k : ℕ) :
      ∀ᵐ z ∂μ, |U j z + F j (z.1,z.2.val) -
        (U k z + F k (z.1,z.2.val))| ≤ ‖Δ j k‖ := by
    have htmp := dd41_energyOrder_bound hn p hD hDb hH (F := lifts j) (G := lifts k)
      (S j) (S k) (U j) (U k) (hUsm j) (hUsm k) (hUrep j) (hUrep k)
      ‖Δ j k‖ (hboundary j k) (hinitial j k)
      (hboundaryRev j k) (hinitialRev j k)
    filter_upwards [htmp] with z hz
    simpa only [hL j, hL k] using hz
  let uFun (j : ℕ) : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ := fun z =>
    U j z + F j (z.1,z.2.val)
  have hcoord : Continuous (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
      (z.1,z.2.val)) := continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)
  have hFsm (j : ℕ) : StronglyMeasurable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
      F j (z.1,z.2.val)) := ((hF j).continuous.comp hcoord).stronglyMeasurable
  have hufsm (j : ℕ) : StronglyMeasurable (uFun j) := by
    exact (hUsm j).add (hFsm j)
  have horder0 (j : ℕ) : ∀ᵐ z ∂μ, |uFun j z - (U₀ z + 0)| ≤ ‖Cj j‖ := by
    have htmp := dd41_energyOrder_bound hn p hD hDb hH (F := lifts j)
        (G := dd41_constantLifting (D := D) (a := a) (H := H) 0)
        (S j) S₀ (U j) U₀ (hUsm j) hU₀sm (hUrep j) hU₀rep ‖Cj j‖
        (hboundary0 j) (hinitial0 j) (hboundary0Rev j) (hinitial0Rev j)
    filter_upwards [htmp] with z hz
    simpa only [uFun, hL j, dd41_constantLifting] using hz
  have hbound (j : ℕ) : ∀ᵐ z ∂μ, |uFun j z| ≤ ‖Cj j‖ := by
    filter_upwards [horder0 j,hU₀zero] with z hz hz0
    have hz' : |uFun j z - 0| ≤ ‖Cj j‖ := by
      simpa only [hz0, add_zero] using hz
    simpa only [uFun, sub_zero] using hz'
  let hμfinite : IsFiniteMeasure μ := PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hDb a (a + H)
  have hMem : ∀ j, MemLp (uFun j) (⊤ : ℝ≥0∞) μ := by
    intro j
    exact @MemLp.of_bound _ ℝ _ (⊤ : ℝ≥0∞) μ inferInstance hμfinite
      (uFun j) (hufsm j).aestronglyMeasurable ‖Cj j‖ (by
      filter_upwards [hbound j] with z hz
      simpa only [Real.norm_eq_abs] using hz)
  let u : ℕ → Lp ℝ (⊤ : ℝ≥0∞) μ := fun j => MemLp.toLp (uFun j) (hMem j)
  have hrepIndependent : ∀ j (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ)
      (hVsm : StronglyMeasurable V)
      (hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        ((S j).path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => V (x,t)),
      U j =ᵐ[μ] V := by
    intro j V hVsm hVrep
    exact dd41_jointRepresentatives_unique hDb (U j) V (hUsm j) hVsm
      (S j).path (hUrep j) hVrep
  have hClass : ∀ j,
      (∃ (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ)
        (_hVsm : StronglyMeasurable V)
        (_hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          ((S j).path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => V (x,t)),
        ∃ hVmem : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
          V z + F j (z.1,z.2.val)) (⊤ : ℝ≥0∞) μ,
          u j = MemLp.toLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
            V z + F j (z.1,z.2.val)) hVmem) ∧
      (∀ (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ)
      (hVsm : StronglyMeasurable V)
      (hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        ((S j).path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => V (x,t)),
      ∃ hVmem : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
        V z + F j (z.1,z.2.val)) (⊤ : ℝ≥0∞) μ,
        u j = MemLp.toLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
          V z + F j (z.1,z.2.val)) hVmem) := by
    intro j
    constructor
    · exact ⟨U j, hUsm j, hUrep j, hMem j, rfl⟩
    · intro V hVsm hVrep
      have hVU := hrepIndependent j V hVsm hVrep
      let VFun : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ := fun z =>
        V z + F j (z.1,z.2.val)
      have hVFunSm : StronglyMeasurable VFun := by
        exact hVsm.add (hFsm j)
      have hVBound : ∀ᵐ z ∂μ, |VFun z| ≤ ‖Cj j‖ := by
        filter_upwards [hbound j,hVU] with z hboundz hrepz
        change |U j z + F j (z.1,z.2.val)| ≤ ‖Cj j‖ at hboundz
        have hpoint : |V z + F j (z.1,z.2.val)| ≤ ‖Cj j‖ := by
          simpa only [hrepz] using hboundz
        simpa only [VFun] using hpoint
      let hVmem : MemLp VFun (⊤ : ℝ≥0∞) μ :=
        @MemLp.of_bound _ ℝ _ (⊤ : ℝ≥0∞) μ inferInstance hμfinite
          VFun hVFunSm.aestronglyMeasurable ‖Cj j‖ (by
            filter_upwards [hVBound] with z hz
            simpa only [Real.norm_eq_abs] using hz)
      refine ⟨hVmem, ?_⟩
      apply Lp.ext
      filter_upwards [(hMem j).coeFn_toLp, hVmem.coeFn_toLp, hVU] with z hu hv hUV
      change (MemLp.toLp (uFun j) (hMem j) : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ) z = _ at hu
      change (MemLp.toLp VFun hVmem : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ) z = _ at hv
      change U j z = V z at hUV
      dsimp [uFun, VFun] at hu hv ⊢
      rw [hu, hUV, hv]
  have hLpcontract (j k : ℕ) : ‖u j - u k‖ ≤ ‖Δ j k‖ := by
    have hdiffMem : MemLp (uFun j - uFun k) (⊤ : ℝ≥0∞) μ :=
      (hMem j).sub (hMem k)
    have hdiffBound : ∀ᵐ z ∂μ, |uFun j z - uFun k z| ≤ ‖Δ j k‖ := by
      simpa only [uFun] using horder j k
    have hnorm := dd41_lpnorm_bound μ (uFun j - uFun k) hdiffMem
      ‖Δ j k‖ (norm_nonneg _) hdiffBound
    calc
      ‖u j - u k‖ = ‖MemLp.toLp (uFun j - uFun k) hdiffMem‖ := by
        rw [← MemLp.toLp_sub (hMem j) (hMem k)]
      _ ≤ ‖Δ j k‖ := hnorm
  have hRHSsmall : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ j k, N ≤ j → N ≤ k → ‖Δ j k‖ < ε := by
    intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hFuniform) (ε / 4) hε4)
    refine ⟨N,?_⟩
    intro j k hj hk
    have hnorm : ‖Δ j k‖ ≤ ε / 2 := by
      apply (ContinuousMap.norm_le (Δ j k) (by positivity)).2
      intro z
      change ‖F j z - F k z‖ ≤ ε / 2
      rw [Real.norm_eq_abs]
      have hzK : (z : PParabolic.Space n × ℝ) ∈ K := hPδK z.property
      have hjerr : |F j z - E₁ z| < ε / 4 := by
        have h := hN j hj z hzK
        rw [Real.dist_eq] at h
        simpa only [abs_sub_comm] using h
      have hkerr : |E₁ z - F k z| < ε / 4 := by
        have h := hN k hk z hzK
        rw [Real.dist_eq] at h
        exact h
      calc
        |F j z - F k z| ≤ |F j z - E₁ z| + |E₁ z - F k z| := abs_sub_le _ _ _
        _ ≤ ε / 2 := by linarith
    exact lt_of_le_of_lt hnorm (by linarith)
  have hCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hRHSsmall ε hε
    refine ⟨N,?_⟩
    intro j hj k hk
    exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using hLpcontract j k)
      (hN j k hj hk)
  obtain ⟨uLimit,huLimit⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hDeltaTendsto : Tendsto (fun jk : ℕ × ℕ => ‖Δ jk.1 jk.2‖)
      (atTop ×ˢ atTop) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨J,hJ⟩ := hRHSsmall ε hε
    have hIci : Set.Ici J ∈ atTop := by
      exact Filter.eventually_atTop.2 ⟨J,fun j hj => hj⟩
    have hProd := Filter.prod_mem_prod hIci hIci
    filter_upwards [hProd] with jk hjk
    have hNN : 0 ≤ ‖Δ jk.1 jk.2‖ := norm_nonneg _
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hNN] using
      hJ jk.1 jk.2 hjk.1 hjk.2
  refine ⟨Δ, ?_⟩
  constructor
  · intro j k z
    rfl
  · refine ⟨S, hSunique, ?_⟩
    refine ⟨u, hClass, hEndpoint, ?_⟩
    refine ⟨(fun j => (S j).initialZero), hLpcontract, hRHSsmall,
      hDeltaTendsto, hCauchy, ?_⟩
    exact ⟨uLimit, huLimit⟩



private theorem rn159h_parent_lp_package
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (Pδ : Set (PParabolic.Space n × ℝ)) [CompactSpace Pδ]
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)))
    (G : ℕ → PParabolic.Space n × ℝ → ℝ)
    (Δsrc Δ : ℕ → ℕ → C({z : PParabolic.Space n × ℝ // z ∈ Pδ}, ℝ))
    (hΔ : ∀ j k, Δsrc j k = Δ j k)
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j))
    (uLp : ℕ → Lp ℝ (⊤ : ℝ≥0∞)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + ((b-a)+1))))
    (hClass : ∀ j,
      ∃ (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+1)) → ℝ)
        (_hVsm : StronglyMeasurable V)
        (_hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
          (S j).path.interior t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t)),
        ∃ hVmem : MemLp
          (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+1)) =>
            V z + G j (z.1,z.2.val)) (⊤ : ℝ≥0∞)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + ((b-a)+1))),
          uLp j = MemLp.toLp
            (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+1)) =>
              V z + G j (z.1,z.2.val)) hVmem)
    (hContract : ∀ j k, ‖uLp j - uLp k‖ ≤ ‖Δsrc j k‖)
    (hDeltaTendsto : Tendsto (fun jk : ℕ × ℕ => ‖Δsrc jk.1 jk.2‖)
      (atTop ×ˢ atTop) (𝓝 0))
    (hLimit : ∃ uLpLimit, Tendsto uLp atTop (𝓝 uLpLimit)) :
    ∃ uLp : ℕ → Lp ℝ (⊤ : ℝ≥0∞)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + ((b-a)+1))),
      (∀ j,
        ∃ (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+1)) → ℝ)
          (_hVsm : StronglyMeasurable V)
          (_hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
            (S j).path.interior t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t)),
          ∃ hVmem : MemLp
            (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+1)) =>
              V z + G j (z.1,z.2.val)) (⊤ : ℝ≥0∞)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + ((b-a)+1))),
            uLp j = MemLp.toLp
              (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + ((b-a)+1)) =>
                V z + G j (z.1,z.2.val)) hVmem) ∧
      (∀ j k, ‖uLp j - uLp k‖ ≤ ‖Δ j k‖) ∧
      Tendsto (fun jk : ℕ × ℕ => ‖Δ jk.1 jk.2‖)
        (atTop ×ˢ atTop) (𝓝 0) ∧
      ∃ uLpLimit, Tendsto uLp atTop (𝓝 uLpLimit) :=
  ⟨uLp, hClass,
    (by
      intro j k
      rw [← hΔ j k]
      exact hContract j k),
    (by
      have hfun :
          (fun jk : ℕ × ℕ => ‖Δ jk.1 jk.2‖) =
            (fun jk : ℕ × ℕ => ‖Δsrc jk.1 jk.2‖) := by
        funext jk
        rw [← hΔ jk.1 jk.2]
      rw [hfun]
      exact hDeltaTendsto),
    hLimit⟩

/-- Transfer the uniform-limit conclusion to the selected smooth-approximation
   family, including its solution and continuous representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd4_parent_composition
    {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (f : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b} → ℝ)
    (hf : Continuous f) :
    ∃ e : PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)),
      Continuous e ∧
      (∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}, e z = f z) ∧
      ∃ _hGsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j),
        (∀ j, (F j).toFun = G j) ∧
        TendstoUniformlyOn G e atTop (closure D ×ˢ Icc a (b + 1)) ∧
        TendstoUniformlyOn G e atTop
          (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))) ∧
        (∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
      ∃ u v w : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ uLimit : PParabolic.Space n × ℝ → ℝ,
        (∀ j,
          PParabolic.IsWeakSolution p (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) (u j) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
          ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
          v j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] (u j) ∧
          (∀ q : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
            q =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] (u j) →
            ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v j z = q z) ∧
          (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w j z = (F j).toFun z) ∧
          ContinuousOn (w j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
          (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
            z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w j z = v j z)) ∧
        (∀ j k, essSup (fun z : PParabolic.Space n × ℝ =>
            ((|u j z - u k z| : ℝ) : EReal))
            (volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))) ≤
          ((sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
            PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))) : ℝ) : EReal)) ∧
        (∀ j k z, z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b →
          |w j z - w k z| ≤
            sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
              PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)))) ∧
        (∀ j k z, z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b →
          |w j z - w k z| ≤
            sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
              PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j k, J ≤ j → J ≤ k →
          ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)),
            |(F j).toFun z - (F k).toFun z| < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j k, J ≤ j → J ≤ k →
          ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b, |w j z - w k z| < ε) ∧
        ContinuousOn uLimit (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        TendstoUniformlyOn w uLimit atTop (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        (∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}, uLimit z = f z) ∧
        (∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j)),
          S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1))] (S j).correction ∧
            S'.path = (S j).path) ∧
        (∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j)),
          ∃ u₀ v₀ w₀ : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSolution p
              (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) u₀ ∧
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
              (fun x => u₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                fun x => S'.path.interior t x + (F j).toFun (x,t.val)) ∧
            ContinuousOn v₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
            v₀ =ᵐ[volume.restrict
              (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ ∧
            (∀ q : PParabolic.Space n × ℝ → ℝ,
              ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
              q =ᵐ[volume.restrict
                (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ →
              ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v₀ z = q z) ∧
            (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w₀ z = (F j).toFun z) ∧
            ContinuousOn w₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
            (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
              z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w₀ z = v₀ z))) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd42_parent_uniform_boundary_convergence hn p lo hi
    hnondeg hfaces D hDbox hD hDb a b hab f hf

end Wiener.Resolutivity.Dirichlet
end
