/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.CappedEvolution
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.ConsumerWithMaps
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Set Wiener.Evolution
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ParametricXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
@[irreducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℝ) (u : d.X) (du : d.XStar) (U : ℝ → d.H) : Prop :=
  ContinuousOn U (Set.Icc 0 d.T) ∧
  U 0 = 0 ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
  (∀ (w : d.V) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
  (∀ v : d.X,
    (∫ t, du t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, (inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (Pmap u y - d.psiExtension y) * Pmap v y)
        ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * Pmap v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))

@[irreducible] private def c7ParamSource {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (du : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
    (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) ∧
      (∀ w : d.X,
        (∫ t, du.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
private theorem c7ParamSourceExists {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ u du U V G, c7ParamSource d epsilon u du U V G := by
  unfold c7ParamSource
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_capped_evolution d.dimension_pos d epsilon he
private theorem c7MapFive {A B C D E F : Type*}
    (P : A → B → C → D → E → Prop) (Q : A → B → F → Prop)
    (hs : ∃ a b c d e, P a b c d e)
    (hm : ∀ a b c d e, P a b c d e → ∃ f, Q a b f) : ∃ a b f, Q a b f := by
  obtain ⟨a,b,c,d,e,h⟩ := hs
  obtain ⟨f,hf⟩ := hm a b c d e h
  exact ⟨a,b,f,hf⟩
private theorem c7ParamMapper {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hPV : ∀ V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) → V = Pmap)
    (hGV : ∀ G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) → G = Gmap)
    (epsilon : ℝ) (he : 0 < epsilon)
    (u : d.X) (du : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
    (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : c7ParamSource d epsilon u du U V G) :
    ∃ Ureal, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData d Pmap Gmap epsilon u du Ureal := by
  unfold c7ParamSource at h
  obtain ⟨Ureal, _hSame, hd⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_consumer_data_with_maps d epsilon he u du U V G
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    Pmap Gmap (hPV V h.2.2.2.1) (hGV G h.2.2.2.2.1)
  refine ⟨Ureal, ?_⟩
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData
  exact hd
private theorem c7ParametricCore {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hPV : ∀ V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) → V = Pmap)
    (hGV : ∀ G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) → G = Gmap)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ u du U, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData d Pmap Gmap epsilon u du U := by
  exact c7MapFive (c7ParamSource d epsilon) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData d Pmap Gmap epsilon)
    (c7ParamSourceExists d epsilon he)
    (c7ParamMapper d Pmap Gmap hPV hGV epsilon he)
private theorem c7SectionMaps_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableEq E]
    (V W : d.X →L[ℝ] Lp E p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hVW : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, V u (x,t) = W u (x,t)) : V = W := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | V u y = W u y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (V u)).measurable
      (Lp.stronglyMeasurable (W u)).measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr (hVW u))
private theorem c7ValueMaps_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (V W : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hV : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      V u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hW : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x) :
    V = W := by
  apply c7SectionMaps_eq d V W
  intro u
  filter_upwards [hV u, hW u] with t hVt hWt
  filter_upwards [hVt, hWt] with x hx hy
  exact hx.trans hy.symm
private theorem c7GradientMaps_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G H : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (hH : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      H u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) : G = H := by
  apply c7SectionMaps_eq d G H
  intro u
  filter_upwards [hG u, hH u] with t hGt hHt
  filter_upwards [hGt, hHt] with x hx hy
  exact hx.trans hy.symm
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C7 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Pmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ∀ (epsilon : ℝ), 0 < epsilon →
      ∃ (u : d.X) (du : d.XStar) (U : ℝ → d.H),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData d Pmap Gmap epsilon u du U := by
  intro epsilon he
  have hPV : ∀ V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) → V = Pmap := by
    intro V hV
    exact Wiener.Resolutivity.Obstacle.c7ValueMaps_eq d V Pmap hV hP
  have hGV : ∀ G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) → G = Gmap := by
    intro G hGG
    exact Wiener.Resolutivity.Obstacle.c7GradientMaps_eq d G Gmap hGG hG
  exact Wiener.Resolutivity.Obstacle.c7ParametricCore d Pmap Gmap hPV hGV epsilon he
end Wiener.Resolutivity.Obstacle
end
