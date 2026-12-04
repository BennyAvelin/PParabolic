/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxDual
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.WeakAdapter
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersXNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersXNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersValueMeasurableSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MeasurableSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := borel _

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersValueBorelSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    BorelSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := ⟨rfl⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersValueSeparable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) :=
  PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersHMeasurableSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MeasurableSpace d.H := borel _

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersHBorelSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    BorelSpace d.H := ⟨rfl⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentAdaptersHSeparable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace.SeparableSpace d.H := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D

private theorem c10Parent_sourceTime_ae_to_evolution {E : Type*}
    [MeasurableSpace E] [MeasurableEq E] {T : ℝ} {f g : ℝ → E}
    (hf : Measurable f) (hg : Measurable g)
    (hfg : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => g t.val := by
  let bad : Set ℝ := {r | f r ≠ g r}
  have hbad : MeasurableSet bad := by
    exact (measurableSet_eq_fun hf hg).compl
  have hnull : PParabolic.FunctionSpaces.timeMeasure T bad = 0 := by
    exact ae_iff.mp hfg
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
        volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hnullSub : PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T
      {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | f t.val ≠ g t.val} = 0 := by
    calc
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T
          {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | f t.val ≠ g t.val} =
          (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
            (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) bad := by
              have hset : ({t : PParabolic.FunctionSpaces.Evolution.Time 0 T | f t.val ≠ g t.val} : Set _)
                  = (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) ⁻¹' bad := by
                ext t
                rfl
              rw [hset, Measure.map_apply (by fun_prop) hbad]
      _ = PParabolic.FunctionSpaces.timeMeasure T bad := by rw [hmap]
      _ = 0 := hnull
  apply ae_iff.mpr
  exact hnullSub

private def c10Parent_clampTime {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := fun r =>
  ⟨min d.T (max 0 r), le_min d.T_pos.le (le_max_left 0 r), min_le_left _ _⟩

private theorem c10Parent_clampTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c10Parent_clampTime d) :=
  (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
    (fun r => ⟨le_min d.T_pos.le (le_max_left 0 r), min_le_left _ _⟩)

private theorem c10Parent_sourcePath_to_real_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hPath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T u : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0) :
    (fun r : ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 r)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0 := by
  exact (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u).symm.trans hPath

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_sourcePath_to_evolution {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hPath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T u : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => U.interior t := by
  let κ := Wiener.Resolutivity.Obstacle.c10Parent_clampTime d
  let pathRep : ℝ → d.H := fun r =>
    if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0
  let g : ℝ → d.H := fun r =>
    if hr : r ∈ Set.Ioo (0 : ℝ) d.T then U (κ r) else 0
  have hκinside (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) d.T) :
      κ r = PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩ := by
    apply Subtype.ext
    change min d.T (max 0 r) = r
    rw [max_eq_right hr.1.le, min_eq_right hr.2.le]
  have hPathClamp : pathRep =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    change (if h : r ∈ Set.Ioo (0 : ℝ) d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, h⟩) else 0) =
      (if h : r ∈ Set.Ioo (0 : ℝ) d.T then U (κ r) else 0)
    rw [dif_pos hr, dif_pos hr]
    exact congrArg U (hκinside r hr).symm
  have hreal := Wiener.Resolutivity.Obstacle.c10Parent_sourcePath_to_real_ae d u U hPath
  have hreal' := hreal.trans hPathClamp
  let hfm := fun r : ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 r)
  have hfmMeas : Measurable hfm := by
    exact ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable u)).measurable
  have hg : Measurable g := by
    exact Measurable.ite measurableSet_Ioo
      (U.continuous.comp (Wiener.Resolutivity.Obstacle.c10Parent_clampTime_continuous d)).measurable measurable_const
  have hevolution := Wiener.Resolutivity.Obstacle.c10Parent_sourceTime_ae_to_evolution hfmMeas hg hreal'
  have hκtime (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) : κ t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
    apply Subtype.ext
    change min d.T (max 0 t.val) = t.val
    rw [max_eq_right t.property.1.le, min_eq_right t.property.2.le]
  filter_upwards [hevolution] with t ht
  have hgtime : g t.val = U.interior t := by
    change (if ht : t.val ∈ Set.Ioo (0 : ℝ) d.T then U (κ t.val) else 0) = _
    rw [dif_pos t.property, hκtime t]
    rfl
  exact ht.trans hgtime


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_gradient_map_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (w : d.X) : Gmap w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w := by
  let e := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d
  have he : ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (e f t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        fun x => f (x,t) :=
    Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv_existsUnique d).exists
  have heG := he (Gmap w)
  have hGsections := hG w
  have hGradSpec := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct_spec d w).1
  have hIter : e (Gmap w) = e (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w) := by
    apply Lp.ext
    filter_upwards [heG, hGsections, hGradSpec] with t h₁ h₃ h₄
    apply Lp.ext
    have hmap : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => (w.val t).val.fst.val.snd x := by
      exact Lp.ext_iff.mp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (w.1 t))
    filter_upwards [h₁, h₃, h₄, hmap] with x h₁ h₃ h₄ hmap
    exact h₁.trans (h₃.trans (hmap.trans h₄.symm))
  exact e.injective hIter


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_value_ae_of_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (w : d.X)
    (f g : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      f (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x)
    (hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x) :
    (f : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (g : PParabolic.Space n × ℝ → ℝ) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have htime : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = g (x,t) := by
    filter_upwards [hf, hg] with t hft hgt
    filter_upwards [hft, hgt] with x hx hy
    exact hx.trans hy.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | f y = g y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable g).measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htime)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_flux_integral_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u v : d.X)
    (hFluxAE : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y))
    (hGradAE : ∀ w : d.X,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => Gmap w y) :
    (∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
      (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hFlux : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y) := by
    filter_upwards [hFluxAE, hGradAE u] with y hflux hgrad
    exact hflux.trans (congrArg (fun z => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) hgrad)
  have hGv := hGradAE v
  apply integral_congr_ae
  filter_upwards [hFlux, hGv] with y hflux hgrad
  calc
    inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) =
        inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y) (Gmap v y) :=
          congrArg (fun z => inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y) z) hgrad
    _ = inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) :=
          congrArg (fun z => inner ℝ z (Gmap v y)) hflux

private theorem c10Parent_penalty_pointwise_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u v : d.X) (y : PParabolic.Space n × ℝ)
    (hh : h y = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
    (hU : F u y = Vmap u y) (hV : F v y = Vmap v y) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y := by
  have hBeta : PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) := by
    calc
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) =
          -h y * min (max (-(F u y - d.psiExtension y)) 0 / epsilon) 1 :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source epsilon h y (F u y - d.psiExtension y)
      _ = -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y *
          min (max (-(Vmap u y - d.psiExtension y)) 0 / epsilon) 1 := by
        calc
          -h y * min (max (-(F u y - d.psiExtension y)) 0 / epsilon) 1 =
              -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y *
                min (max (-(F u y - d.psiExtension y)) 0 / epsilon) 1 :=
            congrArg (fun z => -z * min (max (-(F u y - d.psiExtension y)) 0 / epsilon) 1) hh
          _ = -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y *
                min (max (-(Vmap u y - d.psiExtension y)) 0 / epsilon) 1 :=
            congrArg (fun z => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y *
              min (max (-(z - d.psiExtension y)) 0 / epsilon) 1) hU
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) := rfl
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * F v y :=
          congrArg (fun z => z * F v y) hBeta
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y :=
          congrArg (fun z => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
            (Vmap u y - d.psiExtension y) * z) hV

private theorem c10Parent_q_pointwise_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v : d.X) (y : PParabolic.Space n × ℝ)
    (hq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y = d.q y)
    (hV : F v y = Vmap v y) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y = d.q y * Vmap v y := by
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y = d.q y * F v y := congrArg (fun z => z * F v y) hq
    _ = d.q y * Vmap v y := congrArg (fun z => d.q y * z) hV


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_penalty_integral_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u v : d.X)
    (hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    (hFu : (F u : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (Vmap u : PParabolic.Space n × ℝ → ℝ))
    (hFv : (F v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (Vmap v : PParabolic.Space n × ℝ → ℝ)) :
    (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
      (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Vmap u y - d.psiExtension y) * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  apply integral_congr_ae
  filter_upwards [hcoeff, hFu, hFv] with y hh hU hV
  exact Wiener.Resolutivity.Obstacle.c10Parent_penalty_pointwise_identity d epsilon h F Vmap u v y hh hU hV

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_q_integral_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v : d.X)
    (hq : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => d.q y)
    (hFv : (F v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (Vmap v : PParabolic.Space n × ℝ → ℝ)) :
    (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  apply integral_congr_ae
  filter_upwards [hq, hFv] with y hq hV
  exact Wiener.Resolutivity.Obstacle.c10Parent_q_pointwise_identity d F Vmap v y hq hV




end Wiener.Resolutivity.Obstacle
end
