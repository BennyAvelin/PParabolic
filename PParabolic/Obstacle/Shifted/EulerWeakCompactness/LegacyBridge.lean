/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.WeakLimitComposition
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
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph
section CanonicalSource
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_source_result
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u k) y))
    (hMu : ∀ k, (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u k) y - d.psiExtension y))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion d u du U xi mu := by
  obtain ⟨R, hR, _⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_eq_positivePart d
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent n p d epsilon hepsilon hepsilon_zero u du U xi mu R hR hXi hMu hC7

end CanonicalSource

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace d)

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance ℝ
    (inferInstance : NormedField ℝ) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace d)



local instance (priority := 4000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : TopologicalSpace
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @UniformSpace.toTopologicalSpace d.XStar
    (@PseudoMetricSpace.toUniformSpace d.XStar
      (@MetricSpace.toPseudoMetricSpace d.XStar
        (@NormedAddCommGroup.toMetricSpace d.XStar (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd d))))

/-- Equality of the two explicit primal norm packages. -/
private theorem c11Legacy_x_normed_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d := rfl

private theorem c11Legacy_x_space_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace d := rfl

/-- The primal scalar-action packages coincide as well as their normed structures. -/
private theorem c11Legacy_x_module_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule d = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d := rfl

private theorem c11Legacy_xstar_normed_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup d = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd d := rfl

private theorem c11Legacy_xstar_space_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace d = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace d := rfl

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_metricTopology {E : Type*} (s : NormedAddCommGroup E) : TopologicalSpace E :=
  @UniformSpace.toTopologicalSpace E
    (@PseudoMetricSpace.toUniformSpace E
      (@MetricSpace.toPseudoMetricSpace E (@NormedAddCommGroup.toMetricSpace E s)))

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_sourceDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.XStar :=
  (@Lp.instAddCommGroup ℝ (StrongDual ℝ d.V)
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup (StrongDual ℝ d.V))).toAddCommMonoid

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_targetDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.XStar :=
  (@Lp.instAddCommGroup ℝ (StrongDual ℝ d.V)
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup (StrongDual ℝ d.V))).toAddCommMonoid

private theorem c11Legacy_xstar_add_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_sourceDualAdd d = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_targetDualAdd d := rfl

private theorem c11Legacy_xstar_topology_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_metricTopology (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup d) =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_metricTopology (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd d) :=
  congrArg (fun s : NormedAddCommGroup d.XStar => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_metricTopology s)
    (c11Legacy_xstar_normed_eq d)

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_sourceDualModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : @Module ℝ d.XStar Real.semiring (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_sourceDualAdd d) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule d

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_targetDualModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : @Module ℝ d.XStar Real.semiring (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_targetDualAdd d) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule d

private theorem c11Legacy_xstar_module_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Eq.mp (congrArg (fun a : AddCommMonoid d.XStar => @Module ℝ d.XStar inferInstance a)
      (c11Legacy_xstar_add_eq d)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_sourceDualModule d) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule d := by
  rfl

private def c11Legacy_Weak {E : Type*}
    (a : AddCommMonoid E) (t : TopologicalSpace E)
    (m : @Module ℝ E inferInstance a) (u : ℕ → E) (u₀ : E) : Prop :=
  letI : AddCommMonoid E := a
  letI : TopologicalSpace E := t
  letI : Module ℝ E := m
  ∀ L : StrongDual ℝ E, Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))

private theorem c11Legacy_transportWeak {E : Type*}
    (a b : AddCommMonoid E) (t v : TopologicalSpace E)
    (m : @Module ℝ E inferInstance a) (q : @Module ℝ E inferInstance b)
    (ha : a = b) (ht : t = v)
    (hm : Eq.mp (congrArg (fun c : AddCommMonoid E => @Module ℝ E inferInstance c) ha) m = q)
    (u : ℕ → E) (u₀ : E) (h : c11Legacy_Weak a t m u u₀) :
    c11Legacy_Weak b v q u u₀ := by
  subst b
  subst v
  cases hm
  exact h



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_weak_derivative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let E : Type := d.XStar
    let sourceAdd : AddCommMonoid E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_sourceDualAdd d
    let targetAdd : AddCommMonoid E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_targetDualAdd d
    let sourceTopology : TopologicalSpace E :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_metricTopology (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup d)
    let targetTopology : TopologicalSpace E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_metricTopology (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd d)
    let sourceModule : @Module ℝ E Real.semiring sourceAdd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_sourceDualModule d
    let targetModule : @Module ℝ E Real.semiring targetAdd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_targetDualModule d
    ∀ (du : ℕ → E) (du₀ : E),
      (letI : AddCommMonoid E := sourceAdd
       letI : TopologicalSpace E := sourceTopology
       letI : Module ℝ E := sourceModule
       ∀ L : StrongDual ℝ E, Tendsto (fun k => L (du k)) atTop (𝓝 (L du₀))) →
      (letI : AddCommMonoid E := targetAdd
       letI : TopologicalSpace E := targetTopology
       letI : Module ℝ E := targetModule
       ∀ L : StrongDual ℝ E, Tendsto (fun k => L (du k)) atTop (𝓝 (L du₀))) := by
  intro E sourceAdd targetAdd sourceTopology targetTopology sourceModule targetModule du du₀ h
  exact @Wiener.Resolutivity.Obstacle.c11Legacy_transportWeak E sourceAdd targetAdd sourceTopology targetTopology
    sourceModule targetModule (Wiener.Resolutivity.Obstacle.c11Legacy_xstar_add_eq d) (Wiener.Resolutivity.Obstacle.c11Legacy_xstar_topology_eq d)
    (Wiener.Resolutivity.Obstacle.c11Legacy_xstar_module_eq d) du du₀ h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_weak_value {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (u₀ : d.X)
    (h : (letI : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
      letI : AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid
      letI : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
      letI : Module ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule d
      letI : TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d
      ∀ L : StrongDual ℝ d.X, Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀)))) :
    ∀ L : StrongDual ℝ d.X, Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀)) := h

private theorem c11Legacy_pack {A B C D E F G H I J K L : Prop}
    (a : A) (b : B) (c : C) (d : D) (e : E) (f : F)
    (g : G) (h : H) (i : I) (j : J) (k : K) (l : L) :
    A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H ∧ I ∧ J ∧ K ∧ L :=
  ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_limit_data {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC11Result : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion d u du U xi mu) :
    let P := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d
    let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d
    (∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x) ∧
    (∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x) ∧
    ∃ (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
      (xi₀ : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ),
      StrictMono sigma ∧ ((∀ L : StrongDual ℝ d.X, Tendsto (fun k => L ((fun k => u (sigma k)) k)) atTop (𝓝 (L u₀))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)),
        Tendsto (fun k => L ((fun k => du (sigma k)) k)) atTop (𝓝 (L du₀))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L ((fun k => xi (sigma k)) k)) atTop (𝓝 (L xi₀))) ∧
      (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, (fun k => mu (sigma k)) k y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
          (𝓝 (∫ y, rho₀ y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) d.T, ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L ((fun k => U (sigma k)) k t)) atTop (𝓝 (L (U₀ t)))) ∧
      ContinuousOn U₀ (Set.Icc 0 d.T) ∧ U₀ 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U₀ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du₀.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u₀ y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ rho₀ y ∧ rho₀ y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ w : d.X,
        (∫ t, du₀.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (xi₀ y) (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := by
  have hs := hC11Result
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion at hs
  obtain ⟨hP, hG, u₀, du₀, xi₀, rho₀, sigma, hSigma,
    hWu, hWdu, hWxi, hWrho, U₀, hUc, hUz, hUae, hWH, hDer, hObs, hRho, hEq⟩ := hs
  let P := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d
  have h11 := Wiener.Resolutivity.Obstacle.c11Legacy_pack
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_weak_value d (fun k => u (sigma k)) u₀ hWu)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_weak_derivative d (fun k => du (sigma k)) du₀ hWdu) hWxi
      (fun (z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) => hWrho z (Lp.memLp z))
      (fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T) => hWH t ht.1 ht.2)
      hUc hUz hUae hDer hObs hRho hEq
  exact ⟨hP, hG, u₀, du₀, U₀, xi₀, rho₀, sigma, hSigma, h11⟩


end Wiener.Resolutivity.Obstacle
end
