/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Convergence and flux conclusions for the canonical source data. -/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CommonWeakLimitData
public import PParabolic.Equation.Weak.Basic.Definitions
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle
namespace Wiener.Resolutivity.Obstacle.Background
end Wiener.Resolutivity.Obstacle.Background
namespace Wiener.Resolutivity.Obstacle.SourceBackground
end Wiener.Resolutivity.Obstacle.SourceBackground
namespace Wiener.Resolutivity.Obstacle.SourceGeometry
end Wiener.Resolutivity.Obstacle.SourceGeometry


@[expose] public section

open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.backgroundLimitXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.backgroundLimitGraphGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.backgroundLimitGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.backgroundLimitGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  neighborhood : Set (PParabolic.Space n × ℝ)
  isOpen_neighborhood : IsOpen neighborhood
  field : PParabolic.Space n × ℝ → PParabolic.HilbertVec n
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) field neighborhood
  covers : closure d.Q ⊆ neighborhood
  memLp : MemLp field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background.coefficient {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  b.memLp.toLp b.field

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta (p : PParabolic.Exponent) :=
  {δ : NNReal // if p.val ≤ 2 then 0 < δ ∧ δ ≤ 1 else δ = 0}

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background.data {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) : PParabolic.ShiftedObstacleData n p :=
  { d with
    aNeighborhood := b.neighborhood
    aNeighborhood_open := b.isOpen_neighborhood
    aExtension := b.field
    aExtension_smooth := b.smooth
    aNeighborhood_contains_closedCylinder := b.covers
    delta := δ.val
    delta_range := δ.property }

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (b.data δ)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) :
    PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := by
  have hD : (b.data δ).D = d.D := rfl
  exact Eq.mp (congrArg (fun D => PParabolic.FunctionSpaces.Evolution.HPath D 0 d.T) hD) (r b δ).lim.U

-- Elaborate the generated SizeOf instance separately from the structure.
set_option genSizeOf false in
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  u : d.X
  U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T
  G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d

deriving instance SizeOf for PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit

/-- The predicate that, for every admissible parameter sequence tending to
zero, the regularized paths converge uniformly to `out.1` and their gradients
converge to `out.2`. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d)
    (out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, Tendsto (fun k => (δs k).val) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b (δs k) t - out.1 t‖ < ε) ∧
    Tendsto (fun k => (r b (δs k)).maps.G (r b (δs k)).lim.u) atTop (𝓝 out.2)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d s.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d s.u s.U ∧
  (p.val ≤ 2 → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty d r b (s.U, s.G s.u) ∧
    ∀ out, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty d r b out → out = (s.U, s.G s.u)) ∧
  (∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, 2 < p.val →
    s.U = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b δ ∧ s.G s.u = (r b δ).maps.G (r b δ).lim.u)

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) where
  fields : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d
  tends : Tendsto (fun k => (fields k).coefficient) atTop (𝓝 a)

/-- The predicate that, along every smooth-background approximation of the
given coefficient, the paths converge uniformly to `out.1` and the gradients
converge to `out.2`. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖(smooth (seq.fields k)).U t - out.1 t‖ < ε) ∧
    Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
      atTop (𝓝 out.2)

/-- The predicate that `out` has a representative with the stated path and
gradient agreement and has zero initial value. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairRegularity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  (∃ (u : d.X) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u out.1 ∧ G u = out.2) ∧
  out.1 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry (n : ℕ) where
  dim_pos : 1 ≤ n
  center : PParabolic.Space n
  radius : ℝ
  radius_pos : 0 < radius
  T : ℝ
  T_pos : 0 < T

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.D {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) : Set (PParabolic.Space n) :=
  PParabolic.Existence.Resolutivity.Obstacle.cDataDomain g.center g.radius

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.Q {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder g.center g.radius g.T

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.μ {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) : Measure (PParabolic.Space n × ℝ) :=
  (PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T)

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.X {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :=
  PParabolic.FunctionSpaces.Internal.sourceTimeV p (D := g.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius) g.T

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceGeometryXNormed {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    NormedAddCommGroup (g.X p) :=
  @Lp.instNormedAddCommGroup ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius))
    (inferInstance : MeasurableSpace ℝ) p.q (PParabolic.FunctionSpaces.timeMeasure g.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceGeometryXSpace {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    NormedSpace ℝ (g.X p) :=
  @Lp.instNormedSpace ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius))
    (inferInstance : MeasurableSpace ℝ) p.q (PParabolic.FunctionSpaces.timeMeasure g.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius)) ℝ
    (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceGeometryXTopology {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    TopologicalSpace (g.X p) :=
  @UniformSpace.toTopologicalSpace (g.X p)
    (@PseudoMetricSpace.toUniformSpace (g.X p)
      (@MetricSpace.toPseudoMetricSpace (g.X p)
        (@NormedAddCommGroup.toMetricSpace (g.X p) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceGeometryXNormed p g))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceGeometryXModule {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    Module ℝ (g.X p) :=
  @NormedSpace.toModule ℝ (g.X p) (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceGeometryXNormed p g).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceGeometryXSpace p g)

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) where
  q : Lp ℝ ∞ (volume.restrict g.Q)
  q_nonpos : ∀ᵐ y ∂volume.restrict g.Q, q y ≤ 0
  psi : PParabolic.Space n × ℝ → ℝ
  psi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi
  psi_compact : HasCompactSupport psi
  psi_support : tsupport psi ⊆ g.Q
  psi_nonpos : ∀ y ∈ g.Q, psi y ≤ 0

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueMap {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :=
  g.X p →L[ℝ] Lp ℝ p.q g.μ

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :=
  g.X p →L[ℝ] Lp (PParabolic.HilbertVec n) p.q g.μ

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueSections {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueMap p g) : Prop :=
  ∀ v : g.X p, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure g.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure g.D,
    P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius) (v.1 t) x

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap p g) : Prop :=
  ∀ v : g.X p, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure g.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure g.D,
    G v (x,t) = (v.1 t).val.fst.val.snd x

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (u : g.X p) (U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) : Prop :=
  ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius) g.T u :
    Lp (PParabolic.FunctionSpaces.ValueLp g.D) p.q (PParabolic.FunctionSpaces.timeMeasure g.T)) : ℝ → PParabolic.FunctionSpaces.ValueLp g.D) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure g.T] (fun t => if ht : t ∈ Set.Ioo 0 g.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)

set_option genSizeOf false in
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) where
  u : g.X p
  U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T
  G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap p g

deriving instance SizeOf for PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit

/-- A family of source value maps and limits indexed by source geometry, datum,
and background coefficient. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family (p : PParabolic.Exponent) (n : ℕ) where
  valueMap : (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueMap p g
  valueSections : ∀ g, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueSections p g (valueMap g)
  limit : (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g → Lp (PParabolic.HilbertVec n) p.q g.μ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g

/-- A smooth vector field on a neighborhood of the closed source cylinder that
belongs to the required Lp space. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) where
  neighborhood : Set (PParabolic.Space n × ℝ)
  isOpen_neighborhood : IsOpen neighborhood
  field : PParabolic.Space n × ℝ → PParabolic.HilbertVec n
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) field neighborhood
  covers : closure g.Q ⊆ neighborhood
  memLp : MemLp field p.q g.μ

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground.coefficient {n : ℕ} {p : PParabolic.Exponent} {g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n}
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) : Lp (PParabolic.HilbertVec n) p.q g.μ := b.memLp.toLp b.field

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) where
  fields : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g
  tends : Tendsto (fun k => (fields k).coefficient) atTop (𝓝 a)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceValueMap p g) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g)
    (φ : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  - P w.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
    inner ℝ (PParabolic.Obstacle.Internal.shiftedFluxLp p a (w.G w.u) y)
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) - data.q y * φ y

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedClaims {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : Prop :=
  z.base.objects.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ z.base.maps.P z.base.objects.w y) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ z.c14.reaction y ∧ z.c14.reaction y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d z.base.maps.G z.base.objects.w z.base.objects.derivative =
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d z.base.maps.P z.c14.reaction ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    z.c14.reaction y * (z.base.maps.P z.base.objects.w y - d.psiExtension y) = 0) ∧
  (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ z.base.maps.P v y) →
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d z.base.maps.P z.base.maps.G
      z.base.objects.w z.base.objects.derivative v)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims (p : PParabolic.Exponent) (n : ℕ) (Cen Cst : ℝ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U ∧
    w.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 ∧
    (∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t - w.U t‖ < ε) ∧
      Tendsto (fun k =>
        (F.limit g data (seq.fields k).coefficient).G
          (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 (w.G w.u))) ∧
    (∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g w.u y ∧ F.valueMap g w.u y ≤ 0 ∧
      -(y.2 * ‖data.q‖) ≤ F.valueMap g w.u y) ∧
    ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
      Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
    (2 < p.val → (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
      Cen * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
    (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ g.Q → (∀ y, 0 ≤ φ y) →
      0 ≤ ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ) ∧
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → O ⊆ g.Q →
      ∀ M : ℝ, g.T * ‖data.q‖ < M → (∀ y ∈ O, data.psi y = -M) →
      ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ.restrict O) = 0)) ∧
  (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data₁ data₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), data₁.q = data₂.q →
    (∀ y ∈ g.Q, data₁.psi y ≤ data₂.psi y) →
    ∀ a : Lp (PParabolic.HilbertVec n) p.q g.μ, ∀ᵐ y ∂g.μ,
      F.valueMap g (F.limit g data₁ a).u y ≤ F.valueMap g (F.limit g data₂ a).u y) ∧
  (p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ), 0 ≤ K → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
      ∀ a b : Lp (PParabolic.HilbertVec n) p.q g.μ, ‖a‖ + ‖b‖ ≤ B →
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
      ‖(F.limit g data a).G (F.limit g data a).u -
        (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) ≤
      C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
        PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ (2 : ℕ)) ∧
  (2 < p.val → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a b : Lp (PParabolic.HilbertVec n) p.q g.μ),
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
    ‖(F.limit g data a).G (F.limit g data a).u -
      (F.limit g data b).G (F.limit g data b).u‖ ^ p.val ≤
    Cst * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ p.dual.val)

/-- The predicate that the given family of limits has the stated path and
gradient convergence along every smooth-background approximation, together
with uniqueness and the stated trace and initial-value properties. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (W : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d) : Prop :=
  ∀ a, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d (W a).G ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d (W a).u (W a).U ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a ((W a).U, (W a).G (W a).u) ∧
    (∀ out, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out → out = ((W a).U, (W a).G (W a).u)) ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairRegularity d ((W a).U, (W a).G (W a).u)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (_pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) : Prop :=
    ∃ W : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily d smooth W

/-- The `CData` determined by a source geometry, datum, background field, and
regularization parameter. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData {n : ℕ} {p : PParabolic.Exponent} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) : PParabolic.ShiftedObstacleData n p :=
  { dimension_pos := g.dim_pos
    center := g.center
    radius := g.radius
    radius_pos := g.radius_pos
    T := g.T
    T_pos := g.T_pos
    aNeighborhood := b.neighborhood
    aNeighborhood_open := b.isOpen_neighborhood
    aExtension := b.field
    aExtension_smooth := b.smooth
    aNeighborhood_contains_closedCylinder := b.covers
    psiExtension := data.psi
    psiExtension_smooth := data.psi_smooth
    psiExtension_compact := data.psi_compact
    psiExtension_support := data.psi_support
    psi_nonpos := data.psi_nonpos
    q := data.q
    q_nonpos := data.q_nonpos
    delta := δ.val
    delta_range := δ.property }

/-- A family of regularized solutions indexed by source geometry, datum,
background field, and admissible parameter. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily (p : PParabolic.Exponent) (n : ℕ) where
  solution : (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) → (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) →
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) → (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)

/-- The path associated with a regularized solution, expressed on the source
domain. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath {n : ℕ} {p : PParabolic.Exponent} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)) : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := by
  have hD : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ).D = g.D := rfl
  exact Eq.mp (congrArg (fun D => PParabolic.FunctionSpaces.Evolution.HPath D 0 g.T) hD) z.lim.U

/-- The predicate that, for every admissible parameter sequence tending to
zero, the associated regularized paths and gradients converge to the specified
pair. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty {n : ℕ} {p : PParabolic.Exponent} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (out : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T × Lp (PParabolic.HilbertVec n) p.q g.μ) : Prop :=
  ∀ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, Tendsto (fun k => (δs k).val) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)) t - out.1 t‖ < ε) ∧
    Tendsto (fun k => (R.solution g data b (δs k)).maps.G
      (R.solution g data b (δs k)).lim.u) atTop (𝓝 out.2)

/-- The predicate that the smooth-background limits agree with the regularized
solution limits when `p ≤ 2`, and agree with each regularized solution for
every admissible parameter when `p > 2`. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin (p : PParabolic.Exponent) (n : ℕ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) : Prop :=
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
    let w := F.limit g data b.coefficient
    (p.val ≤ 2 → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R (w.U, w.G w.u) ∧
      ∀ out, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R out → out = (w.U, w.G w.u)) ∧
    (2 < p.val → ∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ) = w.U ∧
      (R.solution g data b δ).maps.G (R.solution g data b δ).lim.u = w.G w.u)

/-- The predicate that each regularized solution has the required map, path,
and derivative sections, zero initial value, obstacle and reaction bounds,
complementarity, equation, and variational inequality. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims (p : PParabolic.Exponent) (n : ℕ)
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) : Prop :=
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
    let z := R.solution g data b δ
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z.base.maps) ∧
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)
      z.base.objects.w z.base.objects.U) ∧
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolDerivativeSpec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)
      z.base.objects.w z.base.objects.derivative) ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedClaims (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z

/-- The statement that positive constants, a family of source limits, and a
family of regularized solutions exist with the stated energy and stability
estimates, obstacle and comparison properties, and distributional and
variational identities. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30ParentStatement (p : PParabolic.Exponent) (n : ℕ) : Prop :=
    ∃ Cen Cst : ℝ, 0 < Cen ∧ 0 < Cst ∧
      ∃ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R

end Wiener.Resolutivity.Obstacle
end
