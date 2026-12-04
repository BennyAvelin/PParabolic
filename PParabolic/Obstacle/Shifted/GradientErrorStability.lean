/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Degenerate stability for the CDataRegSol carrier. -/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.GradientStabilityComparison
import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
import PParabolic.Analysis.EuclideanMidpointIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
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

/-- The second coefficient datum in the comparison, with the common source q, ψ,
domain and time interval, and the degenerate parameter required for p>2. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood) :
    PParabolic.ShiftedObstacleData n p :=
  { d with
    aNeighborhood := bNeighborhood
    aNeighborhood_open := hbOpen
    aExtension := bExtension
    aExtension_smooth := hbSmooth
    aNeighborhood_contains_closedCylinder := hbContains
    delta := 0
    delta_range := by simp [not_le_of_gt hp] }

/-- The source error field E, using the same second solution gradient in
both shifted fluxes. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (g₂ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₂ y) -
    PParabolic.Existence.Internal.shiftedFlux p (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains).delta
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains).aExtension y
      (g₂ y)

/-- The source gradient ∇d, using the two fixed joint gradients. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
  r₁.maps.G r₁.selected.base.objects.w y - r₂.maps.G r₂.selected.base.objects.w y

/-- The source gradient belongs to the product Lp space because both fixed
joint gradients do. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradient_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn
  exact (Lp.memLp (r₁.maps.G r₁.selected.base.objects.w)).sub
    (Lp.memLp (r₂.maps.G r₂.selected.base.objects.w))

/-- For every product-space `Lp` field, the difference of the two shifted fluxes
belongs to the dual product `Lp` space. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceError_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (g₂ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains g₂)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let d₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
  have h₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d g₂
  have h₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d₂ g₂
  change MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₂ y) -
      PParabolic.Existence.Internal.shiftedFlux p d₂.delta d₂.aExtension y (g₂ y))
    p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  exact h₁.sub h₂

/-- The Lp class of the source error field E. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (g₂ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceError_memLp d hp bNeighborhood hbOpen bExtension hbSmooth hbContains g₂).toLp
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains g₂)

/-- The Lp class of the source gradient ∇d. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradient_memLp d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂).toLp
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂)

/-- The time representative of d=w₁-w₂, fixed by the two CDataRegSol inputs. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → d.H := fun t => by
      let d₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
      have hD : d₂.D = d.D := rfl
      exact r₁.selected.base.objects.U t -
        cast (congrArg (fun D : Set (PParabolic.Space n) => PParabolic.FunctionSpaces.ValueLp D) hD)
          (r₂.selected.base.objects.U t)

/-- The constant in the degenerate monotonicity estimate. -/
private def c23B9Constant (p : PParabolic.Exponent) : ℝ := (2 : ℝ) ^ (2 - p.val) / (p.val - 1)

/-- The monotonicity integrand in the comparison with δ=0. -/
private noncomputable def c23MonotonicityIntegrand {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    PParabolic.Space n × ℝ → ℝ := fun y =>
      inner ℝ
        (PParabolic.Equation.pFlux p (d.aExtension y + r₁.maps.G r₁.selected.base.objects.w y) -
          PParabolic.Equation.pFlux p (d.aExtension y + r₂.maps.G r₂.selected.base.objects.w y))
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y)

/-- The monotonicity integrand before the degenerate specialization of the
comparison estimate. -/
private noncomputable def c23C21MonotonicityIntegrand {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    PParabolic.Space n × ℝ → ℝ := fun y =>
      inner ℝ
        (PParabolic.Equation.Internal.regularizedFlux p d.delta
          (d.aExtension y + r₁.maps.G r₁.selected.base.objects.w y) -
         PParabolic.Equation.Internal.regularizedFlux p d.delta
          (d.aExtension y + r₂.maps.G r₂.selected.base.objects.w y))
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y)

/-- Integration over the source cylinder `Q_t = D × (0,t)` with respect to the product measure of the source data. -/
private def c23PastIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  ∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then f y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private theorem c23PastCutoff_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : Integrable f (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    Integrable (fun y => if y.2 ∈ Set.Ioo (0 : ℝ) t then f y else 0)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hs : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioo (0 : ℝ) t} :=
    measurableSet_Ioo.preimage measurable_snd
  have hIndicator := hf.indicator hs
  have hAE : ({y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioo (0 : ℝ) t}.indicator f) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => if y.2 ∈ Set.Ioo (0 : ℝ) t then f y else 0) := by
    filter_upwards with y
    by_cases hy : y.2 ∈ Set.Ioo (0 : ℝ) t
    · have hmem : y ∈ {z : PParabolic.Space n × ℝ | z.2 ∈ Set.Ioo (0 : ℝ) t} := hy
      rw [Set.indicator_of_mem hmem, if_pos hy]
    · have hmem : y ∉ {z : PParabolic.Space n × ℝ | z.2 ∈ Set.Ioo (0 : ℝ) t} := fun h => hy h
      rw [Set.indicator_apply, if_neg hmem, if_neg hy]
  exact hIndicator.congr hAE

private theorem c23Monotonicity_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    Integrable (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let g₁ := r₁.maps.G r₁.selected.base.objects.w
  let g₂ := r₂.maps.G r₂.selected.base.objects.w
  let g := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hA := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d
  have hg₁ := Lp.memLp g₁
  have hg₂ := Lp.memLp g₂
  have hg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradient_memLp d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have h₁ := PParabolic.Equation.Internal.integrable_pFlux_inner p (hA.add hg₁) hg
  have h₂ := PParabolic.Equation.Internal.integrable_pFlux_inner p (hA.add hg₂) hg
  have hAE : (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => inner ℝ (PParabolic.Equation.pFlux p (d.aExtension y + g₁ y)) (g y) -
        inner ℝ (PParabolic.Equation.pFlux p (d.aExtension y + g₂ y)) (g y)) := by
    filter_upwards with y
    change inner ℝ (PParabolic.Equation.pFlux p (d.aExtension y + g₁ y) -
        PParabolic.Equation.pFlux p (d.aExtension y + g₂ y)) (g₁ y - g₂ y) =
      inner ℝ (PParabolic.Equation.pFlux p (d.aExtension y + g₁ y)) (g₁ y - g₂ y) -
        inner ℝ (PParabolic.Equation.pFlux p (d.aExtension y + g₂ y)) (g₁ y - g₂ y)
    rw [inner_sub_left]
  exact (h₁.sub h₂).congr hAE.symm

private theorem c23PastCoercivity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains))
    (t : ℝ) :
    c23B9Constant p * c23PastIntegral d t
      (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖ ^ p.val) ≤
    c23PastIntegral d t
      (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) := by
  let g₁ := r₁.maps.G r₁.selected.base.objects.w
  let g₂ := r₂.maps.G r₂.selected.base.objects.w
  let g := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  let mono := c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hg : MemLp g p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradient_memLp d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hpow : Integrable (fun y => ‖g y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hg
  have hmono : Integrable mono (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    c23Monotonicity_integrable d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hleft := c23PastCutoff_integrable d t (hpow.const_mul (c23B9Constant p))
  have hright := c23PastCutoff_integrable d t hmono
  have hpoint : ∀ y : PParabolic.Space n × ℝ,
      c23B9Constant p * ‖g y‖ ^ p.val ≤ mono y := by
    intro y
    have hB9 := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp.le).2 n
      (d.aExtension y + g₁ y) (d.aExtension y + g₂ y)
    have hdiff : (d.aExtension y + g₁ y) - (d.aExtension y + g₂ y) = g y := by
      dsimp [g, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn]
      abel
    change c23B9Constant p * ‖g y‖ ^ p.val ≤ mono y
    rw [← hdiff]
    simpa [c23B9Constant, mono, c23MonotonicityIntegrand, g,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn] using hB9
  have hIntegral := integral_mono_ae hleft hright
    (ae_of_all (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) fun y => by
      by_cases hy : y.2 ∈ Set.Ioo (0 : ℝ) t
      · simpa only [hy, if_pos] using hpoint y
      · simp only [hy, if_false]
        exact le_rfl)
  calc
    _ = ∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then
          c23B9Constant p * ‖g y‖ ^ p.val else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      unfold c23PastIntegral
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y.2 ∈ Set.Ioo (0 : ℝ) t
      · simp only [hy, if_pos]
        rfl
      · simp only [hy, if_false, mul_zero]
    _ ≤ ∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then mono y else 0)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hIntegral
    _ = _ := rfl

private theorem c23PastIntegral_terminal {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (f : PParabolic.Space n × ℝ → ℝ) :
    c23PastIntegral d d.T f = ∫ y, f y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  unfold c23PastIntegral
  apply integral_congr_ae
  have hQ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  filter_upwards [hQ] with y hy
  have ht : y.2 ∈ Set.Ioo (0 : ℝ) d.T := by
    have hy' : y.1 ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius ∧ 0 < y.2 ∧ y.2 < d.T := by
      simpa [PParabolic.ShiftedObstacleData.Q, PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder] using hy
    exact hy'.2
  simp [ht]

private theorem c23_integral_norm_mul_norm_le {α X Y : Type*}
    [MeasurableSpace α] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {μ : Measure α} (p : PParabolic.Exponent) {f : α → X} {g : α → Y}
    (hf : MemLp f p.dual.q μ) (hg : MemLp g p.q μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      (eLpNorm f p.dual.q μ).toReal * (eLpNorm g p.q μ).toReal := by
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    p.real_holder_conjugate.symm
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun x => norm_nonneg (g x)) hf.norm hg.norm
  rw [hf.eLpNorm_eq_integral_rpow_norm p.dual.q_ne_zero p.dual.q_lt_top.ne,
    hg.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val, one_div] using hH

private theorem c23_holder {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (E : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∫ y, ‖E y‖ * ‖g y‖ ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ ‖E‖ * ‖g‖ := by
  have h := c23_integral_norm_mul_norm_le p (Lp.memLp E) (Lp.memLp g)
  have hE : ‖E‖ = (eLpNorm (E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal := by
    rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable E)]
  have hg : ‖g‖ = (eLpNorm (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal := by
    rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable g)]
  rw [← hE, ← hg] at h
  exact h

private theorem c23SourceErrorClass_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (g₂ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains g₂ :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains g₂ :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceError_memLp d hp bNeighborhood hbOpen bExtension hbSmooth hbContains g₂).coeFn_toLp

private theorem c23SourceGradientClass_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradient_memLp d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂).coeFn_toLp

private theorem c23SourceProduct_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    Integrable
      (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
          (r₂.maps.G r₂.selected.base.objects.w) y‖ *
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
    (r₂.maps.G r₂.selected.base.objects.w)
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hbase := (Lp.memLp E).norm.integrable_mul (Lp.memLp G).norm
  change Integrable (fun y => ‖E y‖ * ‖G y‖) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) at hbase
  exact hbase

private theorem c23_holder_of_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (E : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : (E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] f)
    (hG : (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g) :
    (∫ y, ‖f y‖ * ‖g y‖ ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ ‖E‖ * ‖G‖ := by
  have hAE : (fun y => ‖E y‖ * ‖G y‖) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => ‖f y‖ * ‖g y‖) := by
    filter_upwards [hE, hG] with y hEy hGy
    exact congrArg₂ (fun (x z : PParabolic.HilbertVec n) => ‖x‖ * ‖z‖) hEy hGy
  calc
    _ = ∫ y, ‖E y‖ * ‖G y‖ ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae hAE.symm
    _ ≤ _ := c23_holder d E G

private theorem c23PastLpNorm_rpow {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] f) :
    c23PastIntegral d d.T (fun y => ‖f y‖ ^ p.val) = ‖G‖ ^ p.val := by
  have hAE : (fun y => ‖G y‖ ^ p.val) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => ‖f y‖ ^ p.val) := by
    filter_upwards [hG] with y hGy
    exact congrArg (fun z : PParabolic.HilbertVec n => ‖z‖ ^ p.val) hGy
  calc
    _ = ∫ y, ‖f y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := c23PastIntegral_terminal d _
    _ = ∫ y, ‖G y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := integral_congr_ae hAE.symm
    _ = _ := (PParabolic.Analysis.Internal.lp_norm_rpow_integral p G).symm

private abbrev c23C21At {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) : Prop :=
  ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
    (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
        ⟨t, ht⟩‖ ^ 2 +
      c23PastIntegral d t
        (c23C21MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) ≤
    c23PastIntegral d t
      (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
          (r₂.maps.G r₂.selected.base.objects.w) y‖ *
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖)

private theorem c23_energy_scalar_core {p c e g : ℝ} (hp : 2 < p) (hc : 0 < c)
    (he : 0 ≤ e) (hg : 0 ≤ g) (henergy : c * g ^ (p - 1) ≤ e) :
    g ^ p ≤ (1 / c) ^ (p / (p - 1)) * e ^ (p / (p - 1)) ∧
    (∀ H : ℝ, (1 / 2) * H ^ 2 ≤ e * g →
      H ^ 2 ≤ 2 * (1 / c) ^ (1 / (p - 1)) * e ^ (p / (p - 1))) := by
  have hp1 : 1 < p := by linarith
  let q : ℝ := 1 / (p - 1)
  let r : ℝ := p / (p - 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hpminus : p - 1 ≠ 0 := by linarith
  by_cases hg0 : g = 0
  · subst g
    constructor
    · rw [Real.zero_rpow (ne_of_gt (lt_trans zero_lt_two hp))]
      positivity
    · intro H hH
      have hsq : 0 ≤ H ^ 2 := sq_nonneg H
      have hH0 : H ^ 2 = 0 := by nlinarith
      rw [hH0]
      positivity
  · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
    have hepos : 0 < e := by
      by_contra hnot
      have he0 : e = 0 := le_antisymm (le_of_not_gt hnot) he
      subst e
      have hgp : 0 < g ^ (p - 1) := Real.rpow_pos_of_pos hgpos _
      have hcontra : 0 < c * g ^ (p - 1) := mul_pos hc hgp
      linarith [henergy]
    have hdiv : g ^ (p - 1) ≤ e / c := by
      apply (le_div_iff₀ hc).2
      nlinarith [henergy]
    have hqmul : (p - 1) * q = 1 := by
      dsimp [q]
      field_simp [hpminus]
    have hrmul : (p - 1) * r = p := by
      dsimp [r]
      field_simp [hpminus]
    have hqpow : (g ^ (p - 1)) ^ q ≤ (e / c) ^ q :=
      Real.rpow_le_rpow (by positivity) hdiv hq.le
    have hqleft : (g ^ (p - 1)) ^ q = g := by
      rw [← Real.rpow_mul (le_of_lt hgpos) (p - 1) q, hqmul, Real.rpow_one]
    have hqright : (e / c) ^ q = (1 / c) ^ q * e ^ q := by
      rw [div_eq_mul_inv, Real.mul_rpow he (inv_nonneg.mpr hc.le), one_div, mul_comm]
    have hqbound : g ≤ (1 / c) ^ q * e ^ q := by
      calc
        g = (g ^ (p - 1)) ^ q := hqleft.symm
        _ ≤ (e / c) ^ q := hqpow
        _ = (1 / c) ^ q * e ^ q := hqright
    have hrpow : (g ^ (p - 1)) ^ r ≤ (e / c) ^ r :=
      Real.rpow_le_rpow (by positivity) hdiv hr.le
    have hrleft : (g ^ (p - 1)) ^ r = g ^ p := by
      rw [← Real.rpow_mul (le_of_lt hgpos) (p - 1) r, hrmul]
    have hrright : (e / c) ^ r = (1 / c) ^ r * e ^ r := by
      rw [div_eq_mul_inv, Real.mul_rpow he (inv_nonneg.mpr hc.le), one_div, mul_comm]
    have hgrad : g ^ p ≤ (1 / c) ^ r * e ^ r := by
      calc
        g ^ p = (g ^ (p - 1)) ^ r := hrleft.symm
        _ ≤ (e / c) ^ r := hrpow
        _ = (1 / c) ^ r * e ^ r := hrright
    constructor
    · simpa only [r] using hgrad
    · intro H hH
      have hprod : 1 + q = r := by
        dsimp [q, r]
        field_simp [hpminus]
        ring
      have hepow : e * e ^ q = e ^ r := by
        calc
          e * e ^ q = e ^ 1 * e ^ q := by rw [Real.rpow_one]
          _ = e ^ (1 + q) := (Real.rpow_add hepos 1 q).symm
          _ = e ^ r := by rw [hprod]
      have hHbound : H ^ 2 ≤ 2 * e * g := by nlinarith
      have hHbound' : H ^ 2 ≤ 2 * e * ((1 / c) ^ q * e ^ q) :=
        hHbound.trans (by nlinarith [he, hqbound])
      calc
        H ^ 2 ≤ 2 * e * ((1 / c) ^ q * e ^ q) := hHbound'
        _ = 2 * (1 / c) ^ q * e ^ r := by rw [← hepow]; ring
        _ = 2 * (1 / c) ^ (1 / (p - 1)) * e ^ (p / (p - 1)) := by
          simp only [q, r]

/-- The degenerate comparison estimate for the fixed canonical solution pair. -/
private theorem c23_c21_from_adapter {n : ℕ} {p : PParabolic.Exponent} (hp : 2 < p.val)
    (d : PParabolic.ShiftedObstacleData n p)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)) :
    ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
      (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
          ⟨t, ht⟩‖ ^ 2 +
        c23PastIntegral d t
          (c23C21MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) ≤
      c23PastIntegral d t
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
            (r₂.maps.G r₂.selected.base.objects.w) y‖ *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖) := by
  intro t ht
  let d₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
  have hD : d₂.D = d.D := rfl
  have hcast :
      cast (congrArg (fun D : Set (PParabolic.Space n) => PParabolic.FunctionSpaces.ValueLp D) hD)
        (r₂.selected.base.objects.U ⟨t, ht⟩) = r₂.selected.base.objects.U ⟨t, ht⟩ := by
    cases hD
    rfl
  convert (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_comparison_for_c23 d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
    r₁ r₂ t ht) using 1 <;>
    simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference, hcast, c23PastIntegral,
      c23C21MonotonicityIntegrand, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData] <;> rfl

/-- The first stability estimate, with every bound stated for the same fixed
source objects. -/
private theorem c23_step1 {n : ℕ} {p : PParabolic.Exponent} (hp : 2 < p.val) (d : PParabolic.ShiftedObstacleData n p)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains))
    :
    let E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
      (r₂.maps.G r₂.selected.base.objects.w)
    let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
    let cp := c23B9Constant p
    let e := ‖E‖
    let g := ‖G‖
    (∀ (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) d.T), cp * c23PastIntegral d t
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖ ^ p.val) ≤
      c23PastIntegral d t
        (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂)) ∧
    c23PastIntegral d d.T
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
          (r₂.maps.G r₂.selected.base.objects.w) y‖ *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖) ≤ e * g ∧
    (g = 0 → g ^ p.val ≤ (1 / cp) ^ (p.val / (p.val - 1)) * e ^ (p.val / (p.val - 1))) ∧
    (0 < g → g ^ (p.val - 1) ≤ cp⁻¹ * e) ∧
    cp * g ^ (p.val - 1) ≤ e ∧
    g ^ p.val ≤ (1 / cp) ^ (p.val / (p.val - 1)) * e ^ (p.val / (p.val - 1)) ∧
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
        ⟨d.T, ⟨d.T_pos.le, le_rfl⟩⟩‖ ^ 2 ≤
      2 * (1 / cp) ^ (1 / (p.val - 1)) * e ^ (p.val / (p.val - 1)) := by
  dsimp only
  let E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
    (r₂.maps.G r₂.selected.base.objects.w)
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  let cp := c23B9Constant p
  let e := ‖E‖
  let g := ‖G‖
  have hC21 := c23_c21_from_adapter hp d bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hd0 : d.delta = 0 := by
    simpa [not_le_of_gt hp] using d.delta_range
  have hC21Mono : c23C21MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ =
      c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ := by
    funext y
    simp [c23C21MonotonicityIntegrand, c23MonotonicityIntegrand, hd0,
      PParabolic.Equation.Internal.regularizedFlux_zero_parameter]
  have hcoercive := c23PastCoercivity d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hgradientAE := c23SourceGradientClass_ae d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hgradIntegral := c23PastLpNorm_rpow d G
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂)
    hgradientAE
  have hB9 : ∀ t : ℝ, cp * c23PastIntegral d t
      (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖ ^ p.val) ≤
      c23PastIntegral d t
        (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) := by
    intro t
    simpa only [cp] using hcoercive t
  have hB9T : cp * g ^ p.val ≤
      c23PastIntegral d d.T
        (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) := by
    rw [← hgradIntegral]
    exact hB9 d.T
  have hErrorAE := c23SourceErrorClass_ae d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
    (r₂.maps.G r₂.selected.base.objects.w)
  have hHolder := c23_holder_of_ae d E G
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
      (r₂.maps.G r₂.selected.base.objects.w))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂)
    hErrorAE hgradientAE
  have hHolderT : c23PastIntegral d d.T
      (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
        (r₂.maps.G r₂.selected.base.objects.w) y‖ *
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖) ≤ e * g := by
    rw [c23PastIntegral_terminal]
    simpa only [e, g] using hHolder
  have hC21T := hC21 d.T ⟨d.T_pos.le, le_rfl⟩
  have hC21T' : (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
        ⟨d.T, ⟨d.T_pos.le, le_rfl⟩⟩‖ ^ 2 +
      c23PastIntegral d d.T
        (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) ≤
      c23PastIntegral d d.T
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
            (r₂.maps.G r₂.selected.base.objects.w) y‖ *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖) := by
    simpa only [hC21Mono] using hC21T
  have hc : 0 < cp := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp.le).1
  have he : 0 ≤ e := norm_nonneg _
  have hg : 0 ≤ g := norm_nonneg _
  have hHnonneg : 0 ≤ (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
      ⟨d.T, ⟨d.T_pos.le, le_rfl⟩⟩‖ ^ 2 := by positivity
  have hmonoLE : c23PastIntegral d d.T
        (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) ≤
      c23PastIntegral d d.T
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
            (r₂.maps.G r₂.selected.base.objects.w) y‖ *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖) := by
    linarith [hC21T', hHnonneg]
  have henergyProd : cp * g ^ p.val ≤ e * g := hB9T.trans (hmonoLE.trans hHolderT)
  have henergy : cp * g ^ (p.val - 1) ≤ e := by
    by_cases hg0 : g = 0
    · rw [hg0, Real.zero_rpow (by linarith : p.val - 1 ≠ 0)]
      simpa using he
    · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
      have hpow : g ^ p.val = g ^ (p.val - 1) * g := by
        calc
          g ^ p.val = g ^ ((p.val - 1) + 1) := by congr 1; ring
          _ = g ^ (p.val - 1) * g ^ (1 : ℝ) := Real.rpow_add hgpos (p.val - 1) 1
          _ = _ := by rw [Real.rpow_one]
      have hmul : (cp * g ^ (p.val - 1)) * g ≤ e * g := by
        calc
          _ = cp * g ^ p.val := by rw [hpow]; ring
          _ ≤ e * g := henergyProd
      have hmul' : g * (cp * g ^ (p.val - 1)) ≤ g * e := by nlinarith [hmul]
      exact (mul_le_mul_iff_right₀ hgpos).mp hmul'
  have hscalar := c23_energy_scalar_core (p := p.val) (c := cp) (e := e) (g := g)
    hp hc he hg henergy
  have hdiv : 0 < g → g ^ (p.val - 1) ≤ cp⁻¹ * e := by
    intro hpos
    have hdiv : g ^ (p.val - 1) ≤ e / cp :=
      (le_div_iff₀ hc).2 (by nlinarith [henergy])
    calc
      _ ≤ e / cp := hdiv
      _ = cp⁻¹ * e := by rw [div_eq_mul_inv, mul_comm]
  have hzero : g = 0 → g ^ p.val ≤ (1 / cp) ^ (p.val / (p.val - 1)) * e ^ (p.val / (p.val - 1)) :=
    fun _ => hscalar.1
  have hHhalf : (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
        ⟨d.T, ⟨d.T_pos.le, le_rfl⟩⟩‖ ^ 2 ≤ e * g := by
    have hmono0 : 0 ≤ c23PastIntegral d d.T
        (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) :=
      le_trans (mul_nonneg hc.le (Real.rpow_nonneg hg _)) hB9T
    linarith [hC21T', hHolderT]
  exact ⟨(fun t _ => hB9 t), hHolderT, hzero, hdiv, henergy, hscalar.1,
    (hscalar.2 _ hHhalf)⟩


/-- The resulting stability bound uses the preceding estimates and the timewise
comparison estimate after the zero-parameter specialization, the discarded-term
inequality, the cutoff comparison, each time bound, and their supremum. -/
private theorem c23_step2 {n : ℕ} {p : PParabolic.Exponent} (hp : 2 < p.val) (d : PParabolic.ShiftedObstacleData n p)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains))
    :
    (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
      (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
          ⟨t, ht⟩‖ ^ 2 +
        c23PastIntegral d t
          (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) ≤
      c23PastIntegral d t
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
            (r₂.maps.G r₂.selected.base.objects.w) y‖ *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖)) ∧
    (∀ (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) d.T),
      0 ≤ c23PastIntegral d t
        (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂)) ∧
    (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
      (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
          ⟨t, ht⟩‖ ^ 2 ≤
      c23PastIntegral d t
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
            (r₂.maps.G r₂.selected.base.objects.w) y‖ *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖)) ∧
    (∀ (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) d.T),
      c23PastIntegral d t
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
            (r₂.maps.G r₂.selected.base.objects.w) y‖ *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖) ≤
      c23PastIntegral d d.T
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
            (r₂.maps.G r₂.selected.base.objects.w) y‖ *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖)) ∧
    (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
          ⟨t, ht⟩‖ ^ 2 ≤
        2 * (1 / c23B9Constant p) ^ (1 / (p.val - 1)) *
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
              (r₂.maps.G r₂.selected.base.objects.w)‖ ^ (p.val / (p.val - 1))) ∧
    (sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ t‖ ^ 2)) ≤
      2 * (1 / c23B9Constant p) ^ (1 / (p.val - 1)) *
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
            (r₂.maps.G r₂.selected.base.objects.w)‖ ^ (p.val / (p.val - 1))) := by
  let E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
    (r₂.maps.G r₂.selected.base.objects.w)
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  let cp := c23B9Constant p
  let e := ‖E‖
  let g := ‖G‖
  have hC21 := c23_c21_from_adapter hp d bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hstep := c23_step1 hp d bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  rcases hstep with ⟨hB9, hHolderT, hzero, hdiv, henergy, hgrad, hHT⟩
  have hd0 : d.delta = 0 := by
    simpa [not_le_of_gt hp] using d.delta_range
  have hC21Mono : c23C21MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ =
      c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ := by
    funext y
    simp [c23C21MonotonicityIntegrand, c23MonotonicityIntegrand, hd0,
      PParabolic.Equation.Internal.regularizedFlux_zero_parameter]
  have hc : 0 < cp := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp.le).1
  have he : 0 ≤ e := norm_nonneg _
  have hg : 0 ≤ g := norm_nonneg _
  have hscalar := c23_energy_scalar_core (p := p.val) (c := cp) (e := e) (g := g)
    hp hc he hg henergy
  let rawProduct : PParabolic.Space n × ℝ → ℝ := fun y =>
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
      (r₂.maps.G r₂.selected.base.objects.w) y‖ *
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖
  have hErrAE := c23SourceErrorClass_ae d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
    (r₂.maps.G r₂.selected.base.objects.w)
  have hGradAE := c23SourceGradientClass_ae d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hProdClassInt := c23SourceProduct_integrable d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  change Integrable (fun y => ‖E y‖ * ‖G y‖) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) at hProdClassInt
  have hProdAE : (fun y => ‖E y‖ * ‖G y‖) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] rawProduct := by
    filter_upwards [hErrAE, hGradAE] with y hEy hGy
    exact congrArg₂ (fun (x z : PParabolic.HilbertVec n) => ‖x‖ * ‖z‖) hEy hGy
  have hProdInt : Integrable rawProduct (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hProdClassInt.congr hProdAE
  have hRawCutoff (t : ℝ) : Integrable
      (fun y => if y.2 ∈ Set.Ioo (0 : ℝ) t then rawProduct y else 0)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := c23PastCutoff_integrable d t hProdInt
  have hRhsMonotone (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T) :
      c23PastIntegral d t rawProduct ≤ c23PastIntegral d d.T rawProduct := by
    have hIntT := hRawCutoff d.T
    have hIntt := hRawCutoff t
    unfold c23PastIntegral
    apply integral_mono_ae hIntt hIntT
    filter_upwards with y
    by_cases hyt : y.2 ∈ Set.Ioo (0 : ℝ) t
    · have hyT : y.2 ∈ Set.Ioo (0 : ℝ) d.T :=
        ⟨hyt.1, lt_of_lt_of_le hyt.2 ht.2⟩
      simp only [hyt, if_pos, hyT]
      exact le_rfl
    · by_cases hyT : y.2 ∈ Set.Ioo (0 : ℝ) d.T
      · simp only [hyt, if_false, hyT, if_pos]
        dsimp [rawProduct]
        positivity
      · simp only [hyt, if_false, hyT, if_false]
        exact le_rfl
  have hmonoNonneg : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
      0 ≤ c23PastIntegral d t
        (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) := by
    intro t ht
    have hpowerNonneg : 0 ≤ c23PastIntegral d t
        (fun y => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientFn d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ y‖ ^ p.val) := by
      unfold c23PastIntegral
      exact integral_nonneg fun y => by split_ifs <;> positivity
    exact le_trans (mul_nonneg hc.le hpowerNonneg) (hB9 t ht)
  have hC21time : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
      (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
          ⟨t, ht⟩‖ ^ 2 +
        c23PastIntegral d t
          (c23MonotonicityIntegrand d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂) ≤
      c23PastIntegral d t rawProduct := by
    intro t ht
    have h := hC21 t ht
    simpa only [hC21Mono, rawProduct] using h
  have hHalfRhs : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
      (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
          ⟨t, ht⟩‖ ^ 2 ≤ c23PastIntegral d t rawProduct := by
    intro t ht
    have h := hC21time t ht
    have hnonneg := hmonoNonneg t ht
    linarith
  have hTimeBound : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T),
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
          ⟨t, ht⟩‖ ^ 2 ≤
        2 * (1 / cp) ^ (1 / (p.val - 1)) * e ^ (p.val / (p.val - 1)) := by
    intro t ht
    have hHalfEg : (1 / 2 : ℝ) * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
          ⟨t, ht⟩‖ ^ 2 ≤ e * g := by
      exact (hHalfRhs t ht).trans ((hRhsMonotone t ht).trans (by simpa only [rawProduct, e, g] using hHolderT))
    exact hscalar.2 _ hHalfEg
  have hSup : sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ t‖ ^ 2)) ≤
      2 * (1 / cp) ^ (1 / (p.val - 1)) * e ^ (p.val / (p.val - 1)) := by
    let t0 : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := ⟨0, le_rfl, d.T_pos.le⟩
    let f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → ℝ := fun t =>
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ t‖ ^ 2
    have hne : (Set.range f).Nonempty := ⟨f t0, ⟨t0, rfl⟩⟩
    change sSup (Set.range f) ≤ _
    apply csSup_le hne
    rintro _ ⟨t, rfl⟩
    exact hTimeBound t.1 t.2
  exact ⟨hC21time, hmonoNonneg, hHalfRhs, hRhsMonotone,
    (by simpa only [cp, e] using hTimeBound), (by simpa only [cp, e] using hSup)⟩

/-- For the two canonical regularized solutions, one for `d` and one for the second
datum, the degenerate stability estimate holds with a constant depending only
on `p`, uniformly in the dimension and source data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23_parent (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
        (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
        (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
        (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
        (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)),

        let E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
          (r₂.maps.G r₂.selected.base.objects.w)
        let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
        let e := ‖E‖
        let g := ‖G‖
        sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ t‖ ^ 2)) +
          g ^ p.val ≤ Cp * e ^ (p.val / (p.val - 1)) := by
  let cp := Wiener.Resolutivity.Obstacle.c23B9Constant p
  let Cp := (1 / cp) ^ (p.val / (p.val - 1)) +
    2 * (1 / cp) ^ (1 / (p.val - 1))
  have hc : 0 < cp := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp.le).1
  have hCp : 0 < Cp := by
    dsimp [Cp]
    positivity
  refine ⟨Cp, hCp, ?_⟩
  intro n d bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  have hC21 := Wiener.Resolutivity.Obstacle.c23_c21_from_adapter hp d bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  dsimp only
  let E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
    (r₂.maps.G r₂.selected.base.objects.w)
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  let e := ‖E‖
  let g := ‖G‖
  have h1 := Wiener.Resolutivity.Obstacle.c23_step1 hp d bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  rcases h1 with ⟨_, _, _, _, _, hgrad, _⟩
  have h2 := Wiener.Resolutivity.Obstacle.c23_step2 hp d bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
  rcases h2 with ⟨_, _, _, _, _, hsup⟩
  have hsum :
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ t‖ ^ 2)) +
        g ^ p.val ≤
        2 * (1 / cp) ^ (1 / (p.val - 1)) * e ^ (p.val / (p.val - 1)) +
          (1 / cp) ^ (p.val / (p.val - 1)) * e ^ (p.val / (p.val - 1)) := by
    exact add_le_add hsup (by simpa only [g, E, G, e, cp] using hgrad)
  calc
    _ ≤ 2 * (1 / cp) ^ (1 / (p.val - 1)) * e ^ (p.val / (p.val - 1)) +
          (1 / cp) ^ (p.val / (p.val - 1)) * e ^ (p.val / (p.val - 1)) := hsum
    _ = Cp * e ^ (p.val / (p.val - 1)) := by
      dsimp [Cp]
      ring

end Wiener.Resolutivity.Obstacle
end
