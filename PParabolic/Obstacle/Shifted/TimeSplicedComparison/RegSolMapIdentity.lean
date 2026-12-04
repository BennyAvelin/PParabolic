/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The two time-spliced source data share their value and gradient maps. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

/-- The zero regularization is admissible in the degenerate range. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible {p : PParabolic.Exponent} (hp : 2 < p.val) :
    if p.val ≤ 2 then 0 < (0 : NNReal) ∧ (0 : NNReal) ≤ 1 else (0 : NNReal) = 0 := by
  simp [not_le_of_gt hp]

/-- The Lp property is proved from the given smooth data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N) :
    MemLp B p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp
    { d with
      aNeighborhood := N
      aNeighborhood_open := hN
      aExtension := B
      aExtension_smooth := hB
      aNeighborhood_contains_closedCylinder := hC }

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_value_maps_agree {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (sigma : NNReal)
    (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := bNeighborhood, isOpen_neighborhood := hbOpen, field := bExtension, smooth := hbSmooth, covers := hbContains, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d bNeighborhood hbOpen bExtension hbSmooth hbContains } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩)) (u : d.X) :
    s₁.base.maps.P u = s₂.base.maps.P u := by
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hsec₁ := s₁.base.map_sections.value_sections.holds u
  have hsec₂ := s₂.base.map_sections.value_sections.holds u
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      s₁.base.maps.P u (x,t) = s₂.base.maps.P u (x,t) := by
    filter_upwards [hsec₁, hsec₂] with t ht₁ ht₂
    filter_upwards [ht₁, ht₂] with x hx₁ hx₂
    calc
      s₁.base.maps.P u (x,t) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x := hx₁
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x := rfl
      _ = s₂.base.maps.P u (x,t) := hx₂.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      s₁.base.maps.P u y = s₂.base.maps.P u y} := by
    exact (Lp.stronglyMeasurable (s₁.base.maps.P u)).measurableSet_eq_fun
      (Lp.stronglyMeasurable (s₂.base.maps.P u))
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr
    ((Measure.ae_ae_comm hm).mpr hsec)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_gradient_maps_agree {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (sigma : NNReal)
    (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := bNeighborhood, isOpen_neighborhood := hbOpen, field := bExtension, smooth := hbSmooth, covers := hbContains, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d bNeighborhood hbOpen bExtension hbSmooth hbContains } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩)) (u : d.X) :
    s₁.base.maps.G u = s₂.base.maps.G u := by
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hsec₁ := s₁.base.map_sections.gradient_sections.holds u
  have hsec₂ := s₂.base.map_sections.gradient_sections.holds u
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      s₁.base.maps.G u (x,t) = s₂.base.maps.G u (x,t) := by
    filter_upwards [hsec₁, hsec₂] with t ht₁ ht₂
    filter_upwards [ht₁, ht₂] with x hx₁ hx₂
    calc
      s₁.base.maps.G u (x,t) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x := hx₁
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap
            (({ neighborhood := bNeighborhood, isOpen_neighborhood := hbOpen, field := bExtension, smooth := hbSmooth, covers := hbContains, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d bNeighborhood hbOpen bExtension hbSmooth hbContains } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩)
            (u.1 t) x := rfl
      _ = s₂.base.maps.G u (x,t) := hx₂.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      s₁.base.maps.G u y = s₂.base.maps.G u y} := by
    exact (Lp.stronglyMeasurable (s₁.base.maps.G u)).measurableSet_eq_fun
      (Lp.stronglyMeasurable (s₂.base.maps.G u))
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae hm).mpr
    ((Measure.ae_ae_comm hm).mpr hsec)

end Wiener.Resolutivity.Obstacle
end
