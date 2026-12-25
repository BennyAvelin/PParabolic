/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Measure
public import PParabolic.Regularity.Singular.Reflection.PullbackL2
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Actual bounded L² restriction and reflection on the source cap. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

private theorem map_restrict_le_of_mapsTo {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {F : α → β} (hF : MeasurePreserving F μ ν) {G : Set α} {D : Set β}
    (hD : MeasurableSet D) (hmap : MapsTo F G D) :
    (μ.restrict G).map F ≤ ν.restrict D := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply hF.measurable hS, Measure.restrict_apply (hS.preimage hF.measurable),
    Measure.restrict_apply hS]
  calc
    μ (F ⁻¹' S ∩ G) ≤ μ (F ⁻¹' (S ∩ D)) :=
      measure_mono (fun x hx => ⟨hx.1,hmap hx.2⟩)
    _ = ν (S ∩ D) := hF.measure_preimage (hS.inter hD).nullMeasurableSet

/-- The actual reflected-cap pushforward is dominated by the original ball measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.map_reflectionCap_le {n : ℕ} {R a : ℝ} (hR : 0 < R)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a) :
    (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)).map (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a) ≤
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)) :=
  Wiener.LocalEnergy.Singular.map_restrict_le_of_mapsTo (PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_planeReflection e he a)
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) (6*R)).measurableSet (fun _ hx => PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_maps_ball hR e he ha hx)

/-- Restriction of the actual original L² class to the cap, as a continuous linear contraction. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictionL2 {n : ℕ} (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ) :
    PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)) →L[ℝ] PParabolic.FunctionSpaces.ValueLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.dominatedPullbackL2 id measurable_id (by
    rw [Measure.map_id]
    exact Measure.restrict_mono
      (show PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a ⊆
        PParabolic.euclideanBall (6 * R) from Set.inter_subset_left) le_rfl)

/-- Literal reflected pullback of the original L² class to the cap, as a continuous linear contraction. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectionL2 {n : ℕ} {R a : ℝ} (hR : 0 < R)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a) :
    PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)) →L[ℝ] PParabolic.FunctionSpaces.ValueLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.dominatedPullbackL2 (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_planeReflection e he a).measurable
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.map_reflectionCap_le hR e he ha)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capRestrictionL2 {n : ℕ} (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ)
    (f : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R))) :
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictionL2 R e a f : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)] f :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_dominatedPullbackL2 _ _ _ f

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capReflectionL2 {n : ℕ} {R a : ℝ} (hR : 0 < R)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    (f : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R))) :
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectionL2 hR e he ha f : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)]
      (fun x => f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_dominatedPullbackL2 _ _ _ f

/-- The actual reflected path remains continuous in the cap L² norm at every closed time. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedPath {n : ℕ} {R a b T : ℝ} (hR : 0 < R)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) b T) : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) b T :=
  ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectionL2 hR e he ha (u t),
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectionL2 hR e he ha).continuous.comp u.continuous⟩

/-- The actual restricted path remains continuous in the cap L² norm at every closed time. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedPath {n : ℕ} {R b T : ℝ} (e : PParabolic.HilbertVec n) (a : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) b T) : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) b T :=
  ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictionL2 R e a (u t),
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictionL2 R e a).continuous.comp u.continuous⟩


/-- The cap is open in the original coordinate topology. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap {n : ℕ} (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ) :
    IsOpen (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) := by
  have hc : Continuous (fun x : PParabolic.Space n => inner ℝ (PParabolic.HilbertVec.ofVec x) e) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.inner continuous_const
  exact (PParabolic.Analysis.isOpen_euclideanBall (6*R)).inter (isOpen_Ioi.preimage hc)

/-- The reflected initial datum dominates the actual zero datum on the cap.
Both sides are the bounded pullbacks of the original initial L² class. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.initial_cap_order {n : ℕ} {R a : ℝ} (hR : 0 < R)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    (f : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
    (hf : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ f x)
    (hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → f x = 0) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
      PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictionL2 R e a f x ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectionL2 hR e he ha f x := by
  have hsub : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) ≤ PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)) :=
    Measure.restrict_mono
      (show PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a ⊆
        PParabolic.euclideanBall (6 * R) from Set.inter_subset_left) le_rfl
  have hQ : Measure.QuasiMeasurePreserving (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a)
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) :=
    ⟨(PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_planeReflection e he a).measurable.aemeasurable,
      Measure.absolutelyContinuous_of_le (PParabolic.Regularity.Internal.LocalEnergy.Singular.map_reflectionCap_le hR e he ha)⟩
  filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capRestrictionL2 R e a f, PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capReflectionL2 hR e he ha f,
    ae_mono hsub hs, MeasureTheory.QuasiMeasurePreserving.ae hQ hf,
    ae_restrict_mem (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a).measurableSet] with x hv hr hzero hnonneg hx
  rw [hv,hr,hzero (fun hy => Set.disjoint_left.mp (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_disjoint_inner e he ha) hx hy)]
  exact hnonneg

end Wiener.LocalEnergy.Singular
