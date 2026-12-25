/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Set Filter
open Wiener.LocalEnergy.Weak
open scoped ENNReal Topology

private theorem source_maps_energy_on {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (u : d.X)
    (hsections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p d.D 0 d.T (maps.P u) (maps.G u) := by
  let hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hw : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.FunctionSpaces.HasWeakGradientOn d.D (fun x => maps.P u (x,t))
        (fun x i => maps.G u (x,t) i) := by
    filter_upwards [hsections.value_sections.holds u, hsections.gradient_sections.holds u]
      with t hp hg
    have hbase : PParabolic.FunctionSpaces.HasWeakGradientOn d.D
        ((u.1 t).val.fst.val.fst : PParabolic.Space n → ℝ)
        (fun x i => (u.1 t).val.fst.val.snd x i) :=
      PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD (u.1 t).val.fst.property
    have hpv := Lp.ext_iff.mp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply p hD (u.1 t))
    have hgv := Lp.ext_iff.mp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (u.1 t))
    have hv : ((u.1 t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        fun x => maps.P u (x,t) := by
      filter_upwards [hp, hpv] with x hpx hx
      exact hx.symm.trans hpx.symm
    have hgrad (i : Fin n) : (fun x => (u.1 t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        fun x => maps.G u (x,t) i := by
      filter_upwards [hg, hgv] with x hgx hx
      exact congrArg (fun z : PParabolic.HilbertVec n => z i) (hx.symm.trans hgx.symm)
    exact PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hv hgrad hbase
  refine ⟨?_, ?_, hw⟩
  · exact Lp.memLp (maps.P u)
  · exact Lp.memLp (maps.G u)

private theorem raw_energy_of_cylinder {n : ℕ} {p : PParabolic.Exponent}
    (D : Set (PParabolic.Space n)) (T : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfull : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D 0 T v g)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D 0 T)))
    (hg : AEStronglyMeasurable g (volume.restrict (PParabolic.spaceTimeCylinder D 0 T))) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder D 0 T) v g := by
  refine ⟨hv, hg, ?_⟩
  intro U _hU _hUc a b hab hcontain
  have hmid : a < (a+b)/2 ∧ (a+b)/2 < b := by constructor <;> linarith only [hab]
  have hsub : U ⊆ D := by
    intro x hx
    have hz : (x, (a+b)/2) ∈ (PParabolic.spaceTimeCylinder D 0 T) := hcontain
      (show (x, (a+b)/2) ∈ closure U ×ˢ Icc a b from
        ⟨subset_closure hx, ⟨hmid.1.le, hmid.2.le⟩⟩)
    exact hz.1
  by_cases hUempty : U = ∅
  · subst U
    refine ⟨?_, ?_, ?_⟩
    · simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    · simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    · exact Eventually.of_forall fun _ i φ _ _ _ => by simp
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hUempty
    have ht : Ioo a b ⊆ Ioo 0 T := by
      intro t ht
      have hz : (x,t) ∈ (PParabolic.spaceTimeCylinder D 0 T) := hcontain
        (show (x,t) ∈ closure U ×ˢ Icc a b from
          ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩)
      exact hz.2
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hfull) hsub ht)


private theorem source_maps_raw_energy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (u : d.X)
    (hsections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q (maps.P u) (maps.G u) := by
  have hfull : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p d.D 0 d.T (maps.P u) (maps.G u) :=
    source_maps_energy_on d maps u hsections
  have hv : AEStronglyMeasurable (maps.P u) (volume.restrict d.Q) :=
    Eq.mp (congrArg
      (fun ν : Measure (PParabolic.Space n × ℝ) => AEStronglyMeasurable (maps.P u) ν)
      (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm) (Lp.memLp (maps.P u)).aestronglyMeasurable
  have hg : AEStronglyMeasurable (maps.G u) (volume.restrict d.Q) :=
    Eq.mp (congrArg
      (fun ν : Measure (PParabolic.Space n × ℝ) => AEStronglyMeasurable (maps.G u) ν)
      (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm) (Lp.memLp (maps.G u)).aestronglyMeasurable
  exact raw_energy_of_cylinder d.D d.T (maps.P u) (maps.G u) hfull hv hg

/-- The fixed source Bochner element has its identified joint weak gradient. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_bochner_hasEnergyOnOpen {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (hH : PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections H) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H) := by
  rcases hH with ⟨hs⟩
  exact Wiener.Resolutivity.Argument.source_maps_raw_energy d H.maps H.value hs

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveEnergyXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

/-- Negating the same source element negates its actual joint value and gradient. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_energy_neg_hasEnergyOnOpen {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (hsections : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q
      ((-PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : PParabolic.Space n × ℝ → ℝ)
      ((-PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
        PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by
  rcases hsections with ⟨hs⟩
  have he := Wiener.Resolutivity.Argument.source_maps_raw_energy d u.maps (-u.value) hs
  have hp : u.maps.P (-u.value) = -(u.maps.P u.value) := u.maps.P.map_neg u.value
  have hg : u.maps.G (-u.value) = -(u.maps.G u.value) := u.maps.G.map_neg u.value
  change PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q
    ((-(u.maps.P u.value) : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : PParabolic.Space n × ℝ → ℝ)
    ((-(u.maps.G u.value) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
      PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
  exact Eq.mp (congrArg₂
    (fun (f : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n))
    hp hg) he

end Wiener.Resolutivity.Argument
end
