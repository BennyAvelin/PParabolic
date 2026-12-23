/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.CapacitaryPotential
import PParabolic.Equation.Weak.SignAndConstants
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
import PParabolic.GeneralReference.Capacity.ExistsUniqueCapacitaryMeasure

/-! Empty compact-obstacle data have zero potential, Riesz measure, and capacity. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

private theorem zero_is_riesz_measure {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) :
    IsRieszMeasure p U (fun _ => (0 : ℝ)) (0 : Measure U) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  refine ⟨fun _ => 0, ?_, ?_⟩
  · refine ⟨aestronglyMeasurable_const, ?_⟩
    intro D hD b T hbt hc hsub
    exact Equation.Internal.Comparison.constant_energy p
      (Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hbt hc) b T 0
  · intro φ
    have hzero (y : Space n × ℝ) :
        Equation.LocalEnergy.Weak.weakIntegrand p (fun _ => (0 : ℝ))
          (fun _ => (0 : HilbertVec n)) φ y = 0 := by
      simp [Equation.LocalEnergy.Weak.weakIntegrand]
    constructor
    · have hInt : Integrable (fun _ : Space n × ℝ => (0 : ℝ)) (volume.restrict U) :=
        integrable_zero (Space n × ℝ) ℝ (volume.restrict U)
      exact hInt.congr (Eventually.of_forall fun y => (hzero y).symm)
    · simp_rw [hzero]
      simp

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`, `subsec:capacity-proof`): For every
Wiener exponent and positive-height reference datum with empty compact set, the
canonical potential, its full Riesz measure, and its capacity all vanish. -/
theorem potential_measure_capacity_eq_zero_of_empty {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n)
    (hK : d.compactSet = ∅) :
    GeneralReference.capacitaryPotential hn p hp d = (fun _ => 0) ∧
    GeneralReference.capacitaryMeasure hn p hp d = 0 ∧
    GeneralReference.parabolicCapacity hn p hp d = 0 := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  have hUopen : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hQopen : IsOpen (GeneralReference.cylinder d.toReferenceCylinder) := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hObstacle : (GeneralReference.compactObstacle d).function = fun _ => (0 : ℝ) := by
    funext z
    simp [GeneralReference.compactObstacle, hK]
  have hzeroMajorant :
      (fun _ => (0 : EReal)) ∈ Supersolutions.Comparison.pointwiseMajorants p U
        (GeneralReference.compactObstacle d).function :=
    Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants
      p U hUopen (GeneralReference.compactObstacle d).function 0 le_rfl (by
        intro y hy
        simp [hObstacle])
  have hred (z : U) :
      Supersolutions.Comparison.pointwiseReduction p U
        (GeneralReference.compactObstacle d).function z.val = 0 := by
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U
        (GeneralReference.compactObstacle d).function, v.val z.val) = 0
    apply le_antisymm
    · exact iInf_le_of_le
        (⟨(fun _ => (0 : EReal)), hzeroMajorant⟩ :
          Supersolutions.Comparison.pointwiseMajorants p U
            (GeneralReference.compactObstacle d).function) (by simp)
    · apply le_iInf
      intro v
      exact (v.property.2 z.val z.property).1
  have hregularized (z : U) :
      Analysis.Comparison.lowerRegularization U
        (Supersolutions.Comparison.pointwiseReduction p U
          (GeneralReference.compactObstacle d).function) z.val = 0 := by
    have henv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
      U hUopen (Supersolutions.Comparison.pointwiseReduction p U
        (GeneralReference.compactObstacle d).function)
    have hzero : LowerSemicontinuousOn (fun _ : Space n × ℝ => (0 : EReal)) U :=
      continuousOn_const.lowerSemicontinuousOn
    have hlo : Analysis.Comparison.lowerRegularization U
        (Supersolutions.Comparison.pointwiseReduction p U
          (GeneralReference.compactObstacle d).function) z.val ≤ 0 := by
      calc
        _ ≤ Supersolutions.Comparison.pointwiseReduction p U
            (GeneralReference.compactObstacle d).function z.val :=
          henv.2.1 z.val z.property
        _ = 0 := hred z
    have hhi : (0 : EReal) ≤ Analysis.Comparison.lowerRegularization U
        (Supersolutions.Comparison.pointwiseReduction p U
          (GeneralReference.compactObstacle d).function) z.val :=
      henv.2.2 (fun _ => (0 : EReal)) hzero (by
        intro y hy
        rw [hred ⟨y, hy⟩]) z.val z.property
    exact le_antisymm hlo hhi
  obtain ⟨u, hu, _hsuper, _hweak, _hnonneg, _hbound, _hzeroValues,
      _hstrip, _hoffSupport⟩ :=
    PParabolic.GeneralReference.balayage_properties hn p hp d.domain d.bottom
      (GeneralReference.compactObstacle d)
  have hrealZero (z : U) : u z.val = 0 := by
    apply EReal.coe_injective
    calc
      (u z.val : EReal) =
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) z := hu z
      _ = 0 := hregularized z
  have hpotentialFormula : ∀ z : GeneralReference.cylinder d.toReferenceCylinder,
      ((0 : ℝ) : EReal) =
        GeneralReference.balayage p d.domain d.bottom (GeneralReference.compactObstacle d)
          ⟨z.val, z.property.1, z.property.2.1⟩ := by
    intro z
    calc
      ((0 : ℝ) : EReal) = (u z.val : EReal) := by
        rw [hrealZero ⟨z.val, ⟨z.property.1, z.property.2.1⟩⟩]
      _ = GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d)
          ⟨z.val, z.property.1, z.property.2.1⟩ :=
        hu ⟨z.val, ⟨z.property.1, z.property.2.1⟩⟩
  have hpotentialZero :
      (fun _ : GeneralReference.cylinder d.toReferenceCylinder => (0 : ℝ)) =
        GeneralReference.capacitaryPotential hn p hp d :=
    (GeneralReference.capacitaryPotential_characterization hn p hp d
      (fun _ => 0)).mp hpotentialFormula
  have hmeasurePotential :
      GeneralReference.IsPotentialRieszMeasure p
        (GeneralReference.cylinder d.toReferenceCylinder)
        (fun z => GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨z.val, z.property.1, z.property.2.1⟩)
        (0 : Measure (GeneralReference.cylinder d.toReferenceCylinder)) := by
    refine ⟨hQopen, (fun _ => 0), ?_, zero_is_riesz_measure p _⟩
    intro z
    exact hpotentialFormula z
  have hmeasureZero :
      GeneralReference.capacitaryMeasure hn p hp d = 0 := by
    have hcapMeasurePotential :=
      (GeneralReference.capacitaryMeasure_characterization hn p hp d
        (GeneralReference.capacitaryMeasure hn p hp d)).mpr rfl
    have hUnique :=
      PParabolic.GeneralReference.existsUnique_capacitaryMeasure hn p hp d
    exact (hUnique.unique hmeasurePotential hcapMeasurePotential).symm
  have hcapacityZero : GeneralReference.parabolicCapacity hn p hp d = 0 := by
    change GeneralReference.capacitaryMeasure hn p hp d
      (Subtype.val ⁻¹' d.compactSet) = 0
    rw [hmeasureZero]
    simp
  exact ⟨hpotentialZero.symm, hmeasureZero, hcapacityZero⟩

end PParabolic.GeneralReference
