/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteIntrinsicRecurrence
public import PParabolic.Equation.Weak.Basic.Definitions

/-! Source normalization for the forced waiting representative proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Filter Classical
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierB.ExistsForcedWaitingRepresentative

private theorem cylinder_ae {n : ℕ}
    (fdagger f : PParabolic.Space n × ℝ → ℝ)
    (hEq : fdagger =ᵐ[volume] f) (D : Set (PParabolic.Space n)) (b T : ℝ) :
    fdagger =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] f := by
  change fdagger =ᵐ[(volume.restrict D).prod (volume.restrict (Ioo b T))] f
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ae_restrict_of_ae hEq

private theorem cylinder_le_volume {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ volume := by
  change (volume.restrict D).prod (volume.restrict (Ioo b T)) ≤ volume
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact Measure.restrict_le_self

private theorem dyadic_ae {n : ℕ}
    (fdagger f : PParabolic.Space n × ℝ → ℝ)
    (hEq : fdagger =ᵐ[volume] f) (R : ℝ) (j : ℤ) :
    fdagger =ᵐ[((volume.restrict (PParabolic.euclideanBall (n := n) R)).prod
      (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime j)
        (-2 * PParabolic.Capacity.Necessity.dyadicTime j))))] f := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ae_restrict_of_ae hEq

/-- (manuscript, `lem:forced-waiting`): normalize one source by its compact support and a.e. sign,
preserving its a.e. class, every finite cylinder source class, every compact smooth test
integral, and all source dyadic ball-strip integrals.
-/
theorem exists_essentially_bounded_source_representative_preserving_dyadic_integrals {n : ℕ}
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f ⊤ (volume : Measure (PParabolic.Space n × ℝ)))
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K)
    (hsupport : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), z ∉ K → f z = 0)
    (hnonneg : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), 0 ≤ f z) :
    ∃ fdagger : PParabolic.Space n × ℝ → ℝ,
      fdagger = (fun z => if z ∈ K then max (f z) 0 else 0) ∧
      fdagger =ᵐ[volume] f ∧
      (∀ z, 0 ≤ fdagger z) ∧
      Function.support fdagger ⊆ K ∧
      MemLp fdagger ⊤ (volume : Measure (PParabolic.Space n × ℝ)) ∧
      (∀ (D : Set (PParabolic.Space n)) (b T : ℝ),
        MemLp fdagger ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      (∀ (D : Set (PParabolic.Space n)) (b T : ℝ),
        (MemLp fdagger ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ↔
          MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))) ∧
      (∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
        (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)),
        (∫ z, fdagger z * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ z, f z * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ R : ℝ, 0 < R → ∀ j : ℤ,
        let μ := (volume.restrict (PParabolic.euclideanBall (n := n) R)).prod
          (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime j)
            (-2 * PParabolic.Capacity.Necessity.dyadicTime j)))
        (∫ z, fdagger z ∂μ) = ∫ z, f z ∂μ) := by
  classical
  let fdagger : PParabolic.Space n × ℝ → ℝ := fun z =>
    if z ∈ K then max (f z) 0 else 0
  have hEq : fdagger =ᵐ[volume] f := by
    filter_upwards [hnonneg, hsupport] with z hz_nonneg hz_support
    by_cases hz : z ∈ K
    · simp [fdagger, hz, max_eq_left hz_nonneg]
    · simp [fdagger, hz, hz_support hz]
  have hmem : MemLp fdagger ⊤ (volume : Measure (PParabolic.Space n × ℝ)) :=
    (memLp_congr_ae hEq).2 hf
  have hlocal : ∀ (D : Set (PParabolic.Space n)) (b T : ℝ),
      MemLp fdagger ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    intro D b T
    have hmem_f := hf.mono_measure (cylinder_le_volume D b T)
    exact (memLp_congr_ae (cylinder_ae fdagger f hEq D b T)).2 hmem_f
  refine ⟨fdagger, rfl, hEq, ?_, ?_, hmem, hlocal, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ K
    · simp [fdagger, hz]
    · simp [fdagger, hz]
  · intro z hz
    by_contra hnot
    apply hz
    simp [fdagger, hnot]
  · intro D b T
    exact memLp_congr_ae (cylinder_ae fdagger f hEq D b T)
  · intro D b T φ
    apply integral_congr_ae
    filter_upwards [cylinder_ae fdagger f hEq D b T] with z hz
    exact congrArg (fun r : ℝ => r * φ.val z) hz
  · intro R hR j
    apply integral_congr_ae
    filter_upwards [dyadic_ae fdagger f hEq R j] with z hz
    exact hz
