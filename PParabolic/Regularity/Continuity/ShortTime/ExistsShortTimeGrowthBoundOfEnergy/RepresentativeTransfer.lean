/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction

import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Equation.Weak.Trace.HorizonEnergy
import PParabolic.Regularity.Continuity.RepresentativeOverlap
import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousForcedSlabRepresentative.Proof
import PParabolic.Regularity.Continuity.Representatives.ContinuousRepresentativeEqL1PathEverySlice.Proof

/-! Proof glue for the short-time growth-bound This constructs one bounded continuous representative
from the energy data while retaining the supplied path, gradient, and raw equation conclusions. -/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierB.ExistsShortTimeGrowthBoundOfEnergy

/-- In dimension at least two and for p > 2, take a nonnegative bounded whole-space p-Laplace energy
solution with essentially bounded, nonnegative compactly supported forcing and an identified L¹
path. A bounded continuous representative identifies that same path and retains the given energy
gradient and raw forced equation. -/
theorem exists_bounded_continuous_representative_with_energy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (b T : ℝ) (hT : 0 < T)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hball : ∀ R : ℝ, 0 < R →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        (PParabolic.euclideanBall R) b (b + T) U G)
    (hraw : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation
      p Set.univ b (b + T) U f G)
    (hf : MemLp f ⊤
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b + T)))
    (_hfsupport : ∃ Kf : Set (PParabolic.Space n × ℝ), IsCompact Kf ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b + T),
        y ∉ Kf → f y = 0)
    (_hfnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      Set.univ b (b + T), 0 ≤ f y)
    (hUbound : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      Set.univ b (b + T), 0 ≤ U y ∧ U y ≤ M)
    (Q : C(Ico b (b + T), Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hQ : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b + T),
      (Q ⟨t.val, t.property.1.le, t.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
        (fun x => U (x, t.val))) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.spaceTimeCylinder Set.univ b (b + T)) ∧
      V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b + T)] U ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ PParabolic.spaceTimeCylinder Set.univ b (b + T),
        0 ≤ V z ∧ V z ≤ M) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b + T),
        (Q ⟨t.val, t.property.1.le, t.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          (fun x => V (x, t.val))) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          (PParabolic.euclideanBall R) b (b + T) V G) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b (b + T) V G ∧
      (∀ R : ℝ, 0 < R → ∀ s : ℝ, b < s → s < b + T →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          (PParabolic.euclideanBall (2 * R)) b s V G) ∧
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation
        p Set.univ b (b + T) V f G := by
  classical
  have hbt : b < b + T := by linarith
  rcases hUbound with ⟨M, hUbound⟩
  let M0 : ℝ := max M 0
  have hM0 : 0 ≤ M0 := by simp [M0]
  have hUbound0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      Set.univ b (b + T), 0 ≤ U y ∧ U y ≤ M0 := by
    filter_upwards [hUbound] with y hy
    exact ⟨hy.1, hy.2.trans (le_max_left M 0)⟩
  have hUabs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      Set.univ b (b + T), |U y| ≤ M0 := by
    filter_upwards [hUbound0] with y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2
  have hlocalU :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.hasLocalEnergy_of_forall_ball_energy p b (b + T) hbt U G hball).1
  obtain ⟨V, hVcont, hVeq, _hVabs⟩ :=
    PParabolic.Internal.TierB.exists_continuous_forced_slab_representative
      hn p hp b (b + T) M0 hbt hM0 U f G hlocalU hraw hf hUabs

  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder Set.univ b (b + T)
  have hΩopen : IsOpen Ω := by
    simpa only [Ω, PParabolic.spaceTimeCylinder] using
      (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))).prod isOpen_Ioo
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (n := n) (Set.univ : Set (PParabolic.Space n)) b (b + T) =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict Ω := by
    change (volume.restrict (Set.univ : Set (PParabolic.Space n))).prod
        (volume.restrict (Ioo b (b + T))) =
      volume.restrict (Set.univ ×ˢ Ioo b (b + T))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hVeq' : V =ᵐ[volume.restrict Ω] U := by
    simpa only [hmeasure] using hVeq
  have hUbound0' : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U z ∧ U z ≤ M0 := by
    simpa only [hmeasure] using hUbound0
  have hpoint : ∀ z ∈ Ω, 0 ≤ V z ∧ V z ≤ M0 :=
    (PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives (n := n)).2.1
      Ω U V 0 M0 hΩopen hVcont hVeq' hUbound0'

  have hballV : ∀ R : ℝ, 0 < R →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        (PParabolic.euclideanBall R) b (b + T) V G := by
    intro R hR
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (n := n) (PParabolic.euclideanBall R) b (b + T) ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (n := n) (Set.univ : Set (PParabolic.Space n)) b (b + T) :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
        (n := n) (D := Set.univ) (U := PParabolic.euclideanBall R)
        (b := b) (T := b + T) (a := b) (c := b + T)
        (subset_univ _) (by intro _ ht; exact ht)
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hball R hR) (ae_mono hμ hVeq.symm) Filter.EventuallyEq.rfl
  have hballwiseV :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.hasLocalEnergy_of_forall_ball_energy p b (b + T) hbt V G hballV
  have hrawVandLocal := PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation.congr_ae_value_source_and_energy
    (n := n) (p := p) (D := Set.univ) isOpen_univ hbt hlocalU hraw hVeq.symm
      Filter.EventuallyEq.rfl

  have hprod : (volume : Measure (PParabolic.Space n)).prod
        (volume.restrict (Ioo b (b + T))) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict
        ((Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b + T)) := by
    calc
      (volume : Measure (PParabolic.Space n)).prod
          (volume.restrict (Ioo b (b + T))) =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (n := n) (Set.univ : Set (PParabolic.Space n)) b (b + T) := by
            simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
              Measure.restrict_univ]
      _ = (volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b + T)) := by
            simpa only [Ω, PParabolic.spaceTimeCylinder] using hmeasure
  have hVeqprod : V =ᵐ[volume.prod (volume.restrict (Ioo b (b + T)))] U := by
    rw [hprod]
    simpa only [Ω, PParabolic.spaceTimeCylinder] using hVeq'
  have hsections := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hVeqprod)
  let Qreal : ℝ → PParabolic.Space n → ℝ := fun t =>
    if ht : t ∈ Ioo b (b + T) then
      (Q ⟨t, ht.1.le, ht.2⟩ : PParabolic.Space n → ℝ)
    else 0
  have hshareReal : ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
      (fun x => V (x, t)) =ᵐ[volume] Qreal t := by
    filter_upwards [hsections, ae_restrict_mem isOpen_Ioo.measurableSet] with t hsec ht
    have hQslice := hQ ⟨t, ht.1, ht.2⟩
    have hsec' : (fun x : PParabolic.Space n => V (x, t)) =ᵐ[volume]
        (fun x => U (x, t)) := by
      filter_upwards [hsec] with x hx
      exact hx
    simpa only [Qreal, dif_pos ht] using hsec'.trans hQslice.symm
  have hshareSub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b + T),
      (fun x => V (x, t.val)) =ᵐ[volume] Qreal t.val :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hshareReal
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b + T),
      (fun x => V (x, t.val)) =ᵐ[volume]
        (Q ⟨t.val, t.property.1.le, t.property.2⟩ : PParabolic.Space n → ℝ) := by
    filter_upwards [hshareSub] with t ht
    simpa only [Qreal, dif_pos t.property] using ht
  have hQall :=
    PParabolic.Internal.TierB.continuous_representative_eq_l1_path_every_slice
      b (b + T) hbt V hVcont Q hshare
  have hballwiseVbottom : ∀ R : ℝ, 0 < R → ∀ s : ℝ, b < s → s < b + T →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        (PParabolic.euclideanBall (2 * R)) b s V G := hballwiseV.2
  refine ⟨V, hVcont, hVeq, ⟨M0, hM0, hpoint⟩, ?_, hballV,
    hrawVandLocal.2, hballwiseVbottom, hrawVandLocal.1⟩
  intro t
  exact (hQall t).symm

end PParabolic.Internal.TierB.ExistsShortTimeGrowthBoundOfEnergy
