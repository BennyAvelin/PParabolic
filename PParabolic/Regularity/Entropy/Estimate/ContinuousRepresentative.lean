/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Inner physical mass and identification for continuous solution representatives. -/

public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- Continuity on an open set rules out arbitrary exceptional-value changes. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {s : Set X} (hs : IsOpen s)
    {f : X → ℝ} (hf : ContinuousOn f s) {C : ℝ}
    (hae : ∀ᵐ x ∂μ.restrict s, f x ≤ C) : ∀ x ∈ s, f x ≤ C := by
  have heq : (fun x => min (f x) C) =ᵐ[μ.restrict s] f :=
    hae.mono (fun _ hx => min_eq_left hx)
  have hall := Measure.eqOn_open_of_ae_eq heq hs (hf.inf continuousOn_const) hf
  intro x hx
  calc
    f x = min (f x) C := (hall hx).symm
    _ ≤ C := min_le_right _ _

/-- The actual essential bound of a continuous representative holds at every
point of its open physical cylinder. -/
private theorem abs_le_on_cylinder_of_ae {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} {U : PParabolic.Space n × ℝ → ℝ}
    (hU : ContinuousOn U (D ×ˢ Ioo a b)) {H : ℝ}
    (hbound : ∀ᵐ y ∂(volume.restrict D).prod (volume.restrict (Ioo a b)),
      |U y| ≤ H) : ∀ y ∈ D ×ˢ Ioo a b, |U y| ≤ H := by
  rw [Measure.prod_restrict] at hbound
  exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae (hD.prod isOpen_Ioo) hU.abs hbound

/-- For a continuous representative, the genuine mass on an inner physical
ball is continuous in time. Its boundedness and slice integrability are proved
from the original cylinder essential bound. -/
private theorem continuousOn_inner_mass {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b r : ℝ} {U : PParabolic.Space n × ℝ → ℝ}
    (hU : ContinuousOn U (D ×ˢ Ioo a b)) {H : ℝ}
    (hbound : ∀ᵐ y ∂(volume.restrict D).prod (volume.restrict (Ioo a b)),
      |U y| ≤ H)
    (hsub : PParabolic.euclideanBall (n := n) r ⊆ D) :
    ContinuousOn (fun t => ∫ x in PParabolic.euclideanBall r, U (x,t)) (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) r)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top.ne
  have hA := (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).measurableSet
  have hb := abs_le_on_cylinder_of_ae hD hU hbound
  apply continuousOn_of_dominated (bound := fun _ => H)
  · intro t ht
    apply ContinuousOn.aestronglyMeasurable (s := PParabolic.euclideanBall r) _ hA
    exact hU.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨hsub hx, ht⟩)
  · intro t ht
    filter_upwards [ae_restrict_mem hA] with x hx
    exact hb (x,t) ⟨hsub hx, ht⟩
  · exact integrable_const H
  · filter_upwards [ae_restrict_mem hA] with x hx
    exact hU.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hsub hx, ht⟩)

/-- A bound at almost every identified energy slice extends to every time of
the continuous representative by proved mass continuity. This is the final
representative-transfer step, not an entropy estimate or a PDE theorem. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.inner_mass_le_of_ae {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b r : ℝ} {U : PParabolic.Space n × ℝ → ℝ}
    (hU : ContinuousOn U (D ×ˢ Ioo a b)) {H : ℝ}
    (hbound : ∀ᵐ y ∂(volume.restrict D).prod (volume.restrict (Ioo a b)),
      |U y| ≤ H)
    (hsub : PParabolic.euclideanBall (n := n) r ⊆ D) {C : ℝ}
    (hmass : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∫ x in PParabolic.euclideanBall r, U (x,t)) ≤ C) :
    ∀ t ∈ Ioo a b, (∫ x in PParabolic.euclideanBall r, U (x,t)) ≤ C :=
  PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae isOpen_Ioo (Wiener.LocalEnergy.Entropy.Estimate.continuousOn_inner_mass hD hU hbound hsub) hmass

/-- Continuous energy-trace mass and continuous raw-representative mass agree
at every time once their genuine almost-everywhere slice sharing is known. -/
private theorem eqOn_inner_mass_of_ae {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b r : ℝ} {U : PParabolic.Space n × ℝ → ℝ}
    (hU : ContinuousOn U (D ×ˢ Ioo a b)) {H : ℝ}
    (hbound : ∀ᵐ y ∂(volume.restrict D).prod (volume.restrict (Ioo a b)),
      |U y| ≤ H)
    (hsub : PParabolic.euclideanBall (n := n) r ⊆ D)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Ioo a b))
    (hshare : m =ᵐ[volume.restrict (Ioo a b)]
      fun t => ∫ x in PParabolic.euclideanBall r, U (x,t)) :
    EqOn m (fun t => ∫ x in PParabolic.euclideanBall r, U (x,t)) (Ioo a b) :=
  Measure.eqOn_open_of_ae_eq hshare isOpen_Ioo hm
    (continuousOn_inner_mass hD hU hbound hsub)

end Wiener.LocalEnergy.Entropy.Estimate
