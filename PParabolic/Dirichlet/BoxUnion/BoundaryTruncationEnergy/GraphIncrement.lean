/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The graph increment compares two source graph elements. -/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet
open Filter
@[instance_reducible] private noncomputable def sourceMixedGraph_dual_normedSpace_d_d36_graph_increment {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ)
    (inferInstance : RingHomIsometric (RingHom.id ℝ))
    ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : SMulCommClass ℝ ℝ ℝ)

local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropyGraphDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ)
    (inferInstance : RingHomIsometric (RingHom.id ℝ))
    ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : SMulCommClass ℝ ℝ ℝ)

private theorem source_orderedLift_parent_integral_apply
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (μ : Measure (PParabolic.FunctionSpaces.Evolution.Time a b)) (hf : Integrable f μ)
    (v : PParabolic.MixedGraph p hD) :
    ((@MeasureTheory.integral (PParabolic.FunctionSpaces.Evolution.Time a b)
       (StrongDual ℝ (PParabolic.MixedGraph p hD))
       (inferInstance : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)))
       (sourceMixedGraph_dual_normedSpace_d_d36_graph_increment p hD)
       (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b)) μ f) v) =
      ∫ t, f t v ∂μ := by
  exact @ContinuousLinearMap.integral_apply (PParabolic.FunctionSpaces.Evolution.Time a b) ℝ
    (inferInstance : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time a b)) μ ℝ
    (inferInstance : RCLike ℝ)
    (inferInstance : NormedAddCommGroup ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (PParabolic.MixedGraph p hD)
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    f hf v

private theorem source_orderedLift_parent_graph_increment
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 1 ≤ n)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)] U.interior)
    (f : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), f t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hA3 := PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.sourceA3_bounded_open_parent hn p D hD hDb
    (lt_add_of_pos_right a hH) (u := u) (f := f) hu hf hweak
  obtain ⟨W, hW, _hWunique⟩ := hA3
  have hWU : W = U := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_hpath_ext_of_ae hH W U
    (hW.1.symm.trans hUrep)
  have hfSlice (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H)) (hst : s.val ≤ t.val) :
      Integrable f (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    exact (hf.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
  intro s t hst v
  have hvector := hW.2.1 s t hst
  rw [hWU] at hvector
  have hEval := congrArg (fun d : StrongDual ℝ (PParabolic.MixedGraph p hD) => d v) hvector
  exact hEval.trans
    (source_orderedLift_parent_integral_apply (p := p) (hD := hD)
       f
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) (hfSlice s t hst) v)

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_graph_increment_shifted
    {n : ℕ} {D : Set (PParabolic.Space n)} (hn : 1 ≤ n)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let f : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    exact PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a hf0
  have hweak' : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), f t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    intro v φ hφ hc hs
    simpa only [f] using hweak v φ hφ hc hs
  simpa only [f] using
    (Wiener.Resolutivity.Dirichlet.source_orderedLift_parent_graph_increment hn hD hDb hH p
      u hu U hUrep f hf hweak')


end Wiener.Resolutivity.Dirichlet
end
