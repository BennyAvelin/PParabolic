/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegData
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener

/-- Negating a graph path preserves its space-time integrability and identifies
its inclusion almost everywhere with the negated continuous source path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_path_ae {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D) (a b : ℝ)
    (w : ℝ → PParabolic.MixedGraph p hD)
    (hwlp : MemLp w p.q (volume.restrict (Ioo a b)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior) :
    MemLp (-w) p.q (volume.restrict (Ioo a b)) ∧
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (-U).interior ∧
    (∀ t : ℝ, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t) =
      -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) := by
  have hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (-U).interior := by
    filter_upwards [hUrep] with t ht
    calc
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t.val) =
          -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val) := by simp [map_neg]
      _ = -U.interior t := congrArg Neg.neg ht
      _ = (-U).interior t := by rfl
  have hpoint : ∀ t : ℝ, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t) =
      -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) := by
    intro t
    simp [map_neg]
  exact ⟨hwlp.neg, hrep, hpoint⟩

/-- The earlier graph-path conclusion follows when the original graph path is
continuous in the source inclusion. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_path_continuous_compat {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D) (a b : ℝ)
    (w : ℝ → PParabolic.MixedGraph p hD)
    (hwlp : MemLp w p.q (volume.restrict (Ioo a b)))
    (hwcont : ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) (Icc a b)) :
    MemLp (-w) p.q (volume.restrict (Ioo a b)) ∧
    ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-w) t)) (Icc a b) ∧
    (∀ t : ℝ, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-w) t) =
      -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) := by
  let U : PParabolic.FunctionSpaces.Evolution.HPath D a b :=
    ⟨fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t), hwcont.domRestrict⟩
  have hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior := by
    filter_upwards with t
    rfl
  have hnew := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_path_ae p hD a b w hwlp U hUrep
  have hfun : (fun t : ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-w) t)) =
      (fun t => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) := by
    funext t
    simp [map_neg]
  have hcont : ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-w) t)) (Icc a b) := by
    rw [hfun]
    exact hwcont.neg
  exact ⟨hnew.1, hcont, hnew.2.2⟩
end Wiener.Resolutivity.Dirichlet
