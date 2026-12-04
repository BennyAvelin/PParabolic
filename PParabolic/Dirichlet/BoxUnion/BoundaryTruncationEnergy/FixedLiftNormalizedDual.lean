/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CombinedIncrement
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ScalarPairing
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dualNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dualNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dualCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

/-- The ordinary derivative and normalized dual increment for a previously
fixed source lift and its already identified continuous path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_fixed_lift_normalized_dual_increment {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (η : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * η t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv η t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F₀.toFun (x,t.val)) :
    ∃ Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => fderiv ℝ F₀.toFun (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∧
      let f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t =>
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) + PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
      let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
        ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
          (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
      let g0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
      MemLp g0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), s.val ≤ t.val → ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (Z0 t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (Z0 s) =
            ∫ τ, g0 τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hlifts := PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_hpath_and_timeDerivative hD hDb F₀
  obtain ⟨L',Ld,G,hL',hLd,hG,hGc,hGnear⟩ := hlifts
  have hLeq : L' = L := by
    ext t
    exact (hL' t).trans (hL t).symm
  subst L'
  have hcomb := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_combined_increment hn hD hDb hT p u hu U hU f0 hf0 hweak
    F₀ L Ld G hG hGc hGnear hL hLd
  have hf := hcomb.1
  have hinc := hcomb.2
  have hnorm := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_scalar_increment_pairing_limits.{0,0} hT (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (U+L)
    p _ hf hinc (fun _ => 0) (by exact MemLp.zero)
  exact ⟨Ld,hLd,hf,hnorm.1,hinc,hnorm.2.2.1⟩

end Wiener.Resolutivity.Dirichlet
end
