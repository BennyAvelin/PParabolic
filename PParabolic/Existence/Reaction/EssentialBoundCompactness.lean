/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTimeCompactness
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped Topology ENNReal NNReal
namespace Wiener.DirichletSpace


/-- An essential value bound and a time translation modulus give time Lp compactness. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_timeLp_of_essential_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : PParabolic.IsEnergyExponent n p)
    (b T : ℝ) (hbt : b < T)
    (z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : ∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (A K : ℝ) (hA : ∀ j, (∫ t, ‖z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A)
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hbound : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖(f j).interior t‖ ≤ K)
    (hJ : ∀ j, (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp (z j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (f j).interior)
    (htrans : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T-b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-ρ), ‖(f j).interior (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) -
          (f j).interior (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-ρ)) ≤ η) :
    ∃ hf : ∀ j, MemLp (f j).interior p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      TotallyBounded (range fun j => (hf j).toLp (f j).interior) ∧
      ∀ (E : Submodule ℝ (PParabolic.FunctionSpaces.ValueLp D)) [FiniteDimensional ℝ E],
        ∃ hproj : ∀ j, MemLp (fun t => E.starProjection ((f j).interior t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
          TotallyBounded (range fun j => (hproj j).toLp (fun t => E.starProjection ((f j).interior t))) := by
  have hm (j : ℕ) : AEStronglyMeasurable (f j).interior (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (f j).continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T) |>.aestronglyMeasurable
  have hpoint (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖(f j).interior t‖ ≤ K :=
    PParabolic.FunctionSpaces.Internal.Evolution.norm_closedPath_le_of_ae hbt (f j) K (hbound j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  refine ⟨fun j => PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hpoint j) p.q, ?_, ?_⟩
  · exact PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_range_timeLp hp hbt z hz A hA (fun j => (f j).interior) hm hpoint hJ htrans
  · intro E _
    refine ⟨fun j => PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound
      (E.starProjection.continuous.comp_aestronglyMeasurable (hm j))
      (fun t => (E.norm_starProjection_apply_le _).trans (hpoint j t)) p.q, ?_⟩
    exact PParabolic.FunctionSpaces.Internal.Evolution.totallyBounded_range_projected_timeLp E p hbt (fun j => (f j).interior) hm hpoint htrans

end Wiener.DirichletSpace

