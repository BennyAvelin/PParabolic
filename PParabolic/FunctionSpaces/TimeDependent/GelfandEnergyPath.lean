/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.GelfandTriple.GelfandSmoothApproximation
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The original raw hypotheses produce the smooth approximations needed for
the energy identity.
One unique closed H path satisfies the energy identity at every ordered pair
of closed times. No initial V value, spatial cap or p≥2 hypothesis is imposed.
The result gives a continuous H representative and energy identity, without
constructing a solution of the evolution equation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Original raw V, V* and H-infinity data with the original all-V compact-test
identity have one unique continuous closed-H representative. The same original
profiles give the integrable pairing, original distributional derivative and
exact energy identity, including both endpoints and equal endpoint pairs. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃! U : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] U.interior ∧
      Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖U t‖^2 - (1/2 : ℝ) * ‖U s‖^2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨f, _, _, hf, _, _, _, hJz, hzlim, hdlim, hJlim, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_gelfand_smooth_approximation hp hbt hz hd hH hweak
  obtain ⟨U, ⟨hAE, _, hpair, henergy⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_closedTime_energy_limit_of_smooth_approximation hp hbt hz hJz hd
      f hf hzlim hdlim hJlim
  refine ⟨U, ⟨hAE, hpair, ?_, henergy⟩, ?_⟩
  · intro v φ hφ hc hs
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hAE] with t ht
        rw [ht]
      _ = _ := hweak v φ hφ hc hs
  · intro V hV
    exact PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt V U (hV.1.symm.trans hAE)

end Wiener.Evolution
end
