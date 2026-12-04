/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation
import PParabolic.Equation.Evolution.TruncationDissipativity
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity

/-! Nonnegativity preservation for scalar-source evolution paths with
zero initial trace. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Evolution

/-- A bounded, a.e. nonnegative scalar source and zero initial trace preserve
nonnegativity along the evolution path. -/
theorem ae_nonneg_of_nonneg_source_of_initial_nonneg {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {hDb : Bornology.IsBounded D} {b T M : ℝ}
    {ρ : PParabolic.Space n × ℝ → ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hReaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M
      (fun x t _ => ρ (x, t.val)))
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
      hn p hD hDb hp hbt 0 (fun x t _ => ρ (x, t.val)) P)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (δ : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb)
    (hW : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
      hn p hD hDb hp (fun x t _ => ρ (x, t.val)) P z δ)
    (hρ0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ ρ (y.1, y.2.val)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P t x := by
  obtain ⟨w, hw, hint, hfull⟩ := hW.exists_lower_truncation_dissipative hp hReaction hρ0
  have hWeak := hW.2.2.2.1
  have hShared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) =
        Lp.posPart (-P.interior t) := hfull.mono fun _ ht => ht.1
  have hδ : MemLp (fun t => -δ t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    convert hW.2.1.neg using 1 <;> rfl
  obtain ⟨_, hEnergy⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt
      (-P) 0 hδ hw (hWeak.neg hp)
      (hShared.mono fun _ ht => by
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,
          ContinuousMap.neg_apply, sub_zero] using ht)
  have hInitial : PParabolic.Analysis.Internal.Analysis.positivePartEnergy
      ((-P) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [Lp.ext_iff.mp hsol.1,
      Lp.coeFn_neg (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hn hz
    change (-(P (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) x =
      -(P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) at hn
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 at hz
    have hx' : P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = 0 := by
      calc
        P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x =
            (0 : PParabolic.FunctionSpaces.ValueLp D) x := hx
        _ = 0 := hz
    change (-(P (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) x ≤
      (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hn, hz, hx']
    simp
  intro t
  have hEq := hEnergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  have hSign : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (-δ τ) (w τ) ≤ 0 := hfull.mono fun _ ht => ht.2
  have hI : (∫ τ, (-δ τ) (w τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hSign.filter_mono (ae_mono Measure.restrict_le_self))
  rw [hInitial, sub_zero] at hEq
  have hZero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-P t) 0 = 0 :=
    le_antisymm (hEq.trans_le hI)
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have hLower := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hZero
  filter_upwards [hLower, Lp.coeFn_neg (P t),
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hn hz
  change (-(P t)) x = -(P t x) at hn
  change (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 at hz
  change (-(P t)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hn, hz] at hx
  exact neg_nonpos.mp hx

end PParabolic.Equation.Evolution
