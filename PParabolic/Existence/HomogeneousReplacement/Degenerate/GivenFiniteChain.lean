/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.GivenDataStep
public import PParabolic.FunctionSpaces.TimeDependent.TimeCells
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Construction and uniqueness of the finite chain on a uniform partition,
from the original rough space-time shift and bounded forcing. -/

public section

open MeasureTheory

namespace Wiener.Replacement

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
  {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  {b T M : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
  (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
  (f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)

/-- Literal finite chain on the original partition. Initial data is only an H
class, while every positive state has an actual zero-trace V witness. -/
@[expose] def _root_.PParabolic.Existence.Internal.Replacement.IsGivenFiniteEulerChain (q : PParabolic.FunctionSpaces.ValueLp D) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) : Prop :=
  u 0 = q ∧ ∀ k : Fin K, ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) ∧
    PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k) (a := a) (f := f) (u k.castSucc) w

/-- Every step is produced by the actual averaged shifted minimization theorem.
The common forcing and rough shift retain their literal full-cylinder values. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_unique_givenFiniteEulerChain
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M)
    (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃! u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D, PParabolic.Existence.Internal.Replacement.IsGivenFiniteEulerChain hn p hp ho hb hbt hK a f q u := by
  classical
  have hs (k : Fin K) (q₀ : PParabolic.FunctionSpaces.ValueLp D) := PParabolic.Existence.Internal.Replacement.exists_unique_givenCellEuler hn p hp ho hb
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k) ha hf hbound q₀
  let step (k : Fin K) (q₀ : PParabolic.FunctionSpaces.ValueLp D) := (hs k q₀).exists.choose
  have hstep (k : Fin K) (q₀ : PParabolic.FunctionSpaces.ValueLp D) :
      PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k) (a := a) (f := f) q₀ (step k q₀) :=
    (hs k q₀).exists.choose_spec
  let u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D := Fin.induction q
    (fun k q₀ => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (step k q₀)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)))
  have hu : PParabolic.Existence.Internal.Replacement.IsGivenFiniteEulerChain hn p hp ho hb hbt hK a f q u :=
    ⟨rfl, fun k => ⟨step k (u k.castSucc), rfl, hstep k (u k.castSucc)⟩⟩
  refine ⟨u, hu, fun v hv => ?_⟩
  apply funext
  apply Fin.induction
  · exact hv.1.trans hu.1.symm
  · intro k hk
    obtain ⟨v₀, hv₀, hev⟩ := hv.2 k
    obtain ⟨u₀, hu₀, heu⟩ := hu.2 k
    rw [hk] at hev
    have heq := (hs k (u k.castSucc)).unique hev heu
    exact hv₀.trans ((congrArg
      (fun w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)))
      heq).trans hu₀.symm)

end Wiener.Replacement
