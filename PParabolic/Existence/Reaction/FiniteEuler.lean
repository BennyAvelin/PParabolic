/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Finite implicit Euler recursion from arbitrary L2 initial data. -/
module

public import PParabolic.Existence.Rothe.Variational.EulerDirichlet
namespace Wiener
end Wiener
namespace Wiener.IsFiniteDirichletEulerChain
end Wiener.IsFiniteDirichletEulerChain


/-! Finite recursion for a sequence of spatial reactions already known to satisfy
 the original one-step assumptions. Time averaging is a separate obligation. -/

@[expose] public section

open MeasureTheory

noncomputable section
namespace Wiener

variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- The initial state belongs only to H. Each subsequent state has a V witness
satisfying the Euler equation against every V test. Index k denotes step k+1. -/
def _root_.PParabolic.Existence.Internal.IsFiniteDirichletEulerChain {K : ℕ} (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D)
    (f : Fin K → PParabolic.Space n → ℝ → ℝ) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) : Prop :=
  u 0 = q ∧ ∀ k : Fin K, ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h (u k.castSucc) (f k) w

/-- Each positive state has exactly one V witness; the equation still ranges
 over every V test, including when the initial H datum has no V representative. -/
theorem _root_.PParabolic.Existence.Internal.IsFiniteDirichletEulerChain.step_existsUnique {K : ℕ} {h : ℝ}
    {q : PParabolic.FunctionSpaces.ValueLp D} {f : Fin K → PParabolic.Space n → ℝ → ℝ}
    {u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D}
    (hu : PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp h q f u) (k : Fin K) :
    ∃! w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp) ∧
        PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h (u k.castSucc) (f k) w := by
  obtain ⟨w, hw, he⟩ := hu.2 k
  refine ⟨w, ⟨hw, he⟩, ?_⟩
  intro z hz
  exact PParabolic.FunctionSpaces.DirichletSpace.toValueLp_injective hp (hz.1.symm.trans hw)

/-- Unique finite Euler chain, including the empty chain, with arbitrary L2
initial data and a uniform positive step. No time-reaction hypothesis is used. -/
theorem _root_.PParabolic.Existence.Internal.exists_unique_finite_dirichlet_euler_chain
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (h : ℝ) (hh : 0 < h)
    (q : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (K : ℕ) (f : Fin K → PParabolic.Space n → ℝ → ℝ)
    (hf : ∀ k, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k)) :
    ∃! u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D,
      PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp h q f u := by
  classical
  have hs (k : Fin K) (a : PParabolic.FunctionSpaces.ValueLp D) :
      ∃! w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h a (f k) w :=
    PParabolic.Existence.Internal.exists_unique_dirichlet_euler_step n hn p hp D ho hb hDboundary h hh a M (f k) (hf k)
  let step (k : Fin K) (a : PParabolic.FunctionSpaces.ValueLp D) := (hs k a).exists.choose
  have hstep (k : Fin K) (a : PParabolic.FunctionSpaces.ValueLp D) :
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h a (f k) (step k a) :=
    (hs k a).exists.choose_spec
  let u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D :=
    Fin.induction q (fun k a => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (step k a)) hp))
  have hu : PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp h q f u := by
    refine ⟨rfl, fun k => ⟨step k (u k.castSucc), rfl, hstep k (u k.castSucc)⟩⟩
  refine ⟨u, hu, ?_⟩
  intro v hv
  apply funext
  apply Fin.induction
  · exact hv.1.trans hu.1.symm
  · intro k hk
    obtain ⟨a, ha, hea⟩ := hv.2 k
    obtain ⟨b, hb', heb⟩ := hu.2 k
    rw [hk] at hea
    have hab : a = b := (hs k (u k.castSucc)).unique hea heb
    exact ha.trans ((congrArg (fun w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) hab).trans hb'.symm)

end Wiener
end
