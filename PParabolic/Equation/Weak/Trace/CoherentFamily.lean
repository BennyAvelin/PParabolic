/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.Coherence
public import PParabolic.Equation.Evolution.TruncationDissipativity

/-! A coherent family of actual local energy paths selected from the literal
raw weak solution. The index is precisely the set of interior time windows.
No trace or derivative data are assumed by this original-data consumer. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

/-- The continuous paths produced directly from local weak data can be selected
simultaneously on all interior intervals, with exact restriction compatibility. -/
private theorem exists_coherent_local_cutoff_energyPaths
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ U) :
    ∃ P : ∀ w : {ac : ℝ × ℝ // b < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < T},
        PParabolic.FunctionSpaces.Evolution.HPath U w.val.1 w.val.2,
      (∀ w, ∃ (z : PParabolic.FunctionSpaces.Evolution.Time w.val.1 w.val.2 → PParabolic.Sobolev p hU)
        (d : PParabolic.FunctionSpaces.Evolution.Time w.val.1 w.val.2 →
          PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU (hcU.isBounded.subset subset_closure)),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU (hcU.isBounded.subset subset_closure) hp (P w) z d ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure w.val.1 w.val.2,
          ((P w).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
            fun x => q x * V (x,t.val)) ∧
      ∀ w₁ w₂ (ha : w₂.val.1 ≤ w₁.val.1) (hc : w₁.val.2 ≤ w₂.val.2),
        PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (P w₂) ha hc = P w₁ := by
  classical
  have hex (w : {ac : ℝ × ℝ // b < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < T}) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_local_cutoff_energyPath (hn := hn) hp h hM hbound U hU hcU hUD
      w.val.1 w.val.2 w.property.1 w.property.2.1 w.property.2.2 q hq hcq hsq
  choose P z d hw using hex
  refine ⟨P, ?_, ?_⟩
  · intro w
    exact ⟨z w, d w, (hw w).1, (hw w).2.1⟩
  · intro w₁ w₂ ha hc
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictPath_eq_of_raw (R := fun y => q y.1 * V y) w₁.property.2.1 ha hc (P w₂) (P w₁)
      (hw w₂).2.1 (hw w₁).2.1

end Wiener.LocalEnergy.Weak.Trace
end
