/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval

/-! Order properties of paths with values in the Dirichlet space. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution

/--
If a Dirichlet-valued path dominates the indicator of K almost everywhere in space for almost every time, then its value Lp slice is nonnegative for almost every time. -/
theorem ae_nonneg_of_indicator_le
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ}
    (u : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (K : Set (PParabolic.Space n × ℝ))
    (hmajor : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x, t.val)) ≤
          ((u t).scalarLp : PParabolic.Space n → ℝ) x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (u t) := by
  let henergy : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2 (by
      have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hratio : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ (by linarith)).2
        nlinarith
      exact hratio.trans hp2)
  filter_upwards [hmajor] with t ht
  apply (Lp.coeFn_nonneg _).1
  filter_upwards
    [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae henergy (u t), ht]
    with x hvalue horder
  have hindicator :
      0 ≤ Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x, t.val) := by
    by_cases hx : (x, t.val) ∈ K
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have horder' :
      Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x, t.val) ≤
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (u t) :
            PParabolic.Space n → ℝ) x := by
    exact horder.trans_eq hvalue.symm
  exact hindicator.trans horder'

end PParabolic.FunctionSpaces.Evolution

end
