/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity

import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.Holder

/-! The isometric dual density representation for bounded-open Dirichlet cylinders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section


open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology


namespace PParabolic.FunctionSpaces.DirichletSpace

/-- For the fixed gradient-norm Dirichlet carrier on a finite time interval,
every continuous linear functional has one Bochner dual density representing
it on all tests, with exactly the same operator norm. -/
theorem exists_time_dual_density_norm_eq
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ}
    (L : StrongDual ℝ
      (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∃ g : Lp (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
      ((NormedSpace.inclusionInDoubleDual ℝ
        (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).flip.lpPairing
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q g = L) ∧
        ‖g‖ = ‖L‖ := by
  obtain ⟨g, hrep, hle⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_dual_density_norm_le
    p (b := b) (T := T)
    (PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual
      (hn := hn) (p := p) (ho := ho) (hb := hb)) L
  refine ⟨g, hrep, ?_⟩
  apply le_antisymm
  · exact hle
  · apply ContinuousLinearMap.opNorm_le_bound L (norm_nonneg g)
    intro u
    have hholder := @PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
      _ _ _ _ _ _ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.q p.dual.q
      inferInstance inferInstance p.holder_conjugate u g
    calc
      ‖L u‖ = ‖((NormedSpace.inclusionInDoubleDual ℝ
          (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).flip.lpPairing
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q g) u‖ := by
        rw [← hrep]
      _ = |∫ t, g t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T| := by
        rw [Real.norm_eq_abs, ContinuousLinearMap.lpPairing_eq_integral]
        congr 1
      _ ≤ ‖g‖ * ‖u‖ := hholder.2

end PParabolic.FunctionSpaces.DirichletSpace

end
