/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.TranslationGradient
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.ExistCore
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.TranslationInterface
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity.Data

/-- Spatial translation carries the unique whole-space `H_p` resolvent to the
unique resolvent for the translated datum. The target minimizer is identified by
graph equality with the translated source minimizer. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.wholeSpaceResolvent_translation_commutes {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) :
    ∀ y : PParabolic.Space n,
      ∃! u : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        (∀ w, PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g u ≤
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w) ∧
        (∀ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
          (∀ w,
            PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam
              (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g) v ≤
            PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam
              (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g) w) ↔
          v = PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y u) := by
  intro y
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam g with
    ⟨u, hu, hunique⟩
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam
      (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g) with
    ⟨u', hu', huunique⟩
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceHomogeneousTranslation_interface hn p y with
    ⟨_, _, _, _, _, _, hinverse, hfunctional⟩
  have htranslated :
      ∀ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam
            (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g)
            (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y u) ≤
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam
            (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g) v := by
    intro v
    let vback := PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y) v
    have hright := (hinverse v).2
    calc
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam
          (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g)
          (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y u) =
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g u :=
          hfunctional g lam hlam u
      _ ≤ PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g vback := hu vback
      _ = PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam
          (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g)
          (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y vback) :=
            (hfunctional g lam hlam vback).symm
      _ = PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam
          (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp (2 : ℝ≥0∞) y g) v := by
            rw [hright]
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · intro v
    constructor
    · intro hv
      calc
        v = u' := huunique v hv
        _ = PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y u :=
          (huunique (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y u)
            htranslated).symm
    · intro hv
      rw [hv]
      exact htranslated
  · intro u₂ hu₂
    exact hunique u₂ hu₂.1

end Wiener.Resolutivity.Data

end
