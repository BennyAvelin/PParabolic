/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Graphs
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.TranslationGradient
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity

/-- Every spatial translation acts on the whole-space resolutivity graph by a
linear isometric bijection, preserves the weak-gradient graph, and transports
the resolvent functional exactly. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceHomogeneousTranslation_interface {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∀ y : PParabolic.Space n,
      ((∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ((PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.fst =ᵐ[volume]
            fun x => z.val.fst (x + y)) ∧
        ((PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.snd =ᵐ[volume]
            fun x => z.val.snd (x + y))) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
          ((PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.fst : PParabolic.Space n → ℝ)
          (fun x i => (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.snd x i))) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ‖(PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.fst‖ = ‖z.val.fst‖ ∧
        ‖(PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z).val.snd‖ = ‖z.val.snd‖) ∧
      (∀ z w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (z + w) =
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z + PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y w) ∧
      (∀ (c : ℝ) (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p),
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (c • z) =
          c • PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ‖PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z‖ = ‖z‖) ∧
      Function.Bijective (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y) ∧
      (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y) (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z) = z ∧
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p (-y) z) = z) ∧
      (∀ (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) (lam : ℝ),
        0 < lam →
        ∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateLp 2 y g)
              (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceTranslateHomogeneous p y z) =
            PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z) := by
  intro y
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceHomogeneousTranslation_transport hn p y with
    ⟨hcomponentsAE, hweakGradient, _hTestIdentity, hcomponentNorm,
      hadd, hsmul, hgraphNorm, hbijective, hinverse, hfunctional⟩
  exact ⟨⟨hcomponentsAE, hweakGradient⟩, hcomponentNorm, hadd, hsmul,
    hgraphNorm, hbijective, hinverse, hfunctional⟩

end Wiener.Resolutivity
