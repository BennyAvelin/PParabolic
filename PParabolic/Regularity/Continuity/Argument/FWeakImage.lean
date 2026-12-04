/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Normed.Module.DoubleDual
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.NormNum
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Filter
open scoped Topology
/-- A bounded sequence in a reflexive space has a unique weak cluster point
when an injective continuous linear image converges strongly. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Argument.weak_image_of_strong_injective_image
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (P : X →L[ℝ] Y) (G : X →L[ℝ] Z) (hP : Function.Injective P)
    (seq : ℕ → X) (v : X) (hbound : ∃ C : ℝ, ∀ k, ‖seq k‖ ≤ C)
    (hstrong : Tendsto (fun k => P (seq k)) atTop (𝓝 (P v))) :
    ∀ L : StrongDual ℝ Z,
      Tendsto (fun k => L (G (seq k))) atTop (𝓝 (L (G v))) := by
  intro L
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨C,hC⟩ := hbound
  obtain ⟨x,τ,hτ,hweak,_hnorm⟩ := PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence hX
    (fun k => seq (ns k)) ⟨C,fun k => hC (ns k)⟩
  have hdual (l : StrongDual ℝ Y) : l (P x) = l (P v) := by
    have hw : Tendsto (fun k => l (P (seq (ns (τ k))))) atTop (𝓝 (l (P x))) := by
      convert hweak (l.comp P) using 1 <;> rfl
    have hs : Tendsto (fun k => l (P (seq (ns (τ k))))) atTop (𝓝 (l (P v))) :=
      (l.continuous.tendsto _).comp ((hstrong.comp hns).comp hτ.tendsto_atTop)
    exact tendsto_nhds_unique hw hs
  have hx : P x = P v := by
    have hz (l : StrongDual ℝ Y) : l (P x - P v) = 0 := by
      rw [map_sub,hdual l,sub_self]
    have hn : ‖P x - P v‖ ≤ 0 := by
      apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) _ (by norm_num)
      intro l
      rw [hz l]
      simp
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  have hsame : x = v := hP hx
  refine ⟨τ, ?_⟩
  have hw : Tendsto (fun k => L (G (seq (ns (τ k))))) atTop (𝓝 (L (G x))) := by
    convert hweak (L.comp G) using 1 <;> rfl
  simpa only [hsame] using hw
end Wiener.Resolutivity.Argument
end
