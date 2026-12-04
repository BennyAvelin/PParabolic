/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Reaction.ReactionRepresentative
public import PParabolic.Equation.Operator.Reaction.ScalarPrimitive
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.IsBoundedNonincreasingReaction
end Wiener.IsBoundedNonincreasingReaction


/-! The literal reaction primitive and its measurable representative. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Wiener

/-- The signed reaction primitive in the one-step functional. -/
noncomputable def _root_.PParabolic.Equation.Internal.reactionPrimitive {n : ℕ} (f : PParabolic.Space n → ℝ → ℝ)
    (x : PParabolic.Space n) (s : ℝ) : ℝ := PParabolic.Equation.Internal.scalarPrimitive (f x) s

@[simp] theorem _root_.PParabolic.Equation.Internal.reactionPrimitive_zero {n : ℕ} (f : PParabolic.Space n → ℝ → ℝ) (x : PParabolic.Space n) :
    PParabolic.Equation.Internal.reactionPrimitive f x 0 = 0 := PParabolic.Equation.Internal.scalarPrimitive_zero (f x)

private theorem reactionPrimitive_eq_mul_integral_unit {n : ℕ}
    (f : PParabolic.Space n → ℝ → ℝ) (x : PParabolic.Space n) (s : ℝ) :
    PParabolic.Equation.Internal.reactionPrimitive f x s = s * ∫ θ in (0 : ℝ)..1, f x (θ * s) :=
  PParabolic.Equation.Internal.scalarPrimitive_eq_mul_integral_unit (f x) s

private theorem IsBoundedNonincreasingReaction.ae_regularized_primitive_eq {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ s,
      PParabolic.Equation.Internal.reactionPrimitive (PParabolic.Equation.Internal.regularizedReaction M f) x s = PParabolic.Equation.Internal.reactionPrimitive f x s := by
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_regularizedReaction_eq (hf := hf))] with x hx
  have heq : PParabolic.Equation.Internal.regularizedReaction M f x = f x := funext hx
  intro s
  exact congrArg (fun g : ℝ → ℝ => PParabolic.Equation.Internal.scalarPrimitive g s) heq

/-- Both the reaction and primitive agree for all scalars on the same good set. -/
private theorem IsBoundedNonincreasingReaction.ae_representative_identities {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ s,
      PParabolic.Equation.Internal.regularizedReaction M f x s = f x s ∧
      PParabolic.Equation.Internal.reactionPrimitive (PParabolic.Equation.Internal.regularizedReaction M f) x s = PParabolic.Equation.Internal.reactionPrimitive f x s := by
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_regularizedReaction_eq (hf := hf)), (Wiener.IsBoundedNonincreasingReaction.ae_regularized_primitive_eq (hf := hf))] with x hx hp
  exact fun s => ⟨hx s, hp s⟩

private theorem IsBoundedNonincreasingReaction.regularized_primitive_joint_measurable {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    Measurable (fun z : NullMeasurableSpace (PParabolic.Space n) (PParabolic.FunctionSpaces.spatialMeasure D) × ℝ =>
      PParabolic.Equation.Internal.reactionPrimitive (PParabolic.Equation.Internal.regularizedReaction M f) z.1 z.2) := by
  let X := NullMeasurableSpace (PParabolic.Space n) (PParabolic.FunctionSpaces.spatialMeasure D)
  have hparam : Measurable (fun z : (X × ℝ) × ℝ =>
      PParabolic.Equation.Internal.regularizedReaction M f z.1.1 (z.2 * z.1.2)) :=
    (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.regularizedReaction_joint_measurable (hf := hf)).comp
      ((measurable_fst.fst).prodMk (measurable_snd.mul measurable_fst.snd))
  have hint : Measurable (fun z : X × ℝ =>
      ∫ θ, PParabolic.Equation.Internal.regularizedReaction M f z.1 (θ * z.2)
        ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (hparam.stronglyMeasurable.integral_prod_right').measurable
  have hmul := measurable_snd.mul hint
  convert hmul using 1
  funext z
  exact (reactionPrimitive_eq_mul_integral_unit (PParabolic.Equation.Internal.regularizedReaction M f)
    (show PParabolic.Space n from z.1) z.2).trans (congrArg (fun r : ℝ => z.2 * r)
      (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)))

/-- Composition is measurable for the completed spatial measure, and transfers
to the original primitive across a single scalar-independent null set. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_comp_aestronglyMeasurable {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) {u : PParabolic.Space n → ℝ}
    (hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.spatialMeasure D)) :
    AEStronglyMeasurable (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (u x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let X := NullMeasurableSpace (PParabolic.Space n) (PParabolic.FunctionSpaces.spatialMeasure D)
  have hu' : Measurable (fun x : X => u x) := hu.aemeasurable.nullMeasurable.measurable'
  have hc : Measurable (fun x : X => PParabolic.Equation.Internal.reactionPrimitive (PParabolic.Equation.Internal.regularizedReaction M f) x (u x)) :=
    (Wiener.IsBoundedNonincreasingReaction.regularized_primitive_joint_measurable (hf := hf)).comp (measurable_id.prodMk hu')
  have hnull : NullMeasurable
      (fun x : PParabolic.Space n => PParabolic.Equation.Internal.reactionPrimitive (PParabolic.Equation.Internal.regularizedReaction M f) x (u x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := hc
  apply hnull.aemeasurable.aestronglyMeasurable.congr
  filter_upwards [(Wiener.IsBoundedNonincreasingReaction.ae_regularized_primitive_eq (hf := hf))] with x hx
  exact hx (u x)

theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_comp_congr_ae {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (_hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) {u v : PParabolic.Space n → ℝ}
    (huv : u =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v) :
    (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (u x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (v x)) := by
  filter_upwards [huv] with x hx
  rw [hx]

theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_primitive_lipschitz {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ s t,
      |PParabolic.Equation.Internal.reactionPrimitive f x s - PParabolic.Equation.Internal.reactionPrimitive f x t| ≤ M * |s - t| := by
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hf := hf))] with x hx
  exact PParabolic.Equation.Internal.scalarPrimitive_abs_sub_le hx.1 hx.2.1

theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_primitive_abs_le {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ s, |PParabolic.Equation.Internal.reactionPrimitive f x s| ≤ M * |s| := by
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hf := hf))] with x hx
  exact PParabolic.Equation.Internal.scalarPrimitive_abs_le hx.1 hx.2.1

theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_primitive_concaveOn {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ConcaveOn ℝ Set.univ (PParabolic.Equation.Internal.reactionPrimitive f x) := by
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hf := hf))] with x hx
  exact PParabolic.Equation.Internal.scalarPrimitive_concaveOn hx.1 hx.2.2

/-- The full secant-slope, concavity and negative-convexity conclusion. -/
private theorem IsBoundedNonincreasingReaction.ae_primitive_concavity {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (∀ s t u : ℝ, s < t → t < u →
        (PParabolic.Equation.Internal.reactionPrimitive f x u - PParabolic.Equation.Internal.reactionPrimitive f x t) / (u - t) ≤
          (PParabolic.Equation.Internal.reactionPrimitive f x t - PParabolic.Equation.Internal.reactionPrimitive f x s) / (t - s)) ∧
      ConcaveOn ℝ Set.univ (PParabolic.Equation.Internal.reactionPrimitive f x) ∧
      ConvexOn ℝ Set.univ (fun s => -PParabolic.Equation.Internal.reactionPrimitive f x s) := by
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_primitive_concaveOn (hf := hf))] with x hx
  refine ⟨?_, hx, hx.neg⟩
  intro s t u hst htu
  exact hx.slope_anti_adjacent (Set.mem_univ s) (Set.mem_univ u) hst htu

/-- The source representative bridge uses one exceptional set for all scalar
arguments and all graph evaluations of both the reaction and its primitive. -/
private theorem IsBoundedNonincreasingReaction.exists_common_null_set_representative {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∃ N : Set (PParabolic.Space n), NullMeasurableSet N (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (PParabolic.FunctionSpaces.spatialMeasure D) N = 0 ∧
      (∀ x ∈ N, ∀ s, PParabolic.Equation.Internal.regularizedReaction M f x s = 0) ∧
      (∀ x ∉ N, ∀ s, PParabolic.Equation.Internal.regularizedReaction M f x s = f x s ∧
        PParabolic.Equation.Internal.reactionPrimitive (PParabolic.Equation.Internal.regularizedReaction M f) x s = PParabolic.Equation.Internal.reactionPrimitive f x s) ∧
      Measurable (fun z : NullMeasurableSpace (PParabolic.Space n) (PParabolic.FunctionSpaces.spatialMeasure D) × ℝ =>
        PParabolic.Equation.Internal.regularizedReaction M f z.1 z.2) ∧
      Measurable (fun z : NullMeasurableSpace (PParabolic.Space n) (PParabolic.FunctionSpaces.spatialMeasure D) × ℝ =>
        PParabolic.Equation.Internal.reactionPrimitive (PParabolic.Equation.Internal.regularizedReaction M f) z.1 z.2) ∧
      (∀ u : PParabolic.Space n → ℝ,
        (fun x => PParabolic.Equation.Internal.regularizedReaction M f x (u x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => f x (u x)) ∧
        (fun x => PParabolic.Equation.Internal.reactionPrimitive (PParabolic.Equation.Internal.regularizedReaction M f) x (u x))
          =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (u x))) := by
  refine ⟨(PParabolic.Equation.Internal.reactionGoodSet M f)ᶜ,
    (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.nullMeasurableSet_reactionGoodSet (hf := hf)).compl,
    mem_ae_iff.mp (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_mem_reactionGoodSet (hf := hf)), ?_, ?_,
    (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.regularizedReaction_joint_measurable (hf := hf)),
    (Wiener.IsBoundedNonincreasingReaction.regularized_primitive_joint_measurable (hf := hf)), ?_⟩
  · intro x hx s
    exact if_neg hx
  · intro x hx s
    have hx' : x ∈ PParabolic.Equation.Internal.reactionGoodSet M f := Set.notMem_compl_iff.mp hx
    have heq : PParabolic.Equation.Internal.regularizedReaction M f x = f x := funext fun _ => if_pos hx'
    exact ⟨congrFun heq s, congrArg (fun g : ℝ → ℝ => PParabolic.Equation.Internal.scalarPrimitive g s) heq⟩
  · intro u
    refine ⟨(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.regularizedReaction_comp_ae_eq (hf := hf) u), ?_⟩
    filter_upwards [(Wiener.IsBoundedNonincreasingReaction.ae_regularized_primitive_eq (hf := hf))] with x hx
    exact hx (u x)

end Wiener
