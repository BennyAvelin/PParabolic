/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
namespace Wiener
end Wiener


/-! The whole-space mixed and homogeneous distributional graphs. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

noncomputable section

/-- Pairs of a full Sobolev class and an L² class with the same value. -/
abbrev _root_.PParabolic.FunctionSpaces.Internal.WholeSpaceMixedGraph {n : ℕ} (p : PParabolic.Exponent) :=
  { z : WithLp 1 (PParabolic.Sobolev p (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))) ×
        Lp ℝ 2 (volume : Measure (PParabolic.Space n))) //
    (z.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] (z.snd : PParabolic.Space n → ℝ) }

/-- Pairs of an L² value and an Lp Euclidean distributional gradient. -/
abbrev _root_.PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph {n : ℕ} (p : PParabolic.Exponent) :=
  { z : WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
        Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))) //
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (z.fst : PParabolic.Space n → ℝ) (fun x i => z.snd x i) }

instance _root_.PParabolic.FunctionSpaces.Internal.instGraphs3479a746 {n : ℕ} {p : PParabolic.Exponent} : Norm (PParabolic.FunctionSpaces.Internal.WholeSpaceMixedGraph (n := n) p) :=
  ⟨fun z => ‖z.val‖⟩

instance _root_.PParabolic.FunctionSpaces.Internal.instGraphs28c5028a {n : ℕ} {p : PParabolic.Exponent} : Norm (PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) :=
  ⟨fun z => ‖z.val‖⟩

/-- The mixed graph carries the sum of the Sobolev and L² norms. -/
private def wholeSpaceMixedNorm {n : ℕ} {p : PParabolic.Exponent} (z : PParabolic.FunctionSpaces.Internal.WholeSpaceMixedGraph (n := n) p) : ℝ :=
  ‖z.val.fst‖ + ‖z.val.snd‖

/-- The homogeneous graph carries the sum of the L² and gradient Lp norms. -/
private def wholeSpaceHomogeneousNorm {n : ℕ} {p : PParabolic.Exponent}
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) : ℝ :=
  ‖z.val.fst‖ + ‖z.val.snd‖

/-- The homogeneous graph is identified by its L² value. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.wholeSpaceHomogeneousGraph_value_injective {n : ℕ} (p : PParabolic.Exponent) :
    Function.Injective (fun z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p => z.val.fst) := by
  intro u v huv
  change u.val.fst = v.val.fst at huv
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (u.val.fst : PParabolic.Space n → ℝ)
      (fun x i => v.val.snd x i) := by
    rw [huv]
    exact v.property
  have hc := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n)))
    (fun i => by simpa only [Measure.restrict_univ] using (Lp.memLp u.val.snd).eval_piLp i)
    (fun i => by simpa only [Measure.restrict_univ] using (Lp.memLp v.val.snd).eval_piLp i)
    u.property hw
  have hg : u.val.snd = v.val.snd := by
    apply Lp.ext
    have hc' : ∀ i, (fun x => u.val.snd x i) =ᵐ[volume] (fun x => v.val.snd x i) := by
      intro i
      simpa only [Measure.restrict_univ] using hc i
    filter_upwards [Filter.eventually_all.mpr hc'] with x hx
    apply PiLp.ext
    intro i
    exact hx i
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  exact Prod.ext huv hg

/-- The mixed graph is identified by its L² value. -/
private theorem wholeSpaceMixedGraph_value_injective {n : ℕ} (p : PParabolic.Exponent) :
    Function.Injective (fun z : PParabolic.FunctionSpaces.Internal.WholeSpaceMixedGraph (n := n) p => z.val.snd) := by
  intro u v huv
  change u.val.snd = v.val.snd at huv
  have ha : (u.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      (v.val.fst.val.fst : PParabolic.Space n → ℝ) := by
    calc
      _ =ᵐ[volume] (u.val.snd : PParabolic.Space n → ℝ) := u.property
      _ =ᵐ[volume] (v.val.snd : PParabolic.Space n → ℝ) := by rw [huv]
      _ =ᵐ[volume] (v.val.fst.val.fst : PParabolic.Space n → ℝ) := v.property.symm
  have hf : u.val.fst.val.fst = v.val.fst.val.fst := by
    apply Lp.ext
    simpa only [Measure.restrict_univ] using ha
  have hz := PParabolic.Sobolev.value_injective p (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))) hf
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  exact Prod.ext hz huv

/-- Both source graphs have their sum norms and are determined by their L² value. -/
private theorem wholeSpaceGraphs_norms_and_value_injective {n : ℕ} (p : PParabolic.Exponent) :
    (∀ z : PParabolic.FunctionSpaces.Internal.WholeSpaceMixedGraph (n := n) p,
      ‖z‖ = wholeSpaceMixedNorm z) ∧
    (∀ z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
      ‖z‖ = wholeSpaceHomogeneousNorm z) ∧
    Function.Injective (fun z : PParabolic.FunctionSpaces.Internal.WholeSpaceMixedGraph (n := n) p => z.val.snd) ∧
    Function.Injective (fun z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p => z.val.fst) := by
  refine ⟨?_, ?_, wholeSpaceMixedGraph_value_injective p,
    PParabolic.FunctionSpaces.Internal.wholeSpaceHomogeneousGraph_value_injective p⟩
  · intro z
    change ‖z.val‖ = wholeSpaceMixedNorm z
    simpa only [wholeSpaceMixedNorm, ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
      WithLp.prod_norm_eq_add (p := 1) (by norm_num) z.val
  · intro z
    change ‖z.val‖ = wholeSpaceHomogeneousNorm z
    simpa only [wholeSpaceHomogeneousNorm, ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
      WithLp.prod_norm_eq_add (p := 1) (by norm_num) z.val

end

end Wiener
