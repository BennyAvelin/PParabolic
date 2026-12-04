/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

public import Mathlib.Algebra.MvPolynomial.Eval
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.Brouwer
end Wiener.Analysis.Brouwer


public section

open scoped ContDiff

open Set Metric MeasureTheory

namespace Wiener.Analysis.Brouwer

private theorem norm_le_sum_coordinates (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    ‖v‖ = ‖∑ i, (B.repr v i) • B i‖ := congrArg norm (B.sum_repr v).symm
    _ ≤ ∑ i, ‖(B.repr v i) • B i‖ := norm_sum_le _ _
    _ = _ := by simp only [B, EuclideanSpace.basisFun_repr, norm_smul,
      OrthonormalBasis.norm_eq_one, mul_one]

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_polynomial_uniform_approximation (n : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f K) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Fin n → MvPolynomial (Fin n) ℝ, ∀ x ∈ K,
      ‖WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => x j) (P i)) - f x‖ < ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coord : Fin n → C(K, ℝ) := fun i =>
    ⟨fun x => (x.val) i, (continuous_apply i).comp (by fun_prop)⟩
  let ev : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(K, ℝ) := MvPolynomial.aeval coord
  have hsep : ev.range.SeparatesPoints := by
    intro x y hxy
    have hne : ∃ i, (x.val) i ≠ (y.val) i := by
      by_contra hh
      push Not at hh
      apply hxy
      apply Subtype.ext
      apply PiLp.ext
      exact hh
    obtain ⟨i, hi⟩ := hne
    refine ⟨coord i, ⟨coord i, ⟨?_, rfl⟩⟩, hi⟩
    exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X coord i⟩
  let η : ℝ := ε / ((n : ℝ) + 1)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hη : 0 < η := div_pos hε hn
  have happrox : ∀ i : Fin n, ∃ P : MvPolynomial (Fin n) ℝ, ∀ x : K,
      ‖MvPolynomial.eval (fun j => x.val j) P - f x.val i‖ < η := by
    intro i
    have hc : Continuous (fun x : K => f x.val i) :=
      (PiLp.continuous_apply 2 _ i).comp (continuousOn_iff_continuous_domRestrict.mp hf)
    obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      ev.range hsep _ hc η hη
    obtain ⟨P, hP⟩ := g.property
    refine ⟨P, ?_⟩
    intro x
    have heval : (ev P) x = MvPolynomial.eval (fun j => x.val j) P := by
      exact MvPolynomial.comp_aeval_apply coord (ContinuousMap.evalAlgHom ℝ ℝ x) P
    change ev P = (g : C(K, ℝ)) at hP
    rw [← heval, hP]
    exact hg x
  choose P hP using happrox
  refine ⟨P, ?_⟩
  intro x hx
  let v := WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => x j) (P i)) - f x
  have hb : ∀ i : Fin n, ‖v i‖ ≤ η := fun i => (hP i ⟨x, hx⟩).le
  calc
    ‖v‖ ≤ ∑ i, ‖v i‖ := Wiener.Analysis.Brouwer.norm_le_sum_coordinates n v
    _ ≤ ∑ _i : Fin n, η := Finset.sum_le_sum (fun i _ => hb i)
    _ = (n : ℝ) * η := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    _ < ε := by
      have he : ((n : ℝ) + 1) * η = ε := mul_div_cancel₀ ε (ne_of_gt hn)
      nlinarith only [hη, he]

end Wiener.Analysis.Brouwer
