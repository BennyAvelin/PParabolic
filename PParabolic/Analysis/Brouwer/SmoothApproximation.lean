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

public import PParabolic.Analysis.Brouwer.PolynomialApproximation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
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

private theorem contDiff_mvPolynomial_eval (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun j => x j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => a))
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul (contDiff_piLp_apply 2)

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_smooth_uniform_approximation (n : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ContinuousOn f K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, ‖g x - f x‖ < ε := by
  obtain ⟨P, hP⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_polynomial_uniform_approximation n K hK f hf ε hε
  refine ⟨fun x => WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => x j) (P i)), ?_, hP⟩
  apply contDiff_piLp'
  intro i
  exact Wiener.Analysis.Brouwer.contDiff_mvPolynomial_eval n (P i)

end Wiener.Analysis.Brouwer
