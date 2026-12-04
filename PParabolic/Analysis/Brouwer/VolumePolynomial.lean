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

private theorem exists_integral_affine_product_polynomial
    (n : ℕ)
    {ι : Type*} (s : Finset ι) (a b : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i, ContinuousOn (a i) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hb : ∀ i, ContinuousOn (b i) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContinuousOn f (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, P.eval t =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, f x * ∏ i ∈ s, (a i x + t * b i x) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
      refine ⟨Polynomial.C (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, f x), ?_⟩
      intro t
      simp only [Polynomial.eval_C, Finset.prod_empty, mul_one]
  | @insert i s hi ih =>
      obtain ⟨P, hP⟩ := ih (fun x => f x * a i x) (hf.mul (ha i))
      obtain ⟨Q, hQ⟩ := ih (fun x => f x * b i x) (hf.mul (hb i))
      refine ⟨P + Polynomial.X * Q, ?_⟩
      intro t
      have hc : ContinuousOn (fun x => ∏ j ∈ s, (a j x + t * b j x))
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        exact continuousOn_finsetProd s fun j _ => (ha j).add (continuousOn_const.mul (hb j))
      have hI := ((hf.mul (ha i)).mul hc).integrableOn_compact (μ := volume) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      have hJ := ((hf.mul (hb i)).mul hc).integrableOn_compact (μ := volume) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      have hI' := hI.mono_set ball_subset_closedBall
      have hJ' := hJ.mono_set ball_subset_closedBall
      change IntegrableOn (fun x => f x * a i x * ∏ j ∈ s, (a j x + t * b j x)) _ at hI'
      change IntegrableOn (fun x => f x * b i x * ∏ j ∈ s, (a j x + t * b j x)) _ at hJ'
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hP, hQ,
        Finset.prod_insert hi]
      rw [← integral_const_mul t, ← integral_add hI' (hJ'.const_mul t)]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_volume_polynomial (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, P.eval t =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (fderiv ℝ (fun y => (1 - t) • y + t • r y) x).det := by
  classical
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i j _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j
  let b : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i j x => B.repr ((fderiv ℝ r x) (B j)) i - a i j x
  have ha : ∀ i j, ContinuousOn (a i j) (closedBall 0 1) :=
    fun _ _ => continuousOn_const
  have hc := (hr.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU
  have hb : ∀ i j, ContinuousOn (b i j) (closedBall 0 1) := by
    intro i j
    exact ((continuous_apply i).comp_continuousOn
      (B.continuous_coe_repr.comp_continuousOn
        (hc.clm_apply continuousOn_const))).sub (ha i j)
  have hpoly : ∀ σ : Equiv.Perm (Fin n), ∃ P : Polynomial ℝ, ∀ t : ℝ,
      P.eval t = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (Equiv.Perm.sign σ : ℝ) * ∏ i, (a (σ i) i x + t * b (σ i) i x) := by
    intro σ
    exact Wiener.Analysis.Brouwer.exists_integral_affine_product_polynomial n Finset.univ
      (fun i => a (σ i) i) (fun i => b (σ i) i)
      (fun i => ha (σ i) i) (fun i => hb (σ i) i)
      (fun _ => (Equiv.Perm.sign σ : ℝ)) continuousOn_const
  choose P hP using hpoly
  refine ⟨∑ σ, P σ, ?_⟩
  intro t
  have hI : ∀ σ : Equiv.Perm (Fin n), IntegrableOn
      (fun x => (Equiv.Perm.sign σ : ℝ) * ∏ i, (a (σ i) i x + t * b (σ i) i x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro σ
    have hcont : ContinuousOn
        (fun x => (Equiv.Perm.sign σ : ℝ) * ∏ i, (a (σ i) i x + t * b (σ i) i x))
        (closedBall 0 1) := continuousOn_const.mul (continuousOn_finsetProd _ fun i _ =>
          (ha (σ i) i).add (continuousOn_const.mul (hb (σ i) i)))
    exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [Polynomial.eval_finsetSum]
  simp only [hP]
  rw [← integral_finsetSum _ (fun σ _ => hI σ)]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro x hx
  have hd := (hr.differentiableOn one_ne_zero x (hBU (ball_subset_closedBall hx))).differentiableAt
    (hU.mem_nhds (hBU (ball_subset_closedBall hx)))
  have hD : fderiv ℝ (fun y => (1 - t) • y + t • r y) x =
      (1 - t) • ContinuousLinearMap.id ℝ _ + t • fderiv ℝ r x :=
    (((hasFDerivAt_id x).const_smul (1 - t)).add (hd.hasFDerivAt.const_smul t)).fderiv
  dsimp only
  rw [hD, ContinuousLinearMap.det, ← LinearMap.det_toMatrix B, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.add_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  dsimp [a, b]
  have hB : B.repr (B i) (σ i) = (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i := by
    simp only [B, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [hB]
  ring

end Wiener.Analysis.Brouwer
