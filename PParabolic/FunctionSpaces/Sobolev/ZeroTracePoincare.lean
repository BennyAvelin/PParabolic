/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SmoothPoincare
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import Mathlib.MeasureTheory.SpecificCodomains.Pi


/-! Poincare on bounded domains for genuine compact-smooth zero-trace witnesses. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Wiener

private theorem normLp_tendsto_of_sub
    {n : ℕ} {p : ENNReal} {μ : Measure (PParabolic.Space n)} (hp : 1 ≤ p)
    {F : ℕ → PParabolic.Space n → ℝ} {f : PParabolic.Space n → ℝ}
    (hF : ∀ k, MemLp (F k) p μ) (hf : MemLp f p μ)
    (h : Tendsto (fun k => eLpNorm (fun x => F k x - f x) p μ) atTop (𝓝 0)) :
    Tendsto (fun k => (eLpNorm (F k) p μ).toReal) atTop
      (𝓝 (eLpNorm f p μ).toReal) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have ht : Tendsto (fun k => (hF k).toLp (F k)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).2
      (by simpa only [Pi.sub_apply] using! h)
  simpa only [Lp.norm_toLp] using ht.norm

private theorem deriv_support_subset_aux {n : ℕ} {f : PParabolic.Space n → ℝ}
    {D : Set (PParabolic.Space n)} (hsub : tsupport f ⊆ D) (i : Fin n) :
    Function.support (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D := by
  intro x hx
  apply hsub
  apply support_fderiv_subset (𝕜 := ℝ) (f := f)
  change fderiv ℝ f x ≠ 0
  intro hz
  apply hx
  simp only [hz, zero_apply]

/-- A uniform Poincare constant controls the value by any single coordinate
of the weak gradient. It depends only on the domain and the exponent. -/
theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_coord_constant
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDbounded : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (eLpNorm u.toW1pFunction.toFun p.q (volume.restrict D)).toReal ≤
        C * (eLpNorm (fun x => u.toW1pFunction.grad x i) p.q
          (volume.restrict D)).toReal := by
  obtain ⟨R, hR, hbound⟩ := hDbounded.exists_pos_norm_le
  refine ⟨p.val * R, mul_nonneg p.pos.le hR.le, ?_⟩
  intro u
  have hm (k : ℕ) : MemLp (u.approx k) p.q (volume.restrict D) :=
    ((u.approx_smooth k).continuous.memLp_of_hasCompactSupport
      (u.approx_hasCompactSupport k)).restrict D
  have hdm (k : ℕ) :
      MemLp (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
        (volume.restrict D) := by
    have hc : Continuous (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      ((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport
      ((u.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
  have hineq (k : ℕ) :
      (eLpNorm (u.approx k) p.q (volume.restrict D)).toReal ≤
        p.val * R * (eLpNorm
          (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q
          (volume.restrict D)).toReal := by
    have hcoord (x : PParabolic.Space n) (hx : x ∈ tsupport (u.approx k)) : |x i| ≤ R := by
      exact (show ‖x i‖ ≤ ‖x‖ from norm_le_pi_norm x i).trans
        (hbound x (u.approx_support_subset k hx))
    have hs := PParabolic.FunctionSpaces.Internal.smooth_poincare_coord ((u.approx_smooth k).of_le (by simp))
      (u.approx_hasCompactSupport k) i hR.le hcoord p.one_lt
    have hv := eLpNorm_restrict_eq_of_support_subset (p := p.q) (μ := volume)
      (u.approx_smooth k).continuous.aestronglyMeasurable
      ((subset_tsupport _).trans (u.approx_support_subset k))
    have hd := eLpNorm_restrict_eq_of_support_subset (p := p.q) (μ := volume)
      (((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable
      (deriv_support_subset_aux (u.approx_support_subset k) i)
    rw [hv, hd]
    exact hs
  have hleft := Wiener.normLp_tendsto_of_sub (inferInstance : Fact (1 ≤ p.q)).out hm
    u.toW1pFunction.memLp u.tendsto_approx
  have hright := Wiener.normLp_tendsto_of_sub (inferInstance : Fact (1 ≤ p.q)).out hdm
    (u.toW1pFunction.gradMemLp i) (u.tendsto_approx_grad i)
  exact le_of_tendsto_of_tendsto' hleft (tendsto_const_nhds.mul hright) hineq

/-- On any bounded open domain, every genuine zero-trace Sobolev witness
satisfies Poincare with the Euclidean gradient norm, for every finite `p > 1`.
The constant is chosen before the witness. -/
theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_constant
    {n : ℕ} [NeZero n] {D : Set (PParabolic.Space n)} (_hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (eLpNorm u.toW1pFunction.toFun p.q (volume.restrict D)).toReal ≤
        C * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
          (volume.restrict D)).toReal := by
  obtain ⟨C, hC, hineq⟩ :=
    PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_coord_constant hDbounded p (0 : Fin n)
  refine ⟨C, hC, ?_⟩
  intro u
  have hgrad : MemLp u.toW1pFunction.grad p.q (volume.restrict D) :=
    MemLp.of_eval u.toW1pFunction.gradMemLp
  have hvec : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
      (volume.restrict D) :=
    (PParabolic.HilbertVec.ofVecL n).lipschitz.comp_memLp (map_zero _) hgrad
  have hnorm : eLpNorm (fun x => u.toW1pFunction.grad x (0 : Fin n)) p.q
      (volume.restrict D) ≤
      eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
        (volume.restrict D) :=
    eLpNorm_mono (u.toW1pFunction.gradMemLp 0).aestronglyMeasurable
      (fun x => PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) 0)
  exact (hineq u).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hvec.eLpNorm_ne_top hnorm) hC)

end Wiener

/-- If `D` contains `tsupport f`, then it contains the support of each coordinate derivative of `f`. -/
theorem _root_.Wiener.deriv_support_subset {n : ℕ} {f : PParabolic.Space n → ℝ}
    {D : Set (PParabolic.Space n)} (hsub : tsupport f ⊆ D) (i : Fin n) :
    Function.support (fun x => (fderiv ℝ f x)
      (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D :=
  Wiener.deriv_support_subset_aux hsub i

