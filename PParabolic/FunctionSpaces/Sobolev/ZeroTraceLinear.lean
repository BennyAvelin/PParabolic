/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
namespace Wiener
end Wiener


/-! Linear operations on actual zero-trace Sobolev witnesses. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Wiener

/-- The zero representative has a zero-trace witness with the zero gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_zero {n : ℕ} (U : Set (PParabolic.Space n)) (p : PParabolic.Exponent) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction U p.q,
      w.toW1pFunction.toFun = 0 ∧ w.toW1pFunction.grad = 0 := by
  let w : PParabolic.FunctionSpaces.W10pFunction U p.q :=
    { toW1pFunction :=
        { toFun := 0
          grad := 0
          memLp := MemLp.zero
          gradMemLp := fun _ => MemLp.zero
          hasWeakGradient := by
            intro i φ hφ hc hs
            simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] }
      approx := fun _ => 0
      approx_smooth := fun _ => contDiff_const
      approx_hasCompactSupport := fun _ => HasCompactSupport.zero
      approx_support_subset := fun _ => by simp only [tsupport_zero, Set.empty_subset]
      tendsto_approx := by
        simpa only [Pi.zero_apply, sub_self, eLpNorm_zero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0))
      tendsto_approx_grad := fun _ => by
        simpa only [fderiv_zero, zero_apply, Pi.zero_apply,
          sub_self, eLpNorm_zero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0)) }
  exact ⟨w, rfl, rfl⟩

private theorem exponent_one_le_q (p : PParabolic.Exponent) : (1 : ℝ≥0∞) ≤ p.q :=
  (inferInstance : Fact (1 ≤ p.q)).out

private theorem approx_memLp {n : ℕ} {U : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) : MemLp f p.q (volume.restrict U) := by
  have hcont : Continuous f := (hf.differentiable (by simp)).continuous
  exact (hcont.memLp_of_hasCompactSupport hfc).restrict U

private theorem approx_grad_memLp {n : ℕ} {U : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (i : Fin n) :
    MemLp (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q (volume.restrict U) := by
  have hderiv_cont : Continuous (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    simpa using (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    simpa using hfc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  exact (hderiv_cont.memLp_of_hasCompactSupport hderiv_supp).restrict U

private noncomputable def addWitness {n : ℕ} {U : Set (PParabolic.Space n)}
    (hU : IsOpen U) (p : PParabolic.Exponent) (u v : PParabolic.FunctionSpaces.W10pFunction U p.q) : PParabolic.FunctionSpaces.W10pFunction U p.q := by
  let f : PParabolic.Space n → ℝ := fun x => u.toW1pFunction.toFun x + v.toW1pFunction.toFun x
  let G : PParabolic.Space n → PParabolic.Space n := fun x i => u.toW1pFunction.grad x i + v.toW1pFunction.grad x i
  let ψ : ℕ → PParabolic.Space n → ℝ := fun k x => u.approx k x + v.approx k x
  have hψsmooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) := by
    intro k
    exact (u.approx_smooth k).add (v.approx_smooth k)
  have hψcompact : ∀ k, HasCompactSupport (ψ k) := by
    intro k
    exact (u.approx_hasCompactSupport k).add (v.approx_hasCompactSupport k)
  have hψsupport : ∀ k, tsupport (ψ k) ⊆ U := by
    intro k
    exact (tsupport_add (u.approx k) (v.approx k)).trans
      (Set.union_subset (u.approx_support_subset k) (v.approx_support_subset k))
  have hvalue : Tendsto
      (fun k => eLpNorm (fun x => ψ k x - f x) p.q (volume.restrict U))
      atTop (nhds 0) := by
    have hdom : ∀ k,
        eLpNorm (fun x => ψ k x - f x) p.q (volume.restrict U) ≤
          eLpNorm (fun x => u.approx k x - u.toW1pFunction.toFun x) p.q
            (volume.restrict U) +
          eLpNorm (fun x => v.approx k x - v.toW1pFunction.toFun x) p.q
            (volume.restrict U) := by
      intro k
      have huerr : AEStronglyMeasurable
          (fun x => u.approx k x - u.toW1pFunction.toFun x) (volume.restrict U) :=
        (approx_memLp p (u.approx k) (u.approx_smooth k)
          (u.approx_hasCompactSupport k)).sub u.toW1pFunction.memLp |>.aestronglyMeasurable
      have hverr : AEStronglyMeasurable
          (fun x => v.approx k x - v.toW1pFunction.toFun x) (volume.restrict U) :=
        (approx_memLp p (v.approx k) (v.approx_smooth k)
          (v.approx_hasCompactSupport k)).sub v.toW1pFunction.memLp |>.aestronglyMeasurable
      have heq : (fun x => ψ k x - f x) =
          (fun x => (u.approx k x - u.toW1pFunction.toFun x) +
            (v.approx k x - v.toW1pFunction.toFun x)) := by
        funext x
        simp [ψ, f]
        ring
      rw [heq]
      exact eLpNorm_add_le huerr hverr (exponent_one_le_q p)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using u.tendsto_approx.add v.tendsto_approx)
      (fun _ => bot_le) hdom
  have hgrad : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm
        (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i)
        p.q (volume.restrict U)) atTop (nhds 0) := by
    intro i
    have hdom : ∀ k,
        eLpNorm
          (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i)
          p.q (volume.restrict U) ≤
        eLpNorm
          (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
            u.toW1pFunction.grad x i) p.q (volume.restrict U) +
        eLpNorm
          (fun x => (fderiv ℝ (v.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
            v.toW1pFunction.grad x i) p.q (volume.restrict U) := by
      intro k
      have huerr : AEStronglyMeasurable
          (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
            u.toW1pFunction.grad x i) (volume.restrict U) :=
        (approx_grad_memLp p (u.approx k) (u.approx_smooth k)
          (u.approx_hasCompactSupport k) i).sub (u.toW1pFunction.gradMemLp i) |>.aestronglyMeasurable
      have hverr : AEStronglyMeasurable
          (fun x => (fderiv ℝ (v.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
            v.toW1pFunction.grad x i) (volume.restrict U) :=
        (approx_grad_memLp p (v.approx k) (v.approx_smooth k)
          (v.approx_hasCompactSupport k) i).sub (v.toW1pFunction.gradMemLp i) |>.aestronglyMeasurable
      have hderiv : ∀ x,
          (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
            (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) +
              (fderiv ℝ (v.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        intro x
        have h := fderiv_add
          (((u.approx_smooth k).differentiable (by simp)).differentiableAt :
            DifferentiableAt ℝ (u.approx k) x)
          (((v.approx_smooth k).differentiable (by simp)).differentiableAt :
            DifferentiableAt ℝ (v.approx k) x)
        change (fderiv ℝ (u.approx k + v.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
        exact congrArg (fun L => L (PParabolic.FunctionSpaces.Internal.basisVec i)) h
      have heq : (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) =
          (fun x => ((fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
              u.toW1pFunction.grad x i) +
            ((fderiv ℝ (v.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
              v.toW1pFunction.grad x i)) := by
        funext x
        rw [hderiv x]
        simp [G]
        ring
      rw [heq]
      exact eLpNorm_add_le huerr hverr (exponent_one_le_q p)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (u.tendsto_approx_grad i).add (v.tendsto_approx_grad i))
      (fun _ => bot_le) hdom
  have hweak := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hU p
    u.toW1pFunction.memLp v.toW1pFunction.memLp
    u.toW1pFunction.gradMemLp v.toW1pFunction.gradMemLp
    u.toW1pFunction.hasWeakGradient v.toW1pFunction.hasWeakGradient
  let base : PParabolic.FunctionSpaces.W1pFunction U p.q :=
    { toFun := f
      grad := G
      memLp := u.toW1pFunction.memLp.add v.toW1pFunction.memLp
      gradMemLp := fun i => (u.toW1pFunction.gradMemLp i).add (v.toW1pFunction.gradMemLp i)
      hasWeakGradient := hweak }
  exact
    { toW1pFunction := base
      approx := ψ
      approx_smooth := hψsmooth
      approx_hasCompactSupport := hψcompact
      approx_support_subset := hψsupport
      tendsto_approx := hvalue
      tendsto_approx_grad := hgrad }

/-- The sum of two actual zero-trace witnesses has one actual witness whose
function and coordinate gradients are the corresponding sums. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_add {n : ℕ} {U : Set (PParabolic.Space n)} (hU : IsOpen U) (p : PParabolic.Exponent)
    (u v : PParabolic.FunctionSpaces.W10pFunction U p.q) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction U p.q,
      w.toW1pFunction.toFun = u.toW1pFunction.toFun + v.toW1pFunction.toFun ∧
      w.toW1pFunction.grad = fun x i => u.toW1pFunction.grad x i + v.toW1pFunction.grad x i := by
  exact ⟨Wiener.addWitness hU p u v, rfl, rfl⟩

private noncomputable def smulWitness {n : ℕ} {U : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (c : ℝ) (u : PParabolic.FunctionSpaces.W10pFunction U p.q) : PParabolic.FunctionSpaces.W10pFunction U p.q := by
  let f : PParabolic.Space n → ℝ := fun x => c • u.toW1pFunction.toFun x
  let G : PParabolic.Space n → PParabolic.Space n := fun x i => c • u.toW1pFunction.grad x i
  let ψ : ℕ → PParabolic.Space n → ℝ := fun k x => c • u.approx k x
  have hψsmooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) := by
    intro k
    exact (u.approx_smooth k).const_smul c
  have hψcompact : ∀ k, HasCompactSupport (ψ k) := by
    intro k
    exact HasCompactSupport.smul_left (f := fun _ : PParabolic.Space n => c)
      (u.approx_hasCompactSupport k)
  have hψsupport : ∀ k, tsupport (ψ k) ⊆ U := by
    intro k
    have h := tsupport_smul_subset_right (fun _ : PParabolic.Space n => c) (u.approx k)
    exact h.trans (u.approx_support_subset k)
  have hvalue : Tendsto
      (fun k => eLpNorm (fun x => ψ k x - f x) p.q (volume.restrict U))
      atTop (nhds 0) := by
    have hscaled : Tendsto
        (fun k => ‖c‖ₑ *
          eLpNorm (fun x => u.approx k x - u.toW1pFunction.toFun x)
            p.q (volume.restrict U)) atTop (nhds 0) := by
      have hmul :=
        ((ENNReal.continuous_const_mul (by simp : ‖c‖ₑ ≠ ∞)).continuousAt.tendsto).comp
          u.tendsto_approx
      have hmul' : Tendsto (fun k => ‖c‖ₑ *
          eLpNorm (fun x => u.approx k x - u.toW1pFunction.toFun x)
            p.q (volume.restrict U)) atTop (nhds (‖c‖ₑ * 0)) := by
        convert hmul using 1
        rfl
      simpa using hmul'
    have heq : (fun k => eLpNorm (fun x => ψ k x - f x) p.q (volume.restrict U)) =
        fun k => ‖c‖ₑ *
          eLpNorm (fun x => u.approx k x - u.toW1pFunction.toFun x)
            p.q (volume.restrict U) := by
      funext k
      have hpoint : (fun x => ψ k x - f x) =
          fun x => c • (u.approx k x - u.toW1pFunction.toFun x) := by
        funext x
        simp [ψ, f, smul_eq_mul]
        ring
      rw [hpoint]
      change eLpNorm (c • (fun x => u.approx k x - u.toW1pFunction.toFun x))
        p.q (volume.restrict U) = _
      rw [eLpNorm_const_smul]
    rw [heq]
    exact hscaled
  have hgrad : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm
        (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i)
        p.q (volume.restrict U)) atTop (nhds 0) := by
    intro i
    have hscaled : Tendsto
        (fun k => ‖c‖ₑ *
          eLpNorm
            (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
              u.toW1pFunction.grad x i) p.q (volume.restrict U))
        atTop (nhds 0) := by
      have hmul :=
        ((ENNReal.continuous_const_mul (by simp : ‖c‖ₑ ≠ ∞)).continuousAt.tendsto).comp
          (u.tendsto_approx_grad i)
      have hmul' : Tendsto (fun k => ‖c‖ₑ *
          eLpNorm
            (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
              u.toW1pFunction.grad x i) p.q (volume.restrict U))
          atTop (nhds (‖c‖ₑ * 0)) := by
        convert hmul using 1
        rfl
      simpa using hmul'
    have hderiv : ∀ k x,
        (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
          c • ((fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      intro k x
      have hd := fderiv_const_smul
        (((u.approx_smooth k).differentiable (by simp)).differentiableAt :
          DifferentiableAt ℝ (u.approx k) x) c
      change (fderiv ℝ (c • u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      have hcoord := congrArg (fun L => L (PParabolic.FunctionSpaces.Internal.basisVec i)) hd
      exact hcoord
    have heq : (fun k => eLpNorm
        (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i)
        p.q (volume.restrict U)) =
        fun k => ‖c‖ₑ *
          eLpNorm
            (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
              u.toW1pFunction.grad x i) p.q (volume.restrict U) := by
      funext k
      have hpoint : (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - G x i) =
          fun x => c • ((fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
            u.toW1pFunction.grad x i) := by
        funext x
        rw [hderiv k x]
        simp [G, smul_eq_mul]
        ring
      rw [hpoint]
      change eLpNorm
          (c • (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
            u.toW1pFunction.grad x i)) p.q (volume.restrict U) = _
      rw [eLpNorm_const_smul]
    rw [heq]
    exact hscaled
  have hweak := PParabolic.FunctionSpaces.Internal.weakGradient_smul c u.toW1pFunction.hasWeakGradient
  let base : PParabolic.FunctionSpaces.W1pFunction U p.q :=
    { toFun := f
      grad := G
      memLp := u.toW1pFunction.memLp.const_smul c
      gradMemLp := fun i => (u.toW1pFunction.gradMemLp i).const_smul c
      hasWeakGradient := hweak }
  exact
    { toW1pFunction := base
      approx := ψ
      approx_smooth := hψsmooth
      approx_hasCompactSupport := hψcompact
      approx_support_subset := hψsupport
      tendsto_approx := hvalue
      tendsto_approx_grad := hgrad }

/-- Constant real scaling preserves an actual zero-trace witness, with the
function and every coordinate gradient scaled by the same constant. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_smul {n : ℕ} {U : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (c : ℝ) (u : PParabolic.FunctionSpaces.W10pFunction U p.q) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction U p.q,
      w.toW1pFunction.toFun = c • u.toW1pFunction.toFun ∧
      w.toW1pFunction.grad = fun x i => c • u.toW1pFunction.grad x i := by
  exact ⟨Wiener.smulWitness p c u, rfl, rfl⟩

/-- Subtraction is addition after scaling the second actual zero-trace
witness by `-1`; both operations preserve the original support constraint. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_sub {n : ℕ} {U : Set (PParabolic.Space n)} (hU : IsOpen U) (p : PParabolic.Exponent)
    (u v : PParabolic.FunctionSpaces.W10pFunction U p.q) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction U p.q,
      w.toW1pFunction.toFun = u.toW1pFunction.toFun - v.toW1pFunction.toFun ∧
      w.toW1pFunction.grad = fun x i => u.toW1pFunction.grad x i - v.toW1pFunction.grad x i := by
  obtain ⟨minusV, hminusValue, hminusGrad⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p (-1) v
  obtain ⟨w, hvalue, hgrad⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_add hU p u minusV
  refine ⟨w, ?_, ?_⟩
  · rw [hvalue]
    rw [hminusValue]
    funext x
    simp [sub_eq_add_neg]
  · rw [hgrad]
    rw [hminusGrad]
    funext x
    funext i
    simp [sub_eq_add_neg]


end Wiener
