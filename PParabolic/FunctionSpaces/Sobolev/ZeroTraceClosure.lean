/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
The diagonal chooses supported smooth approximants of the same input sequence.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.WeakGradientClosure
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener


/-! Strong zero-trace closure with an actual supported smooth approximation. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Wiener


/-- Assuming `hu` and `hDu` give the function and gradient integrability, and
`hvalue` and `hgradient` give coordinatewise strong convergence of `uSeq`, its
limit is a `W10pFunction`. A diagonal of the supported smooth approximations
provides the zero-trace data. -/
private noncomputable def buildW10pOfELpNormTendsto
    {n : ℕ} {U : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {Du : PParabolic.Space n → PParabolic.Space n}
    (hu : PParabolic.FunctionSpaces.Internal.MemLpOn U p.q u)
    (hDu : PParabolic.FunctionSpaces.Internal.GradMemLpOn U p.q Du)
    (uSeq : ℕ → PParabolic.FunctionSpaces.W10pFunction U p.q)
    (hvalue : Tendsto
      (fun k => eLpNorm
        (fun x => (uSeq k).toW1pFunction.toFun x - u x)
        p.q (volume.restrict U)) atTop (nhds 0))
    (hgradient : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm
        (fun x => (uSeq k).toW1pFunction.grad x i - Du x i)
        p.q (volume.restrict U)) atTop (nhds 0)) :
    PParabolic.FunctionSpaces.W10pFunction U p.q := by
  classical
  let μ : Measure (PParabolic.Space n) := volume.restrict U
  have hpq : 1 ≤ p.q := by
    simpa [PParabolic.Exponent.q] using ENNReal.ofReal_le_ofReal p.one_lt.le
  let target : PParabolic.FunctionSpaces.W1pFunction U p.q :=
    { toFun := u
      grad := Du
      memLp := hu
      gradMemLp := hDu
      hasWeakGradient := PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p hu hDu
        (fun k => (uSeq k).toW1pFunction.memLp)
        (fun k i => (uSeq k).toW1pFunction.gradMemLp i)
        (fun k => (uSeq k).toW1pFunction.hasWeakGradient)
        (by simpa only [μ] using hvalue)
        (by
          intro i
          simpa only [μ] using hgradient i) }
  let ε : ℕ → ℝ≥0∞ := fun k => (↑(k + 1))⁻¹
  have hε_pos : ∀ k, 0 < ε k := by
    intro k
    simp only [ε]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k + 1))
  have hε_tendsto : Tendsto ε atTop (nhds 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hex : ∀ k, ∃ j,
      eLpNorm
        (fun x => (uSeq k).approx j x - (uSeq k).toW1pFunction.toFun x)
        p.q μ < ε k ∧
      ∀ i : Fin n, eLpNorm
        (fun x => (fderiv ℝ ((uSeq k).approx j) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
          (uSeq k).toW1pFunction.grad x i) p.q μ < ε k := by
    intro k
    have hvalue_eventually : ∀ᶠ j in atTop,
        eLpNorm
          (fun x => (uSeq k).approx j x - (uSeq k).toW1pFunction.toFun x)
          p.q μ < ε k :=
      (uSeq k).tendsto_approx.eventually_lt_const (hε_pos k)
    have hgradient_eventually : ∀ i : Fin n, ∀ᶠ j in atTop,
        eLpNorm
          (fun x => (fderiv ℝ ((uSeq k).approx j) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
            (uSeq k).toW1pFunction.grad x i) p.q μ < ε k :=
      fun i => ((uSeq k).tendsto_approx_grad i).eventually_lt_const (hε_pos k)
    have hgradient_eventually_all : ∀ᶠ j in atTop, ∀ i : Fin n,
        eLpNorm
          (fun x => (fderiv ℝ ((uSeq k).approx j) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
            (uSeq k).toW1pFunction.grad x i) p.q μ < ε k :=
      Filter.eventually_all.2 hgradient_eventually
    exact (hvalue_eventually.and hgradient_eventually_all).exists
  choose j hj using hex
  let ψ : ℕ → PParabolic.Space n → ℝ := fun k => (uSeq k).approx (j k)
  have htarget_value : Tendsto
      (fun k => eLpNorm
        (fun x => (uSeq k).toW1pFunction.toFun x - target.toFun x)
        p.q μ) atTop (nhds 0) := by
    simpa only [target, μ] using hvalue
  have hvalue_bound : Tendsto (fun k => ε k + eLpNorm
      (fun x => (uSeq k).toW1pFunction.toFun x - target.toFun x) p.q μ)
      atTop (nhds 0) := by
    simpa using hε_tendsto.add htarget_value
  have htarget_gradient : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm
      (fun x => (uSeq k).toW1pFunction.grad x i - target.grad x i)
      p.q μ) atTop (nhds 0) := by
    intro i
    simpa only [target, μ] using hgradient i
  have hgradient_bound : ∀ i : Fin n, Tendsto (fun k => ε k + eLpNorm
      (fun x => (uSeq k).toW1pFunction.grad x i - target.grad x i) p.q μ)
      atTop (nhds 0) := by
    intro i
    simpa using hε_tendsto.add (htarget_gradient i)
  exact
    { toW1pFunction := target
      approx := ψ
      approx_smooth := fun k => (uSeq k).approx_smooth (j k)
      approx_hasCompactSupport := fun k => (uSeq k).approx_hasCompactSupport (j k)
      approx_support_subset := fun k => (uSeq k).approx_support_subset (j k)
      tendsto_approx := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          hvalue_bound (fun k => zero_le) (fun k => ?_)
        have hsm_ψ : AEStronglyMeasurable (ψ k) μ :=
          ((uSeq k).approx_smooth (j k)).continuous.aestronglyMeasurable
        have hsm_seq : AEStronglyMeasurable
            (uSeq k).toW1pFunction.toFun μ :=
          (uSeq k).toW1pFunction.memLp.aestronglyMeasurable
        have hsm_target : AEStronglyMeasurable target.toFun μ :=
          target.memLp.aestronglyMeasurable
        have hdecomp :
            (fun x => ψ k x - target.toFun x) =
              (fun x => ψ k x - (uSeq k).toW1pFunction.toFun x) +
                (fun x => (uSeq k).toW1pFunction.toFun x - target.toFun x) := by
          funext x
          simp only [Pi.add_apply]
          ring
        rw [hdecomp]
        refine (eLpNorm_add_le (hsm_ψ.sub hsm_seq) (hsm_seq.sub hsm_target)
          hpq).trans ?_
        exact add_le_add (le_of_lt (hj k).1) le_rfl
      tendsto_approx_grad := by
        intro i
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hgradient_bound i) (fun k => zero_le) (fun k => ?_)
        have hsm_dψ : AEStronglyMeasurable
            (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) μ := by
          have hcont : ContDiff ℝ (⊤ : ℕ∞)
              (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
            (((uSeq k).approx_smooth (j k)).fderiv_right (m := (⊤ : ℕ∞))
              (by norm_cast)).clm_apply contDiff_const
          exact hcont.continuous.aestronglyMeasurable
        have hsm_seq : AEStronglyMeasurable
            (fun x => (uSeq k).toW1pFunction.grad x i) μ :=
          (uSeq k).toW1pFunction.gradMemLp i |>.aestronglyMeasurable
        have hsm_target : AEStronglyMeasurable
            (fun x => target.grad x i) μ :=
          target.gradMemLp i |>.aestronglyMeasurable
        have hdecomp :
            (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - target.grad x i) =
              (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
                (uSeq k).toW1pFunction.grad x i) +
                (fun x => (uSeq k).toW1pFunction.grad x i - target.grad x i) := by
          funext x
          simp only [Pi.add_apply]
          ring
        rw [hdecomp]
        refine (eLpNorm_add_le (hsm_dψ.sub hsm_seq) (hsm_seq.sub hsm_target)
          hpq).trans ?_
        exact add_le_add (le_of_lt ((hj k).2 i)) le_rfl }

/-- Assuming `hu`, `hDu`, `hvalue`, and `hgradient` give the integrability and
coordinatewise strong convergence of `uSeq`, there is a zero-trace limit with
the prescribed value and gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto
    {n : ℕ} {U : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {Du : PParabolic.Space n → PParabolic.Space n}
    (hu : PParabolic.FunctionSpaces.Internal.MemLpOn U p.q u)
    (hDu : PParabolic.FunctionSpaces.Internal.GradMemLpOn U p.q Du)
    (uSeq : ℕ → PParabolic.FunctionSpaces.W10pFunction U p.q)
    (hvalue : Tendsto
      (fun k => eLpNorm
        (fun x => (uSeq k).toW1pFunction.toFun x - u x)
        p.q (volume.restrict U)) atTop (nhds 0))
    (hgradient : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm
        (fun x => (uSeq k).toW1pFunction.grad x i - Du x i)
        p.q (volume.restrict U)) atTop (nhds 0)) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction U p.q,
      w.toW1pFunction.toFun = u ∧ w.toW1pFunction.grad = Du := by
  exact ⟨Wiener.buildW10pOfELpNormTendsto p hu hDu uSeq hvalue hgradient, rfl, rfl⟩

end Wiener
