/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.Elliptic.EllipticBoundaryCaps
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl

/-! A continuous nonnegative Poisson cap on a bounded Lipschitz domain. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff

namespace PParabolic.Elliptic

/-- (manuscript, `full:thm:degenerate-continuity`):
Scale the zero-boundary unit Poisson solution once to obtain a coherent
zero-trace Sobolev cap and its continuous representative. -/
theorem exists_nonneg_continuous_poisson_cap {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (F : ℝ) (hF : 0 ≤ F) :
    ∃ (w : PParabolic.FunctionSpaces.W1pFunction D p.q)
      (v : PParabolic.Space n → ℝ),
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D 0 w ∧
      (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (w.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
          F * (∫ x in D, φ.toW1pFunction.toFun x)) ∧
      v =ᵐ[volume.restrict D] w.toFun ∧
      ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = 0) ∧
      (∀ x ∈ closure D, 0 ≤ v x) := by
  have hpLower : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with ⟨hbelow, _⟩ | habove
    · exact hbelow
    · have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 0 < (n : ℝ) + 1 := by linarith
      have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        rw [div_lt_iff₀ hden]
        nlinarith
      exact hfrac.trans habove
  have hpNe : p.val ≠ 2 := by
    rcases hp with ⟨_, hbelow⟩ | habove
    · exact ne_of_lt hbelow
    · exact ne_of_gt habove
  obtain ⟨b, v, hbtrace, hbeq, hv, hvcont, hvboundary, _huniq, hvpositive⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_solution
      hn p hpLower hpNe D hD hDc hDb hDl (fun _ => 0) (by fun_prop)
  have hvnonneg : ∀ x ∈ closure D, 0 ≤ v x := by
    have h := hvpositive (by intro x hx; simp)
    exact h.1
  let c : ℝ := F ^ (1 / (p.val - 1))
  have hc : 0 ≤ c := Real.rpow_nonneg hF _
  have hcPower : c ^ (p.val - 1) = F := by
    by_cases hF0 : F = 0
    · subst F
      dsimp [c]
      rw [Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr p.one_lt)).ne']
      exact Real.zero_rpow (ne_of_gt (sub_pos.mpr p.one_lt))
    ·
      dsimp [c]
      rw [← Real.rpow_mul hF]
      have hexp : (1 / (p.val - 1)) * (p.val - 1) = 1 := by
        field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
      rw [hexp, Real.rpow_one]
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => c * b.toFun x
    grad := fun x i => c * b.grad x i
    memLp := b.memLp.const_smul c
    gradMemLp := fun i => (b.gradMemLp i).const_smul c
    hasWeakGradient := by
      simpa only [Pi.smul_apply, smul_eq_mul] using
        PParabolic.FunctionSpaces.Internal.weakGradient_smul c b.hasWeakGradient
  }
  let vF : PParabolic.Space n → ℝ := fun x => c • v x
  have htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D 0 w := by
    rcases hbtrace with ⟨z, hz⟩
    have hz' : b.toFun =ᵐ[volume.restrict D] z.toW1pFunction.toFun := by
      filter_upwards [hz] with x hx
      simpa using hx
    obtain ⟨zF, hzF, _⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p c z
    refine ⟨zF, ?_⟩
    filter_upwards [hz'] with x hx
    change c * b.toFun x = 0 + zF.toW1pFunction.toFun x
    rw [hx, zero_add]
    simpa [smul_eq_mul] using (congrFun hzF x).symm
  have hrep : vF =ᵐ[volume.restrict D] w.toFun := by
    filter_upwards [hv] with x hx
    change c • v x = c * b.toFun x
    rw [hx]
    simp [smul_eq_mul]
  have hcont : ContinuousOn vF (closure D) := by
    change ContinuousOn (c • v) (closure D)
    exact hvcont.const_smul c
  have hboundary : ∀ x ∈ frontier D, vF x = 0 := by
    intro x hx
    change c • v x = 0
    rw [hvboundary x hx]
    simp
  have hnonneg : ∀ x ∈ closure D, 0 ≤ vF x := by
    intro x hx
    change 0 ≤ c * v x
    exact mul_nonneg hc (hvnonneg x hx)
  have heqF : ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ
        (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (w.grad x)))
        (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
        F * (∫ x in D, φ.toW1pFunction.toFun x) := by
    intro φ
    have hgrad (x : PParabolic.Space n) :
        PParabolic.HilbertVec.ofVec (w.grad x) =
          c • PParabolic.HilbertVec.ofVec (b.grad x) := by
      have hcoord : w.grad x = c • b.grad x := by
        funext i
        simp [w, smul_eq_mul]
      rw [hcoord, ← PParabolic.HilbertVec.ofVecL_apply, map_smul,
        PParabolic.HilbertVec.ofVecL_apply]
    have hscale (x : PParabolic.Space n) :
        PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (w.grad x)) =
          c ^ (p.val - 1) • PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b.grad x)) := by
      rw [hgrad]
      exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg
        p hc _
    calc
      _ = ∫ x in D, c ^ (p.val - 1) * inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
            apply setIntegral_congr_ae
            · exact hD.measurableSet
            · filter_upwards [] with x _
              rw [hscale, real_inner_smul_left]
      _ = c ^ (p.val - 1) * ∫ x in D, inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
            rw [integral_const_mul]
      _ = c ^ (p.val - 1) * ∫ x in D, φ.toW1pFunction.toFun x := by
            rw [hbeq φ]
      _ = F * ∫ x in D, φ.toW1pFunction.toFun x := by rw [hcPower]
  exact ⟨w, vF, htrace, heqF, hrep, hcont, hboundary, hnonneg⟩

end PParabolic.Elliptic
