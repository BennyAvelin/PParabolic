/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Equation.Scaling.Definitions
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear

/-! Scaling of continuous torsion profiles for elliptic Dirichlet problems. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.Elliptic

/-- Scale the positive continuous zero-boundary torsion solution while retaining
its literal weak Poisson equation. -/
theorem exists_scaled_continuous_torsion {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b₀ : PParabolic.FunctionSpaces.W1pFunction D.carrier p.q)
    (W₀ : PParabolic.Space n → ℝ)
    (htrace₀ : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D.carrier 0 b₀)
    (hpoisson₀ : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D.carrier
      D.geometry.1 D.geometry.2.2.1 D.geometry.2.2.2 b₀)
    (hW₀ae : W₀ =ᵐ[volume.restrict D.carrier] b₀.toFun)
    (hW₀cont : ContinuousOn W₀ (closure D.carrier))
    (hW₀boundary : ∀ x ∈ frontier D.carrier, W₀ x = 0)
    (hW₀nonneg : ∀ x ∈ closure D.carrier, 0 ≤ W₀ x)
    (hW₀pos : ∀ x ∈ D.carrier, 0 < W₀ x)
    (B : ℝ) (hB : 0 < B) :
    ∃ cap : PParabolic.FunctionSpaces.W1pFunction D.carrier p.q,
    ∃ W : PParabolic.Space n → ℝ,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D.carrier 0 cap ∧
      (∀ φ : PParabolic.FunctionSpaces.W10pFunction D.carrier p.q,
        (∫ x in D.carrier, inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (cap.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
          B ^ (p.val - 1) * (∫ x in D.carrier, φ.toW1pFunction.toFun x)) ∧
      W =ᵐ[volume.restrict D.carrier] cap.toFun ∧
      ContinuousOn W (closure D.carrier) ∧
      (∀ x, W x = B * W₀ x) ∧
      (∀ x ∈ frontier D.carrier, W x = 0) ∧
      (∀ x ∈ closure D.carrier, 0 ≤ W x) ∧
      (∀ x ∈ D.carrier, 0 < W x) := by
  let cap : PParabolic.FunctionSpaces.W1pFunction D.carrier p.q := {
    toFun := fun x => B * b₀.toFun x
    grad := fun x i => B * b₀.grad x i
    memLp := b₀.memLp.const_smul B
    gradMemLp := fun i => (b₀.gradMemLp i).const_smul B
    hasWeakGradient := by
      simpa only [Pi.smul_apply, smul_eq_mul] using
        PParabolic.FunctionSpaces.Internal.weakGradient_smul B b₀.hasWeakGradient
  }
  let W : PParabolic.Space n → ℝ := fun x => B * W₀ x
  have htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D.carrier 0 cap := by
    obtain ⟨z₀, hz₀⟩ := htrace₀
    have hb₀z₀ : b₀.toFun =ᵐ[volume.restrict D.carrier] z₀.toW1pFunction.toFun := by
      filter_upwards [hz₀] with x hx
      simpa using hx
    obtain ⟨z, hz, _hzgrad⟩ :=
      PParabolic.FunctionSpaces.Internal.exists_w10p_smul p B z₀
    refine ⟨z, ?_⟩
    filter_upwards [hb₀z₀] with x hx
    change B * b₀.toFun x = 0 + z.toW1pFunction.toFun x
    rw [hx]
    simpa [smul_eq_mul] using (congrFun hz x).symm
  have hWae : W =ᵐ[volume.restrict D.carrier] cap.toFun := by
    filter_upwards [hW₀ae] with x hx
    change B * W₀ x = B * b₀.toFun x
    rw [hx]
  have hcont : ContinuousOn W (closure D.carrier) := by
    change ContinuousOn (fun x => B * W₀ x) (closure D.carrier)
    exact continuousOn_const.mul hW₀cont
  have hboundary : ∀ x ∈ frontier D.carrier, W x = 0 := by
    intro x hx
    change B * W₀ x = 0
    rw [hW₀boundary x hx]
    simp
  have hnonneg : ∀ x ∈ closure D.carrier, 0 ≤ W x := by
    intro x hx
    change 0 ≤ B * W₀ x
    exact mul_nonneg hB.le (hW₀nonneg x hx)
  have hpositive : ∀ x ∈ D.carrier, 0 < W x := by
    intro x hx
    change 0 < B * W₀ x
    exact mul_pos hB (hW₀pos x hx)
  have hpoisson : ∀ φ : PParabolic.FunctionSpaces.W10pFunction D.carrier p.q,
      (∫ x in D.carrier, inner ℝ
        (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (cap.grad x)))
        (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
        B ^ (p.val - 1) * (∫ x in D.carrier, φ.toW1pFunction.toFun x) := by
    intro φ
    have hgrad (x : PParabolic.Space n) :
        PParabolic.HilbertVec.ofVec (cap.grad x) = B •
          PParabolic.HilbertVec.ofVec (b₀.grad x) := by
      have hcoord : cap.grad x = B • b₀.grad x := by
        funext i
        simp [cap, smul_eq_mul]
      rw [hcoord, ← PParabolic.HilbertVec.ofVecL_apply, map_smul,
        PParabolic.HilbertVec.ofVecL_apply]
    calc
      _ = ∫ x in D.carrier, inner ℝ
          (PParabolic.Equation.pFlux p
            (B • PParabolic.HilbertVec.ofVec (b₀.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
            apply integral_congr_ae
            filter_upwards with x
            rw [hgrad x]
      _ = ∫ x in D.carrier, inner ℝ
          (B ^ (p.val - 1) • PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b₀.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
            apply integral_congr_ae
            filter_upwards with x
            rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hB]
      _ = B ^ (p.val - 1) *
          ∫ x in D.carrier, inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (b₀.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
              simp only [inner_smul_left, conj_trivial]
              rw [integral_const_mul]
      _ = B ^ (p.val - 1) *
          ∫ x in D.carrier, φ.toW1pFunction.toFun x := by rw [hpoisson₀ φ]
  exact ⟨cap, W, htrace, hpoisson, hWae, hcont, (fun _ => rfl),
    hboundary, hnonneg, hpositive⟩

end PParabolic.Elliptic
