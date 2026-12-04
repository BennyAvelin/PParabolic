/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Equation.Operator.Euler.Equation

import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
import PParabolic.Equation.Scaling.Definitions
import Mathlib.Tactic.Ring

/-! Affine trace data with a constant p-flux load and its scaling law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

namespace PParabolic.Elliptic.Internal.Comparison


/-- The affine trace and constant physical p-flux load condition
-/
def HasAffineConstantLoad {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (g : PParabolic.Space n → ℝ) (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) : Prop :=
  PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
    ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D,
        inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
        f * ∫ x in D, φ.toW1pFunction.toFun x


/-- Positive scaling sends an affine load witness to a witness with datum
`c • g` and load `c^(p.val - 1) * f`, with value and gradient identities for
that same scaled witness. -/
theorem HasAffineConstantLoad.exists_smul {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (g : PParabolic.Space n → ℝ) (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb : HasAffineConstantLoad p D g f b) (c : ℝ) (hc : 0 < c) :
    ∃ b' : PParabolic.FunctionSpaces.W1pFunction D p.q,
      HasAffineConstantLoad p D (fun x => c • g x)
        (c ^ (p.val - 1) * f) b' ∧
      b'.toFun = c • b.toFun ∧
      b'.grad = fun x => c • b.grad x := by
  let b' : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := c • b.toFun
    grad := fun x => c • b.grad x
    memLp := b.memLp.const_smul c
    gradMemLp := fun i => (b.gradMemLp i).const_smul c
    hasWeakGradient :=
      PParabolic.FunctionSpaces.Internal.weakGradient_smul c b.hasWeakGradient
  }
  have htrace :
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D
        (fun x => c • g x) b' := by
    obtain ⟨v, hv⟩ := hb.1
    obtain ⟨v', hvVal, _hvGrad⟩ :=
      PParabolic.FunctionSpaces.Internal.exists_w10p_smul p c v
    refine ⟨v', ?_⟩
    filter_upwards [hv] with x hx
    rw [hvVal]
    change c • b.toFun x = c • g x + c • v.toW1pFunction.toFun x
    rw [hx]
    exact smul_add c (g x) (v.toW1pFunction.toFun x)
  have hflux (x : PParabolic.Space n) :
      PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (b'.grad x)) =
        c ^ (p.val - 1) • PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (b.grad x)) := by
    have hgrad : PParabolic.HilbertVec.ofVec (b'.grad x) =
        c • PParabolic.HilbertVec.ofVec (b.grad x) := by
      change PParabolic.HilbertVec.ofVecL n (c • b.grad x) =
        c • PParabolic.HilbertVec.ofVecL n (b.grad x)
      exact map_smul (PParabolic.HilbertVec.ofVecL n) c (b.grad x)
    rw [hgrad]
    exact PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos
      p hc (PParabolic.HilbertVec.ofVec (b.grad x))
  have hequation :
      ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (b'.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
          (c ^ (p.val - 1) * f) *
            ∫ x in D, φ.toW1pFunction.toFun x := by
    intro φ
    calc
      (∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (b'.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)))
          = ∫ x in D,
              c ^ (p.val - 1) *
                inner ℝ
                  (PParabolic.Equation.pFlux p
                    (PParabolic.HilbertVec.ofVec (b.grad x)))
                  (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
              apply integral_congr_ae
              filter_upwards with x
              rw [hflux x, real_inner_smul_left]
      _ = c ^ (p.val - 1) *
            ∫ x in D,
              inner ℝ
                (PParabolic.Equation.pFlux p
                  (PParabolic.HilbertVec.ofVec (b.grad x)))
                (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
              rw [integral_const_mul]
      _ = c ^ (p.val - 1) *
            (f * ∫ x in D, φ.toW1pFunction.toFun x) := by
              rw [hb.2 φ]
      _ = (c ^ (p.val - 1) * f) *
            ∫ x in D, φ.toW1pFunction.toFun x := by
              ring
  refine ⟨b', ?_, rfl, rfl⟩
  exact ⟨htrace, hequation⟩


end PParabolic.Elliptic.Internal.Comparison

end
