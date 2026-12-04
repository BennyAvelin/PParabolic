/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.Existence.Rothe.Variational.EulerDual
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The canonical L² injection into the dual of the source gradient-norm space.
It also identifies the dual time difference in the Euler equation. -/

@[expose] public section

noncomputable section

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Exact sign and inverse-step normalization for arbitrary real h (even h = 0). -/
private theorem hToDual_timeDifference_apply
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (h⁻¹ • ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q)) v =
      h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) := by
  rw [PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply, real_inner_smul_left]

/-- The canonical image is the unique dual element with the Euler pairing. -/
private theorem hToDual_timeDifference_eq
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hd : ∀ v, d v = h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (h⁻¹ • ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q)) = d := by
  ext v
  exact (hToDual_timeDifference_apply hp h q u v).trans (hd v).symm

/-- The produced source constant bounds the actual canonical H image. It precedes
hp, the step, the real reaction bound and every datum; no L¹ estimate is assumed. -/
private theorem exists_norm_hToDual_timeDifference_le :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h M : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb), PParabolic.Equation.IsBoundedNonincreasingReaction D M f →
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f u →
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (h⁻¹ • ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q))‖ ≤
        ‖u‖ ^ (p.val - 1) + C₁ * |M| := by
  obtain ⟨C₁, hC₁, hE⟩ := PParabolic.Existence.Internal.exists_euler_time_difference_dual_constant_real hn ho hb p
  refine ⟨C₁, hC₁, ?_⟩
  intro hp h M q f u hf hu
  obtain ⟨d, hd, _⟩ := hE hp h M q f u hf hu
  rw [hToDual_timeDifference_eq hp h q u d hd.1]
  exact hd.2

end Wiener.DirichletSpace
end
