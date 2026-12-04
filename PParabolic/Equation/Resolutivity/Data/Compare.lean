/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Combines the positive-part comparison for the resolvents with the uniform
local representative bound. -/
module

public import PParabolic.Equation.Resolutivity.Data.PositiveTest
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity.Data

private theorem wholeSpaceResolvent_zero_data {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam) :
    PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
        (0 : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) = 0 := by
  have hchar := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_euler_characterization p hn lam hlam
    (0 : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
  have hzeroEuler :
      ∀ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ∫ x, (((0 : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
            (n := n) p).val.fst - 0 : Lp ℝ 2
            (volume : Measure (PParabolic.Space n))) x) * v.val.fst x ∂volume +
          lam * ∫ x,
            inner ℝ (PParabolic.Equation.pFlux p
              ((0 : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
                (n := n) p).val.snd x)) (v.val.snd x) ∂volume = 0 := by
    intro v
    simp
  exact ((hchar.2 0).mp hzeroEuler).symm

/-- The source L-infinity comparison for the two actual whole-space resolvents,
including its zero-data corollary. The L-infinity classes and their norms are
represented by the corresponding `MemLp` values at exponent `⊤`. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_linf_contraction {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam) :
    (∀ (g₁ g₂ : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
      (hdata : MemLp (fun x : PParabolic.Space n => (g₁ - g₂) x)
        (⊤ : ENNReal) volume),
      let U₁ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₁
      let U₂ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₂
      let M := ‖hdata.toLp (fun x : PParabolic.Space n => (g₁ - g₂) x)‖
      ∃ hOut : MemLp (fun x : PParabolic.Space n => U₁.val.fst x - U₂.val.fst x)
          (⊤ : ENNReal) volume,
        ‖hOut.toLp (fun x => U₁.val.fst x - U₂.val.fst x)‖ ≤
          M) ∧
    (∀ (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
      (hg : MemLp (fun x : PParabolic.Space n => g x) (⊤ : ENNReal) volume),
      ∃ hOut : MemLp
          (fun x : PParabolic.Space n =>
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x)
          (⊤ : ENNReal) volume,
        ‖hOut.toLp (fun x =>
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x)‖ ≤
          ‖hg.toLp (fun x : PParabolic.Space n => g x)‖) := by
  constructor
  · intro g₁ g₂ hdata
    exact
      (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_positivePart_difference_test
        p hn lam hlam g₁ g₂ hdata).2.2
  · intro g hg
    let zero : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := 0
    have hinputEq :
        (fun x : PParabolic.Space n => (g - zero) x) =ᵐ[volume]
          fun x => g x := by
      have hzeroFn : (fun x : PParabolic.Space n => zero x) =ᵐ[volume]
          fun _ => (0 : ℝ) := by
        simp [zero]
      filter_upwards [Lp.coeFn_sub g zero, hzeroFn] with x hsub hzero
      rw [hsub, Pi.sub_apply, hzero]
      simp
    have hinput : MemLp (fun x : PParabolic.Space n => (g - zero) x)
        (⊤ : ENNReal) volume := by
      refine ⟨hg.1.congr hinputEq.symm, ?_⟩
      rw [eLpNorm_congr_ae hinputEq]
      exact hg.2
    have hcmp := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_positivePart_difference_test
      p hn lam hlam g zero hinput
    rcases hcmp.2.2 with ⟨hOutDiff, hOutDiffBound⟩
    have hzeroData : PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam zero = 0 := by
      simpa [zero] using Wiener.Resolutivity.Data.wholeSpaceResolvent_zero_data p hn lam hlam
    have hOutEq :
        (fun x : PParabolic.Space n =>
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x -
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam zero).val.fst x) =ᵐ[volume]
          fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x := by
      rw [hzeroData]
      simp
    have hOut : MemLp
        (fun x : PParabolic.Space n =>
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x)
        (⊤ : ENNReal) volume := by
      refine ⟨hOutDiff.1.congr hOutEq, ?_⟩
      rw [eLpNorm_congr_ae hOutEq.symm]
      exact hOutDiff.2
    have hOutLp : hOut.toLp
          (fun x : PParabolic.Space n =>
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x) =
        hOutDiff.toLp (fun x : PParabolic.Space n =>
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x -
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam zero).val.fst x) := by
      apply Lp.ext
      exact hOut.coeFn_toLp.trans
        (hOutEq.symm.trans hOutDiff.coeFn_toLp.symm)
    have hInputLp : hinput.toLp
          (fun x : PParabolic.Space n => (g - zero) x) =
        hg.toLp (fun x : PParabolic.Space n => g x) := by
      apply Lp.ext
      exact hinput.coeFn_toLp.trans (hinputEq.trans hg.coeFn_toLp.symm)
    refine ⟨hOut, ?_⟩
    calc
      ‖hOut.toLp (fun x : PParabolic.Space n =>
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x)‖ =
        ‖hOutDiff.toLp (fun x : PParabolic.Space n =>
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst x -
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam zero).val.fst x)‖ :=
              congrArg norm hOutLp
      _ ≤ ‖hinput.toLp (fun x : PParabolic.Space n => (g - zero) x)‖ :=
        hOutDiffBound
      _ = ‖hg.toLp (fun x : PParabolic.Space n => g x)‖ :=
        congrArg norm hInputLp

end Wiener.Resolutivity.Data

end
