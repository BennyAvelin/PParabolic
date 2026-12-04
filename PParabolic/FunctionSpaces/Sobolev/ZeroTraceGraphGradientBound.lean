/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
namespace Wiener
end Wiener
namespace Wiener.ZeroTraceClass
end Wiener.ZeroTraceClass

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener

/-- On a bounded domain the full zero-trace graph norm is controlled by its
gradient coordinate, uniformly over all zero-trace classes. -/
theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound
    {n : ℕ} [NeZero n] (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD, ‖w‖ ≤ C * ‖w.val.snd‖ := by
  obtain ⟨A,hA,hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p hD hb
  refine ⟨A+1, by linarith, ?_⟩
  intro w
  have hw : ‖w‖ ≤ ‖w.val.fst‖ + ‖w.val.snd‖ := by
    let x := w.val
    have he : x = WithLp.toLp p.q (x.fst, 0) + WithLp.toLp p.q (0, x.snd) := by
      rw [← WithLp.toLp_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
      rfl
    calc
      ‖w‖ = ‖x‖ := rfl
      _ = ‖WithLp.toLp p.q (x.fst, 0) + WithLp.toLp p.q (0, x.snd)‖ := congrArg norm he
      _ ≤ ‖WithLp.toLp p.q (x.fst, 0)‖ + ‖WithLp.toLp p.q (0, x.snd)‖ := norm_add_le _ _
      _ = ‖w.val.fst‖ + ‖w.val.snd‖ := by rw [WithLp.norm_toLp_fst,WithLp.norm_toLp_snd]
  have hval : ‖w.val.fst‖ ≤ A * ‖w.val.snd‖ := by
    simpa only [PParabolic.FunctionSpaces.vNorm] using hP w
  calc
    ‖w‖ ≤ ‖w.val.fst‖ + ‖w.val.snd‖ := hw
    _ ≤ A * ‖w.val.snd‖ + ‖w.val.snd‖ := by linarith only [hval]
    _ = (A+1) * ‖w.val.snd‖ := by ring
end Wiener
end
