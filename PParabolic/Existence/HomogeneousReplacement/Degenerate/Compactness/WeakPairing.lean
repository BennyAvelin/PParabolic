/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.StrongWeak
public import PParabolic.Analysis.EnergyDiagonal
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Strong/weak work convergence used for the original forcing term. -/

public section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Wiener.Replacement.Compactness

theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.tendsto_bilinear_of_strong_weak_of_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] Y →L[ℝ] ℝ) (x : ℕ → X) (y : ℕ → Y) (u : X) (v : Y)
    (hx : Tendsto x atTop (𝓝 u))
    (hy : ∀ K : StrongDual ℝ Y, Tendsto (fun j => K (y j)) atTop (𝓝 (K v)))
    (C : ℝ) (hC : ∀ j, ‖y j‖ ≤ C) :
    Tendsto (fun j => B (x j) (y j)) atTop (𝓝 (B u v)) := by
  have hu : Tendsto (fun j => (‖B‖ * ‖x j - u‖) * C) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul] using
      (((hx.sub_const u).norm).const_mul ‖B‖).mul_const C
  have he : Tendsto (fun j => B (x j) (y j) - B u (y j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => ?_) hu
    have hEq : B (x j) (y j) - B u (y j) = B (x j - u) (y j) := by
      rw [map_sub, _root_.sub_apply]
    rw [hEq]
    exact ((B (x j - u)).le_opNorm (y j)).trans
      ((mul_le_mul_of_nonneg_right (B.le_opNorm (x j - u)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hC j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  simpa only [zero_add, sub_add_cancel] using he.add (hy (B u))

open Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.norm_stepV_le (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) {A : ℝ}
    (hV : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖w k‖ ^ p.val ≤ A) :
    ‖PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w‖ ≤ A ^ p.val⁻¹ := by
  apply PParabolic.FunctionSpaces.Internal.Evolution.norm_toLp_timeDirichlet_le_of_integral_bound
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
  exact hV

end Wiener.Replacement.Compactness
