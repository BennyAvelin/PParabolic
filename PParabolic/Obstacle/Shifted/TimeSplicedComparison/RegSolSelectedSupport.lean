/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_base_fields {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    s.base.maps = s.maps ∧ s.base.objects.w = s.lim.u ∧
      s.base.objects.derivative = s.lim.du := by
  have hm : s.base.maps = s.maps :=
    (congrArg (fun b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d => b.maps) s.base_is_selected).trans
      s.selected.base_maps
  have hl : s.base.c11Limits = s.lim :=
    (congrArg (fun b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d => b.c11Limits) s.base_is_selected).trans
      s.selected.base_c11Limits
  have hw := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.w) s.base.objects_are_c11_limits
  have hf := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.derivative) s.base.objects_are_c11_limits
  exact ⟨hm, hw.trans (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d => l.u) hl),
    hf.trans (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d => l.du) hl)⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_obstacle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s.maps.P s.lim.u y := by
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_base_fields d s
  have hp : s.base.maps.P s.base.objects.w = s.maps.P s.lim.u :=
    (congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P s.base.objects.w) hf.1).trans
      (congrArg s.maps.P hf.2.1)
  have hpAE := Lp.ext_iff.mp hp
  filter_upwards [s.c14.obstacle.holds, hpAE] with y hy heq
  exact hy.trans_eq heq

private theorem c21_regsol_selected_variational {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (v : d.X)
    (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s.maps.P v y) :
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s.maps.P s.maps.G s.lim.u s.lim.du v := by
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_base_fields d s
  have hp : s.base.maps.P v = s.maps.P v :=
    congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P v) hf.1
  have hpAE := Lp.ext_iff.mp hp
  have hvb : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s.base.maps.P v y := by
    filter_upwards [hv, hpAE] with y hy heq
    exact hy.trans_eq heq.symm
  have h := s.c15.variational.holds v hvb
  have hres : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s.base.maps.P s.base.maps.G
      s.base.objects.w s.base.objects.derivative v =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s.maps.P s.maps.G s.lim.u s.lim.du v := by
    calc
      _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s.maps.P s.maps.G
          s.base.objects.w s.base.objects.derivative v :=
        congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d m.P m.G
          s.base.objects.w s.base.objects.derivative v) hf.1
      _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s.maps.P s.maps.G s.lim.u s.base.objects.derivative v :=
        congrArg (fun w : d.X => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s.maps.P s.maps.G
          w s.base.objects.derivative v) hf.2.1
      _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s.maps.P s.maps.G s.lim.u s.lim.du v :=
        congrArg (fun f : d.XStar => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s.maps.P s.maps.G
          s.lim.u f v) hf.2.2
  exact h.trans hres.le

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_variational_add {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (z : d.X)
    (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ s.maps.P (s.lim.u+z) y) :
    0 ≤ (∫ r, s.lim.du r (z.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (s.maps.G s.lim.u y))
        (s.maps.G z y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
      ∫ y, d.q y * s.maps.P z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have h := Wiener.Resolutivity.Obstacle.c21_regsol_selected_variational d s (s.lim.u+z) hv
  have heq : s.lim.u+z-s.lim.u = z := add_sub_cancel_left _ _
  change 0 ≤ (∫ r, s.lim.du r ((s.lim.u+z-s.lim.u).1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (s.maps.G s.lim.u y))
      (s.maps.G (s.lim.u+z-s.lim.u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
    ∫ y, d.q y * s.maps.P (s.lim.u+z-s.lim.u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d at h
  simpa only [heq] using h

end Wiener.Resolutivity.Obstacle
end
