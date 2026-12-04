/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolSelectedSupport
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolCommonMaps
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.FeasibleCut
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21VICutsXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_variational_cuts {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (sigma : NNReal) (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    let u₂ : d.X := s₂.lim.u
    let f₂ : d.XStar := s₂.lim.du
    let z₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₂-s₁.lim.u) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t
    let z₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (s₁.lim.u-u₂) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s₁.maps.P (s₁.lim.u+z₀) y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s₂.maps.P (u₂+z₁) y) ∧
    (0 ≤ (∫ r, s₁.lim.du r (z₀.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (s₁.maps.G s₁.lim.u y))
        (s₁.maps.G z₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
      ∫ y, d.q y * s₁.maps.P z₀ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (0 ≤ (∫ r, f₂ r (z₁.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p sigma B y (s₁.maps.G u₂ y))
        (s₁.maps.G z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
      ∫ y, d.q y * s₁.maps.P z₁ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let d₂ := ({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩
  let u₂ : d.X := s₂.lim.u
  let f₂ : d.XStar := s₂.lim.du
  let z₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₂-s₁.lim.u) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t
  let z₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (s₁.lim.u-u₂) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t
  have hP (w : d.X) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_value_maps_agree d N hN B hB hC sigma hsigma s₁ s₂ w
  have hG (w : d.X) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_gradient_maps_agree d N hN B hB hC sigma hsigma s₁ s₂ w
  have ho₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_obstacle d s₁
  have ho₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_obstacle d₂ s₂
  have ho₁₀ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s₁.maps.P u₂ y := by
    have hm := Lp.ext_iff.mp (hP u₂)
    filter_upwards [ho₁, hm] with y hy heq
    exact hy.trans_eq heq.symm
  have ho₀₁ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d₂, d₂.psiExtension y ≤ s₂.maps.P s₁.lim.u y := by
    have hm := Lp.ext_iff.mp (hP s₁.lim.u)
    filter_upwards [ho₀, hm] with y hy heq
    exact hy.trans_eq heq
  have hv₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_cut_competitor_obstacle d s₁.maps.P s₁.sections.value_sections.holds
    s₁.lim.u u₂ ho₀ ho₁₀ t
  have hv₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_cut_competitor_obstacle d₂ s₂.maps.P s₂.sections.value_sections.holds
    s₂.lim.u s₁.lim.u ho₁ ho₀₁ t
  have hvi₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_variational_add d s₁ z₀ hv₀
  have hvi₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_variational_add d₂ s₂ z₁ hv₁
  have hf :
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p sigma B y (s₂.maps.G u₂ y))
        (s₂.maps.G z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p sigma B y (s₁.maps.G u₂ y))
        (s₁.maps.G z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards with y
    have hgsol := congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) (hG u₂)
    have hgtest := congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) (hG z₁)
    exact congrArg₂ (fun a b : PParabolic.HilbertVec n => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p sigma B y a) b)
      hgsol.symm hgtest.symm
  have hq : (∫ y, d.q y * s₂.maps.P z₁ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * s₁.maps.P z₁ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards with y
    exact congrArg (fun z : ℝ => d.q y*z)
      (congrArg (fun z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) (hP z₁)).symm
  have heq := congrArg₂ (fun a b : ℝ =>
    (∫ r, f₂ r (z₁.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + a-b) hf hq
  exact ⟨hv₀, hv₁, hvi₀, hvi₁.trans heq.le⟩

end Wiener.Resolutivity.Obstacle
end
