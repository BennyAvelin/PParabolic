/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceIdentification
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolSpliceVI
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolSelectedSupport
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_splice_packet {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (sigma : NNReal) (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    let w₀ := s₁.base.objects.w
    let w₁ : d.X := s₂.base.objects.w
    let u₀ := s₁.lim.u
    let u₁ : d.X := s₂.lim.u
    let v₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w₀ w₁ s
    let v₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₀ w₁ s
    (u₀+PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₁-u₀) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s = v₀) ∧
    (u₁+PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₀-u₁) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s = v₁) ∧
    (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, v₀.1 r =
      (Set.Ioo (0 : ℝ) s.val).indicator (fun r => w₁.1 r) r +
      (Set.Ioo s.val d.T).indicator (fun r => w₀.1 r) r) ∧
    (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, v₁.1 r =
      (Set.Ioo (0 : ℝ) s.val).indicator (fun r => w₀.1 r) r +
      (Set.Ioo s.val d.T).indicator (fun r => w₁.1 r) r) ∧
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s₁.base.maps.P s₁.base.maps.G
      w₀ s₁.base.objects.derivative v₀ ∧
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩) s₂.base.maps.P s₂.base.maps.G
      w₁ s₂.base.objects.derivative v₁ := by
  let d₂ := ({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩
  let w₀ := s₁.base.objects.w
  let w₁ : d.X := s₂.base.objects.w
  let u₀ := s₁.lim.u
  let u₁ : d.X := s₂.lim.u
  let v₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w₀ w₁ s
  let v₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₀ w₁ s
  have h₀ : w₀ = u₀ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_base_fields d s₁).2.1
  have h₁ : w₁ = u₁ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_base_fields d₂ s₂).2.1
  have hc := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_cut_competitors_eq_splices n p d u₀ u₁ s
  have he₀ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d u₀ u₁ s = v₀ :=
    (congrArg₂ (fun x y : d.X => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d x y s) h₀ h₁).symm
  have he₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d u₀ u₁ s = v₁ :=
    (congrArg₂ (fun x y : d.X => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d x y s) h₀ h₁).symm
  have hs := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_splice_competitor_sections n p d w₀ w₁ s
  have hvi := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_splice_variational_pair n p d N hN B hB hC sigma hsigma s₁ s₂ s
  exact ⟨hc.1.trans he₀,hc.2.1.trans he₁,hs.2.1,hs.2.2,hvi.1,hvi.2⟩
end Wiener.Resolutivity.Obstacle
end
