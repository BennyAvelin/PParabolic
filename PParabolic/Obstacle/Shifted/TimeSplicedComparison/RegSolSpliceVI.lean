/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SplicesFeasible
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolVariationalExplicit
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolVariational
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_splice_variational_pair {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (bNeighborhood : Set (PParabolic.Space n × ℝ))
    (hbOpen : IsOpen bNeighborhood)
    (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
    (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
    (sigma : NNReal)
    (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := bNeighborhood, isOpen_neighborhood := hbOpen, field := bExtension, smooth := hbSmooth, covers := hbContains, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d bNeighborhood hbOpen bExtension hbSmooth hbContains } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s₁.base.maps.P s₁.base.maps.G
        s₁.base.objects.w s₁.base.objects.derivative
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d s₁.base.objects.w
          s₂.base.objects.w t) ∧
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual
        (({ neighborhood := bNeighborhood, isOpen_neighborhood := hbOpen, field := bExtension, smooth := hbSmooth, covers := hbContains, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d bNeighborhood hbOpen bExtension hbSmooth hbContains } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩)
        s₂.base.maps.P s₂.base.maps.G
        s₂.base.objects.w s₂.base.objects.derivative
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d s₁.base.objects.w
          s₂.base.objects.w t) := by
  let w₁ := s₁.base.objects.w
  let w₂ := s₂.base.objects.w
  have hP : ∀ w : d.X, ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      s₁.base.maps.P w (x,r) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 r) x :=
    s₁.base.map_sections.value_sections.holds
  have hobs₁ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ s₁.base.maps.P w₁ y := by
    simpa [w₁] using s₁.c14.obstacle.holds
  have hmapsw₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_value_maps_agree d bNeighborhood hbOpen bExtension
    hbSmooth hbContains sigma hsigma s₁ s₂ w₂
  have hmapsw₂ae : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      s₁.base.maps.P w₂ y = s₂.base.maps.P w₂ y := by
    exact Lp.ext_iff.mp hmapsw₂
  have hobs₂ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ s₁.base.maps.P w₂ y := by
    have hsource := s₂.c14.obstacle.holds
    change ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ s₂.base.maps.P w₂ y at hsource
    filter_upwards [hsource, hmapsw₂ae] with y hψ hmaps
    rw [hmaps]
    exact hψ
  have hfeasible := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_both_splices_feasible d s₁.base.maps.P hP
    w₁ w₂ hobs₁ hobs₂ t
  have hv₁ := hfeasible.2.2.2.1
  have hv₂P₁ := hfeasible.2.2.2.2
  have hmapsv₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_value_maps_agree d bNeighborhood hbOpen bExtension
    hbSmooth hbContains sigma hsigma s₁ s₂ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₁ w₂ t)
  have hmapsv₂ae : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      s₁.base.maps.P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₁ w₂ t) y =
        s₂.base.maps.P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₁ w₂ t) y :=
    Lp.ext_iff.mp hmapsv₂
  have hv₂ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure
      (({ neighborhood := bNeighborhood, isOpen_neighborhood := hbOpen, field := bExtension, smooth := hbSmooth, covers := hbContains, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d bNeighborhood hbOpen bExtension hbSmooth hbContains } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩),
      (({ neighborhood := bNeighborhood, isOpen_neighborhood := hbOpen, field := bExtension, smooth := hbSmooth, covers := hbContains, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d bNeighborhood hbOpen bExtension hbSmooth hbContains } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩).psiExtension y ≤
        s₂.base.maps.P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₁ w₂ t) y := by
    change ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ s₂.base.maps.P (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₁ w₂ t) y
    filter_upwards [hv₂P₁, hmapsv₂ae] with y hψ hmaps
    rw [hmaps.symm]
    exact hψ
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_variational_apply d s₁ _ hv₁,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_variational_apply
      (({ neighborhood := bNeighborhood, isOpen_neighborhood := hbOpen, field := bExtension, smooth := hbSmooth, covers := hbContains, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d bNeighborhood hbOpen bExtension hbSmooth hbContains } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩)
      s₂ _ hv₂⟩

end Wiener.Resolutivity.Obstacle
end
