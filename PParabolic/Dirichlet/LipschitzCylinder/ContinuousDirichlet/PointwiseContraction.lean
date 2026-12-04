/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.BottomBarriers
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

theorem _root_.PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) (u v : PParabolic.Space n × ℝ → ℝ)
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hu : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u)
    (hv : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v)
    (k : ℝ)
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), |u z-v z| ≤ k) :
    ∀ z ∈ closure D ×ˢ Icc a b, |u z-v z| ≤ k := by
  have _ := hn
  have _ := hp
  have _ := hp2
  have _ := hDc
  have _ := hDl

  obtain ⟨Gu, hGu, hEq_u⟩ := hu.2
  obtain ⟨Gv, hGv, hEq_v⟩ := hv.2
  have huSub : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) u := by
    refine ⟨hu.1, Gu, hGu, ?_⟩
    intro φ _hφ
    exact (hEq_u φ).le
  have hvSuper : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) v := by
    refine ⟨hv.1, Gv, hGv, ?_⟩
    intro φ _hφ
    exact (hEq_v φ).symm.le
  have huShiftSub :
      PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b)
        (fun z => u z-k) := by
    simpa only [sub_eq_add_neg] using
      PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder (D:=D) (a:=a) (b:=b) huSub (-k)
  have hvShiftSub :
      PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b)
        (fun z => v z-k) := by
    simpa only [sub_eq_add_neg] using
      PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder (D:=D) (a:=a) (b:=b)
        (show PParabolic.IsWeakSubsolution p
            (PParabolic.spaceTimeCylinder D a b) v from by
          refine ⟨hv.1, Gv, hGv, ?_⟩
          intro φ _hφ
          exact (hEq_v φ).le) (-k)
  have hbd_u : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      u z-k ≤ v z := by
    intro z hz
    have h := (abs_le.mp (hbd z hz)).2
    linarith
  have hbd_v : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      v z-k ≤ u z := by
    intro z hz
    have h := (abs_le.mp (hbd z hz)).1
    linarith
  have huShiftC : ContinuousOn (fun z => u z-k) (closure D ×ˢ Icc a b) :=
    huC.sub continuousOn_const
  have hvShiftC : ContinuousOn (fun z => v z-k) (closure D ×ˢ Icc a b) :=
    hvC.sub continuousOn_const
  have horder_u := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hD hDb a b hab
    (fun z => u z-k) v huShiftC hvC huShiftSub hvSuper hbd_u
  have horder_v := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hD hDb a b hab
    (fun z => v z-k) u hvShiftC huC hvShiftSub
    (show PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder D a b) u from by
      refine ⟨hu.1, Gu, hGu, ?_⟩
      intro φ _hφ
      exact (hEq_u φ).symm.le) hbd_v
  intro z hz
  apply abs_le.mpr
  constructor
  · have h := horder_v z hz
    linarith
  · have h := horder_u z hz
    linarith

end Wiener.Comparison
