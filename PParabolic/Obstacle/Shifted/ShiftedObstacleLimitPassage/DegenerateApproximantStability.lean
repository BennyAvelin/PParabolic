/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceFluxConvergence
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.RegularizedFluxLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceApprox
import PParabolic.Obstacle.Shifted.GradientErrorStability
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SelectedObjects
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

private def c29C23Body (p : PParabolic.Exponent) (hp : 2 < p.val) (C : ℝ) : Prop :=
  ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (bNeighborhood : Set (PParabolic.Space n × ℝ)) (hbOpen : IsOpen bNeighborhood)
        (bExtension : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hbSmooth : ContDiffOn ℝ (⊤ : ℕ∞) bExtension bNeighborhood)
        (hbContains : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bNeighborhood)
        (r₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
        (r₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bNeighborhood hbOpen bExtension hbSmooth hbContains)),

        let E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains
          (r₂.maps.G r₂.selected.base.objects.w)
        let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂
        let e := ‖E‖
        let g := ‖G‖
        sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bNeighborhood hbOpen bExtension hbSmooth hbContains r₁ r₂ t‖ ^ 2)) +
          g ^ p.val ≤ C * e ^ (p.val / (p.val - 1))

private theorem c29_c23_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ c29C23Body p hp C := by
  unfold c29C23Body
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23_parent p hp

attribute [local irreducible] c29C23Body

private theorem c29_c23_apply {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (C : ℝ) (hAll : c29C23Body p hp C) (d : PParabolic.ShiftedObstacleData n p)
    (bn : Set (PParabolic.Space n × ℝ)) (hbn : IsOpen bn)
    (bf : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hbs : ContDiffOn ℝ (⊤ : ℕ∞) bf bn)
    (hbc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bn)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bn hbn bf hbs hbc)) :
    sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp bn hbn bf hbs hbc r1 r2 t‖ ^ (2 : ℕ))) +
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bn hbn bf hbs hbc r1 r2‖ ^ p.val ≤
      C * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bn hbn bf hbs hbc
        (r2.maps.G r2.selected.base.objects.w)‖ ^ (p.val / (p.val - 1)) := by
  unfold c29C23Body at hAll
  exact hAll d bn hbn bf hbs hbc r1 r2

private theorem c29_regsol_limit_path {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    z.lim.U t = z.ULimit t.val := by
  have h₁ := z.selected.base.objects_are_c11_limits
  have h₂ := z.selected.base_c11Limits
  have hobj : z.selected.base.objects =
      (⟨z.lim.u, z.lim.du, z.lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) :=
    h₁.trans (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d =>
      (⟨l.u, l.du, l.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d)) h₂)
  have hu : z.selected.base.objects.U t = z.lim.U t :=
    congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.U t) hobj
  exact hu.symm.trans (z.selected.base_path t)

private theorem c29_c23_gradient_class {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val) (bn : Set (PParabolic.Space n × ℝ)) (hbn : IsOpen bn)
    (bf : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hbs : ContDiffOn ℝ (⊤ : ℕ∞) bf bn)
    (hbc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bn)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp bn hbn bf hbs hbc)) :
    let g1 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r1.selected.base.objects.w
    let g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r2.maps.G r2.selected.base.objects.w
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bn hbn bf hbs hbc r1 r2 = g1 - g2 := by
  let g1 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r1.selected.base.objects.w
  let g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r2.maps.G r2.selected.base.objects.w
  change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp bn hbn bf hbs hbc r1 r2 = g1-g2
  apply Lp.ext
  filter_upwards [(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradient_memLp d hp bn hbn bf hbs hbc r1 r2).coeFn_toLp,
    Lp.coeFn_sub g1 g2] with y hy hs
  exact hy.trans hs.symm

private theorem c29_c23_error_class {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val) (bn : Set (PParabolic.Space n × ℝ)) (hbn : IsOpen bn)
    (bf : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hbs : ContDiffOn ℝ (⊤ : ℕ∞) bf bn)
    (hbc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ bn) (hd : d.delta = 0)
    (A B : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hA : A =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] d.aExtension)
    (hB : B =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] bf)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp bn hbn bf hbs hbc G = PParabolic.Obstacle.Internal.shiftedFluxLp p A G - PParabolic.Obstacle.Internal.shiftedFluxLp p B G := by
  apply Lp.ext
  filter_upwards [(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceError_memLp d hp bn hbn bf hbs hbc G).coeFn_toLp,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_shiftedFluxLp_ae p A G, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_shiftedFluxLp_ae p B G, hA, hB,
    Lp.coeFn_sub (PParabolic.Obstacle.Internal.shiftedFluxLp p A G) (PParabolic.Obstacle.Internal.shiftedFluxLp p B G)] with y hy hfa hfb ha hb hs
  simp only [Pi.sub_apply] at hs
  change _ = PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y) - PParabolic.Existence.Internal.shiftedFlux p 0 bf y (G y) at hy
  have hraw := congrArg (fun δ : NNReal => PParabolic.Existence.Internal.shiftedFlux p δ d.aExtension y (G y) - PParabolic.Existence.Internal.shiftedFlux p 0 bf y (G y)) hd
  have hfa' : PParabolic.Obstacle.Internal.shiftedFluxLp p A G y = PParabolic.Existence.Internal.shiftedFlux p 0 d.aExtension y (G y) := by
    rw [hfa]
    simp only [PParabolic.Existence.Internal.shiftedFlux]
    rw [ha]
  have hfb' : PParabolic.Obstacle.Internal.shiftedFluxLp p B G y = PParabolic.Existence.Internal.shiftedFlux p 0 bf y (G y) := by
    rw [hfb]
    simp only [PParabolic.Existence.Internal.shiftedFlux]
    rw [hb]
  exact hy.trans (hraw.trans ((congrArg₂ (fun x z : PParabolic.HilbertVec n => x-z) hfa' hfb').symm.trans hs.symm))

private theorem c29_smooth_degenerate_at {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (C : ℝ) (hAll : c29C23Body p hp C)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    let wa := F.limit g data a.coefficient
    let wb := F.limit g data b.coefficient
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖wa.U t - wb.U t‖ ^ (2 : ℕ)) +
      ‖wa.G wa.u - wb.G wb.u‖ ^ p.val ≤
    C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient (wb.G wb.u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient (wb.G wb.u)‖ ^ p.dual.val := by
  let δ0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible hp⟩
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ0
  let za : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d := R.solution g data a δ0
  let db : PParabolic.ShiftedObstacleData n p := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
  let zb : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol db := R.solution g data b δ0
  let wa := F.limit g data a.coefficient
  let wb := F.limit g data b.coefficient
  have hpinA := (hident.1 g data a).2 hp δ0
  have hpinB := (hident.1 g data b).2 hp δ0
  have hGA : za.maps.G za.selected.base.objects.w = wa.G wa.u :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_gradient_eq_limit d za).trans hpinA.2
  have hGB : zb.maps.G zb.selected.base.objects.w = wb.G wb.u :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_gradient_eq_limit db zb).trans hpinB.2
  have hUA (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) : za.selected.base.objects.U t = wa.U t :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_path_eq_limit d za t).trans
      ((c29_regsol_limit_path d za t).symm.trans
        (congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T => U t) hpinA.1))
  have hUB (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) : zb.selected.base.objects.U t = wb.U t :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_path_eq_limit db zb t).trans
      ((c29_regsol_limit_path db zb t).symm.trans
        (congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T => U t) hpinB.1))
  let GG : Lp (PParabolic.HilbertVec n) p.q g.μ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers za zb
  let EE : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
      (zb.maps.G zb.selected.base.objects.w)
  have hGG : GG = wa.G wa.u - wb.G wb.u :=
    (c29_c23_gradient_class d hp b.neighborhood b.isOpen_neighborhood b.field
      b.smooth b.covers za zb).trans
      (congrArg₂ (fun x z : Lp (PParabolic.HilbertVec n) p.q g.μ => x-z) hGA hGB)
  have hEE : EE = PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient (wb.G wb.u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient (wb.G wb.u) := by
    have hh := c29_c23_error_class d hp b.neighborhood b.isOpen_neighborhood b.field
      b.smooth b.covers rfl a.coefficient b.coefficient
      a.memLp.coeFn_toLp b.memLp.coeFn_toLp (zb.maps.G zb.selected.base.objects.w)
    exact hh.trans (congrArg (fun G : Lp (PParabolic.HilbertVec n) p.q g.μ =>
      PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient G - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G) hGB)
  have hTime : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers za zb = fun t => wa.U t - wb.U t := by
    funext t
    exact congrArg₂ (fun x z : PParabolic.FunctionSpaces.ValueLp g.D => x-z) (hUA t) (hUB t)
  have h := c29_c23_apply p hp C hAll d b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers za zb
  change sSup (Set.range (fun t => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp b.neighborhood
      b.isOpen_neighborhood b.field b.smooth b.covers za zb t‖ ^ 2)) + ‖GG‖ ^ p.val ≤
    C * ‖EE‖ ^ (p.val / (p.val - 1)) at h
  have hl := congrArg₂ (fun x z : ℝ => x+z)
    (congrArg (fun f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T → PParabolic.FunctionSpaces.ValueLp g.D =>
      sSup (Set.range (fun t => ‖f t‖ ^ (2 : ℕ)))) hTime)
    (congrArg (fun q : Lp (PParabolic.HilbertVec n) p.q g.μ => ‖q‖ ^ p.val) hGG)
  have hr := congrArg (fun q : Lp (PParabolic.HilbertVec n) p.dual.q g.μ =>
    C * ‖q‖ ^ (p.val / (p.val - 1))) hEE
  have hprop := congrArg₂ (fun x y : ℝ => x ≤ y) hl hr
  have hf := Eq.mp hprop h
  change (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖wa.U t - wb.U t‖ ^ (2 : ℕ)) +
    ‖wa.G wa.u - wb.G wb.u‖ ^ p.val ≤ C *
      ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient (wb.G wb.u) - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient (wb.G wb.u)‖ ^
        (p.val / (p.val - 1))
  exact hf

private theorem c29_regularized_degenerate_zero {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (C : ℝ) (hAll : c29C23Body p hp C) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    let δ0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible hp⟩
    let za := R.solution g data a δ0
    let zb := R.solution g data b δ0
    let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ0 za
    let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ0 zb
    let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
    let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖Ua t-Ub t‖^(2:ℕ)) + ‖ga-gb‖^p.val ≤
      C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient gb-PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient gb‖^p.dual.val := by
  let δ0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible hp⟩
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ0
  let za : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d := R.solution g data a δ0
  let db : PParabolic.ShiftedObstacleData n p := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
  let zb : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol db := R.solution g data b δ0
  let wa : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g := ⟨za.lim.u,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ0 za,za.maps.G⟩
  let wb : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g := ⟨zb.lim.u,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ0 zb,zb.maps.G⟩
  have hpinA : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ0 za = wa.U ∧ za.maps.G za.lim.u = wa.G wa.u := ⟨rfl,rfl⟩
  have hpinB : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ0 zb = wb.U ∧ zb.maps.G zb.lim.u = wb.G wb.u := ⟨rfl,rfl⟩
  have hGA : za.maps.G za.selected.base.objects.w = wa.G wa.u :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_gradient_eq_limit d za).trans hpinA.2
  have hGB : zb.maps.G zb.selected.base.objects.w = wb.G wb.u :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_gradient_eq_limit db zb).trans hpinB.2
  have hUA (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) : za.selected.base.objects.U t = wa.U t :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_path_eq_limit d za t).trans
      ((c29_regsol_limit_path d za t).symm.trans
        (congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T => U t) hpinA.1))
  have hUB (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) : zb.selected.base.objects.U t = wb.U t :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_path_eq_limit db zb t).trans
      ((c29_regsol_limit_path db zb t).symm.trans
        (congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T => U t) hpinB.1))
  let GG : Lp (PParabolic.HilbertVec n) p.q g.μ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers za zb
  let EE : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
      (zb.maps.G zb.selected.base.objects.w)
  have hGG : GG = wa.G wa.u - wb.G wb.u :=
    (c29_c23_gradient_class d hp b.neighborhood b.isOpen_neighborhood b.field
      b.smooth b.covers za zb).trans
      (congrArg₂ (fun x z : Lp (PParabolic.HilbertVec n) p.q g.μ => x-z) hGA hGB)
  have hEE : EE = PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient (wb.G wb.u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient (wb.G wb.u) := by
    have hh := c29_c23_error_class d hp b.neighborhood b.isOpen_neighborhood b.field
      b.smooth b.covers rfl a.coefficient b.coefficient
      a.memLp.coeFn_toLp b.memLp.coeFn_toLp (zb.maps.G zb.selected.base.objects.w)
    exact hh.trans (congrArg (fun G : Lp (PParabolic.HilbertVec n) p.q g.μ =>
      PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient G - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G) hGB)
  have hTime : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers za zb = fun t => wa.U t - wb.U t := by
    funext t
    exact congrArg₂ (fun x z : PParabolic.FunctionSpaces.ValueLp g.D => x-z) (hUA t) (hUB t)
  have h := c29_c23_apply p hp C hAll d b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers za zb
  change sSup (Set.range (fun t => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp b.neighborhood
      b.isOpen_neighborhood b.field b.smooth b.covers za zb t‖ ^ 2)) + ‖GG‖ ^ p.val ≤
    C * ‖EE‖ ^ (p.val / (p.val - 1)) at h
  have hl := congrArg₂ (fun x z : ℝ => x+z)
    (congrArg (fun f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T → PParabolic.FunctionSpaces.ValueLp g.D =>
      sSup (Set.range (fun t => ‖f t‖ ^ (2 : ℕ)))) hTime)
    (congrArg (fun q : Lp (PParabolic.HilbertVec n) p.q g.μ => ‖q‖ ^ p.val) hGG)
  have hr := congrArg (fun q : Lp (PParabolic.HilbertVec n) p.dual.q g.μ =>
    C * ‖q‖ ^ (p.val / (p.val - 1))) hEE
  have hprop := congrArg₂ (fun x y : ℝ => x ≤ y) hl hr
  have hf := Eq.mp hprop h
  change (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖wa.U t - wb.U t‖ ^ (2 : ℕ)) +
    ‖wa.G wa.u - wb.G wb.u‖ ^ p.val ≤ C *
      ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient (wb.G wb.u) - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient (wb.G wb.u)‖ ^
        (p.val / (p.val - 1))
  exact hf

private def c29DegenerateRawAt {n : ℕ} {p : PParabolic.Exponent} (C : ℝ)
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) : Prop :=
    let za := R.solution g data a δ
    let zb := R.solution g data b δ
    let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za
    let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb
    let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
    let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
    let FA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) gb).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (gb y))
    let FB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) gb).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (gb y))
    ‖Ua-Ub‖^(2:ℕ)+‖ga-gb‖^p.val ≤ C*‖FA-FB‖^p.dual.val

private theorem c29_degenerate_raw_at {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (C : ℝ) (hAll : c29C23Body p hp C) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) : c29DegenerateRawAt C R g data a b δ := by
  let δ0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible hp⟩
  have hval : δ.val = 0 := by
    simpa only [if_neg (not_le.mpr hp)] using δ.property
  have heq : δ = δ0 := Subtype.ext hval
  suffices hz : c29DegenerateRawAt C R g data a b δ0 from
    Eq.mpr (congrArg (c29DegenerateRawAt C R g data a b) heq) hz
  let za := R.solution g data a δ0
  let zb := R.solution g data b δ0
  let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ0 za
  let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ0 zb
  let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
  let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
  have hi := c29_regularized_degenerate_zero p hp C hAll R g data a b
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_hpath_sup_sq g (Ua-Ub)
  have hl := congrArg (fun x : ℝ => x+‖ga-gb‖^p.val ≤
    C*‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient gb-PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient gb‖^p.dual.val) hs
  have hn := Eq.mp hl hi
  have hFA := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_class_zero p g data a δ0 rfl gb).2
  have hFB := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_class_zero p g data b δ0 rfl gb).2
  have hE := congrArg₂ (fun x y : Lp (PParabolic.HilbertVec n) p.dual.q g.μ => x-y) hFA hFB
  exact Eq.mpr (congrArg (fun E : Lp (PParabolic.HilbertVec n) p.dual.q g.μ =>
    ‖Ua-Ub‖^(2:ℕ)+‖ga-gb‖^p.val ≤ C*‖E‖^p.dual.val) hE) hn

/-- For `p > 2`, there is a positive constant depending only on `p`, independent
of dimension and source data, such that assuming the limit family agrees with
the regularized solutions on smooth backgrounds and converges along every
source-background approximation, the corresponding source limits satisfy the
stability estimate. Every pair of regularized solutions also satisfies the
estimate with the flux error evaluated at the second gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_degenerate_stability_with_approximants (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalDegenerateEstimate p n C F) ∧
      (∀ {n : ℕ} (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
    let za := R.solution g data a δ
    let zb := R.solution g data b δ
    let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za
    let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb
    let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
    let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
    let FA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) gb).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (gb y))
    let FB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) gb).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (gb y))
    ‖Ua-Ub‖^(2:ℕ)+‖ga-gb‖^p.val ≤ C*‖FA-FB‖^p.dual.val) := by
  have hc : ∃ C : ℝ, 0 < C ∧ Wiener.Resolutivity.Obstacle.c29C23Body p hp C := Wiener.Resolutivity.Obstacle.c29_c23_constant p hp
  let C : ℝ := Classical.choose hc
  have hC : 0 < C := (Classical.choose_spec hc).1
  have hAll : Wiener.Resolutivity.Obstacle.c29C23Body p hp C := (Classical.choose_spec hc).2
  refine ⟨C,hC,?_,?_⟩
  · intro n F R hident
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalDegenerateEstimate
    intro g data a b
    let seqs : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a × PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b :=
      Classical.choice (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_smooth_approximation_pair p g a b)
    let aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a := seqs.1
    let bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b := seqs.2
    have hlim := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_pair_approximation_limits p F R hident g data a b aseq bseq
    have hE := hlim.2.2.2.2.2.2.2.2.1
    have hL := hlim.2.2.2.2.2.2.2.2.2.2
    have hineq := Filter.Eventually.of_forall (f := atTop) (fun k =>
      Wiener.Resolutivity.Obstacle.c29_smooth_degenerate_at p hp C hAll F R hident g data (aseq.fields k) (bseq.fields k))
    have hpass := le_of_tendsto_of_tendsto hL (hE.const_mul C) hineq
    exact hpass
  
  · intro n R g data a b δ
    exact Wiener.Resolutivity.Obstacle.c29_degenerate_raw_at p hp C hAll R g data a b δ
end Wiener.Resolutivity.Obstacle
end
