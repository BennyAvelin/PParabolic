/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
public import PParabolic.Obstacle.Shifted.GradientErrorStability
public import PParabolic.Obstacle.Shifted.RemovingRegularization.CarrierError
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

private theorem c26_selected_source_fields {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    s.selected.base.objects.w = s.lim.u ∧ s.selected.base.objects.U = s.lim.U := by
  have h := s.selected.base.objects_are_c11_limits
  rw [s.selected.base_c11Limits] at h
  exact ⟨congrArg PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects.w h, congrArg PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects.U h⟩

private theorem c26_selected_gradient_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    s.maps.G s.selected.base.objects.w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient d s :=
  congrArg (fun u : d.X => s.maps.G u) (c26_selected_source_fields d s).1

private theorem c26_shiftedFluxLp_ae_raw {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    (a g : Lp (PParabolic.HilbertVec n) p.q μ) (raw : α → PParabolic.HilbertVec n)
    (hraw : a =ᵐ[μ] raw) :
    PParabolic.Obstacle.Internal.shiftedFluxLp p a g =ᵐ[μ] fun y => PParabolic.Existence.Internal.shiftedFlux p 0 raw y (g y) := by
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + g)) (PParabolic.Equation.Internal.pFluxLp p a),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (a + g), PParabolic.Equation.Internal.coeFn_pFluxLp p a, Lp.coeFn_add a g, hraw]
    with y hsub hsum ha hadd hr
  change (PParabolic.Equation.Internal.pFluxLp p (a + g) - PParabolic.Equation.Internal.pFluxLp p a) y = _
  simp only [Pi.sub_apply] at hsub
  simp only [Pi.add_apply] at hadd
  calc
    _ = PParabolic.Equation.pFlux p ((a + g) y) - PParabolic.Equation.pFlux p (a y) := by rw [hsub, hsum, ha]
    _ = PParabolic.Equation.pFlux p (raw y + g y) - PParabolic.Equation.pFlux p (raw y) := by rw [hadd, hr]
    _ = PParabolic.Existence.Internal.shiftedFlux p 0 raw y (g y) := by
      simp only [PParabolic.Existence.Internal.shiftedFlux, PParabolic.Equation.Internal.regularizedFlux_zero_parameter]

private def C26C23SourceAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers)) (C : ℝ) : Prop :=
  let E := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp b.neighborhood b.isOpen_neighborhood
    b.field b.smooth b.covers (s₂.maps.G s₂.selected.base.objects.w)
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp b.neighborhood b.isOpen_neighborhood
    b.field b.smooth b.covers s₁ s₂
  sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers s₁ s₂ t‖ ^ 2)) + ‖G‖ ^ p.val ≤
      C * ‖E‖ ^ (p.val / (p.val - 1))

private def C26C23NormalizedAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers)) (C : ℝ) : Prop :=
  let d₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
  let U₁ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := s₁.lim.U
  let U₂ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := s₂.lim.U
  let G₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient d s₁
  let G₂ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient d₂ s₂
  let aLp := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d).toLp d.aExtension
  sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U₁ t - U₂ t‖ ^ 2)) +
    ‖G₁ - G₂‖ ^ p.val ≤
      C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂ - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂‖ ^ p.dual.val

attribute [local irreducible] C26C23SourceAt C26C23NormalizedAt

private theorem c26_c23_normalize_at {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : 2 < p.val) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers)) (C : ℝ)
    (hSource : C26C23SourceAt d hp b s₁ s₂ C) :
    C26C23NormalizedAt d hp b s₁ s₂ C := by
  let d₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
  let G₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient d s₁
  let G₂ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient d₂ s₂
  let aLp : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d).toLp d.aExtension
  let U₁ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := s₁.lim.U
  let U₂ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := s₂.lim.U
  have hδ : d.delta = 0 := by
    have h := d.delta_range
    simpa only [if_neg (not_le_of_gt hp)] using h
  have hTime : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers s₁ s₂ =
      (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => U₁ t - U₂ t) := by
    funext t
    change s₁.selected.base.objects.U t -
      (show d.H from s₂.selected.base.objects.U t) = _
    exact congrArg₂ (fun x y : d.H => x - y)
      (congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T => U t) (c26_selected_source_fields d s₁).2)
      (congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T => U t) (c26_selected_source_fields d₂ s₂).2)
  have hGrad : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers s₁ s₂ = G₁ - G₂ := by
    apply Lp.ext
    filter_upwards [(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradient_memLp d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers s₁ s₂).coeFn_toLp, Lp.coeFn_sub G₁ G₂] with y hsrc hsub
    change (G₁ - G₂) y = G₁ y - G₂ y at hsub
    calc
      _ = s₁.maps.G s₁.selected.base.objects.w y - s₂.maps.G s₂.selected.base.objects.w y := hsrc
      _ = G₁ y - G₂ y :=
        congrArg₂ (fun f g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => f y - g y)
          (c26_selected_gradient_eq d s₁) (c26_selected_gradient_eq d₂ s₂)
      _ = (G₁ - G₂) y := hsub.symm
  have hError : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers G₂ =
      PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂ - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂ := by
    apply Lp.ext
    have ha := c26_shiftedFluxLp_ae_raw p aLp G₂ d.aExtension
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d).coeFn_toLp
    have hb := c26_shiftedFluxLp_ae_raw p b.coefficient G₂ b.field b.memLp.coeFn_toLp
    filter_upwards [(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceError_memLp d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers G₂).coeFn_toLp, ha, hb,
      Lp.coeFn_sub (PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂) (PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂)]
      with y hsrc hA hB hsub
    change (PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂ - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂) y =
      PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂ y - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂ y at hsub
    calc
      _ = PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G₂ y) - PParabolic.Existence.Internal.shiftedFlux p 0 b.field y (G₂ y) := hsrc
      _ = PParabolic.Existence.Internal.shiftedFlux p 0 d.aExtension y (G₂ y) - PParabolic.Existence.Internal.shiftedFlux p 0 b.field y (G₂ y) := by rw [hδ]
      _ = PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂ y - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂ y := by rw [hA, hB]
      _ = (PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂ - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂) y := hsub.symm
  have hSelectedError : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers (s₂.maps.G s₂.selected.base.objects.w) =
      PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂ - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂ :=
    (congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp b.neighborhood b.isOpen_neighborhood
        b.field b.smooth b.covers g) (c26_selected_gradient_eq d₂ s₂)).trans hError
  unfold C26C23SourceAt at hSource
  change sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceTimeDifference d hp b.neighborhood b.isOpen_neighborhood
        b.field b.smooth b.covers s₁ s₂ t‖ ^ 2)) +
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceGradientClass d hp b.neighborhood b.isOpen_neighborhood
        b.field b.smooth b.covers s₁ s₂‖ ^ p.val ≤
    C * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SourceErrorClass d hp b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers (s₂.maps.G s₂.selected.base.objects.w)‖ ^
        (p.val / (p.val - 1)) at hSource
  have hLeft := congrArg₂ (fun x y : ℝ => x + y)
    (congrArg (fun f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → d.H =>
      sSup (Set.range (fun t => ‖f t‖ ^ 2))) hTime)
    (congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => ‖g‖ ^ p.val) hGrad)
  have hRight := congrArg
    (fun e : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      C * ‖e‖ ^ (p.val / (p.val - 1))) hSelectedError
  unfold C26C23NormalizedAt
  exact hLeft.symm.trans_le (hSource.trans_eq hRight)

/-- The degenerate stability estimate for the actual canonical solutions,
normalized to their selected continuous paths and joint Lp gradients. -/
private theorem c26_degenerate_native_stability (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d)
      (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
      (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood
        b.field b.smooth b.covers)),
      let d₂ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23SecondData d hp b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
      let U₁ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := s₁.lim.U
      let U₂ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := s₂.lim.U
      let G₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient d s₁
      let G₂ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient d₂ s₂
      let aLp := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d).toLp d.aExtension
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U₁ t - U₂ t‖ ^ 2)) +
        ‖G₁ - G₂‖ ^ p.val ≤
          C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p aLp G₂ - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient G₂‖ ^ p.dual.val := by
  let result := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c23_parent p hp
  let C : ℝ := Classical.choose result
  have hC : 0 < C := (Classical.choose_spec result).1
  refine ⟨C, hC, ?_⟩
  intro n d b s₁ s₂
  have hSource : C26C23SourceAt d hp b s₁ s₂ C := by
    unfold C26C23SourceAt
    exact (Classical.choose_spec result).2 (n := n) d b.neighborhood b.isOpen_neighborhood
      b.field b.smooth b.covers s₁ s₂
  have h := c26_c23_normalize_at d hp b s₁ s₂ C hSource
  unfold C26C23NormalizedAt at h
  exact h

/-- The degenerate stability estimate holds for the same given smooth limits,
with its constant chosen before both backgrounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_degenerate_smooth_limit_stability {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d,
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
        ‖(smooth a).U t - (smooth b).U t‖ ^ 2)) +
        ‖(smooth a).G (smooth a).u - (smooth b).G (smooth b).u‖ ^ p.val ≤
          C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient ((smooth b).G (smooth b).u) -
            PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient ((smooth b).G (smooth b).u)‖ ^ p.dual.val := by
  let result := Wiener.Resolutivity.Obstacle.c26_degenerate_native_stability p hp
  let C : ℝ := Classical.choose result
  have hC : 0 < C := (Classical.choose_spec result).1
  refine ⟨C, hC, ?_⟩
  intro a b
  let δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, by simp [not_le_of_gt hp]⟩
  let dA : PParabolic.ShiftedObstacleData n p := a.data δ
  let bA : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background dA :=
    { neighborhood := b.neighborhood
      isOpen_neighborhood := b.isOpen_neighborhood
      field := b.field
      smooth := b.smooth
      covers := b.covers
      memLp := b.memLp }
  let UA : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := (r a δ).lim.U
  let UB : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := (r b δ).lim.U
  let GA : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient dA (r a δ)
  let GB : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient (b.data δ) (r b δ)
  have hNative : sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖UA t - UB t‖ ^ 2)) +
      ‖GA - GB‖ ^ p.val ≤
      C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient GB - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient GB‖ ^ p.dual.val :=
    (Classical.choose_spec result).2 (n := n) dA bA (r a δ) (r b δ)
  have ha := (pin a).2.2.2 δ hp
  have hb := (pin b).2.2.2 δ hp
  have hPA : (smooth a).U = UA := ha.1
  have hPB : (smooth b).U = UB := hb.1
  have hGA : (smooth a).G (smooth a).u = GA := ha.2
  have hGB : (smooth b).G (smooth b).u = GB := hb.2
  have hLeft := congrArg₂ (fun x y : ℝ => x + y)
    (congrArg₂ (fun U V : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T =>
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U t - V t‖ ^ 2)))
      hPA.symm hPB.symm)
    (congrArg₂ (fun g h : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      ‖g - h‖ ^ p.val) hGA.symm hGB.symm)
  have hRight := congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
    C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient g - PParabolic.Obstacle.Internal.shiftedFluxLp p b.coefficient g‖ ^ p.dual.val) hGB.symm
  exact hLeft.symm.trans_le (hNative.trans_eq hRight)

end Wiener.Resolutivity.Obstacle
end
