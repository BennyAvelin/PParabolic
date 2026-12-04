/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceTimePairing
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceFluxClasses
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.VaryingRegularizedFlux
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.RegularizedFluxLimits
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
open MeasureTheory Filter Set Wiener
open scoped ENNReal Topology

private theorem c29_source_flux_ae {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (G : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
    let Z : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y))
    Z =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val (fun x => a.coefficient x) y (G y) := by
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
  have hz := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).coeFn_toLp
  filter_upwards [hz, a.memLp.coeFn_toLp] with y hy ha
  exact hy.trans (congrArg (fun v : PParabolic.HilbertVec n =>
    PParabolic.Equation.Internal.regularizedFlux p δ.val (v + G y) - PParabolic.Equation.Internal.regularizedFlux p δ.val v) ha.symm)

/-- At zero regularization, the regularized source flux class equals the
unregularized shifted-flux class for the same source coefficient and gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_class_zero {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (hδ : δ.val = 0) (G : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
    let Z : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y))
    (Z =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y)) ∧
      Z = PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient G := by
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
  refine ⟨(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).coeFn_toLp,?_⟩
  apply Lp.ext
  filter_upwards [Wiener.Resolutivity.Obstacle.c29_source_flux_ae p g data a δ G,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_shiftedFluxLp_ae p a.coefficient G] with y hy hz
  exact hy.trans (by simpa only [hδ] using hz.symm)

/-- Assuming `hG` and `hδs`, the gradient and regularization parameters converge to
their stated limits: the regularized fluxes have the prescribed source
representatives, the stated error bounds in both exponent ranges, and strong
convergence to the shifted flux at the limiting gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_sequence_convergence {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (G : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ) (G0 : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (hG : Tendsto G atTop (𝓝 G0))
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)) :
    let Z : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) (G k)).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (G k y))
    (∀ k, (Z k =ᵐ[g.μ] fun y =>
      PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (G k y)) ∧
      (Z k =ᵐ[g.μ] fun y =>
        PParabolic.Existence.Internal.shiftedFlux p (δs k).val (fun x => (aseq.fields k).coefficient x) y (G k y))) ∧
    (p.val ≤ 2 → ∀ k, ‖Z k - PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (G k)‖ ≤
      2 * (2 : ℝ) ^ (2-p.val) * g.μ.real univ ^ (1/p.conjugate) *
        ((δs k).val : ℝ) ^ (p.val-1)) ∧
    (2 < p.val → ∀ k, (δs k).val = 0 ∧
      Z k = PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (G k)) ∧
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (G k)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a G0)) ∧
    Tendsto Z atTop (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a G0)) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure g.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_domain_bounded g).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure g.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm : IsFiniteMeasure g.μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T))
    infer_instance
  let _ := hm
  let Z : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) (G k)).toLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (G k y))
  have hraw (k : ℕ) : Z k =ᵐ[g.μ] fun y =>
      PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (G k y) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) (G k)).coeFn_toLp
  have hcoef (k : ℕ) : Z k =ᵐ[g.μ] fun y =>
      PParabolic.Existence.Internal.shiftedFlux p (δs k).val (fun x => (aseq.fields k).coefficient x) y (G k y) :=
    Wiener.Resolutivity.Obstacle.c29_source_flux_ae p g data (aseq.fields k) (δs k) (G k)
  have hb (hp : p.val ≤ 2) (k : ℕ) :
      ‖Z k - PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (G k)‖ ≤
      2 * (2 : ℝ) ^ (2-p.val) * g.μ.real univ ^ (1/p.conjugate) *
        ((δs k).val : ℝ) ^ (p.val-1) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_regularized_flux_class p hp g data (aseq.fields k) (δs k) (G k)).2.2
  have hz (hp : 2 < p.val) (k : ℕ) : (δs k).val = 0 ∧
      Z k = PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (G k) := by
    have hd : (δs k).val = 0 := by
      simpa only [if_neg (not_le.mpr hp)] using (δs k).property
    exact ⟨hd,(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_class_zero p g data (aseq.fields k) (δs k) hd (G k)).2⟩
  have hu := (PParabolic.Obstacle.Internal.strong_flux_C27_step2 p g.dim_pos
    (fun k => (aseq.fields k).coefficient) G a G0 aseq.tends hG).2
  have hr : Tendsto Z atTop (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a G0)) := by
    by_cases hp : p.val ≤ 2
    · exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regularized_varying_flux_tendsto p hp g.dim_pos
        (fun k => (aseq.fields k).coefficient) G a G0 aseq.tends hG
        (fun k => (δs k).val) hδs Z hcoef).2
    · have he : Z = fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (G k) :=
        funext (fun k => (hz (lt_of_not_ge hp) k).2)
      rw [he]
      exact hu
  exact ⟨fun k => ⟨hraw k,hcoef k⟩,hb,hz,hu,hr⟩

end Wiener.Resolutivity.Obstacle
end
