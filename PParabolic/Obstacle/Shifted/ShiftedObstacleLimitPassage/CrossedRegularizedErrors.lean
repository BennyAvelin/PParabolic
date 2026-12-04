/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceFluxConvergence
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology

/-- Actual crossed regularized errors: BOTH backgrounds are evaluated at the
SAME second canonical regularized gradient, for the GIVEN source diagonal. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_crossed_regularized_errors {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a b : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδ : Tendsto (fun k => (δs k).val) atTop (𝓝 0))
    (hGB : Tendsto (fun k => (R.solution g data (bseq.fields k) (δs k)).maps.G
      (R.solution g data (bseq.fields k) (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data b).G (F.limit g data b).u))) :
    let gb := fun k => (R.solution g data (bseq.fields k) (δs k)).maps.G
      (R.solution g data (bseq.fields k) (δs k)).lim.u
    let FA : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) (gb k)).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (gb k y))
    let FB : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (bseq.fields k) (δs k)) (gb k)).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (bseq.fields k).field y (gb k y))
    let Eab := PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)
    (∀ k, (FA k =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (gb k y)) ∧
      (FB k =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (bseq.fields k).field y (gb k y)) ∧
      (FA k-FB k =ᵐ[g.μ] fun y =>
        PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (gb k y) -
        PParabolic.Existence.Internal.shiftedFlux p (δs k).val (bseq.fields k).field y (gb k y))) ∧
    (p.val ≤ 2 → ∀ k,
      ‖FA k-PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (gb k)‖ ≤
        2*(2:ℝ)^(2-p.val)*g.μ.real univ^(1/p.conjugate)*((δs k).val:ℝ)^(p.val-1) ∧
      ‖FB k-PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (gb k)‖ ≤
        2*(2:ℝ)^(2-p.val)*g.μ.real univ^(1/p.conjugate)*((δs k).val:ℝ)^(p.val-1)) ∧
    (2 < p.val → ∀ k, (δs k).val = 0 ∧
      FA k = PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (gb k) ∧
      FB k = PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (gb k)) ∧
    Tendsto FA atTop (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u))) ∧
    Tendsto FB atTop (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u))) ∧
    Tendsto (fun k => FA k-FB k) atTop (𝓝 Eab) ∧
    Tendsto (fun k => ‖FA k-FB k‖^ (2:ℕ)) atTop (𝓝 (‖Eab‖^ (2:ℕ))) ∧
    Tendsto (fun k => ‖FA k-FB k‖^p.dual.val) atTop (𝓝 (‖Eab‖^p.dual.val)) := by
  let gb := fun k => (R.solution g data (bseq.fields k) (δs k)).maps.G
    (R.solution g data (bseq.fields k) (δs k)).lim.u
  let G0 := (F.limit g data b).G (F.limit g data b).u
  have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_sequence_convergence p g data a aseq gb G0 hGB δs hδ
  have hb := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_sequence_convergence p g data b bseq gb G0 hGB δs hδ
  let FA : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) (gb k)).toLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (gb k y))
  let FB : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (bseq.fields k) (δs k)) (gb k)).toLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (bseq.fields k).field y (gb k y))
  have hE := ha.2.2.2.2.sub hb.2.2.2.2
  refine ⟨?_,?_,?_,ha.2.2.2.2,hb.2.2.2.2,hE,hE.norm.pow 2,
    hE.norm.rpow_const (Or.inr p.dual.pos.le)⟩
  · intro k
    refine ⟨(ha.1 k).1,(hb.1 k).1,?_⟩
    filter_upwards [Lp.coeFn_sub (FA k) (FB k),(ha.1 k).1,(hb.1 k).1] with y hy hya hyb
    exact hy.trans (congrArg₂ (fun x y : PParabolic.HilbertVec n => x-y) hya hyb)
  · intro hp k
    exact ⟨ha.2.1 hp k,hb.2.1 hp k⟩
  · intro hp k
    exact ⟨(ha.2.2.1 hp k).1,(ha.2.2.1 hp k).2,(hb.2.2.1 hp k).2⟩
end Wiener.Resolutivity.Obstacle
end
