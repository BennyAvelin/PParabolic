/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.CommonRegularizations
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.CrossedRegularizedErrors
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
private def c29FullBase {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) : Prop :=
    let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) (R.solution g data (aseq.fields k) (δs k))
    let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) (R.solution g data (bseq.fields k) (δs k))
    let Ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (aseq.fields k) (δs k)).maps.G
        (R.solution g data (aseq.fields k) (δs k)).lim.u
    let Gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (bseq.fields k) (δs k)).maps.G
        (R.solution g data (bseq.fields k) (δs k)).lim.u
    Antitone (fun k => (δs k).val) ∧
    Tendsto (fun k => (δs k).val) atTop (𝓝 0) ∧
    (2 < p.val → ∀ k, (δs k).val = 0) ∧
    (∀ k,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ua k t - (F.limit g data (aseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Ga k) ((F.limit g data (aseq.fields k).coefficient).G
        (F.limit g data (aseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹ ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ub k t - (F.limit g data (bseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Gb k) ((F.limit g data (bseq.fields k).coefficient).G
        (F.limit g data (bseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹) ∧
    Tendsto Ua atTop (𝓝 (F.limit g data a).U) ∧
    Tendsto Ub atTop (𝓝 (F.limit g data b).U) ∧
    Tendsto Ga atTop (𝓝 ((F.limit g data a).G (F.limit g data a).u)) ∧
    Tendsto Gb atTop (𝓝 ((F.limit g data b).G (F.limit g data b).u))

private def c29FullDiagonalBody {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) : Prop :=
    let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) (R.solution g data (aseq.fields k) (δs k))
    let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) (R.solution g data (bseq.fields k) (δs k))
    let Ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (aseq.fields k) (δs k)).maps.G
        (R.solution g data (aseq.fields k) (δs k)).lim.u
    let Gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (bseq.fields k) (δs k)).maps.G
        (R.solution g data (bseq.fields k) (δs k)).lim.u
    (Antitone (fun k => (δs k).val) ∧
    Tendsto (fun k => (δs k).val) atTop (𝓝 0) ∧
    (2 < p.val → ∀ k, (δs k).val = 0) ∧
    (∀ k,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ua k t - (F.limit g data (aseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Ga k) ((F.limit g data (aseq.fields k).coefficient).G
        (F.limit g data (aseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹ ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ub k t - (F.limit g data (bseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Gb k) ((F.limit g data (bseq.fields k).coefficient).G
        (F.limit g data (bseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹) ∧
    Tendsto Ua atTop (𝓝 (F.limit g data a).U) ∧
    Tendsto Ub atTop (𝓝 (F.limit g data b).U) ∧
    Tendsto Ga atTop (𝓝 ((F.limit g data a).G (F.limit g data a).u)) ∧
    Tendsto Gb atTop (𝓝 ((F.limit g data b).G (F.limit g data b).u))) ∧
    (let gb := fun k => (R.solution g data (bseq.fields k) (δs k)).maps.G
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
    Tendsto (fun k => ‖FA k-FB k‖^p.dual.val) atTop (𝓝 (‖Eab‖^p.dual.val))) ∧
    Tendsto (fun k => Ua k-Ub k) atTop (𝓝 ((F.limit g data a).U-(F.limit g data b).U)) ∧
    Tendsto (fun k => Ga k-Gb k) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u-(F.limit g data b).G (F.limit g data b).u)) ∧
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (Gb k)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u))) ∧
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (Gb k)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u))) ∧
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (Gb k)-
      PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (Gb k)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u)-
        PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)))

private theorem c29FullDiagonalAugment {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hb : c29FullBase F R g data aseq bseq δs) : c29FullDiagonalBody F R g data aseq bseq δs := by
  have hδ := hb.2.1
  have hUA := hb.2.2.2.2.1
  have hUB := hb.2.2.2.2.2.1
  have hGA := hb.2.2.2.2.2.2.1
  have hGB := hb.2.2.2.2.2.2.2
  let gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
    (R.solution g data (bseq.fields k) (δs k)).maps.G
      (R.solution g data (bseq.fields k) (δs k)).lim.u
  let G0 := (F.limit g data b).G (F.limit g data b).u
  have hA := (PParabolic.Obstacle.Internal.strong_flux_C27_step2 p g.dim_pos
    (fun k => (aseq.fields k).coefficient) gb a G0 aseq.tends hGB).2
  have hB := (PParabolic.Obstacle.Internal.strong_flux_C27_step2 p g.dim_pos
    (fun k => (bseq.fields k).coefficient) gb b G0 bseq.tends hGB).2
  exact ⟨hb,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_crossed_regularized_errors F R g data a b aseq bseq δs hδ hGB,
    hUA.sub hUB,hGA.sub hGB,hA,hB,hA.sub hB⟩

/-- Assuming `hident` identifies the regularized and limiting data, one source
diagonal gives the path and gradient approximation bounds, crossed-flux limits,
and convergence of the regularized crossed-flux error. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_full_stability_diagonal {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b) :
    ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
    let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) (R.solution g data (aseq.fields k) (δs k))
    let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) (R.solution g data (bseq.fields k) (δs k))
    let Ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (aseq.fields k) (δs k)).maps.G
        (R.solution g data (aseq.fields k) (δs k)).lim.u
    let Gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (bseq.fields k) (δs k)).maps.G
        (R.solution g data (bseq.fields k) (δs k)).lim.u
    (Antitone (fun k => (δs k).val) ∧
    Tendsto (fun k => (δs k).val) atTop (𝓝 0) ∧
    (2 < p.val → ∀ k, (δs k).val = 0) ∧
    (∀ k,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ua k t - (F.limit g data (aseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Ga k) ((F.limit g data (aseq.fields k).coefficient).G
        (F.limit g data (aseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹ ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ub k t - (F.limit g data (bseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Gb k) ((F.limit g data (bseq.fields k).coefficient).G
        (F.limit g data (bseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹) ∧
    Tendsto Ua atTop (𝓝 (F.limit g data a).U) ∧
    Tendsto Ub atTop (𝓝 (F.limit g data b).U) ∧
    Tendsto Ga atTop (𝓝 ((F.limit g data a).G (F.limit g data a).u)) ∧
    Tendsto Gb atTop (𝓝 ((F.limit g data b).G (F.limit g data b).u))) ∧
    (let gb := fun k => (R.solution g data (bseq.fields k) (δs k)).maps.G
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
    Tendsto (fun k => ‖FA k-FB k‖^p.dual.val) atTop (𝓝 (‖Eab‖^p.dual.val))) ∧
    Tendsto (fun k => Ua k-Ub k) atTop (𝓝 ((F.limit g data a).U-(F.limit g data b).U)) ∧
    Tendsto (fun k => Ga k-Gb k) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u-(F.limit g data b).G (F.limit g data b).u)) ∧
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (Gb k)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u))) ∧
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (Gb k)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u))) ∧
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (Gb k)-
      PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (Gb k)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u)-
        PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u))) := by
  change ∃ δs, Wiener.Resolutivity.Obstacle.c29FullDiagonalBody F R g data aseq bseq δs
  have hs : ∃ δs, Wiener.Resolutivity.Obstacle.c29FullBase F R g data aseq bseq δs :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_common_regularizations F R g data aseq bseq hident
  exact hs.imp (fun δs hb => Wiener.Resolutivity.Obstacle.c29FullDiagonalAugment F R g data aseq bseq δs hb)
end Wiener.Resolutivity.Obstacle
end
