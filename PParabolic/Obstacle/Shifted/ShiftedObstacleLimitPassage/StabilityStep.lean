/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SingularStability
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.DegenerateStability
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalDiagonalLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SingularStabilityStepCase
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.DegenerateStabilityStepCase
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
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_stability_step (p : PParabolic.Exponent) (n : ℕ) :
    (p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ), 0 ≤ K → 0 ≤ B →
      ∃ C : ℝ, 0 < C ∧
        ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate p g K B C F) ∧
    (2 < p.val → ∃ Cst : ℝ, 0 < Cst ∧
      ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalDegenerateEstimate p n Cst F) := by
  constructor
  · intro hp g K B hK hB
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_singular_stability p hp g K B hK hB
  · intro hp
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_degenerate_stability p n hp

/-- In both exponent ranges, given the stated limit identification, a uniform stability
constant and common regularization sequence satisfy the path, gradient, and
crossed-flux error bounds and convergence estimates. -/
private theorem c29_stability_step_with_source_diagonal (p : PParabolic.Exponent) (n : ℕ) :
    (p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ), 0 ≤ K → 0 ≤ B →
      ∃ C : ℝ, 0 < C ∧ ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate p g K B C F ∧
    ∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
    ∀ (a b : Lp (PParabolic.HilbertVec n) p.q g.μ), ‖a‖+‖b‖ ≤ B →
    ∀ (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b),
    ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      (    let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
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
        PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)))) ∧
      (∀ᶠ k in atTop, ‖(aseq.fields k).coefficient‖+‖(bseq.fields k).coefficient‖ ≤ B+1) ∧
      (∀ᶠ k in atTop,
      let za := R.solution g data (aseq.fields k) (δs k)
        let zb := R.solution g data (bseq.fields k) (δs k)
        let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
        let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
        let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) za
        let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) zb
        let FA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) gb).toLp
            (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (gb y))
        let FB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (bseq.fields k) (δs k)) gb).toLp
            (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (bseq.fields k).field y (gb y))
        (‖Ua-Ub‖^(2:ℕ) + ‖ga-gb‖^(2:ℕ) ≤ C*‖FA-FB‖^(2:ℕ)) ∧ ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖Ua t-Ub t‖^(2:ℕ)) + ‖ga-gb‖^(2:ℕ) ≤ C*‖FA-FB‖^(2:ℕ)))) ∧
    (2 < p.val → ∃ C : ℝ, 0 < C ∧ ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalDegenerateEstimate p n C F ∧
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a b : Lp (PParabolic.HilbertVec n) p.q g.μ)
      (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b),
    ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      (    let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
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
        PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)))) ∧
      (∀ k : ℕ,
      let za := R.solution g data (aseq.fields k) (δs k)
    let zb := R.solution g data (bseq.fields k) (δs k)
    let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) za
    let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) zb
    let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
    let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
    let FA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) gb).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (gb y))
    let FB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (bseq.fields k) (δs k)) gb).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (bseq.fields k).field y (gb y))
    (‖Ua-Ub‖^(2:ℕ)+‖ga-gb‖^p.val ≤ C*‖FA-FB‖^p.dual.val) ∧ ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖Ua t-Ub t‖^(2:ℕ))+‖ga-gb‖^p.val ≤ C*‖FA-FB‖^p.dual.val)) ∧
      (∀ᶠ k in atTop,
      let za := R.solution g data (aseq.fields k) (δs k)
    let zb := R.solution g data (bseq.fields k) (δs k)
    let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) za
    let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) zb
    let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
    let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
    let FA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (aseq.fields k) (δs k)) gb).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y (gb y))
    let FB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (bseq.fields k) (δs k)) gb).toLp
        (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (bseq.fields k).field y (gb y))
    (‖Ua-Ub‖^(2:ℕ)+‖ga-gb‖^p.val ≤ C*‖FA-FB‖^p.dual.val) ∧ ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖Ua t-Ub t‖^(2:ℕ))+‖ga-gb‖^p.val ≤ C*‖FA-FB‖^p.dual.val))) := by
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_singular_stability_step_case p n,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_degenerate_stability_step_case p n⟩
end Wiener.Resolutivity.Obstacle
end
