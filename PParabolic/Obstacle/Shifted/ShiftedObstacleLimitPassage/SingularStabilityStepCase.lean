/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.FullStabilityDiagonal
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SingularApproximantStability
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
private theorem c29CaseNormSup {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (U V : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (q L : ℝ) (h : ‖U-V‖^(2:ℕ)+q ≤ L) :
    (‖U-V‖^(2:ℕ)+q ≤ L) ∧
      ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖U t-V t‖^(2:ℕ))+q ≤ L) := by
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_hpath_sup_sq g (U-V)
  exact ⟨h,Eq.mpr (congrArg (fun x : ℝ => x+q ≤ L) hs) h⟩

private def c29CaseInput {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B C : ℝ) : Prop :=
(∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate p g K B C F) ∧
      (∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
        ∀ (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g), ‖a.coefficient‖ + ‖b.coefficient‖ ≤ B+1 →
        ∀ (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        let za := R.solution g data a δ
        let zb := R.solution g data b δ
        let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
        let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
        let Ua := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za
        let Ub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb
        let FA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) gb).toLp
            (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (gb y))
        let FB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) gb).toLp
            (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (gb y))
        ‖Ua-Ub‖^(2:ℕ) + ‖ga-gb‖^(2:ℕ) ≤ C*‖FA-FB‖^(2:ℕ))

/-- Complete actual-source stability step with the same constant and diagonal. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_singular_stability_step_case (p : PParabolic.Exponent) (n : ℕ) :
    p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ), 0 ≤ K → 0 ≤ B →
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
        (‖Ua-Ub‖^(2:ℕ) + ‖ga-gb‖^(2:ℕ) ≤ C*‖FA-FB‖^(2:ℕ)) ∧ ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖Ua t-Ub t‖^(2:ℕ)) + ‖ga-gb‖^(2:ℕ) ≤ C*‖FA-FB‖^(2:ℕ))) := by
  intro hp g K B hK hB
  have hs0 : ∃ C : ℝ, 0 < C ∧ Wiener.Resolutivity.Obstacle.c29CaseInput p g K B C :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_singular_stability_with_approximants p hp g K B hK hB
  let C : ℝ := Classical.choose hs0
  have hC : 0 < C := (Classical.choose_spec hs0).1
  have hc : Wiener.Resolutivity.Obstacle.c29CaseInput p g K B C := (Classical.choose_spec hs0).2
  refine ⟨C,hC,?_⟩
  intro F R hident
  refine ⟨hc.1 F R hident,?_⟩
  intro data hq a b hab aseq bseq
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_full_stability_diagonal F R hident g data aseq bseq
  have hB : ∀ᶠ k in atTop, ‖(aseq.fields k).coefficient‖+‖(bseq.fields k).coefficient‖ ≤ B+1 := by
    have ht := aseq.tends.norm.add bseq.tends.norm
    filter_upwards [ht.eventually_lt_const (hab.trans_lt (lt_add_one B))] with k hk
    exact hk.le
  apply hs.imp
  intro δs hd
  refine ⟨hd,hB,?_⟩
  filter_upwards [hB] with k hk
  have hi := hc.2 data hq (aseq.fields k) (bseq.fields k) hk (δs k) R
  exact Wiener.Resolutivity.Obstacle.c29CaseNormSup g _ _ _ _ hi
end Wiener.Resolutivity.Obstacle
end
