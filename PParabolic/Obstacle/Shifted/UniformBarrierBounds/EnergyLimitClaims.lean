/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.EnergyLimits
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

private theorem c28SupSqConvergence {K E : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [NormedAddCommGroup E]
    (Us : ℕ → C(K, E)) (U : C(K, E)) (h : Tendsto Us atTop (𝓝 U)) :
    Tendsto (fun k => ⨆ t : K, ‖Us k t‖ ^ (2 : ℕ)) atTop
      (𝓝 (⨆ t : K, ‖U t‖ ^ (2 : ℕ))) := by
  simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_sup_sq_eq_norm_sq] using h.norm.pow 2

private theorem c28BackgroundFullConv {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) :
    Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).U) atTop
      (𝓝 (F.limit g data a).U) ∧
    Tendsto (fun k => ‖(F.limit g data (seq.fields k).coefficient).U‖) atTop
      (𝓝 ‖(F.limit g data a).U‖) ∧
    Tendsto (fun k => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖(F.limit g data (seq.fields k).coefficient).U t‖ ^ (2 : ℕ)) atTop
      (𝓝 (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖(F.limit g data a).U t‖ ^ (2 : ℕ))) ∧
    Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u)) ∧
    Tendsto (fun k => ‖(F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u‖) atTop
      (𝓝 ‖(F.limit g data a).G (F.limit g data a).u‖) ∧
    Tendsto (fun k => ‖(F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u‖ ^ p.val) atTop
      (𝓝 (‖(F.limit g data a).G (F.limit g data a).u‖ ^ p.val)) ∧
    Tendsto (fun k => ‖(seq.fields k).coefficient‖ ^ p.val) atTop
      (𝓝 (‖a‖ ^ p.val)) := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) := ⟨PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos⟩
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_energy_convergence F R hId g data a seq
  have hg := ((hId.2 g data a).2.2 seq).2
  exact ⟨h.1, h.1.norm, c28SupSqConvergence _ _ h.1, hg, hg.norm,
    h.2.2.1, h.2.2.2⟩

private theorem c28SmoothFullConv {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (hp : p.val ≤ 2) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)) :
    Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)))
      atTop (𝓝 (F.limit g data b.coefficient).U) ∧
    Tendsto (fun k => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k))‖)
      atTop (𝓝 ‖(F.limit g data b.coefficient).U‖) ∧
    Tendsto (fun k => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)) t‖ ^ (2 : ℕ))
      atTop (𝓝 (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖(F.limit g data b.coefficient).U t‖ ^ (2 : ℕ))) ∧
    Tendsto (fun k => (R.solution g data b (δs k)).maps.G
      (R.solution g data b (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data b.coefficient).G (F.limit g data b.coefficient).u)) ∧
    Tendsto (fun k => ‖(R.solution g data b (δs k)).maps.G
      (R.solution g data b (δs k)).lim.u‖) atTop
      (𝓝 ‖(F.limit g data b.coefficient).G (F.limit g data b.coefficient).u‖) ∧
    Tendsto (fun k => ‖(R.solution g data b (δs k)).maps.G
      (R.solution g data b (δs k)).lim.u‖ ^ p.val) atTop
      (𝓝 (‖(F.limit g data b.coefficient).G (F.limit g data b.coefficient).u‖ ^ p.val)) ∧
    Tendsto (fun k => ((δs k).val : ℝ) ^ p.val * (volume g.Q).toReal)
      atTop (𝓝 0) := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) := ⟨PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos⟩
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_energy_convergence F R hId g data b hp δs hδs
  have hg := (((hId.1 g data b).1 hp).1 δs hδs).2
  exact ⟨h.1, h.1.norm, c28SupSqConvergence _ _ h.1, hg, hg.norm, h.2.2,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_delta_energy_vanishes p δs hδs (volume g.Q).toReal⟩

private theorem c28DeltaAllFilter (p : PParabolic.Exponent) (V : ℝ) :
    Tendsto (fun δ : ℝ => δ ^ p.val * V)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hp : 0 < p.val := lt_trans zero_lt_one p.one_lt
  have h := ((Real.continuous_rpow_const hp.le).mul_const V).tendsto 0
  have hr : Tendsto (fun δ : ℝ => δ ^ p.val * V) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', zero_mul] using h
  exact hr.mono_left nhdsWithin_le_nhds

private theorem c28BackgroundUnique {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (G : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (hU : Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).U) atTop (𝓝 U))
    (hG : Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 G)) :
    (U, G) = ((F.limit g data a).U, (F.limit g data a).G (F.limit g data a).u) := by
  have h := (hId.2 g data a).2.2 seq
  have hu := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_path_tendsto_of_uniform _ _ h.1
  exact Prod.ext (tendsto_nhds_unique hU hu) (tendsto_nhds_unique hG h.2)

/-- All trace, norm, energy-term and uniqueness consequences of the defining
source convergence, for the SAME given family and every given approximation. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_energy_limit_claims {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R) :
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (F.limit g data a).G ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g (F.limit g data a).u (F.limit g data a).U ∧
      (F.limit g data a).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a),
    Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).U) atTop
      (𝓝 (F.limit g data a).U) ∧
    Tendsto (fun k => ‖(F.limit g data (seq.fields k).coefficient).U‖) atTop
      (𝓝 ‖(F.limit g data a).U‖) ∧
    Tendsto (fun k => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖(F.limit g data (seq.fields k).coefficient).U t‖ ^ (2 : ℕ)) atTop
      (𝓝 (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖(F.limit g data a).U t‖ ^ (2 : ℕ))) ∧
    Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u)) ∧
    Tendsto (fun k => ‖(F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u‖) atTop
      (𝓝 ‖(F.limit g data a).G (F.limit g data a).u‖) ∧
    Tendsto (fun k => ‖(F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u‖ ^ p.val) atTop
      (𝓝 (‖(F.limit g data a).G (F.limit g data a).u‖ ^ p.val)) ∧
    Tendsto (fun k => ‖(seq.fields k).coefficient‖ ^ p.val) atTop
      (𝓝 (‖a‖ ^ p.val))) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (_hp : p.val ≤ 2) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (_hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)),
    Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)))
      atTop (𝓝 (F.limit g data b.coefficient).U) ∧
    Tendsto (fun k => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k))‖)
      atTop (𝓝 ‖(F.limit g data b.coefficient).U‖) ∧
    Tendsto (fun k => ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)) t‖ ^ (2 : ℕ))
      atTop (𝓝 (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖(F.limit g data b.coefficient).U t‖ ^ (2 : ℕ))) ∧
    Tendsto (fun k => (R.solution g data b (δs k)).maps.G
      (R.solution g data b (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data b.coefficient).G (F.limit g data b.coefficient).u)) ∧
    Tendsto (fun k => ‖(R.solution g data b (δs k)).maps.G
      (R.solution g data b (δs k)).lim.u‖) atTop
      (𝓝 ‖(F.limit g data b.coefficient).G (F.limit g data b.coefficient).u‖) ∧
    Tendsto (fun k => ‖(R.solution g data b (δs k)).maps.G
      (R.solution g data b (δs k)).lim.u‖ ^ p.val) atTop
      (𝓝 (‖(F.limit g data b.coefficient).G (F.limit g data b.coefficient).u‖ ^ p.val)) ∧
    Tendsto (fun k => ((δs k).val : ℝ) ^ p.val * (volume g.Q).toReal)
      atTop (𝓝 0)) ∧
    (∀ V : ℝ, Tendsto (fun δ : ℝ => δ ^ p.val * V)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
      (_hp : p.val ≤ 2)
      (out : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T × Lp (PParabolic.HilbertVec n) p.q g.μ),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R out →
        out = ((F.limit g data b.coefficient).U,
          (F.limit g data b.coefficient).G (F.limit g data b.coefficient).u)) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (G : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (_hU : Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).U) atTop (𝓝 U))
    (_hG : Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 G)),
    (U, G) = ((F.limit g data a).U, (F.limit g data a).G (F.limit g data a).u)) ∧
    (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
      (_hp : 2 < p.val) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ) = (F.limit g data b.coefficient).U ∧
      (R.solution g data b δ).maps.G (R.solution g data b δ).lim.u =
        (F.limit g data b.coefficient).G (F.limit g data b.coefficient).u) := by
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_pinned_path_and_initial F R hId,
    Wiener.Resolutivity.Obstacle.c28BackgroundFullConv F R hId, Wiener.Resolutivity.Obstacle.c28SmoothFullConv F R hId, Wiener.Resolutivity.Obstacle.c28DeltaAllFilter p,
    (fun g data b hp out hout => ((hId.1 g data b).1 hp).2 out hout),
    Wiener.Resolutivity.Obstacle.c28BackgroundUnique F R hId, (fun g data b hp δ => (hId.1 g data b).2 hp δ)⟩

end Wiener.Resolutivity.Obstacle
end
