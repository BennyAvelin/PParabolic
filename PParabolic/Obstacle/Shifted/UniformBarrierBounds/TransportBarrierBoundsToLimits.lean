/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- energy passage, including intermediate estimates, limits and source identities. -/
module
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.BackgroundEnergy
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.EnergyLimitClaims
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

/-- The conclusions for the original source data,
with ONE positive constant retained throughout both approximation stages. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_step2 (p : PParabolic.Exponent) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
        (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)),
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ z t‖ ^ (2 : ℕ)) +
          ‖z.maps.G z.lim.u‖ ^ p.val ≤
        C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
          (δ.val : ℝ) ^ p.val * (volume g.Q).toReal +
          g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
        else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
      (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
        ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
        let w := F.limit g data b.coefficient
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
          C * (if p.val ≤ 2 then ‖b.coefficient‖ ^ p.val +
            g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
          else g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
      (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
        ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
        ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
          C * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal)) ∧
        (2 < p.val → (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) +
          ‖w.G w.u‖ ^ p.val ≤
          C * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))) ∧
      (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R →
        ((∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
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
        (F.limit g data b.coefficient).G (F.limit g data b.coefficient).u))) := by
  let C : ℝ := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_energy p n)
  have hC := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_energy p n)
  refine ⟨C, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, ?_⟩
  intro F R hId
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_energy_limit_claims F R hId

end Wiener.Resolutivity.Obstacle
end
