/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.CommonRegularizations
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
/-- A projection of the proved complete common-diagonal statement, at the
GIVEN approximation. No solution existence or convergence is assumed. -/
private def c29SCommonBody {n : ℕ} {p : PParabolic.Exponent}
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

private def c29SBody {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) : Prop :=
Tendsto (fun k => (δs k).val) atTop (𝓝 0) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k)
        (R.solution g data (aseq.fields k) (δs k))) atTop (𝓝 (F.limit g data a).U) ∧
      Tendsto (fun k => (R.solution g data (aseq.fields k) (δs k)).maps.G
        (R.solution g data (aseq.fields k) (δs k)).lim.u) atTop
        (𝓝 ((F.limit g data a).G (F.limit g data a).u))

private theorem c29Sproject {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hb : c29SCommonBody F R g data aseq aseq δs) : c29SBody F R g data a aseq δs := by
  exact ⟨hb.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2.2.1⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_single_regularizations {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) :
    ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      Tendsto (fun k => (δs k).val) atTop (𝓝 0) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k)
        (R.solution g data (aseq.fields k) (δs k))) atTop (𝓝 (F.limit g data a).U) ∧
      Tendsto (fun k => (R.solution g data (aseq.fields k) (δs k)).maps.G
        (R.solution g data (aseq.fields k) (δs k)).lim.u) atTop
        (𝓝 ((F.limit g data a).G (F.limit g data a).u)) := by
  change ∃ δs, Wiener.Resolutivity.Obstacle.c29SBody F R g data a aseq δs
  have hs : ∃ δs, Wiener.Resolutivity.Obstacle.c29SCommonBody F R g data aseq aseq δs :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_common_regularizations F R g data aseq aseq hident
  exact hs.imp (fun δs hb => Wiener.Resolutivity.Obstacle.c29Sproject F R g data a aseq δs hb)
end Wiener.Resolutivity.Obstacle
end
