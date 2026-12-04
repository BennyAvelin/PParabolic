/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalSmoothFamily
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
private def c29GlobalLocalBody {n : ℕ} {p : PParabolic.Exponent}
    (F0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (W : Lp (PParabolic.HilbertVec n) p.q g.μ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g) : Prop :=
      (∀ a,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (W a).G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g (W a).u (W a).U ∧
        ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
            ‖(W (seq.fields k).coefficient).U t-(W a).U t‖ < ε) ∧
          Tendsto (fun k => (W (seq.fields k).coefficient).G (W (seq.fields k).coefficient).u)
            atTop (𝓝 ((W a).G (W a).u))) ∧
      (∀ b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g,
        (W b.coefficient).U = (F0.limit g data b.coefficient).U ∧
        (W b.coefficient).G (W b.coefficient).u =
          (F0.limit g data b.coefficient).G (F0.limit g data b.coefficient).u) ∧
      (∀ a, (W a).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0)

private def c29GlobalChosen {n : ℕ} {p : PParabolic.Exponent}
    (F0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F0 R)
    (hC26 : ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
      (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
      (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) : Lp (PParabolic.HilbertVec n) p.q g.μ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g :=
  Classical.choose (show ∃ W, c29GlobalLocalBody F0 g data W from
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c26_physical_family F0 R hPin hC26 g data)
private theorem c29GlobalChosen_spec {n : ℕ} {p : PParabolic.Exponent}
    (F0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F0 R)
    (hC26 : ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
      (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
      (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) :
    c29GlobalLocalBody F0 g data (c29GlobalChosen F0 R hPin hC26 g data) :=
  Classical.choose_spec (show ∃ W, c29GlobalLocalBody F0 g data W from
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c26_physical_family F0 R hPin hC26 g data)
private def c29GlobalFamily {n : ℕ} {p : PParabolic.Exponent}
    (F0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F0 R)
    (hC26 : ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
      (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
      (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n := {
  valueMap := F0.valueMap
  valueSections := F0.valueSections
  limit := fun g data a => c29GlobalChosen F0 R hPin hC26 g data a
}

private def c29GlobalPinAt {n : ℕ} {p : PParabolic.Exponent} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (out : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T × Lp (PParabolic.HilbertVec n) p.q g.μ) : Prop :=
    (p.val ≤ 2 → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R out ∧
      ∀ other, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.PhysicalC24PairProperty g data b R other → other = out) ∧
    (2 < p.val → ∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ) = out.1 ∧
      (R.solution g data b δ).maps.G (R.solution g data b δ).lim.u = out.2)

private theorem c29GlobalIdentification {n : ℕ} {p : PParabolic.Exponent}
    (F0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F0 R)
    (hC26 : ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
      (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
      (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n (c29GlobalFamily F0 R hPin hC26) R := by
  constructor
  · intro g data b
    have hs := (c29GlobalChosen_spec F0 R hPin hC26 g data).2.1 b
    have he :
        ((c29GlobalChosen F0 R hPin hC26 g data b.coefficient).U,
          (c29GlobalChosen F0 R hPin hC26 g data b.coefficient).G
            (c29GlobalChosen F0 R hPin hC26 g data b.coefficient).u) =
        ((F0.limit g data b.coefficient).U,
          (F0.limit g data b.coefficient).G (F0.limit g data b.coefficient).u) :=
      Prod.ext hs.1 hs.2
    change c29GlobalPinAt g data b R _
    have hOld : c29GlobalPinAt g data b R
        ((F0.limit g data b.coefficient).U,
          (F0.limit g data b.coefficient).G (F0.limit g data b.coefficient).u) := hPin g data b
    exact Eq.mpr (congrArg (c29GlobalPinAt g data b R) he) hOld
  · intro g data a
    exact (c29GlobalChosen_spec F0 R hPin hC26 g data).1 a

/-- Assuming a physical smooth pin (`hPin`) and the uniform source estimates
(`hC26`), this construction keeps the regularized family, builds its limit
family, and identifies each smooth source pair with the corresponding physical
pair. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c26_global_bridge {n : ℕ} {p : PParabolic.Exponent}
    (F0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F0 R)
    (hC26 : ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
      (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
      (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin) :
    ∃ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (Rprime : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
      Rprime = R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F Rprime ∧
      (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
        (F.limit g data b.coefficient).U = (F0.limit g data b.coefficient).U ∧
        (F.limit g data b.coefficient).G (F.limit g data b.coefficient).u =
          (F0.limit g data b.coefficient).G (F0.limit g data b.coefficient).u) ∧
      (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        (F.limit g data a).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0) := by
  refine ⟨Wiener.Resolutivity.Obstacle.c29GlobalFamily F0 R hPin hC26,R,rfl,Wiener.Resolutivity.Obstacle.c29GlobalIdentification F0 R hPin hC26,?_,?_⟩
  · intro g data b
    exact (Wiener.Resolutivity.Obstacle.c29GlobalChosen_spec F0 R hPin hC26 g data).2.1 b
  · intro g data a
    exact (Wiener.Resolutivity.Obstacle.c29GlobalChosen_spec F0 R hPin hC26 g data).2.2 a
end Wiener.Resolutivity.Obstacle
end
