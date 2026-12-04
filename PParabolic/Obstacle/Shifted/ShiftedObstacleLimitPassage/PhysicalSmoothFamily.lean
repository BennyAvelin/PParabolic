/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalSourceState
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SmoothRestriction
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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private def c29_base_delta (p : PParabolic.Exponent) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
  if hp : p.val ≤ 2 then ⟨1,by simp only [if_pos hp]; exact ⟨zero_lt_one,le_rfl⟩⟩
  else ⟨0,by simp only [if_neg hp]⟩
private def c29_zero_background {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g :=
  ⟨univ,isOpen_univ,fun _ => 0,contDiffOn_const,subset_univ _,by simp⟩
private def c29_base_data {n : ℕ} {p : PParabolic.Exponent} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) : PParabolic.ShiftedObstacleData n p :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data (c29_zero_background p g) (c29_base_delta p)
private def c29_to_source {n : ℕ} {p : PParabolic.Exponent} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background (c29_base_data (p := p) g data)) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g :=
  ⟨b.neighborhood,b.isOpen_neighborhood,b.field,b.smooth,b.covers,b.memLp⟩
private def c29_to_background {n : ℕ} {p : PParabolic.Exponent} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background (c29_base_data (p := p) g data) :=
  ⟨b.neighborhood,b.isOpen_neighborhood,b.field,b.smooth,b.covers,b.memLp⟩
private def c29_actual_reg_family {n : ℕ} {p : PParabolic.Exponent} (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily (c29_base_data (p := p) g data) :=
  fun b δ => R.solution g data (c29_to_source g data b) δ
private def c29_smooth_state {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g :=
  Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c24_source_state F R hPin g data b)
private theorem c29_smooth_state_spec {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    let s := c29_smooth_state F R hPin g data b
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g s.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g s.u s.U ∧
      s.U = (F.limit g data b.coefficient).U ∧
      s.G s.u = (F.limit g data b.coefficient).G (F.limit g data b.coefficient).u :=
  Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c24_source_state F R hPin g data b)
private def c29_actual_smooth_family {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background (c29_base_data (p := p) g data) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit (c29_base_data (p := p) g data) :=
  fun b => let s := c29_smooth_state F R hPin g data (c29_to_source g data b)
    ⟨s.u,s.U,s.G⟩

private theorem c29_source_gradient_to_c14 {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap p g)
    (hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g G) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections (c29_base_data (p := p) g data) G := by
  constructor
  intro v
  filter_upwards [hG v] with t ht
  filter_upwards [ht] with x hx
  have he := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply (c29_base_data (p := p) g data) (v.1 t)
  exact hx.trans (congrArg (fun q : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure g.D) => q x) he).symm

private theorem c29_actual_smooth_pin {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) :
    ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned (c29_base_data (p := p) g data) (c29_actual_reg_family R g data) b
      (c29_actual_smooth_family F R hPin g data b) := by
  intro b
  let bs := c29_to_source g data b
  let s := c29_smooth_state F R hPin g data bs
  have hs := c29_smooth_state_spec F R hPin g data bs
  have he : (s.U,s.G s.u) = ((F.limit g data bs.coefficient).U,
      (F.limit g data bs.coefficient).G (F.limit g data bs.coefficient).u) :=
    Prod.ext hs.2.2.1 hs.2.2.2
  refine ⟨c29_source_gradient_to_c14 g data s.G hs.1,⟨hs.2.1⟩,?_,?_⟩
  · intro hp
    have hpinned : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty (c29_base_data (p := p) g data) (c29_actual_reg_family R g data) b
        ((F.limit g data bs.coefficient).U,
          (F.limit g data bs.coefficient).G (F.limit g data bs.coefficient).u) ∧
        ∀ out, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty (c29_base_data (p := p) g data) (c29_actual_reg_family R g data) b out →
          out = ((F.limit g data bs.coefficient).U,
            (F.limit g data bs.coefficient).G (F.limit g data bs.coefficient).u) :=
      (hPin g data bs).1 hp
    refine ⟨Eq.mpr (congrArg (fun out => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C24PairProperty (c29_base_data (p := p) g data)
      (c29_actual_reg_family R g data) b out) he) hpinned.1,?_⟩
    intro out hout
    exact (hpinned.2 out hout).trans he.symm
  · intro δ hp
    have hz := (hPin g data bs).2 hp δ
    exact ⟨hs.2.2.1.trans hz.1.symm,hs.2.2.2.trans hz.2.symm⟩

/-- Assuming `hPin` identifies the smooth-background limits with the regularized
solutions and `hC26` gives the corresponding approximation limits, each source
geometry and datum has a family of limits whose paths and gradients converge
along every background approximation, agree with the given smooth limits, and
have zero initial value. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c26_physical_family {n : ℕ} {p : PParabolic.Exponent}
    (F0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F0 R)
    (hC26 : ∀ (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
      (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
      (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) :
    ∃ W : Lp (PParabolic.HilbertVec n) p.q g.μ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g,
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
      (∀ a, (W a).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0) := by
  let d := Wiener.Resolutivity.Obstacle.c29_base_data (p := p) g data
  let r := Wiener.Resolutivity.Obstacle.c29_actual_reg_family R g data
  let smooth := Wiener.Resolutivity.Obstacle.c29_actual_smooth_family F0 R hPin g data
  have pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b) := Wiener.Resolutivity.Obstacle.c29_actual_smooth_pin F0 R hPin g data
  have hfull := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c26_with_smooth_restriction d r smooth pin (hC26 d r smooth pin)
  let W0 := Classical.choose hfull
  have hW := Classical.choose_spec hfull
  let W : Lp (PParabolic.HilbertVec n) p.q g.μ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g := fun a =>
    ⟨(W0 a).u,(W0 a).U,(W0 a).G⟩
  have hU (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
      (W b.coefficient).U = (Wiener.Resolutivity.Obstacle.c29_smooth_state F0 R hPin g data b).U := by
    exact congrArg Prod.fst (hW.2 (Wiener.Resolutivity.Obstacle.c29_to_background g data b))
  have hG (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
      (W b.coefficient).G (W b.coefficient).u =
        (Wiener.Resolutivity.Obstacle.c29_smooth_state F0 R hPin g data b).G (Wiener.Resolutivity.Obstacle.c29_smooth_state F0 R hPin g data b).u := by
    exact congrArg Prod.snd (hW.2 (Wiener.Resolutivity.Obstacle.c29_to_background g data b))
  refine ⟨W,?_,?_,?_⟩
  · intro a
    have ha := hW.1 a
    refine ⟨?_,ha.2.1.holds,?_⟩
    · intro v
      filter_upwards [ha.1.holds v] with t ht
      filter_upwards [ht] with x hx
      have he := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (v.1 t)
      exact hx.trans (congrArg (fun q : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure g.D) => q x) he)
    · intro seq
      let seq0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a := ⟨fun k => Wiener.Resolutivity.Obstacle.c29_to_background g data (seq.fields k),seq.tends⟩
      have ht := ha.2.2.1 seq0
      constructor
      · intro ε hε
        filter_upwards [ht.1 ε hε] with k hk
        intro t
        have he := congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T => U t) (hU (seq.fields k))
        exact Eq.mpr (congrArg (fun u : PParabolic.FunctionSpaces.ValueLp g.D => ‖u-(W a).U t‖ < ε) he) (hk t)
      · have he : (fun k => (W (seq.fields k).coefficient).G (W (seq.fields k).coefficient).u) =
            (fun k => (smooth (seq0.fields k)).G (smooth (seq0.fields k)).u) :=
          funext (fun k => hG (seq.fields k))
        exact Eq.mpr (congrArg (fun f : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ =>
          Tendsto f atTop (𝓝 ((W a).G (W a).u))) he) ht.2
  · intro b
    have hs := Wiener.Resolutivity.Obstacle.c29_smooth_state_spec F0 R hPin g data b
    exact ⟨(hU b).trans hs.2.2.1,(hG b).trans hs.2.2.2⟩
  · intro a
    exact (hW.1 a).2.2.2.2.2
end Wiener.Resolutivity.Obstacle
end
