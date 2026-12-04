/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.UniformRegularizedStability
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
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

private def c29PhysicalUniformBody (n : ℕ) (p : PParabolic.Exponent) (m T K B C : ℝ) : Prop :=
  ∀ (d : PParabolic.ShiftedObstacleData n p),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ ≤ K →
      ∀ (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (σ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
        (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (b.data σ)),
      (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
      let g1 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r1.lim.u
      let g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r2.lim.u
      let U1 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1
      let U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (b.data σ) r2
      g2 = r2.maps.G r2.lim.u ∧
      sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) +
        (eLpNorm (fun y => g1 y - g2 y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
      C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val b.field y (g2 y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2

private theorem c29_physical_uniform_constant (n : ℕ) (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T K B : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ c29PhysicalUniformBody n p m T K B C := by
  unfold c29PhysicalUniformBody
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_uniform_regularized_singular_stability (n := n) p hp m T K B hm hT hK hB

attribute [local irreducible] c29PhysicalUniformBody

private theorem c29_physical_uniform_apply {n : ℕ} (p : PParabolic.Exponent) (m T K B C : ℝ)
    (hAll : c29PhysicalUniformBody n p m T K B C) (d : PParabolic.ShiftedObstacleData n p)
    (hm : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m) (ht : d.T = T) (hq : ‖d.q‖ ≤ K)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (σ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (b.data σ))
    (hB : (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
      (eLpNorm b.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B) :
      let g1 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r1.lim.u
      let g2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := r1.maps.G r2.lim.u
      let U1 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r1
      let U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (b.data σ) r2
      g2 = r2.maps.G r2.lim.u ∧
      sSup (Set.range (fun t => ‖U1 t - U2 t‖ ^ 2)) +
        (eLpNorm (fun y => g1 y - g2 y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 ≤
      C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g2 y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val b.field y (g2 y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ^ 2 := by
  unfold c29PhysicalUniformBody at hAll
  exact hAll d hm ht hq b σ r1 r2 hB

private theorem c29_regsol_limit_path {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    z.lim.U t = z.ULimit t.val := by
  have h₁ := z.selected.base.objects_are_c11_limits
  have h₂ := z.selected.base_c11Limits
  have hobj : z.selected.base.objects =
      (⟨z.lim.u, z.lim.du, z.lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) :=
    h₁.trans (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d =>
      (⟨l.u, l.du, l.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d)) h₂)
  have hu : z.selected.base.objects.U t = z.lim.U t :=
    congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.U t) hobj
  exact hu.symm.trans (z.selected.base_path t)

private theorem c29_background_norm {n : ℕ} {p : PParabolic.Exponent} {g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n}
    (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    (eLpNorm a.field p.q g.μ).toReal = ‖a.coefficient‖ := by
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae a.memLp.coeFn_toLp).symm

private theorem c29_path_identification {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) z = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ z := by
  apply ContinuousMap.ext
  intro t
  exact (c29_regsol_limit_path (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) z t).symm

/-- A uniform constant bounds the path and gradient differences by the crossed-flux error for every admissible regularization and canonical solution pair. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_uniform_physical_singular_stability {n : ℕ} (p : PParabolic.Exponent)
    (hp : p.val ≤ 2) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
      ∀ (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g), ‖a.coefficient‖ + ‖b.coefficient‖ ≤ B →
      ∀ (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
      let za := R.solution g data a δ
      let zb := R.solution g data b δ
      let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
      let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
      let Ua : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za
      let Ub : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb
      let E : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
        PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (gb y) - PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (gb y)
      ‖Ua - Ub‖ ^ (2 : ℕ) +
        (eLpNorm (fun y => ga y - gb y) p.q g.μ).toReal ^ (2 : ℕ) ≤
        C * (eLpNorm E p.dual.q g.μ).toReal ^ (2 : ℕ) := by
  have hm : 0 ≤ g.μ.real Set.univ := ENNReal.toReal_nonneg
  have hc : ∃ C : ℝ, 0 < C ∧ Wiener.Resolutivity.Obstacle.c29PhysicalUniformBody n p (g.μ.real Set.univ) g.T K B C :=
    Wiener.Resolutivity.Obstacle.c29_physical_uniform_constant n p hp (g.μ.real Set.univ) g.T K B hm g.T_pos.le hK hB
  let C : ℝ := Classical.choose hc
  have hC : 0 < C := (Classical.choose_spec hc).1
  have hAll : Wiener.Resolutivity.Obstacle.c29PhysicalUniformBody n p (g.μ.real Set.univ) g.T K B C :=
    (Classical.choose_spec hc).2
  refine ⟨C, hC, ?_⟩
  intro data hq a b hab δ R
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
  let bg : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d := ⟨b.neighborhood, b.isOpen_neighborhood, b.field, b.smooth, b.covers, b.memLp⟩
  let za : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d := R.solution g data a δ
  let zb : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (bg.data δ) := R.solution g data b δ
  let ga : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G za.lim.u
  let gb0 : Lp (PParabolic.HilbertVec n) p.q g.μ := za.maps.G zb.lim.u
  let gb : Lp (PParabolic.HilbertVec n) p.q g.μ := zb.maps.G zb.lim.u
  have hnorm : (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
      (eLpNorm bg.field p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B := by
    change (eLpNorm a.field p.q g.μ).toReal + (eLpNorm b.field p.q g.μ).toReal ≤ B
    rw [Wiener.Resolutivity.Obstacle.c29_background_norm a, Wiener.Resolutivity.Obstacle.c29_background_norm b]
    exact hab
  have h := Wiener.Resolutivity.Obstacle.c29_physical_uniform_apply p (g.μ.real Set.univ) g.T K B C
    hAll d rfl rfl hq bg δ za zb hnorm
  have hG : gb0 = gb := h.1
  have hineq := h.2
  have hgrad : (eLpNorm (fun y => ga y - gb0 y) p.q g.μ).toReal ^ (2 : ℕ) =
      (eLpNorm (fun y => ga y - gb y) p.q g.μ).toReal ^ (2 : ℕ) :=
    congrArg (fun G : Lp (PParabolic.HilbertVec n) p.q g.μ =>
      (eLpNorm (fun y => ga y - G y) p.q g.μ).toReal ^ (2 : ℕ)) hG
  have herr := congrArg (fun G : Lp (PParabolic.HilbertVec n) p.q g.μ =>
    C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y) -
      PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (G y)) p.dual.q g.μ).toReal ^ (2 : ℕ)) hG
  have hUa := Wiener.Resolutivity.Obstacle.c29_path_identification g data a δ za
  have hUb := Wiener.Resolutivity.Obstacle.c29_path_identification g data b δ zb
  have hpath := congrArg₂ (fun U V : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T =>
    sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T => ‖U t - V t‖ ^ (2 : ℕ)))) hUa hUb
  have hleft := congrArg₂ (fun x y : ℝ => x+y) hpath hgrad
  have hprop := congrArg₂ (fun x y : ℝ => x ≤ y) hleft herr
  have ht := Eq.mp hprop hineq
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_hpath_sup_sq g
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ za - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ zb)
  have hsup := congrArg (fun x : ℝ => x +
    (eLpNorm (fun y => ga y - gb y) p.q g.μ).toReal ^ (2 : ℕ) ≤
    C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (gb y) -
      PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (gb y)) p.dual.q g.μ).toReal ^ (2 : ℕ)) hs
  exact Eq.mp hsup ht

end Wiener.Resolutivity.Obstacle
end
