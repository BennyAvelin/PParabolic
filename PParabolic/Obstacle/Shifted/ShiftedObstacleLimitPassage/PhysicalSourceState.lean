/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.RemovingRegularization
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolComparison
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

private theorem c29_path_identification {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) z = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ z := by
  apply ContinuousMap.ext
  intro t
  exact (c29_regsol_limit_path (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) z t).symm

private theorem c29_hpath_tendsto_of_uniform {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (V : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖U k t - V t‖ < ε) :
    Tendsto U atTop (𝓝 V) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk
  rw [dist_eq_norm]
  have hnorm : ‖U k - V‖ ≤ ε / 2 :=
    (ContinuousMap.norm_le (U k - V) (half_pos hε).le).2 (fun t => (hk t).le)
  exact hnorm.trans_lt (half_lt_self hε)

private theorem c29_selected_path_agreement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d z.lim.u z.lim.U := by
  have h₁ := z.selected.base.objects_are_c11_limits
  have h₂ := z.selected.base_c11Limits
  have ho : z.selected.base.objects =
      (⟨z.lim.u,z.lim.du,z.lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) :=
    h₁.trans (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d =>
      (⟨l.u,l.du,l.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d)) h₂)
  exact Eq.mp (congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d o.w o.U) ho) z.selected.base.path_agrees

private theorem c29_source_canonical_gradient_sections {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g z.maps.G := by
  intro v
  have h := z.sections.gradient_sections.holds v
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx
  have he := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) (v.1 t)
  exact hx.trans (congrArg (fun q : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure g.D) => q x) he)

private theorem c29_joint_gradient_identification {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G) (u : d.X)
    (v : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) : G u = v := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  apply Lp.ext
  have ht : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = v (x,t) := by
    filter_upwards [hG.holds u,hv] with t ht hv
    filter_upwards [ht,hv] with x hx hy
    exact hx.trans hy.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | G u y = v y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (G u)).measurable
      (Lp.stronglyMeasurable v).measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr ht)
private theorem c29_c24_source_state_singular {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R) (hp : p.val ≤ 2)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    ∃ s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g s.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g s.u s.U ∧
      s.U = (F.limit g data b.coefficient).U ∧
      s.G s.u = (F.limit g data b.coefficient).G (F.limit g data b.coefficient).u := by
  let δ1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨1,by simp only [if_pos hp]; exact ⟨zero_lt_one,le_rfl⟩⟩
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ1
  let adm : {δ : NNReal // 0 < δ ∧ δ ≤ 1} → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
    fun δ => ⟨δ.val,by simp only [if_pos hp]; exact δ.property⟩
  let z : ∀ δ : {δ : NNReal // 0 < δ ∧ δ ≤ 1}, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ) :=
    fun δ => R.solution g data b (adm δ)
  let wa := F.limit g data b.coefficient
  let out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (wa.U,wa.G wa.u)
  have hseq : ∀ δseq : ℕ → {δ : NNReal // 0 < δ ∧ δ ≤ 1},
      Tendsto (fun k => (δseq k).val) atTop (𝓝 (0:NNReal)) →
      Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k)) atTop (𝓝 out.1) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (δseq k)) atTop (𝓝 out.2) := by
    intro δseq hδ
    have hs := ((hPin g data b).1 hp).1 (fun k => adm (δseq k)) hδ
    have ht := c29_hpath_tendsto_of_uniform g
      (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (adm (δseq k)) (R.solution g data b (adm (δseq k))))
      wa.U hs.1
    have he : (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k)) =
        (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (adm (δseq k)) (R.solution g data b (adm (δseq k)))) := by
      funext k
      exact c29_path_identification g data b (adm (δseq k)) (R.solution g data b (adm (δseq k)))
    exact ⟨Eq.mpr (congrArg (fun f : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T => Tendsto f atTop (𝓝 wa.U)) he) ht,hs.2⟩
  have hc := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_removing_regularization d hp z).2 out hseq
  let w : d.X := Classical.choose hc.2.2
  have hw := Classical.choose_spec hc.2.2
  let zr := R.solution g data b δ1
  have hg : zr.maps.G w = wa.G wa.u :=
    c29_joint_gradient_identification d zr.maps.G zr.sections.gradient_sections w (wa.G wa.u) hw.2.2.1
  exact ⟨⟨w,wa.U,zr.maps.G⟩,c29_source_canonical_gradient_sections g data b δ1 zr,hw.2.1,rfl,hg⟩

private theorem c29_c24_source_state_degenerate {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R) (hp : 2 < p.val)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    ∃ s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g s.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g s.u s.U ∧
      s.U = (F.limit g data b.coefficient).U ∧
      s.G s.u = (F.limit g data b.coefficient).G (F.limit g data b.coefficient).u := by
  let δ0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible hp⟩
  let z := R.solution g data b δ0
  have hpath := c29_selected_path_agreement (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ0) z
  have hid := (hPin g data b).2 hp δ0
  refine ⟨⟨z.lim.u,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ0 z,z.maps.G⟩,
    c29_source_canonical_gradient_sections g data b δ0 z,?_,hid.1,hid.2⟩
  exact hpath.holds

/-- Assuming a physical smooth pin (`hPin`), the parameter-limit result supplies
coherent graph states for the smooth pairs. The pin identifies those pairs; no
equation, stability, or new regularized-solution existence is assumed. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c24_source_state {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hPin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) :
    ∃ s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g s.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g s.u s.U ∧
      s.U = (F.limit g data b.coefficient).U ∧
      s.G s.u = (F.limit g data b.coefficient).G (F.limit g data b.coefficient).u := by
  by_cases hp : p.val ≤ 2
  · exact Wiener.Resolutivity.Obstacle.c29_c24_source_state_singular F R hPin hp g data b
  · exact Wiener.Resolutivity.Obstacle.c29_c24_source_state_degenerate F R hPin (lt_of_not_ge hp) g data b
end Wiener.Resolutivity.Obstacle
end
