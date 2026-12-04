/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal

/-- A mixed graph path and the source smooth lift have joint Sobolev
representatives with the actual graph-plus-lift value and gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_graph_lift_joint_representatives {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ,
      ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n,
        StronglyMeasurable U ∧ StronglyMeasurable G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (x,t) = (w t).val.snd x + F.toFun (x,t.val)) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n, G (x,t) i =
            (w t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
          PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i)) ∧
        MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
        MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
  obtain ⟨g,hg,hgc,hgeq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨l,hlc,hlval,hlgrad⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p hD hDb g hg hgc
  let z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD :=
    fun t => PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t).val.fst
  have hzsm : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have hc : Continuous (fun v : PParabolic.MixedGraph p hD =>
        PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD v.val.fst) :=
      (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).continuous.comp
        ((WithLp.continuous_fst 1 _ _).comp continuous_subtype_val)
    exact hc.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply hw.of_le hzsm
    exact Filter.Eventually.of_forall (fun t => WithLp.norm_fst_le _ (w t).val)
  have hl : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => l t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hlc p.q
  let y : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t => z t + l t.val
  have hy : MemLp y p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hz.add hl
  obtain ⟨U,G,hU,hG,hsections,hmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p hD a b y hy.aestronglyMeasurable
  have hm := hmom p.q ENNReal.ofReal_ne_top hy
  refine ⟨U,G,hU,hG,?_,hm.2.2 rfl |>.1,hm.2.2 rfl |>.2.1⟩
  filter_upwards [hsections] with t ht
  have hwval : ((w t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w t).val.snd := (w t).property
  have hvaladd := Lp.coeFn_add (z t).val.fst (l t.val).val.fst
  have hgradadd := Lp.coeFn_add (z t).val.snd (l t.val).val.snd
  refine ⟨?_,?_,ht.2.2⟩
  · filter_upwards [ht.1,hwval,hlval t.val,hvaladd,ae_restrict_mem hD.measurableSet] with x hxy hwx hlx hadd hxD
    have heq : g (x,t.val) = F.toFun (x,t.val) :=
      (hgeq (x,t.val) ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).self_of_nhds
    change ((z t + l t.val).val.fst : PParabolic.Space n → ℝ) x = U (x,t) at hxy
    change ((z t).val.fst + (l t.val).val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _ at hadd
    simp only [Pi.add_apply] at hadd
    change ((z t).val.fst + (l t.val).val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = U (x,t) at hxy
    change ((w t).val.fst.val.fst : PParabolic.Space n → ℝ) x = (w t).val.snd x at hwx
    rw [hadd] at hxy
    change ((w t).val.fst.val.fst : PParabolic.Space n → ℝ) x + (l t.val).val.fst x = U (x,t) at hxy
    rw [hwx,hlx,heq] at hxy
    exact hxy.symm
  · filter_upwards [ht.2.1,hlgrad t.val,hgradadd,ae_restrict_mem hD.measurableSet] with x hxy hlx hadd hxD
    change ((z t + l t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = G (x,t) at hxy
    change ((z t).val.snd + (l t.val).val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _ at hadd
    simp only [Pi.add_apply] at hadd
    change ((z t).val.snd + (l t.val).val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = G (x,t) at hxy
    rw [hadd,hlx] at hxy
    intro i
    have hd := PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F g hg hgeq ⟨x,hxD⟩ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hdi : PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => g (y,t.val)) x i =
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      have h := congrArg (fun v : PParabolic.HilbertVec n => v i) hd.1
      exact h.symm
    change ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x +
      PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => g (y,t.val)) x = G (x,t) at hxy
    have hcoord := congrArg (fun v : PParabolic.HilbertVec n => v i) hxy.symm
    simpa only [PiLp.add_apply,hdi] using hcoord
end Wiener.Resolutivity.Dirichlet
