/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- For smooth boundary lifts with unique energy solutions, the corresponding continuous representatives converge uniformly on the enlarged cylinder. -/
module
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Unique
import PParabolic.Dirichlet.BoxUnion.SmoothBoundaryApproximation.LinfinityCauchy
import PParabolic.Comparison.Energy.BoxUnion.OrderedLiftComparison
import PParabolic.Dirichlet.BoxUnion.SmoothBoundaryApproximation
import PParabolic.Dirichlet.BoxUnion.BoundaryApproximation
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.LateralLimit
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.BottomLimit
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.Representatives
public import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.UniformLimit
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.SetNotation
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section

open Filter MeasureTheory Set Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.Replacement
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

private theorem rn157_continuous_le_of_ae_on_open
    {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f ≤ᵐ[volume.restrict U] g) :
    ∀ z ∈ U, f z ≤ g z := by
  intro z hz
  by_contra hnot
  have hstrict : g z < f z := lt_of_not_ge hnot
  have hfAt : ContinuousAt f z := (hf z hz).continuousAt (hU.mem_nhds hz)
  have hgAt : ContinuousAt g z := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hdiff : ContinuousAt (fun y => f y - g y) z := hfAt.sub hgAt
  have hpos : {y | 0 < f y - g y} ∈ 𝓝 z :=
    hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hz) hpos)
  have hballU : Metric.ball z r ⊆ U := by
    intro y hy
    exact (hball hy).1
  have hballPos : ∀ y ∈ Metric.ball z r, g y < f y := by
    intro y hy
    exact sub_pos.mp (hball hy).2
  have hfalse : ∀ᵐ y ∂volume.restrict (Metric.ball z r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hballU) hfg,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hle hy
    exact (not_le_of_gt (hballPos y hy)) hle
  have hzero : volume (Metric.ball z r) = 0 := by
    have hzeroUniv : (volume.restrict (Metric.ball z r)) Set.univ = 0 := by
      simpa using (ae_iff.mp hfalse)
    simpa using hzeroUniv
  exact ((Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hr⟩).ne' hzero)

private theorem rn157_continuous_le_on_closure
    {α : Type*} [PseudoMetricSpace α]
    {U K : Set α} {f g : α → ℝ}
    (hclosure : closure U = K) (hUK : U ⊆ K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hbound : ∀ z ∈ U, f z ≤ g z) :
    ∀ z ∈ K, f z ≤ g z := by
  intro z hz
  by_contra hnot
  have hstrict : g z < f z := lt_of_not_ge hnot
  have hdiff : ContinuousWithinAt (fun y => f y - g y) K z :=
    (hf z hz).sub (hg z hz)
  have hpos : ∀ᶠ y in 𝓝[K] z, 0 < f y - g y :=
    hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))
  have hzcl : z ∈ closure U := by rw [hclosure]; exact hz
  obtain ⟨V, hV, hVK⟩ :=
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpos)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨y, hyBall, hyU⟩ :=
    (mem_closure_iff.mp hzcl) (Metric.ball z r) Metric.isOpen_ball
      (Metric.mem_ball_self hr)
  have hypos : 0 < f y - g y := hVK ⟨hball hyBall, hUK hyU⟩
  have hystrict : g y < f y := sub_pos.mp hypos
  exact (not_lt_of_ge (hbound y hyU)) hystrict

private theorem rn159_dd2_boundary_sup_control
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) :
    ∃ K : ℝ,
      K = sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) ''
        ((frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a}))) ∧
      0 ≤ K ∧
      ∀ z ∈ (frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a}),
        |F.toFun z - G.toFun z| ≤ K := by
  let bdry : Set (PParabolic.Space n × ℝ) :=
    (frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a})
  let cylinder : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (a + H)
  have hcompact : IsCompact cylinder := by
    dsimp [cylinder]
    exact hDb.isCompact_closure.prod (isCompact_Icc (a := a) (b := a + H))
  have hsubset : bdry ⊆ cylinder := by
    intro z hz
    rcases z with ⟨x,t⟩
    dsimp [bdry, cylinder] at hz ⊢
    rcases hz with hz | hz
    · rcases hz with ⟨hx,ht⟩
      exact ⟨frontier_subset_closure hx,ht⟩
    · rcases hz with ⟨hx,ht⟩
      simp only [Set.mem_singleton_iff] at ht
      subst t
      exact ⟨hx, ⟨le_rfl, le_add_of_nonneg_right hH.le⟩⟩
  have hFcont : ContinuousOn F.toFun cylinder := F.smooth.continuousOn.mono F.contains
  have hGcont : ContinuousOn G.toFun cylinder := G.smooth.continuousOn.mono G.contains
  obtain ⟨CF,hCF⟩ := hcompact.exists_bound_of_continuousOn hFcont.norm
  obtain ⟨CG,hCG⟩ := hcompact.exists_bound_of_continuousOn hGcont.norm
  let K := sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' bdry)
  have himageBound : BddAbove
      ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' bdry) := by
    refine ⟨CF + CG, ?_⟩
    rintro y ⟨z,hz,rfl⟩
    have hzc := hsubset hz
    have hFbound : |F.toFun z| ≤ CF := by
      simpa only [Real.norm_eq_abs, abs_abs] using hCF z hzc
    have hGbound : |G.toFun z| ≤ CG := by
      simpa only [Real.norm_eq_abs, abs_abs] using hCG z hzc
    calc
      |F.toFun z - G.toFun z| ≤ |F.toFun z - 0| + |0 - G.toFun z| :=
        abs_sub_le (F.toFun z) 0 (G.toFun z)
      _ = |F.toFun z| + |G.toFun z| := by simp
      _ ≤ CF + CG := add_le_add hFbound hGbound
  have hKnonneg : 0 ≤ K := by
    by_cases hne :
        ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' bdry).Nonempty
    · obtain ⟨r,hr⟩ := hne
      rcases hr with ⟨z,hz,rfl⟩
      exact (abs_nonneg _).trans (le_csSup himageBound ⟨z,hz,rfl⟩)
    · have hempty :
          ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' bdry) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      simp [K, hempty]
  refine ⟨K, ?_, hKnonneg, ?_⟩
  · rfl
  · intro z hz
    exact le_csSup himageBound ⟨z,hz,rfl⟩

private theorem rn159_ae_eq_product_of_sections
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = g (x,t)) :
    f =ᵐ[μ.prod ν] g := by
  let F := hf.mk f
  let G := hg.mk g
  have hfF : f =ᵐ[μ.prod ν] F := hf.ae_eq_mk
  have hgG : g =ᵐ[μ.prod ν] G := hg.ae_eq_mk
  have hFs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = F (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfF
  have hGs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, g (x,t) = G (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hgG
  have hm1 : MeasurableSet {y : α × β | F y ≤ G y} :=
    measurableSet_le hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable
  have hm2 : MeasurableSet {y : α × β | G y ≤ F y} :=
    measurableSet_le hg.stronglyMeasurable_mk.measurable hf.stronglyMeasurable_mk.measurable
  have hm : MeasurableSet {y : α × β | F y = G y} := by
    convert hm1.inter hm2 using 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, le_antisymm_iff]
  have hFGs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, F (x,t) = G (x,t) := by
    filter_upwards [hsec,hFs,hGs] with t ht hft hgt
    filter_upwards [ht,hft,hgt] with x hx hfx hgx
    rw [← hfx, ← hgx]
    exact hx
  have hFG : ∀ᵐ y ∂μ.prod ν, F y = G y :=
    (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hFGs)
  filter_upwards [hFG,hfF,hgG] with y hy hfy hgy
  rw [hfy,hgy]
  exact hy

private theorem rn159_source_contraction
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)))
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith : 0 < (b-a)+1) F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith : 0 < (b-a)+1) G)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a+((b-a)+1))) u)
    (hv : PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a+((b-a)+1))) v)
    (huSection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+1)),
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => S₁.path.interior t x + F.toFun (x,t.val)))
    (hvSection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+1)),
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => S₂.path.interior t x + G.toFun (x,t.val))) :
    ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (a+((b-a)+1))),
      |u z - v z| ≤
        sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) ''
          PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a+((b-a)+1))) := by
  classical
  let H : ℝ := (b-a)+1
  let T : ℝ := a+H
  let Pδ : Set (PParabolic.Space n × ℝ) := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a T
  have hH : 0 < H := by dsimp [H]; linarith [hab]
  have hcontrol := rn159_dd2_boundary_sup_control hDb hH F G
  obtain ⟨K,hKeq,_hKnonneg,hKbound⟩ := hcontrol
  have hBoundarySet :
      (frontier D ×ˢ Icc a (a+H)) ∪ (closure D ×ˢ {a}) = Pδ := by
    dsimp [Pδ,PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary,T]
    rw [Set.union_comm]
  have hKsource : K =
      sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' Pδ) := by
    calc
      K = sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) ''
          ((frontier D ×ˢ Icc a (a+H)) ∪ (closure D ×ˢ {a}))) := hKeq
      _ = _ := by rw [hBoundarySet]
  have hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), ∀ x ∈ frontier D,
      F.toFun (x,t.val) ≤ G.toFun (x,t.val) + K := by
    intro t x hx
    have habs := hKbound (x,t.val) (Or.inl ⟨hx,t.property⟩)
    linarith [le_abs_self (F.toFun (x,t.val) - G.toFun (x,t.val)), habs]
  have hinitial : ∀ x ∈ D, F.toFun (x,a) ≤ G.toFun (x,a) + K := by
    intro x hx
    have habs := hKbound (x,a) (Or.inr ⟨subset_closure hx, by simp⟩)
    linarith [le_abs_self (F.toFun (x,a) - G.toFun (x,a)), habs]
  obtain ⟨U,V,hUsm,hVsm,hUrep,hVrep,_hOrder,hess⟩ :=
    PParabolic.energySolution_order hn p hD hDb hH S₁ S₂ K hboundary hinitial
  have hessK :
      essSup (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
        ((|U z + F.toFun (z.1,z.2.val) -
          (V z + G.toFun (z.1,z.2.val))| : ℝ) : EReal))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H)) ≤ (K : EReal) := by
    calc
      _ ≤ ((sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) ''
          ((frontier D ×ˢ Icc a (a+H)) ∪ (closure D ×ˢ {a}))) : ℝ) : EReal) := hess
      _ = (K : EReal) := by rw [← hKeq]
  have hAbsAE : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H),
      ((|U z + F.toFun (z.1,z.2.val) -
        (V z + G.toFun (z.1,z.2.val))| : ℝ) : EReal) ≤ (K : EReal) := by
    have hae := ae_le_essSup
      (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H))
      (f := fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
        ((|U z + F.toFun (z.1,z.2.val) -
          (V z + G.toFun (z.1,z.2.val))| : ℝ) : EReal))
    filter_upwards [hae] with z hz
    exact hz.trans hessK
  have huCyl : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H)) := by
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H) =
        volume.restrict (D ×ˢ Ioo a (a+H)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hu.1.1
  have hvCyl : AEStronglyMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H)) := by
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H) =
        volume.restrict (D ×ˢ Ioo a (a+H)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hv.1.1
  have huMap : AEStronglyMeasurable u
      (Measure.map (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := a) (T := a+H))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H))) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    exact huCyl
  have hvMap : AEStronglyMeasurable v
      (Measure.map (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := a) (T := a+H))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H))) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    exact hvCyl
  have huST : AEStronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) => u (z.1,z.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H)) := by
    change AEStronglyMeasurable (u ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := a) (T := a+H)) _
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) a (a+H)).aestronglyMeasurable_map_iff.mp huMap
  have hvST : AEStronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) => v (z.1,z.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H)) := by
    change AEStronglyMeasurable (v ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := a) (T := a+H)) _
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) a (a+H)).aestronglyMeasurable_map_iff.mp hvMap
  have hFsub : D ×ˢ Ioo a (a+H) ⊆ F.neighborhood := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact F.contains ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
  have hGsub : D ×ˢ Ioo a (a+H) ⊆ G.neighborhood := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact G.contains ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
  have hFraw : AEStronglyMeasurable F.toFun
      (volume.restrict (D ×ˢ Ioo a (a+H))) :=
    (F.smooth.continuousOn.mono hFsub).aestronglyMeasurable
      (hD.measurableSet.prod measurableSet_Ioo)
  have hGraw : AEStronglyMeasurable G.toFun
      (volume.restrict (D ×ˢ Ioo a (a+H))) :=
    (G.smooth.continuousOn.mono hGsub).aestronglyMeasurable
      (hD.measurableSet.prod measurableSet_Ioo)
  have hFmap : AEStronglyMeasurable F.toFun
      (Measure.map (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := a) (T := a+H))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H))) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H) =
        volume.restrict (D ×ˢ Ioo a (a+H)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hFraw
  have hGmap : AEStronglyMeasurable G.toFun
      (Measure.map (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := a) (T := a+H))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H))) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H) =
        volume.restrict (D ×ˢ Ioo a (a+H)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hGraw
  have hFsm : AEStronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) => F.toFun (z.1,z.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H)) := by
    change AEStronglyMeasurable (F.toFun ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := a) (T := a+H)) _
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) a (a+H)).aestronglyMeasurable_map_iff.mp hFmap
  have hGsm : AEStronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) => G.toFun (z.1,z.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H)) := by
    change AEStronglyMeasurable (G.toFun ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := a) (T := a+H)) _
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) a (a+H)).aestronglyMeasurable_map_iff.mp hGmap
  have hUplusF : AEStronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) => U z + F.toFun (z.1,z.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H)) := hUsm.aestronglyMeasurable.add hFsm
  have hVplusG : AEStronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) => V z + G.toFun (z.1,z.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H)) := hVsm.aestronglyMeasurable.add hGsm
  have hEqUSec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (x,t.val) = U (x,t) + F.toFun (x,t.val) := by
    filter_upwards [huSection,hUrep] with t hsource hpath
    filter_upwards [hsource,hpath] with x hsource hpath
    calc
      u (x,t.val) = S₁.path.interior t x + F.toFun (x,t.val) := hsource
      _ = U (x,t) + F.toFun (x,t.val) := by rw [hpath]
  have hEqVSec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      v (x,t.val) = V (x,t) + G.toFun (x,t.val) := by
    filter_upwards [hvSection,hVrep] with t hsource hpath
    filter_upwards [hsource,hpath] with x hsource hpath
    calc
      v (x,t.val) = S₂.path.interior t x + G.toFun (x,t.val) := hsource
      _ = V (x,t) + G.toFun (x,t.val) := by rw [hpath]
  have hEqU := rn159_ae_eq_product_of_sections
    (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))
    (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) => u (z.1,z.2.val))
    (fun z => U z + F.toFun (z.1,z.2.val)) huST hUplusF hEqUSec
  have hEqV := rn159_ae_eq_product_of_sections
    (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))
    (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a+H) => v (z.1,z.2.val))
    (fun z => V z + G.toFun (z.1,z.2.val)) hvST hVplusG hEqVSec
  have hRawAE : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a+H),
      ((|u (z.1,z.2.val) - v (z.1,z.2.val)| : ℝ) : EReal) ≤ (K : EReal) := by
    filter_upwards [hAbsAE,hEqU,hEqV] with z habs huEq hvEq
    have hEq : |u (z.1,z.2.val) - v (z.1,z.2.val)| =
        |U z + F.toFun (z.1,z.2.val) -
          (V z + G.toFun (z.1,z.2.val))| := by rw [huEq,hvEq]
    rw [hEq]
    exact habs
  have hRawCyl : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H),
      ((|u z - v z| : ℝ) : EReal) ≤ (K : EReal) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := D) (b := a) (T := a+H)).mp hRawAE
  have hRawVol : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (a+H)),
      ((|u z - v z| : ℝ) : EReal) ≤ (K : EReal) := by
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H) =
        volume.restrict (D ×ˢ Ioo a (a+H)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [← hmeasure]
    exact hRawCyl
  have hcast : (K : EReal) =
      ((sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' Pδ) : ℝ) : EReal) :=
    congrArg (fun r : ℝ => (r : EReal)) hKsource
  filter_upwards [hRawVol] with z hz
  have hz' : ((|u z - v z| : ℝ) : EReal) ≤
      ((sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' Pδ) : ℝ) : EReal) := by
    rw [← hcast]
    exact hz
  exact EReal.coe_le_coe_iff.mp hz'

private theorem rn157_continuousMap_uniform_limit
    {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (V : ℕ → C(α, ℝ))
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j k, J ≤ j → J ≤ k → ∀ x : α, |V j x - V k x| < ε) :
    ∃ VLimit : C(α, ℝ),
      Tendsto V atTop (𝓝 VLimit) ∧
      TendstoUniformlyOn (fun j x => V j x) VLimit atTop Set.univ := by
  have hVCauchy : CauchySeq V := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := hCauchy (ε / 2) (by linarith)
    refine ⟨J, ?_⟩
    intro j hj k hk
    have hnorm : ‖V j - V k‖ ≤ ε / 2 :=
      (ContinuousMap.norm_le (V j - V k) (by linarith)).2 (by
        intro x
        rw [Real.norm_eq_abs]
        exact (hJ j k hj hk x).le)
    calc
      dist (V j) (V k) = ‖V j - V k‖ := by rw [dist_eq_norm]
      _ ≤ ε / 2 := hnorm
      _ < ε := by linarith
  obtain ⟨VLimit, hVLimit⟩ := cauchySeq_tendsto_of_complete hVCauchy
  have hUniform : TendstoUniformlyOn (fun j x => V j x) VLimit atTop Set.univ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hevent := (Metric.tendsto_nhds.mp hVLimit) ε hε
    filter_upwards [hevent] with j hj
    intro x hx
    rw [Real.dist_eq]
    have hdist : dist VLimit (V j) < ε := by
      simpa only [dist_comm] using hj
    have hcoe : ‖VLimit x - V j x‖ ≤ dist VLimit (V j) := by
      calc
        ‖VLimit x - V j x‖ = ‖(VLimit - V j) x‖ := by simp
        _ ≤ ‖VLimit - V j‖ := ContinuousMap.norm_coe_le_norm (VLimit - V j) x
        _ = dist VLimit (V j) := by rw [dist_eq_norm]
    calc
      |VLimit x - V j x| = ‖VLimit x - V j x‖ := by rw [Real.norm_eq_abs]
      _ ≤ dist VLimit (V j) := hcoe
      _ < ε := hdist
  exact ⟨VLimit, hVLimit, hUniform⟩


/-- Assuming `hDD41DD2` gives smooth lifts, weak solutions, and boundary comparison bounds,
`hLiftCauchySource` gives a uniform Cauchy bound for the lifts, and
`hRepresentatives` gives continuous representatives with matching boundary values.
Then the representatives are uniformly Cauchy on the closed cylinder and converge
uniformly to a continuous limit with boundary data `f`. -/
private theorem rn159_transfer_from_ae_bound
    {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (f : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b} → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b - a) + 1)))
    (G : ℕ → PParabolic.Space n × ℝ → ℝ) (e : PParabolic.Space n × ℝ → ℝ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hDD41DD2 :
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧
      (∀ j, PParabolic.IsWeakSolution p
        (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b - a) + 1))) (u j)) ∧
      (∀ j z, (F j).toFun z = G j z) ∧
      TendstoUniformlyOn G e atTop
        (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b - a) + 1))) ∧
      (∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}, e z = f z) ∧
      (∀ j k, ∀ᵐ z ∂volume.restrict
        (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b - a) + 1))),
        |u j z - u k z| ≤
          sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
            PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b - a) + 1)))))
    (hLiftCauchySource : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j k, J ≤ j → J ≤ k → ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a
        (a + ((b - a) + 1)),
        |(F j).toFun z - (F k).toFun z| < ε)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hRepresentatives :
      ∀ j, ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        v j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b)] u j ∧
        (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, v j z = (F j).toFun z)) :
    (∀ j, ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b)) ∧
      (∀ j k z, z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b →
        |v j z - v k z| ≤
          sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
            PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b - a) + 1)))) ∧
      (∀ j k, ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
        |v j z - v k z| ≤
          sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
            PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b - a) + 1)))) ∧
      (∀ j k, essSup (fun z : PParabolic.Space n × ℝ =>
          ((|u j z - u k z| : ℝ) : EReal))
          (volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b - a) + 1)))) ≤
        ((sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
          PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b - a) + 1))) : ℝ) : EReal)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j k, J ≤ j → J ≤ k →
        ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b - a) + 1)),
          |(F j).toFun z - (F k).toFun z| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j k, J ≤ j → J ≤ k →
        ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
          |v j z - v k z| < ε) ∧
      (∃ vLimit : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn vLimit (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        TendstoUniformlyOn v vLimit atTop (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        ∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b},
          vLimit z = f z) := by
  classical
  let T : ℝ := a + ((b - a) + 1)
  let P : Set (PParabolic.Space n × ℝ) := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b
  let Pδ : Set (PParabolic.Space n × ℝ) := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a T
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b
  let Uδ : Set (PParabolic.Space n × ℝ) := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a T
  let K : Set (PParabolic.Space n × ℝ) := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b
  have hbT : b < T := by dsimp [T]; nlinarith [hab]
  have hUopen : IsOpen U := hD.prod isOpen_Ioo
  have hUK : U ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
  have hUδ : U ⊆ Uδ := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx, ⟨ht.1, lt_trans ht.2 hbT⟩⟩
  have hclosure : closure U = K := by
    dsimp [U, K, PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior, PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hPsubK : P ⊆ K := by
    intro z hz
    rcases hz with hz | hz
    · rcases hz with ⟨hx, ht⟩
      simp only [mem_singleton_iff] at ht
      refine ⟨hx, ?_⟩
      rw [ht]
      exact ⟨le_rfl, hab.le⟩
    · rcases hz with ⟨hx, ht⟩
      exact ⟨frontier_subset_closure hx, ht⟩
  have hPsubPδ : P ⊆ Pδ := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · rcases hz with ⟨hx, ht⟩
      exact Or.inr ⟨hx, ⟨ht.1, le_trans ht.2 hbT.le⟩⟩
  rcases hDD41DD2 with ⟨_hGsmooth, _hWeak, hFtoG, hUniform, heBoundary, hSourceBound⟩
  have hUniformLift : TendstoUniformlyOn
      (fun j z => (F j).toFun z) e atTop Pδ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hUniform) ε hε)
    refine Filter.eventually_atTop.2 ⟨J, ?_⟩
    intro j hj z hz
    have h := hJ j hj z hz
    rw [← hFtoG j z] at h
    exact h
  have hLiftCauchy := hLiftCauchySource
  have hAErep : ∀ j k, ∀ᵐ z ∂volume.restrict U,
      |v j z - v k z| ≤
        sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) '' Pδ) := by
    intro j k
    have hsource := hSourceBound j k
    have hsource' := ae_mono (Measure.restrict_mono_set volume hUδ) hsource
    have hjrep := (hRepresentatives j).2.1
    have hkrep := (hRepresentatives k).2.1
    filter_upwards [hsource', hjrep, hkrep] with z hbound hj hk
    rw [hj, hk]
    exact hbound
  have hpointOpen : ∀ j k z, z ∈ U →
      |v j z - v k z| ≤
        sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) '' Pδ) := by
    intro j k z hz
    have hbound :
        (fun y => |v j y - v k y|) ≤ᵐ[volume.restrict U]
          (fun _ => sSup ((fun z : PParabolic.Space n × ℝ =>
            |(F j).toFun z - (F k).toFun z|) '' Pδ)) := by
      filter_upwards [hAErep j k] with y hy
      exact hy
    have hcontj := (hRepresentatives j).1
    have hcontk := (hRepresentatives k).1
    exact rn157_continuous_le_of_ae_on_open U hUopen
      (fun y => |v j y - v k y|)
      (fun _ => sSup ((fun z : PParabolic.Space n × ℝ =>
        |(F j).toFun z - (F k).toFun z|) '' Pδ))
      ((continuous_abs.comp_continuousOn (hcontj.sub hcontk)).mono hUK)
      continuousOn_const hbound z hz
  have hpointClosed : ∀ j k z, z ∈ K →
      |v j z - v k z| ≤
        sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) '' Pδ) := by
    intro j k z hz
    exact rn157_continuous_le_on_closure hclosure hUK
      ((continuous_abs.comp_continuousOn
        ((hRepresentatives j).1.sub (hRepresentatives k).1)))
      continuousOn_const (hpointOpen j k)
      z hz
  have hRepCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j k, J ≤ j → J ≤ k → ∀ z ∈ K,
        |v j z - v k z| < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := hLiftCauchy (ε / 2) (by linarith)
    refine ⟨J, ?_⟩
    intro j k hj hk z hz
    have hsup : sSup ((fun y : PParabolic.Space n × ℝ =>
        |(F j).toFun y - (F k).toFun y|) '' Pδ) ≤ ε / 2 := by
      by_cases hne : Pδ.Nonempty
      · apply csSup_le
        · rcases hne with ⟨y, hy⟩
          exact ⟨|(F j).toFun y - (F k).toFun y|, ⟨y, hy, rfl⟩⟩
        · rintro _ ⟨y, hy, rfl⟩
          exact (hJ j k hj hk y hy).le
      · have hPδ : Pδ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simpa [hPδ] using (show (0 : ℝ) ≤ ε / 2 by positivity)
    exact (hpointClosed j k z hz).trans_lt (by linarith)
  have hKcompact : IsCompact K := by
    dsimp [K, PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder]
    exact hDb.isCompact_closure.prod isCompact_Icc
  let V : ℕ → C(K, ℝ) := fun j =>
    ⟨fun z => v j z,
      (continuousOn_iff_continuous_domRestrict.mp
        (hRepresentatives j).1)⟩
  have hRepCauchy' : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j k, J ≤ j → J ≤ k → ∀ z : K, |V j z - V k z| < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := hRepCauchy ε hε
    refine ⟨J, ?_⟩
    intro j k hj hk z
    exact hJ j k hj hk z.val z.property
  obtain ⟨vLimitMap, hvLimitMap, hvMapUniform⟩ :=
    @rn157_continuousMap_uniform_limit K _
      (isCompact_iff_compactSpace.mp hKcompact) V hRepCauchy'
  let vLimit : PParabolic.Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ K then vLimitMap ⟨z, hz⟩ else 0
  have hvLimitCont : ContinuousOn vLimit K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hlocal : K.domRestrict vLimit = vLimitMap := by
      funext y
      change vLimit y.val = vLimitMap y
      simp [vLimit, y.property]
    exact hlocal ▸ vLimitMap.continuous
  have hvLimitUniform : TendstoUniformlyOn
      v vLimit atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hvMapUniform) ε hε)
    refine Filter.eventually_atTop.2 ⟨J, ?_⟩
    intro j hj z hz
    have h := hJ j hj ⟨z, hz⟩ (Set.mem_univ _)
    have hlimEval : vLimit z = vLimitMap ⟨z, hz⟩ := by simp [vLimit, hz]
    have hVEval : V j ⟨z, hz⟩ = v j z := rfl
    rw [hlimEval, ← hVEval]
    exact h
  have hvLimitBoundary : ∀ z : {z : PParabolic.Space n × ℝ // z ∈ P},
      vLimit z = f z := by
    intro z
    have hzK : z.val ∈ K := hPsubK z.property
    have hvpoint : Tendsto
        (fun j => v j z.val)
        atTop (𝓝 (vLimit z.val)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hvLimitUniform) ε hε)
      refine Filter.eventually_atTop.2 ⟨J, ?_⟩
      intro j hj
      have h := hJ j hj z.val hzK
      simpa only [Real.dist_eq, abs_sub_comm] using h
    have hFpoint : Tendsto
        (fun j => (F j).toFun z.val) atTop (𝓝 (e z.val)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hUniformLift) ε hε)
      refine Filter.eventually_atTop.2 ⟨J, ?_⟩
      intro j hj
      have h := hJ j hj z.val (hPsubPδ z.property)
      simpa only [Real.dist_eq, abs_sub_comm] using h
    have hSeq : (fun j => v j z.val) =
        (fun j => (F j).toFun z.val) := by
      funext j
      exact (hRepresentatives j).2.2 z.val z.property
    have hLimit : vLimit z.val = e z.val :=
      tendsto_nhds_unique (hSeq ▸ hvpoint) hFpoint
    calc
      vLimit z = vLimit z.val := rfl
      _ = e z.val := hLimit
      _ = f z := heBoundary z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hRepresentatives j).1
  · intro j k z hz
    exact hpointOpen j k z hz
  · intro j k z hz
    exact hpointClosed j k z hz
  · intro j k
    have hAEreal : ∀ᵐ z ∂volume.restrict Uδ,
        ((|u j z - u k z| : ℝ) : EReal) ≤
          ((sSup ((fun z : PParabolic.Space n × ℝ =>
            |(F j).toFun z - (F k).toFun z|) '' Pδ) : ℝ) : EReal) := by
      filter_upwards [hSourceBound j k] with z hz
      exact EReal.coe_le_coe_iff.mpr hz
    exact essSup_le_of_ae_le _ hAEreal
  · exact hLiftCauchy
  · exact hRepCauchy
  · exact ⟨vLimit, hvLimitCont, hvLimitUniform, hvLimitBoundary⟩

/- Assuming `hDD12` gives a unique energy solution for each smooth boundary lift, the uniform-limit estimates apply to the corresponding solution paths and continuous representatives. -/
private theorem rn157p4_finish
    {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (f : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b} → ℝ)
    (e : PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)))
    (heBoundary : ∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}, e z = f z)
    (hGsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j))
    (hFtoG : ∀ j, (F j).toFun = G j)
    (hUniform : TendstoUniformlyOn G e atTop
      (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))))
    (hLiftCauchySource : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j k, J ≤ j → J ≤ k → ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a
        (a + ((b-a)+1)),
        |(F j).toFun z - (F k).toFun z| < ε)
    (hDD12 : ∀ j, ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
      ∀ S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
        S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1))] S.correction ∧
          S'.path = S.path) :
    (∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
      ∃ u v w : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ uLimit : PParabolic.Space n × ℝ → ℝ,
        (∀ j,
          PParabolic.IsWeakSolution p (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) (u j) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
          ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
          v j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] (u j) ∧
          (∀ q : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
            q =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] (u j) →
            ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v j z = q z) ∧
          (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w j z = (F j).toFun z) ∧
          ContinuousOn (w j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
          (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
            z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w j z = v j z)) ∧
        (∀ j k, essSup (fun z : PParabolic.Space n × ℝ =>
            ((|u j z - u k z| : ℝ) : EReal))
            (volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))) ≤
          ((sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
            PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))) : ℝ) : EReal)) ∧
        (∀ j k z, z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b →
          |w j z - w k z| ≤
            sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
              PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)))) ∧
        (∀ j k z, z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b →
          |w j z - w k z| ≤
            sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
              PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j k, J ≤ j → J ≤ k →
          ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)),
            |(F j).toFun z - (F k).toFun z| < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j k, J ≤ j → J ≤ k →
          ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b, |w j z - w k z| < ε) ∧
        ContinuousOn uLimit (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        TendstoUniformlyOn w uLimit atTop (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        (∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}, uLimit z = f z) ∧
        (∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j)),
          S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1))] (S j).correction ∧
            S'.path = (S j).path) ∧
        (∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j)),
          ∃ u₀ v₀ w₀ : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSolution p
              (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) u₀ ∧
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
              (fun x => u₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                fun x => S'.path.interior t x + (F j).toFun (x,t.val)) ∧
            ContinuousOn v₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
            v₀ =ᵐ[volume.restrict
              (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ ∧
            (∀ q : PParabolic.Space n × ℝ → ℝ,
              ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
              q =ᵐ[volume.restrict
                (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ →
              ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v₀ z = q z) ∧
            (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w₀ z = (F j).toFun z) ∧
            ContinuousOn w₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
            (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
              z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w₀ z = v₀ z))) := by
  classical
  let S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb
      (by linarith [hab]) (F j) := fun j => Classical.choose (hDD12 j)
  have hDD12chosen : ∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb
      (by linarith [hab]) (F j)),
      S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1))]
        (S j).correction ∧ S'.path = (S j).path := by
    intro j S'
    exact Classical.choose_spec (hDD12 j) S'
  have hSolutionUnique : ∀ j
      (S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j)),
      S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1))] (S j).correction ∧
        S'.path = (S j).path := hDD12chosen
  have hRep : ∀ j, ∃ u₀ v₀ w₀ : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) u₀ ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
        (fun x => u₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
      ContinuousOn v₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
      v₀ =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ ∧
      (∀ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
        q =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ →
        ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v₀ z = q z) ∧
      (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w₀ z = (F j).toFun z) ∧
      ContinuousOn w₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
      (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
        z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w₀ z = v₀ z) := by
    intro j
    let hR := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd42_representatives hn p lo hi hnondeg hfaces D hDbox hD hDb
      a b 1 hab (by norm_num) (F j) (S j)
    rcases hR with ⟨u₀,v₀,w₀,hweak,hsection,hvcont,hvae,hunique,
      _hboundaryLimit,hwcont,hwinside,hwboundary,_htop⟩
    exact ⟨u₀,v₀,w₀,hweak,hsection,hvcont,hvae,hunique,hwboundary,hwcont,hwinside⟩
  have hRepAll : ∀ j
      (S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j)),
      ∃ u₀ v₀ w₀ : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSolution p
          (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) u₀ ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
          (fun x => u₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => S'.path.interior t x + (F j).toFun (x,t.val)) ∧
        ContinuousOn v₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
        v₀ =ᵐ[volume.restrict
          (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ ∧
        (∀ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
          q =ᵐ[volume.restrict
            (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ →
          ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v₀ z = q z) ∧
        (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w₀ z = (F j).toFun z) ∧
        ContinuousOn w₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
          z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w₀ z = v₀ z) := by
    intro j S'
    let hR := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd42_representatives hn p lo hi hnondeg hfaces D hDbox hD hDb
      a b 1 hab (by norm_num) (F j) S'
    rcases hR with ⟨u₀,v₀,w₀,hweak,hsection,hvcont,hvae,hunique,
      _hboundaryLimit,hwcont,hwinside,hwboundary,_htop⟩
    exact ⟨u₀,v₀,w₀,hweak,hsection,hvcont,hvae,hunique,hwboundary,hwcont,hwinside⟩
  let u : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (hRep j)
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (Classical.choose_spec (hRep j))
  let w : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hRep j)))
  have hSelected : ∀ j,
      PParabolic.IsWeakSolution p (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) (u j) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
      ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
      v j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] (u j) ∧
      (∀ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
        q =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] (u j) →
        ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v j z = q z) ∧
      (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w j z = (F j).toFun z) ∧
      ContinuousOn (w j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
      (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
        z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w j z = v j z) := by
    intro j
    let h1 := Classical.choose_spec (hRep j)
    let h2 := Classical.choose_spec h1
    have h3 := Classical.choose_spec h2
    simpa only [u,v,w] using h3
  have hRepData : ∀ j, ContinuousOn (w j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
      (w j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b)] u j) ∧
      (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w j z = (F j).toFun z) := by
    intro j
    obtain ⟨hweak,hsection,hvcont,hvae,_hunique,hwboundary,hwcont,hwinside⟩ := hSelected j
    have hu0ext : PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b ⊆
        PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) := by
      intro z hz
      rcases z with ⟨x,t⟩
      dsimp [PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior,PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior] at hz ⊢
      constructor
      · exact hz.1
      · have hbt : b < a + ((b-a)+1) := by linarith [hab]
        exact ⟨hz.2.1, lt_trans hz.2.2 hbt⟩
    have hu0C : PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b ⊆ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b := by
      intro z hz
      rcases z with ⟨x,t⟩
      dsimp [PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior,PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder] at hz ⊢
      exact ⟨subset_closure hz.1, ⟨hz.2.1.le,hz.2.2.le⟩⟩
    have hwv : w j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b)] v j := by
      filter_upwards [ae_restrict_mem
        ((hD.prod isOpen_Ioo).measurableSet)] with z hz
      exact hwinside z (hu0C hz) (hu0ext hz)
    have hvu : v j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b)] u j :=
      ae_mono (Measure.restrict_mono_set volume hu0ext) hvae
    have hwu : w j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b)] u j := hwv.trans hvu
    refine ⟨hwcont, hwu, hwboundary⟩
  have hSourceBound : ∀ j k, ∀ᵐ z ∂volume.restrict
      (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))),
      |u j z - u k z| ≤
        sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
          PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))) := by
    intro j k
    obtain ⟨hweakj,hsectionj,_,_,_,_,_,_⟩ := hSelected j
    obtain ⟨hweakk,hsectionk,_,_,_,_,_,_⟩ := hSelected k
    have hbound := rn159_source_contraction hn p hD hDb a b hab
      (F j) (F k) (S j) (S k) (u j) (u k) hweakj hweakk hsectionj hsectionk
    simpa only [u, PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior] using hbound
  have hweakActual : ∀ j, PParabolic.IsWeakSolution p
      (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) (u j) :=
    fun j => (hSelected j).1
  have hDD41DD2Actual :
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧
      (∀ j, PParabolic.IsWeakSolution p
        (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) (u j)) ∧
      (∀ j z, (F j).toFun z = G j z) ∧
      TendstoUniformlyOn G e atTop
        (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))) ∧
      (∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}, e z = f z) ∧
      (∀ j k, ∀ᵐ z ∂volume.restrict
        (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))),
        |u j z - u k z| ≤
          sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
            PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)))) :=
    ⟨hGsmooth,hweakActual,(fun j z => congrFun (hFtoG j) z),
      hUniform,heBoundary,hSourceBound⟩
  have hTransfer := rn159_transfer_from_ae_bound hn p D hD hDb a b hab
    f F G e u hDD41DD2Actual hLiftCauchySource w hRepData
  rcases hTransfer with ⟨_hcont,hpointOpen,hpoint,hess,hLiftCauchy,hRepCauchy,
    uLimit,hLimitCont,hLimitUniform,hLimitBoundary⟩
  refine ⟨S,u,v,w,uLimit,hSelected,hess,hpointOpen,hpoint,hLiftCauchy,
    hRepCauchy,hLimitCont,hLimitUniform,hLimitBoundary,hSolutionUnique,hRepAll⟩


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd42_parent_uniform_boundary_convergence
    {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (f : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b} → ℝ)
    (hf : Continuous f) :
    ∃ e : PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)),
      Continuous e ∧
      (∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}, e z = f z) ∧
      ∃ hGsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j),
      (∀ j, (F j).toFun = G j) ∧
      TendstoUniformlyOn G e atTop (closure D ×ˢ Icc a (b + 1)) ∧
      TendstoUniformlyOn G e atTop
        (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))) ∧
      (∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
      ∃ u v w : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ uLimit : PParabolic.Space n × ℝ → ℝ,
        (∀ j,
          PParabolic.IsWeakSolution p (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) (u j) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
          ContinuousOn (v j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
          v j =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] (u j) ∧
          (∀ q : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
            q =ᵐ[volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] (u j) →
            ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v j z = q z) ∧
          (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w j z = (F j).toFun z) ∧
          ContinuousOn (w j) (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
          (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
            z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w j z = v j z)) ∧
        (∀ j k, essSup (fun z : PParabolic.Space n × ℝ =>
            ((|u j z - u k z| : ℝ) : EReal))
            (volume.restrict (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))) ≤
          ((sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
            PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))) : ℝ) : EReal)) ∧
        (∀ j k z, z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Interior D a b →
          |w j z - w k z| ≤
            sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
              PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)))) ∧
        (∀ j k z, z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b →
          |w j z - w k z| ≤
            sSup ((fun z : PParabolic.Space n × ℝ => |(F j).toFun z - (F k).toFun z|) ''
              PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j k, J ≤ j → J ≤ k →
          ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)),
            |(F j).toFun z - (F k).toFun z| < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j k, J ≤ j → J ≤ k →
          ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b, |w j z - w k z| < ε) ∧
        ContinuousOn uLimit (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        TendstoUniformlyOn w uLimit atTop (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
        (∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}, uLimit z = f z) ∧
        (∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j)),
          S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1))] (S j).correction ∧
            S'.path = (S j).path) ∧
        (∀ j (S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j)),
          ∃ u₀ v₀ w₀ : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSolution p
              (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) u₀ ∧
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
              (fun x => u₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                fun x => S'.path.interior t x + (F j).toFun (x,t.val)) ∧
            ContinuousOn v₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) ∧
            v₀ =ᵐ[volume.restrict
              (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ ∧
            (∀ q : PParabolic.Space n × ℝ → ℝ,
              ContinuousOn q (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1))) →
              q =ᵐ[volume.restrict
                (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)))] u₀ →
              ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)), v₀ z = q z) ∧
            (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b, w₀ z = (F j).toFun z) ∧
            ContinuousOn w₀ (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b) ∧
            (∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ClosedCylinder D a b,
              z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedInterior D a (a + ((b-a)+1)) → w₀ z = v₀ z))) := by
  classical
  obtain ⟨E₀,E₁,e₀,Lcut,G,_hPclosed,_hPcompact,_hKcompact,_hE₀,
    _he₀continuous,he₀Boundary,_heOriginal,_heFrozen,hE₁set,_hLcompact,
    _hKL,_hE₁uniform,hPsubset,hPδK,hGsmooth,hPoint,hUniformWhole⟩ :=
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd41_smooth_approximation D hD hDb a b 1 hab zero_lt_one f hf
  let e : PParabolic.Space n × ℝ → ℝ := E₁
  have heBoundary : ∀ z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b},
      e z = f z := by
    intro z
    have hzK := hPδK (hPsubset z.property)
    exact (hE₁set z hzK).trans (he₀Boundary z)
  have hEnd : a + ((b-a)+1) = b+1 := by ring
  have hBoundarySubset : PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1)) ⊆
      closure D ×ˢ Icc a (b + 1) := by
    intro z hz
    have hz' : z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪
        (frontier D ×ˢ Icc a (b + 1)) := by
      simpa only [PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary, hEnd] using hz
    exact hPδK hz'
  have hUniform : TendstoUniformlyOn G e atTop
      (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a (a + ((b-a)+1))) :=
    hUniformWhole.mono hBoundarySubset
  have hFboundary : ∀ j (z : {z : PParabolic.Space n × ℝ // z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157Boundary D a b}),
      |G j z - f z| ≤ 1 / ((j : ℝ) + 1) := by
    intro j z
    have hzK := hPδK (hPsubset z.property)
    have hE1f : E₁ z = f z := (hE₁set z hzK).trans (he₀Boundary z)
    rw [← hE1f]
    exact hPoint j z hzK
  have hCauchyStage := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd41_linfinity_cauchy hn p hD hDb
    (a := a) (b := b) (δ := 1) hab zero_lt_one f E₁ G hGsmooth hPoint
    hFboundary hUniformWhole
  rcases hCauchyStage with ⟨_hFboundaryLinf,_hUniformLinf,hLinf⟩
  rcases hLinf with
    ⟨_hPδcompact,Δ,hΔ,_L,_hL,_S,_hS,_u,_hClass,_hEndpoint,_hInitial,
      _hContract,hDeltaModulus,_hCauchy,_uLimit,_hLpLimit⟩
  let rn157p5CompactSpace : CompactSpace {z : PParabolic.Space n × ℝ // z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b + 1))} :=
    isCompact_iff_compactSpace.mp _hPδcompact
  let F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)) := fun j =>
    { toFun := G j
      neighborhood := univ
      isOpen := isOpen_univ
      contains := subset_univ _
      smooth := (hGsmooth j).contDiffOn }
  have hFtoG : ∀ j, (F j).toFun = G j := by
    intro j
    rfl
  have hLiftCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j k, J ≤ j → J ≤ k → ∀ z ∈ PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary D a
        (a + ((b-a)+1)),
        |(F j).toFun z - (F k).toFun z| < ε := by
    intro ε hε
    obtain ⟨J,hJ⟩ := hDeltaModulus (ε / 2) (by linarith)
    refine ⟨J,?_⟩
    intro j k hj hk z hz
    have hzStage : z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪
        (frontier D ×ˢ Icc a (b + 1)) := by
      simpa only [PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn157ExtendedBoundary, hEnd] using hz
    let zStage : {z : PParabolic.Space n × ℝ // z ∈
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b + 1))} :=
      ⟨z,hzStage⟩
    have hEval := hΔ j k zStage
    have hNorm := ContinuousMap.norm_coe_le_norm (Δ j k) zStage
    calc
      |(F j).toFun z - (F k).toFun z| = |(Δ j k) zStage| := by
        rw [hFtoG j,hFtoG k,hEval]
      _ ≤ ‖Δ j k‖ := by simpa only [Real.norm_eq_abs] using hNorm
      _ < ε := by linarith [hJ j k hj hk]
  have hK : 0 < (b-a)+1 := by linarith [hab]
  have hExtended : a < a + ((b-a)+1) := by linarith [hab]
  have hDD12Raw : ∀ j,
      ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
        ∀ S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b-a)+1)), S'.path t = S.path t := by
    intro j
    exact PParabolic.existsUnique_cauchyDirichlet_energySolution hn p D hD hDb a ((b-a)+1) hK (F j)
  let Sdd : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb
      (by linarith [hab]) (F j) := fun j => Classical.choose (hDD12Raw j)
  have hDD12 : ∀ j,
      ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
        ∀ S' : PParabolic.BoxUnionEnergySolution p hD hDb (by linarith [hab]) (F j),
          S'.correction =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1))] S.correction ∧
            S'.path = S.path := by
    intro j
    refine ⟨Sdd j, ?_⟩
    intro S'
    have hUnique := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lifted_correction_unique hn p hD hDb hExtended (F j)
      S'.correction (Sdd j).correction S'.derivative (Sdd j).derivative
      S'.path (Sdd j).path
      S'.correctionMemLp (Sdd j).correctionMemLp
      S'.derivativeMemLp (Sdd j).derivativeMemLp
      S'.pathRep (Sdd j).pathRep
      S'.pathDerivative (Sdd j).pathDerivative
      S'.weakEquation (Sdd j).weakEquation
      S'.initialZero (Sdd j).initialZero
    have hPathEq : S'.path = (Sdd j).path := by
      ext t
      have hVal : S'.path t = (Sdd j).path t :=
        Classical.choose_spec (hDD12Raw j) S' t
      change (fun x : PParabolic.Space n => S'.path t x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x : PParabolic.Space n => (Sdd j).path t x)
      filter_upwards with x
      exact congrFun
        (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D => fun x : PParabolic.Space n => v x) hVal) x
    exact ⟨hUnique.2.2.2.2.2.2.2, hPathEq⟩
  refine ⟨e,G,F,E₁.continuous,heBoundary,hGsmooth,hFtoG,hUniformWhole,hUniform,?_⟩
  exact Wiener.Resolutivity.Dirichlet.rn157p4_finish hn p lo hi hnondeg hfaces D hDbox hD hDb a b hab f
    e G F heBoundary hGsmooth hFtoG hUniform hLiftCauchy hDD12

end Wiener.Resolutivity.Dirichlet

end
