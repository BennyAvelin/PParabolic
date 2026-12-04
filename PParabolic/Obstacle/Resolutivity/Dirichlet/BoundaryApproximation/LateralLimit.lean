/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
import PParabolic.Supersolutions.Classes
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformConvergence
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Supersolutions.Majorants
import PParabolic.Comparison.Energy.BoxUnion.OrderedLiftComparison
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryDecayIteration.EnergyAdapter
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.FinalJointAE
import PParabolic.Obstacle.Resolutivity.Dirichlet.InteriorContinuityOfRepresentatives
import PParabolic.Dirichlet.BoxUnion.BoundaryApproximation
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.LiftBound
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open Wiener.LocalEnergy.Weak Wiener.Resolutivity.Dirichlet
open scoped ENNReal Topology ContDiff

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

private theorem dd42_continuous_le_of_ae_on_open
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

private theorem dd42_ae_product_le_of_sections
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) ≤ g (x,t)) :
    ∀ᵐ y ∂μ.prod ν, f y ≤ g y := by
  let F := hf.mk f
  let G := hg.mk g
  have hfF : f =ᵐ[μ.prod ν] F := hf.ae_eq_mk
  have hgG : g =ᵐ[μ.prod ν] G := hg.ae_eq_mk
  have hFs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = F (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfF
  have hGs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, g (x,t) = G (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hgG
  have hm : MeasurableSet {y : α × β | F y ≤ G y} :=
    measurableSet_le hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable
  have hFGs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, F (x,t) ≤ G (x,t) := by
    filter_upwards [hsec, hFs, hGs] with t ht hft hgt
    filter_upwards [ht, hft, hgt] with x hx hfx hgx
    rw [← hfx, ← hgx]
    exact hx
  have hFG : ∀ᵐ y ∂μ.prod ν, F y ≤ G y :=
    (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hFGs)
  filter_upwards [hFG, hfF, hgG] with y hy hfy hgy
  rw [hfy, hgy]
  exact hy

private theorem dd42_cube_center {n : ℕ} (x : PParabolic.Space n) (r : ℝ) (hr : 0 < r) :
    x ∈ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r := by
  apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x x r).2
  intro i
  have hsub : x i - x i = 0 := sub_self _
  rw [hsub, abs_zero]
  exact hr

private theorem dd42_time_center (t r : ℝ) (hr : 0 < r) :
    t ∈ Ioo (t-r) (t+r) := by
  constructor
  · exact sub_lt_self _ hr
  · exact lt_add_of_pos_right _ hr

private theorem dd42_inter_prod_mem {α β : Type*} (x : α × β)
    (A : Set (α × β)) (B : Set α) (C : Set β)
    (hA : x ∈ A) (hB : x.1 ∈ B) (hC : x.2 ∈ C) :
    x ∈ A ∩ (B ×ˢ C) := by
  exact ⟨hA,hB,hC⟩

private theorem dd42_boundary_region_subset {α β : Type*}
    (C D : Set α) (T I : Set β) (V : Set (α × β))
    (hV : V ⊆ C ×ˢ T) :
    V ∩ (D ×ˢ I) ⊆ (D ∩ C) ×ˢ T := by
  rintro ⟨x,t⟩ ⟨hVx,hDI⟩
  rcases hDI with ⟨hxD,htI⟩
  rcases hV hVx with ⟨hxC,htT⟩
  exact ⟨⟨hxD,hxC⟩,htT⟩

private theorem dd42_ball_region_subset {n : ℕ} (D : Set (PParabolic.Space n))
    (ζ : PParabolic.Space n × ℝ) (r a T δ : ℝ) :
    (Metric.ball ζ δ ∩
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ Ioo (ζ.2-r) (ζ.2+r))) ∩
      (D ×ˢ Ioo a T) ⊆
    (D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r) ×ˢ Ioo (ζ.2-r) (ζ.2+r) := by
  rintro ⟨x,t⟩ ⟨⟨hball,hbox⟩,hD⟩
  exact ⟨⟨hD.1,hbox.1⟩,hbox.2⟩

private theorem dd42_ae_bounds_to_pointwise {n : ℕ}
    (U O Q : Set (PParabolic.Space n × ℝ)) (hOopen : IsOpen O)
    (hOsubU : O ⊆ U) (hOsubQ : O ⊆ Q)
    (u v : PParabolic.Space n × ℝ → ℝ) (lo hi : ℝ)
    (hrep : v =ᵐ[volume.restrict U] u)
    (hv : ContinuousOn v U)
    (hbound : ∀ᵐ z ∂volume.restrict Q, lo ≤ u z ∧ u z ≤ hi) :
    ∀ z ∈ O, lo ≤ v z ∧ v z ≤ hi := by
  have hOmeasure : volume.restrict O ≤ volume.restrict Q :=
    Measure.restrict_mono hOsubQ le_rfl
  have hrepO : v =ᵐ[volume.restrict O] u :=
    ae_mono (Measure.restrict_mono hOsubU le_rfl) hrep
  have hlowO : (fun _ : PParabolic.Space n × ℝ => lo) ≤ᵐ[volume.restrict O] v := by
    filter_upwards [ae_mono hOmeasure (hbound.mono fun _ hz => hz.1), hrepO]
      with z hz hrv
    rw [hrv]
    exact hz
  have hhighO : v ≤ᵐ[volume.restrict O]
      (fun _ : PParabolic.Space n × ℝ => hi) := by
    filter_upwards [ae_mono hOmeasure (hbound.mono fun _ hz => hz.2), hrepO]
      with z hz hrv
    rw [hrv]
    exact hz
  have hlow := dd42_continuous_le_of_ae_on_open O hOopen
    (fun _ => lo) v continuousOn_const (hv.mono hOsubU) hlowO
  have hhigh := dd42_continuous_le_of_ae_on_open O hOopen
    v (fun _ => hi) (hv.mono hOsubU) continuousOn_const hhighO
  intro z hz
  exact ⟨hlow z hz,hhigh z hz⟩

private theorem dd42_restrict_mono {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A B : Set α) (hAB : A ⊆ B) :
    μ.restrict A ≤ μ.restrict B :=
  Measure.restrict_mono hAB le_rfl

private theorem dd42_lateral_estimates
    {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (_hab : a < b)
    (f : {z : PParabolic.Space n × ℝ // z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)} → ℝ)
    (ζ : PParabolic.Space n × ℝ)
    (hζ : ζ ∈ frontier D ×ˢ Icc a b)
    (hζset : ζ ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b))
    (haζ : a < ζ.2)
    (H : ℝ) (hH : 0 < H) (hbT : b < a+H)
    (e : PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (heCont : Continuous e)
    (heBoundary : ∀ z : {z : PParabolic.Space n × ℝ // z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)},
      e z = f z)
    (hFto : ∀ j, (F j).toFun = G j)
    (hUniform : TendstoUniformlyOn G e atTop
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (M : ℝ) (u v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder D a (a+H)), |u j z| ≤ M)
    (w : ℕ → ℝ → PParabolic.MixedGraph p hD)
    (d : ℕ → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (rep : ℕ → PParabolic.Space n × ℝ → ℝ)
    (grad : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hboch : ∀ j, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a (a+H)) (u j))
    (hcoherent : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D a (a+H)) (u j) (grad j))
    (hweak : ∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D a (a+H)),
      (∫ z in PParabolic.spaceTimeCylinder D a (a+H),
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (grad j) φ z) = 0)
    (hw : ∀ j, MemLp (w j) p.q (volume.restrict (Ioo a (a+H))))
    (hUrep : ∀ j, (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)]
        (S j).path.interior)
    (hd : ∀ j, MemLp (d j) p.dual.q (volume.restrict (Ioo a (a+H))))
    (hderiv : ∀ j, ∀ (v' : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t in Ioo a (a+H),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v') * deriv φ t) =
        -(∫ t in Ioo a (a+H), d j t v' * φ t))
    (hrepmeas : ∀ j, AEStronglyMeasurable (rep j)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a (a+H))))
    (hrepsec : ∀ j, ∀ᵐ t ∂volume.restrict (Ioo a (a+H)),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep j (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t) x)
    (hdecomp : ∀ j, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a (a+H)),
      u j z = (F j).toFun z + rep j z)
    (hRepContinuous : ∀ j, ContinuousOn (v j)
      (PParabolic.spaceTimeCylinder D a (a+H)))
    (hRepAE : ∀ j, v j =ᵐ[volume.restrict
      (PParabolic.spaceTimeCylinder D a (a+H))] (u j)) :
    ∀ ε : ℝ, 0 < ε →
     ∃ J : ℕ, ∃ Nbd : Set (PParabolic.Space n × ℝ), ∃ r : ℝ,
       IsOpen Nbd ∧ ζ ∈ Nbd ∧ 0 < r ∧
       (∀ y ∈
         (((closure D ×ˢ ({a} : Set ℝ)) ∪
           (frontier D ×ˢ Icc a (a+H))) ∩ Nbd),
         |e y - e ζ| < ε/2) ∧
       (∀ j, J ≤ j → ∀ y ∈
         ((closure D ×ˢ ({a} : Set ℝ)) ∪
           (frontier D ×ˢ Icc a (a+H))),
         |(F j).toFun y - e y| < ε/2) ∧
       (∀ j, J ≤ j → ∀ y ∈
         (((closure D ×ˢ ({a} : Set ℝ)) ∪
           (frontier D ×ˢ Icc a (a+H))) ∩ Nbd),
         f ⟨ζ,hζset⟩ - ε ≤ (F j).toFun y ∧
           (F j).toFun y ≤ f ⟨ζ,hζset⟩ + ε) ∧
       (∀ j, J ≤ j →
         (∀ᵐ z ∂volume.restrict
           ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r) ×ˢ
             Ioo (ζ.2-r) (ζ.2+r)),
           f ⟨ζ,hζset⟩ - 2*ε ≤ u j z ∧
             u j z ≤ f ⟨ζ,hζset⟩ + 2*ε) ∧
         ∀ z ∈ Nbd ∩ (D ×ˢ Ioo a (a+H)),
           f ⟨ζ,hζset⟩ - 2*ε ≤ v j z ∧
             v j z ≤ f ⟨ζ,hζset⟩ + 2*ε) := by
  classical
  let T : ℝ := a+H
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a T
  have hT : a < T := by dsimp [T]; exact lt_add_of_pos_right a hH
  have hUopen : IsOpen U := hD.prod isOpen_Ioo
  have hdatum : e ζ = f ⟨ζ,hζset⟩ := heBoundary ⟨ζ,hζset⟩
  have hboundaryResult : ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∃ Nbd : Set (PParabolic.Space n × ℝ), ∃ r : ℝ,
        IsOpen Nbd ∧ ζ ∈ Nbd ∧ 0 < r ∧
        (∀ y ∈
          (((closure D ×ˢ ({a} : Set ℝ)) ∪
            (frontier D ×ˢ Icc a T)) ∩ Nbd),
          |e y - e ζ| < ε/2) ∧
        (∀ j, J ≤ j → ∀ y ∈
          ((closure D ×ˢ ({a} : Set ℝ)) ∪
            (frontier D ×ˢ Icc a T)),
          |(F j).toFun y - e y| < ε/2) ∧
        (∀ j, J ≤ j → ∀ y ∈
          (((closure D ×ˢ ({a} : Set ℝ)) ∪
            (frontier D ×ˢ Icc a T)) ∩ Nbd),
          f ⟨ζ,hζset⟩ - ε ≤ (F j).toFun y ∧
            (F j).toFun y ≤ f ⟨ζ,hζset⟩ + ε) ∧
        (∀ j, J ≤ j →
          (∀ᵐ z ∂volume.restrict
            ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r) ×ˢ
              Ioo (ζ.2-r) (ζ.2+r)),
            f ⟨ζ,hζset⟩ - 2*ε ≤ u j z ∧
              u j z ≤ f ⟨ζ,hζset⟩ + 2*ε) ∧
          ∀ z ∈ Nbd ∩ U,
            f ⟨ζ,hζset⟩ - 2*ε ≤ v j z ∧
              v j z ≤ f ⟨ζ,hζset⟩ + 2*ε) := by
    intro ε hε
    have heAt : ContinuousAt e ζ :=
      isOpen_univ.continuousOn_iff.mp heCont.continuousOn (Set.mem_univ ζ)
    obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp heAt (ε/2) (by linarith)
    let N0 : Set (PParabolic.Space n × ℝ) := Metric.ball ζ δ
    have hN0open : IsOpen N0 := Metric.isOpen_ball
    have hN0center : ζ ∈ Metric.ball ζ δ := Metric.mem_ball_self hδ
    have hconvε := (Metric.tendstoUniformlyOn_iff.mp hUniform) (ε/2) (by linarith)
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.1 hconvε
    have hSandwich : ∀ j, J ≤ j → ∀ y ∈
        (((closure D ×ˢ ({a} : Set ℝ)) ∪
          (frontier D ×ˢ Icc a T)) ∩ N0),
        e ζ - ε ≤ (F j).toFun y ∧ (F j).toFun y ≤ e ζ + ε := by
      intro j hj y hy
      have hEy := hball (by simpa [N0] using hy.2)
      have hGy := hJ j hj y hy.1
      have hEabs : |e y-e ζ| < ε/2 := by
        simpa only [Real.dist_eq] using hEy
      have hGabs : |(F j).toFun y-e y| < ε/2 := by
        rw [Real.dist_eq] at hGy
        rw [← hFto j] at hGy
        simpa [abs_sub_comm] using hGy
      have hEabs' := abs_lt.mp hEabs
      have hGabs' := abs_lt.mp hGabs
      constructor <;> linarith
    have hFsm : ∀ j, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        closure D ×ˢ Icc a T ⊆ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) ((F j).toFun) V := by
      intro j
      exact ⟨(F j).neighborhood, (F j).isOpen, (F j).contains, (F j).smooth⟩
    let Tail : Type := {j : ℕ // J ≤ j}
    let Ftail : Tail → PParabolic.Existence.Replacement.SmoothLifting D a T := fun i => F i.1
    let Utail : Tail → PParabolic.Space n × ℝ → ℝ := fun i => u i.1
    let Gtail : Tail → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun i => grad i.1
    let wtail : Tail → ℝ → PParabolic.MixedGraph p hD := fun i => w i.1
    let dtail : Tail → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun i => d i.1
    let reptail : Tail → PParabolic.Space n × ℝ → ℝ := fun i => rep i.1
    have hbochTail : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U (Utail i) :=
      fun i => by simpa [U,Utail,PParabolic.spaceTimeCylinder] using hboch i.1
    have hcoherentTail : ∀ i, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (Utail i) (Gtail i) :=
      fun i => by simpa [U,Utail,Gtail,PParabolic.spaceTimeCylinder] using hcoherent i.1
    have hweakTail : ∀ i, ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Utail i) (Gtail i) φ z) = 0 :=
      fun i => by simpa [U,Utail,Gtail,PParabolic.spaceTimeCylinder] using hweak i.1
    have hboundTail : ∀ i, ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a T),
        |Utail i z| ≤ M := fun i => by simpa [Utail] using hbound i.1
    have hFsmTail : ∀ i, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        closure D ×ˢ Icc a T ⊆ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) ((Ftail i).toFun) V :=
      fun i => by simpa [Ftail] using hFsm i.1
    have hwTail : ∀ i, MemLp (wtail i) p.q (volume.restrict (Ioo a T)) :=
      fun i => by simpa [wtail] using hw i.1
    have hUrepTail : ∀ i,
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (wtail i t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure a T] (S i.1).path.interior :=
      fun i => by simpa [wtail] using hUrep i.1
    have hdTail : ∀ i, MemLp (dtail i) p.dual.q (volume.restrict (Ioo a T)) :=
      fun i => by
        change MemLp (d i.1) p.dual.q (volume.restrict (Ioo a T))
        exact hd i.1
    have hderivTail : ∀ i, ∀ (v' : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a T →
        (∫ t in Ioo a T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (wtail i t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v') * deriv φ t) =
          -(∫ t in Ioo a T, dtail i t v' * φ t) :=
      fun i => by
        change ∀ (v' : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a T →
          (∫ t in Ioo a T,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i.1 t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v') * deriv φ t) =
            -(∫ t in Ioo a T, d i.1 t v' * φ t)
        exact hderiv i.1
    have hrepmeasTail : ∀ i, AEStronglyMeasurable (reptail i)
        (volume.restrict (PParabolic.spaceTimeCylinder D a T)) :=
      fun i => by simpa [reptail] using hrepmeas i.1
    have hrepsecTail : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo a T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          reptail i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (wtail i t) x :=
      fun i => by simpa [reptail,wtail] using hrepsec i.1
    have hdecompTail : ∀ i,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict U,
          Utail i z = (Ftail i).toFun z + reptail i z :=
      fun i => by simpa [U,Utail,Ftail,reptail,PParabolic.spaceTimeCylinder]
        using hdecomp i.1
    have hnearUpper : ∀ i, ∀ z ∈
        (((frontier D ×ˢ Icc a T) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ N0),
        (Ftail i).toFun z ≤ e ζ + ε := by
      intro i z hz
      have hzP : z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪
          (frontier D ×ˢ Icc a T) := by
        rcases hz.1 with hlat | hbot
        · exact Or.inr hlat
        · exact Or.inl hbot
      have hs := hSandwich i.1 i.2 z ⟨hzP,hz.2⟩
      change (F i.1).toFun z ≤ e ζ + ε
      exact hs.2
    have hnearLower : ∀ i, ∀ z ∈
        (((frontier D ×ˢ Icc a T) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ N0),
        e ζ - ε ≤ (Ftail i).toFun z := by
      intro i z hz
      have hzP : z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪
          (frontier D ×ˢ Icc a T) := by
        rcases hz.1 with hlat | hbot
        · exact Or.inr hlat
        · exact Or.inl hbot
      have hs := hSandwich i.1 i.2 z ⟨hzP,hz.2⟩
      change e ζ - ε ≤ (F i.1).toFun z
      exact hs.1
    have hx₀ : ζ.1 ∈ frontier D := hζ.1
    have ht₀ : ζ.2 < T := lt_of_le_of_lt hζ.2.2 hbT
    have hUpper := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_decay_family_unconditional_joint
      hn p Tail N lo hi hnondeg hfaces D hDbox hD a T hT ζ.1 hx₀ ζ.2 haζ ht₀
      (e ζ + ε) M N0 hN0open hN0center Utail (fun i z => (Ftail i).toFun z)
      Gtail wtail dtail reptail
      hbochTail hcoherentTail hweakTail hboundTail hFsmTail hwTail
      (fun i => (S i.1).path) hUrepTail hdTail hderivTail hrepmeasTail
      hrepsecTail hdecompTail
    have hLower := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_decay_family_unconditional_joint
      hn p Tail N lo hi hnondeg hfaces D hDbox hD a T hT ζ.1 hx₀ ζ.2 haζ ht₀
      (e ζ - ε) M N0 hN0open hN0center Utail (fun i z => (Ftail i).toFun z)
      Gtail wtail dtail reptail
      hbochTail hcoherentTail hweakTail hboundTail hFsmTail hwTail
      (fun i => (S i.1).path) hUrepTail hdTail hderivTail hrepmeasTail
      hrepsecTail hdecompTail
    obtain ⟨ru,hru,hup,_⟩ := hUpper.1 ε hε
    obtain ⟨rl,hrl,_,hdown⟩ := hLower.1 ε hε
    have hup' := hup hnearUpper
    have hdown' := hdown hnearLower
    let r : ℝ := min ru rl / 2
    have hr : 0 < r := half_pos (lt_min hru hrl)
    have hru' : r < ru := by dsimp [r]; linarith [min_le_left ru rl]
    have hrl' : r < rl := by dsimp [r]; linarith [min_le_right ru rl]
    let Q : Set (PParabolic.Space n × ℝ) :=
      (D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r) ×ˢ Ioo (ζ.2-r) (ζ.2+r)
    have hQsub : Q ⊆ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ
        Ioo (ζ.2-r) (ζ.2+r) := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact ⟨hx.2,ht⟩
    have hQopen : IsOpen Q :=
      (hD.inter (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)).prod isOpen_Ioo
    have hmem : ∀ᵐ z ∂volume.restrict Q, z.1 ∈ D := by
      filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
      exact hz.1.1
    have htailAE : ∀ i : Tail,
        ∀ᵐ z ∂volume.restrict Q,
          e ζ - 2*ε ≤ Utail i z ∧ Utail i z ≤ e ζ + 2*ε := by
      intro i
      have hu : ∀ᵐ z ∂volume.restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ Ioo (ζ.2-r) (ζ.2+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (Utail i) (e ζ + ε) z ≤ ε :=
        hup' i r hr hru'
      have hl : ∀ᵐ z ∂volume.restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ Ioo (ζ.2-r) (ζ.2+r)),
          (if z.1 ∈ D then max (e ζ - ε - Utail i z) 0 else 0) ≤ ε :=
        hdown' i r hr hrl'
      have hmu := Measure.restrict_mono hQsub (le_refl volume)
      filter_upwards [ae_mono hmu hu, ae_mono hmu hl, hmem] with z hu hl hzD
      simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation, if_pos hzD] at hu
      simp only [if_pos hzD] at hl
      have hhi : Utail i z - (e ζ + ε) ≤ ε :=
        le_trans (le_max_left _ 0) hu
      have hlo : e ζ - ε - Utail i z ≤ ε :=
        le_trans (le_max_left _ 0) hl
      constructor <;> linarith only [hhi,hlo]
    let Nbd : Set (PParabolic.Space n × ℝ) := Metric.ball ζ δ ∩
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ Ioo (ζ.2-r) (ζ.2+r))
    have hNopen : IsOpen Nbd :=
      hN0open.inter ((PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo)
    have hNspatial : ζ.1 ∈ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r :=
      dd42_cube_center ζ.1 r hr
    have hNtime : ζ.2 ∈ Ioo (ζ.2-r) (ζ.2+r) :=
      dd42_time_center ζ.2 r hr
    have hNcenter : ζ ∈ Nbd :=
      dd42_inter_prod_mem ζ (Metric.ball ζ δ)
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r)
        (Ioo (ζ.2-r) (ζ.2+r)) hN0center hNspatial hNtime
    have hHalfExtension : ∀ y ∈
        (((closure D ×ˢ ({a} : Set ℝ)) ∪
          (frontier D ×ˢ Icc a T)) ∩ Nbd),
        |e y - e ζ| < ε/2 := by
      intro y hy
      have hyN0 : y ∈ N0 := by
        simpa [N0,Nbd] using hy.2.1
      have hdist := hball hyN0
      simpa only [Real.dist_eq] using hdist
    have hHalfLift : ∀ j, J ≤ j → ∀ y ∈
        ((closure D ×ˢ ({a} : Set ℝ)) ∪
          (frontier D ×ˢ Icc a T)),
        |(F j).toFun y - e y| < ε/2 := by
      intro j hj y hy
      have hGy := hJ j hj y hy
      rw [Real.dist_eq] at hGy
      rw [← hFto j] at hGy
      simpa [abs_sub_comm] using hGy
    let O : Set (PParabolic.Space n × ℝ) := Nbd ∩ U
    have hOopen : IsOpen O := hNopen.inter hUopen
    have hOsubU : O ⊆ U := inter_subset_right
    have hOsubQ : O ⊆ Q := by
      exact dd42_ball_region_subset D ζ r a T δ
    have hOmeasure : volume.restrict O ≤ volume.restrict Q :=
      dd42_restrict_mono volume O Q hOsubQ
    have hPointwise : ∀ i : Tail, ∀ z ∈ O,
        e ζ - 2*ε ≤ v i.1 z ∧ v i.1 z ≤ e ζ + 2*ε := by
      intro i z hz
      have hRepContU : ContinuousOn (v i.1) U := by
        simpa [U,PParabolic.spaceTimeCylinder] using hRepContinuous i.1
      exact dd42_ae_bounds_to_pointwise U O Q hOopen hOsubU hOsubQ
        (Utail i) (v i.1) (e ζ - 2*ε) (e ζ + 2*ε)
        (by simpa [U,PParabolic.spaceTimeCylinder,Utail] using hRepAE i.1)
        hRepContU
        (htailAE i) z hz
    have hfinalAE : ∀ j, J ≤ j →
        ∀ᵐ z ∂volume.restrict Q,
          f ⟨ζ,hζset⟩ - 2*ε ≤ u j z ∧ u j z ≤ f ⟨ζ,hζset⟩ + 2*ε := by
      intro j hj
      let i : Tail := ⟨j,hj⟩
      have h := htailAE i
      simpa [Utail,hdatum] using h
    have hfinalPoint : ∀ j, J ≤ j → ∀ z ∈ O,
        f ⟨ζ,hζset⟩ - 2*ε ≤ v j z ∧ v j z ≤ f ⟨ζ,hζset⟩ + 2*ε := by
      intro j hj z hz
      let i : Tail := ⟨j,hj⟩
      have h := hPointwise i z hz
      simpa [hdatum] using h
    have hfinalSandwich : ∀ j, J ≤ j → ∀ y ∈
        (((closure D ×ˢ ({a} : Set ℝ)) ∪
          (frontier D ×ˢ Icc a T)) ∩ Nbd),
        f ⟨ζ,hζset⟩ - ε ≤ (F j).toFun y ∧
          (F j).toFun y ≤ f ⟨ζ,hζset⟩ + ε := by
      intro j hj y hy
      have h := hSandwich j hj y ⟨hy.1,hy.2.1⟩
      simpa [hdatum] using h
    refine ⟨J,Nbd,r,hNopen,hNcenter,hr,hHalfExtension,hHalfLift,?_,?_⟩
    · intro j hj
      exact hfinalSandwich j hj
    · intro j hj
      exact ⟨hfinalAE j hj, fun z hz => hfinalPoint j hj z hz⟩
  exact hboundaryResult

/-- The late-index lateral boundary limit. The smooth approximating lifts are constructed outright; the energy-solution conclusions are stated under the premise that each lift has a unique energy solution. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd42_lateral_limit
    {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (f : {z : PParabolic.Space n × ℝ // z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)} → ℝ)
    (hf : Continuous f) :
    ∃ e : PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)),
      Continuous e ∧
      (∀ z : {z : PParabolic.Space n × ℝ // z ∈
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)},
        e z = f z) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧
      (∀ j, (F j).toFun = G j) ∧
      TendstoUniformlyOn G e atTop
        ((closure D ×ˢ ({a} : Set ℝ)) ∪
          (frontier D ×ˢ Icc a (a + ((b-a)+1)))) ∧
      ((∀ j, ∃ S : PParabolic.BoxUnionEnergySolution p hD hDb
          (by linarith : 0 < (b-a)+1) (F j),
        ∀ S' : PParabolic.BoxUnionEnergySolution p hD hDb
            (by linarith : 0 < (b-a)+1) (F j),
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b-a)+1)), S'.path t = S.path t) →
      ∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb
          (by linarith : 0 < (b-a)+1) (F j),
      ∃ M : ℝ,
      ∃ u v : ℕ → PParabolic.Space n × ℝ → ℝ,
        0 ≤ M ∧
        (∀ j, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b-a)+1)),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            |(S j).path t x + (F j).toFun (x,t.val)| ≤ M) ∧
        b < a + ((b-a)+1) ∧
        (∀ j,
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a + ((b-a)+1))) (u j) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+1)),
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
          ContinuousOn (v j) (D ×ˢ Ioo a (a + ((b-a)+1))) ∧
          v j =ᵐ[volume.restrict (D ×ˢ Ioo a (a + ((b-a)+1)))] (u j) ∧
          PParabolic.IsPParabolic p (D ×ˢ Ioo a (a + ((b-a)+1))) (v j) ∧
          ∀ w : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn w (D ×ˢ Ioo a (a + ((b-a)+1))) →
            w =ᵐ[volume.restrict (D ×ˢ Ioo a (a + ((b-a)+1)))] (u j) →
            ∀ z ∈ D ×ˢ Ioo a (a + ((b-a)+1)), v j z = w z) ∧
        ∀ ζ : PParabolic.Space n × ℝ, (hζ : ζ ∈ frontier D ×ˢ Icc a b) →
          a < ζ.2 →
          ∀ ε : ℝ, 0 < ε →
            ∃ J : ℕ, ∃ Nbd : Set (PParabolic.Space n × ℝ), ∃ r : ℝ,
              IsOpen Nbd ∧ ζ ∈ Nbd ∧ 0 < r ∧
              (∀ y ∈
                (((closure D ×ˢ ({a} : Set ℝ)) ∪
                  (frontier D ×ˢ Icc a (a + ((b-a)+1)))) ∩ Nbd),
                |e y - e ζ| < ε/2) ∧
              (∀ j, J ≤ j → ∀ y ∈
                ((closure D ×ˢ ({a} : Set ℝ)) ∪
                  (frontier D ×ˢ Icc a (a + ((b-a)+1)))),
                |(F j).toFun y - e y| < ε/2) ∧
              (∀ j, J ≤ j → ∀ y ∈
                (((closure D ×ˢ ({a} : Set ℝ)) ∪
                  (frontier D ×ˢ Icc a (a + ((b-a)+1)))) ∩ Nbd),
                f ⟨ζ, Or.inr hζ⟩ - ε ≤
                    (F j).toFun y ∧
                  (F j).toFun y ≤
                    f ⟨ζ, Or.inr hζ⟩ + ε) ∧
              (∀ j, J ≤ j →
                (∀ᵐ z ∂volume.restrict
                  ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r) ×ˢ
                    Ioo (ζ.2-r) (ζ.2+r)),
                  f ⟨ζ, Or.inr hζ⟩ - 2*ε ≤ u j z ∧
                    u j z ≤ f ⟨ζ, Or.inr hζ⟩ + 2*ε) ∧
                ∀ z ∈ Nbd ∩ (D ×ˢ Ioo a (a + ((b-a)+1))),
                  f ⟨ζ, Or.inr hζ⟩ - 2*ε ≤ v j z ∧
                    v j z ≤ f ⟨ζ, Or.inr hζ⟩ + 2*ε)) := by
  classical
  let H : ℝ := (b-a)+1
  let T : ℝ := a+H
  have hH : 0 < H := by dsimp [H]; linarith
  have hT : a < T := by dsimp [T]; linarith
  have hEnd : T = b+1 := by dsimp [T,H]; ring
  have hbT : b < T := by rw [hEnd]; linarith
  have hStage := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd42_approximation_stage hn p D hD hDb a b hab f hf
  obtain ⟨e,G,F,heCont,heBoundary,hGsmooth,hFto,hUniform,_hAfter⟩ := hStage
  refine ⟨e,G,F,heCont,heBoundary,hGsmooth,hFto,hUniform,?_⟩
  intro hDD12Family
  let S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j) := fun j =>
    Classical.choose (by simpa [H] using hDD12Family j)
  have hLiftConvergence : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j : ℕ, J ≤ j → ∀ z ∈
        ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a T)),
        |(F j).toFun z - e z| < ε := by
    intro ε hε
    have hevent := (Metric.tendstoUniformlyOn_iff.mp hUniform) ε hε
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.1 hevent
    refine ⟨J,?_⟩
    intro j hj z hz
    have hd := hJ j hj z hz
    rw [← hFto j] at hd
    simpa only [Real.dist_eq, abs_sub_comm] using hd
  have hBound := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_lift_boundary_bounds hn p hD hDb hH e
    (heCont.continuousOn.mono (Set.subset_univ _)) F hLiftConvergence S
  obtain ⟨M,hMpos,_hLiftBound,hSolBound,_hNear⟩ := hBound
  have hM : 0 ≤ M := hMpos.le
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a T
  have hEnergySource : ∀ j : ℕ,
      ∃ w : ℝ → PParabolic.MixedGraph p hD,
        MemLp w p.q (volume.restrict (Ioo a T)) ∧
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure a T] (S j).path.interior ∧
        ∃ d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD),
          MemLp d p.dual.q (volume.restrict (Ioo a T)) ∧
          (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo a T →
            (∫ t in Ioo a T,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
              -(∫ t in Ioo a T, d t v * φ t)) ∧
          ∃ uraw rep : PParabolic.Space n × ℝ → ℝ,
            ∃ grad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U uraw ∧
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U uraw grad ∧
              (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
                (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw grad φ z) = 0) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x) ∧
              (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict U,
                uraw z = (F j).toFun z + rep z) ∧
              ∃ M' : ℝ,
                ∀ᵐ z ∂volume.restrict U, |uraw z| ≤ M' := by
    intro j
    simpa [T,U,PParabolic.spaceTimeCylinder] using
      PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd34_energy_source_binders hn p hD hDb (a := a) (H := H) hH (F j) (S j)
  choose w hw hUrep d hd hderiv u rep grad hboch hcoherent hweak hrepsec
    hdecomp Msource hMsource using hEnergySource
  have hFsm : ∀ j, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      closure D ×ˢ Icc a T ⊆ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) ((F j).toFun) V := by
    intro j
    exact ⟨(F j).neighborhood, (F j).isOpen, (F j).contains, (F j).smooth⟩
  have hFmeas (j : ℕ) : AEStronglyMeasurable ((F j).toFun)
      (volume.restrict (PParabolic.spaceTimeCylinder D a T)) := by
    have hsub : PParabolic.spaceTimeCylinder D a T ⊆ (F j).neighborhood := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact (F j).contains ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
    exact ((F j).smooth.continuousOn.mono hsub).aestronglyMeasurable
      (hD.measurableSet.prod measurableSet_Ioo)
  have hrepmeas : ∀ j, AEStronglyMeasurable (rep j)
      (volume.restrict (PParabolic.spaceTimeCylinder D a T)) := by
    intro j
    have hEq : (fun z => u j z - (F j).toFun z) =ᵐ[
        volume.restrict (PParabolic.spaceTimeCylinder D a T)] (rep j) := by
      filter_upwards [hdecomp j] with z hz
      linarith
    exact ((hboch j).1.sub (hFmeas j)).congr hEq
  have hmeasure : (PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a T)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a T) := by
    simp only [PParabolic.FunctionSpaces.spatialMeasure, PParabolic.spaceTimeCylinder, Measure.prod_restrict, Measure.volume_eq_prod]
  have hdecompSections (j : ℕ) :
      ∀ᵐ t ∂volume.restrict (Ioo a T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u j (x,t) = (F j).toFun (x,t) + rep j (x,t) := by
    have hprod : ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a T)),
        u j z = (F j).toFun z + rep j z := by
      rw [hmeasure]
      exact hdecomp j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have hdecompTime (j : ℕ) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u j (x,t.val) = (F j).toFun (x,t.val) + rep j (x,t.val) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := T)
      (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u j (x,t) = (F j).toFun (x,t) + rep j (x,t))).mpr (hdecompSections j)
  have hrepTime (j : ℕ) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep j (x,t.val) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t.val) x := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := T)
      (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep j (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t) x)).mpr (hrepsec j)
  have hpathSections (j : ℕ) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t.val) x = (S j).path.interior t x := by
    filter_upwards [hUrep j] with t ht
    exact Lp.ext_iff.mp ht
  have hshare (j : ℕ) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (S j).path.interior t x + (F j).toFun (x,t.val)) := by
    filter_upwards [hdecompTime j, hrepTime j, hpathSections j] with t hdu hr hp
    filter_upwards [hdu,hr,hp] with x hdu hr hp
    calc
      u j (x,t.val) = (F j).toFun (x,t.val) + rep j (x,t.val) := hdu
      _ = (F j).toFun (x,t.val) + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t.val) x := by rw [hr]
      _ = (F j).toFun (x,t.val) + (S j).path.interior t x := by rw [hp]
      _ = (S j).path.interior t x + (F j).toFun (x,t.val) := by ring
  have hboundTime (j : ℕ) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |u j (x,t.val)| ≤ M := by
    filter_upwards [hshare j,
      Filter.Eventually.of_forall (fun t => hSolBound j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))]
      with t ht hb
    filter_upwards [ht, hb] with x hu hbx
    rw [hu]
    exact hbx
  have hbound (j : ℕ) :
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a T), |u j z| ≤ M := by
    have humeas : AEStronglyMeasurable (u j)
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a T))) := by
      rw [hmeasure]
      exact (hboch j).1
    have habs : AEStronglyMeasurable (fun z => |u j z|)
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a T))) := by
      simpa only [Real.norm_eq_abs] using humeas.norm
    have hsec : ∀ᵐ t ∂volume.restrict (Ioo a T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u j (x,t)| ≤ M := by
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
        (b := a) (T := T)
        (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u j (x,t)| ≤ M)).mp
        (hboundTime j)
    have hprod := Wiener.Resolutivity.Dirichlet.dd42_ae_product_le_of_sections
      (PParabolic.FunctionSpaces.spatialMeasure D) (volume.restrict (Ioo a T))
      (fun z => |u j z|) (fun _ => M) habs aestronglyMeasurable_const hsec
    rw [hmeasure] at hprod
    exact hprod
  have hLocalBound (j : ℕ) :
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M' : ℝ, 0 ≤ M' ∧
          ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M' := by
    intro E _hE hEU
    exact ⟨M, hM,
      ae_mono (Measure.restrict_mono hEU le_rfl) (hbound j)⟩
  have hUopen : IsOpen U := hD.prod isOpen_Ioo
  have hIsWeak (j : ℕ) : PParabolic.IsWeakSolution p U (u j) :=
    ⟨hboch j, grad j, hcoherent j, hweak j⟩
  have hRepresentatives : ∀ j : ℕ,
      ∃ vj : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn vj U ∧
        vj =ᵐ[volume.restrict U] (u j) ∧
        PParabolic.IsPParabolic p U vj ∧
        ∀ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q U → q =ᵐ[volume.restrict U] (u j) →
          ∀ z ∈ U, vj z = q z := by
    intro j
    exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_continuous_representative hn p U hUopen (u j) (hIsWeak j)
      (hLocalBound j)
  choose v hRepContinuous hRepAE hRepParabolic hRepUnique using hRepresentatives
  have hPublicRep : ∀ j,
      PParabolic.IsWeakSolution p U (u j) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
      ContinuousOn (v j) U ∧
      v j =ᵐ[volume.restrict U] (u j) ∧
      PParabolic.IsPParabolic p U (v j) ∧
      ∀ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q U → q =ᵐ[volume.restrict U] (u j) →
        ∀ z ∈ U, v j z = q z := by
    intro j
    exact ⟨hIsWeak j,hshare j,hRepContinuous j,hRepAE j,hRepParabolic j,hRepUnique j⟩
  refine ⟨S,M,u,v,hM,?_,hbT,hPublicRep,?_⟩
  · intro j t
    simpa [T] using hSolBound j t
  · intro ζ hζ haζ ε hε
    let hζset : ζ ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪
        (frontier D ×ˢ Icc a b) := Or.inr hζ
    have hboundaryResult := Wiener.Resolutivity.Dirichlet.dd42_lateral_estimates
      (hn := hn) (p := p) (lo := lo) (hi := hi) (hnondeg := hnondeg)
      (hfaces := hfaces) (D := D) (hDbox := hDbox) (hD := hD) (hDb := hDb)
      (a := a) (b := b) (_hab := hab) (f := f) (ζ := ζ) (hζ := hζ)
      (hζset := hζset) (haζ := haζ) (H := H) (hH := hH) (hbT := hbT)
      (e := e) (G := G) (F := F) (heCont := heCont)
      (heBoundary := heBoundary) (hFto := hFto) (hUniform := hUniform)
      (S := S) (M := M) (u := u) (v := v) (hbound := hbound)
      (w := w) (d := d) (rep := rep) (grad := grad)
      (hboch := by simpa [U,PParabolic.spaceTimeCylinder] using hboch)
      (hcoherent := by simpa [U,PParabolic.spaceTimeCylinder] using hcoherent)
      (hweak := by simpa [U,PParabolic.spaceTimeCylinder] using hweak)
      (hw := hw) (hUrep := hUrep) (hd := hd) (hderiv := hderiv)
      (hrepmeas := hrepmeas) (hrepsec := hrepsec)
      (hdecomp := by simpa [U,PParabolic.spaceTimeCylinder] using hdecomp)
      (hRepContinuous := by
        simpa [U,PParabolic.spaceTimeCylinder] using hRepContinuous)
      (hRepAE := by simpa [U,PParabolic.spaceTimeCylinder] using hRepAE)
    obtain ⟨J,Nbd,r,hNo,hNc,hr,hExtHalf,hLiftHalf,hSand,hLocal⟩ :=
      hboundaryResult ε hε
    refine ⟨J,Nbd,r,hNo,hNc,hr,hExtHalf,?_,?_,?_⟩
    · intro j hj y hy
      have h := hLiftHalf j hj y hy
      simpa [T] using h
    · intro j hj y hy
      have h := hSand j hj y hy
      simpa [T] using h
    · intro j hj
      obtain ⟨hae,hpt⟩ := hLocal j hj
      refine ⟨?_,?_⟩
      · simpa [T] using hae
      · intro z hz
        exact hpt z hz

end Wiener.Resolutivity.Dirichlet

end
