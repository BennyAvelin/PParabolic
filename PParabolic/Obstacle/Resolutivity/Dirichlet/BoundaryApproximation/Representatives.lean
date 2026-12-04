/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Supersolutions.Classes
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.Bottom
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.LiftBound
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryDecayIteration.EnergyAdapter
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.FinalJointAE
import PParabolic.Obstacle.Resolutivity.Dirichlet.InteriorContinuityOfRepresentatives
import PParabolic.Dirichlet.BoxUnion.BoundaryApproximation
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.LateralLimit
import PParabolic.Supersolutions.Majorants
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open Wiener.LocalEnergy.Weak Wiener.Resolutivity.Dirichlet
open scoped Topology ENNReal ContDiff

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

private theorem dd42_continuous_le_of_ae_on_open
    {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) (hUopen : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f ≤ᵐ[volume.restrict U] g) :
    ∀ z ∈ U, f z ≤ g z := by
  intro z hz
  by_contra hnot
  have hstrict : g z < f z := lt_of_not_ge hnot
  have hfAt : ContinuousAt f z := (hf z hz).continuousAt (hUopen.mem_nhds hz)
  have hgAt : ContinuousAt g z := (hg z hz).continuousAt (hUopen.mem_nhds hz)
  have hdiff : ContinuousAt (fun y => f y - g y) z := hfAt.sub hgAt
  have hpos : {y | 0 < f y - g y} ∈ 𝓝 z :=
    hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hUopen.mem_nhds hz) hpos)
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

private theorem dd42_patch_continuousOn
    {n : ℕ} (C U P : Set (PParabolic.Space n × ℝ))
    (hUopen : IsOpen U) (F v : PParabolic.Space n × ℝ → ℝ)
    (hF : ContinuousOn F C) (hv : ContinuousOn v U)
    (hcover : ∀ z ∈ C, z ∈ U ∨ z ∈ P)
    (hboundary : ∀ z ∈ P, ∀ ε : ℝ, 0 < ε →
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ y ∈ U, dist y z < ρ → dist (v y) (F z) < ε) :
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn w C ∧
      (∀ z ∈ C, z ∈ U → w z = v z) ∧
      (∀ z ∈ C, z ∉ U → w z = F z) := by
  classical
  let w : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ U then v z else F z
  have hwU : ∀ z ∈ U, w z = v z := by
    intro z hz
    simp [w, hz]
  have hwP : ∀ z ∉ U, w z = F z := by
    intro z hz
    simp [w, hz]
  have hwcont : ContinuousOn w C := by
    intro z hzC
    change Tendsto w (𝓝[C] z) (𝓝 (w z))
    by_cases hzU : z ∈ U
    · have hvat : ContinuousAt v z := (hv z hzU).continuousAt (hUopen.mem_nhds hzU)
      have hUmem : U ∈ 𝓝 z := hUopen.mem_nhds hzU
      obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.mp hUmem
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨rV, hrV, hballV⟩ := Metric.continuousAt_iff.mp hvat ε hε
      let r := min rU rV
      have hr : 0 < r := lt_min hrU hrV
      have hball : Metric.ball z r ∩ C ∈ 𝓝[C] z := by
        apply Metric.mem_nhdsWithin_iff.mpr
        exact ⟨r, hr, subset_rfl⟩
      filter_upwards [hball] with y hy
      have hyC : y ∈ C := hy.2
      have hyd : dist y z < r := Metric.mem_ball.mp hy.1
      have hyU : y ∈ U := hballU (Metric.mem_ball.mpr (lt_of_lt_of_le hyd (min_le_left _ _)))
      rw [hwU y hyU, hwU z hzU]
      exact hballV (lt_of_lt_of_le hyd (min_le_right _ _))
    · have hzP : z ∈ P := (hcover z hzC).resolve_left hzU
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨rB, hrB, hbound⟩ := hboundary z hzP (ε / 2) (by linarith)
      have hFevent : ∀ᶠ y in 𝓝[C] z, dist (F y) (F z) < ε / 2 := by
        filter_upwards [((hF z hzC) (Metric.ball_mem_nhds (F z) (by linarith : 0 < ε / 2)))]
          with y hy
        exact Metric.mem_ball.mp hy
      have hball : Metric.ball z rB ∩ C ∈ 𝓝[C] z := by
        apply Metric.mem_nhdsWithin_iff.mpr
        exact ⟨rB, hrB, subset_rfl⟩
      filter_upwards [hFevent, hball] with y hyF hyball
      have hyC : y ∈ C := hyball.2
      have hyd : dist y z < rB := Metric.mem_ball.mp hyball.1
      by_cases hyU : y ∈ U
      · rw [hwU y hyU, hwP z hzU]
        exact lt_trans (hbound y hyU hyd) (by linarith)
      · have hyP : y ∈ P := (hcover y hyC).resolve_left hyU
        rw [hwP y hyU, hwP z hzU]
        exact lt_trans hyF (by linarith)
  exact ⟨w, hwcont, (by intro z hzC hzU; simp [w, hzU]),
    (by intro z hzC hzU; simp [w, hzU])⟩

private theorem dd42_fixed_lateral_boundary_limit
    {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hD : IsOpen D) (_hDb : Bornology.IsBounded D)
    (a T : ℝ) (hT : a < T)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a T) (u v : PParabolic.Space n × ℝ → ℝ)
    (hboch : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a T) u)
    (grad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D a T) u grad)
    (hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a T),
      (∫ z in PParabolic.spaceTimeCylinder D a T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u grad φ z) = 0)
    (M : ℝ)
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a T), |u z| ≤ M)
    (w : ℝ → PParabolic.MixedGraph p hD)
    (hw : MemLp w p.q (volume.restrict (Ioo a T)))
    (Upath : PParabolic.FunctionSpaces.Evolution.HPath D a T)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a T] Upath.interior)
    (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (volume.restrict (Ioo a T)))
    (hderiv : ∀ (v' : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a T →
      (∫ t in Ioo a T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v') * deriv φ t) =
        -(∫ t in Ioo a T, d t v' * φ t))
    (rep : PParabolic.Space n × ℝ → ℝ)
    (hrepmeas : AEStronglyMeasurable rep
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a T)))
    (hrepsec : ∀ᵐ t ∂volume.restrict (Ioo a T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x)
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a T), u z = F.toFun z + rep z)
    (hRepContinuous : ContinuousOn v (PParabolic.spaceTimeCylinder D a T))
    (hRepAE : v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D a T)] u)
    (ζ : PParabolic.Space n × ℝ) (hζ : ζ.1 ∈ frontier D)
    (haζ : a < ζ.2) (hζT : ζ.2 < T) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ z ∈ PParabolic.spaceTimeCylinder D a T,
        dist z ζ < ρ → |v z - F.toFun ζ| ≤ 2*ε := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a T
  let uFam : Unit → PParabolic.Space n × ℝ → ℝ := fun _ => u
  let FFam : Unit → PParabolic.Space n × ℝ → ℝ := fun _ => F.toFun
  let G : Unit → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun _ => grad
  let wFam : Unit → ℝ → PParabolic.MixedGraph p hD := fun _ => w
  let dFam : Unit → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun _ => d
  let repFam : Unit → PParabolic.Space n × ℝ → ℝ := fun _ => rep
  let UpathFam : Unit → PParabolic.FunctionSpaces.Evolution.HPath D a T := fun _ => Upath
  have hFsm : ∀ i : Unit, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      closure D ×ˢ Icc a T ⊆ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) (FFam i) V := by
    intro i
    exact ⟨F.neighborhood,F.isOpen,F.contains,F.smooth⟩
  have hzClosure : ζ.1 ∈ closure D := frontier_subset_closure hζ
  have hzPar : ζ ∈ (frontier D ×ˢ Icc a T) ∪ (closure D ×ˢ ({a} : Set ℝ)) := by
    left
    exact ⟨hζ, ⟨le_of_lt haζ, le_of_lt hζT⟩⟩
  have hzF : ζ ∈ F.neighborhood := F.contains ⟨hzClosure, ⟨le_of_lt haζ, le_of_lt hζT⟩⟩
  have hFat : ContinuousAt F.toFun ζ :=
    F.smooth.continuousOn.continuousAt (F.isOpen.mem_nhds hzF)
  intro ε hε
  have hε2 : 0 < ε/2 := by linarith
  obtain ⟨δ,hδ,hFδ⟩ := Metric.continuousAt_iff.mp hFat (ε/2) hε2
  let Nbd : Set (PParabolic.Space n × ℝ) := Metric.ball ζ δ
  have hNopen : IsOpen Nbd := Metric.isOpen_ball
  have hNcenter : ζ ∈ Nbd := Metric.mem_ball_self hδ
  have hBoundary : ∀ i : Unit, ∀ y ∈
      (((frontier D ×ˢ Icc a T) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd),
      FFam i y ≤ F.toFun ζ + ε := by
    intro i y hy
    have hyd : dist y ζ < δ := by
      exact Metric.mem_ball.mp hy.2
    have hFy := hFδ hyd
    rw [Real.dist_eq] at hFy
    have hright := (abs_lt.mp hFy).2
    exact le_of_lt (by linarith)
  have hdecay := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_decay_family_unconditional_joint
    hn p Unit N lo hi hnondeg hfaces D hDbox hD a T hT ζ.1 hζ ζ.2 haζ hζT
    (F.toFun ζ + ε) M Nbd hNopen hNcenter uFam FFam G wFam dFam repFam
    (fun _ => hboch) (fun _ => hcoherent) (fun _ => hweak) (fun _ => hbound)
    hFsm (fun _ => hw) UpathFam
    (fun _ => hUrep) (fun _ => hd) (fun _ => hderiv) (fun _ => hrepmeas)
    (fun _ => hrepsec) (fun _ => hdecomp)
  obtain ⟨r₀,hr₀,hupper,_hlower⟩ := hdecay.1 ε hε
  have hupper' := hupper hBoundary
  have hBoundaryLow : ∀ i : Unit, ∀ y ∈
      (((frontier D ×ˢ Icc a T) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd),
      F.toFun ζ - ε ≤ FFam i y := by
    intro i y hy
    have hyd : dist y ζ < δ := Metric.mem_ball.mp hy.2
    have hFy := hFδ hyd
    rw [Real.dist_eq] at hFy
    have hleft := (abs_lt.mp hFy).1
    linarith
  have hdecayLow := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_decay_family_unconditional_joint
    hn p Unit N lo hi hnondeg hfaces D hDbox hD a T hT ζ.1 hζ ζ.2 haζ hζT
    (F.toFun ζ - ε) M Nbd hNopen hNcenter uFam FFam G wFam dFam repFam
    (fun _ => hboch) (fun _ => hcoherent) (fun _ => hweak) (fun _ => hbound)
    hFsm (fun _ => hw) UpathFam (fun _ => hUrep) (fun _ => hd) (fun _ => hderiv)
    (fun _ => hrepmeas) (fun _ => hrepsec) (fun _ => hdecomp)
  obtain ⟨r₁,hr₁,_hupperLow,hdown⟩ := hdecayLow.1 ε hε
  have hdown' := hdown hBoundaryLow
  let r : ℝ := min ((min r₀ r₁)/2) (min ((ζ.2-a)/2) ((T-ζ.2)/2))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr0 : r < r₀ := by
    dsimp [r]
    have hmin : min r₀ r₁ ≤ r₀ := min_le_left _ _
    have hminpos : 0 < min r₀ r₁ := lt_min hr₀ hr₁
    have hhalf : (min r₀ r₁)/2 < r₀ := by linarith
    exact lt_of_le_of_lt (min_le_left _ _) hhalf
  have hr1 : r < r₁ := by
    dsimp [r]
    have hmin : min r₀ r₁ ≤ r₁ := min_le_right _ _
    have hminpos : 0 < min r₀ r₁ := lt_min hr₀ hr₁
    have hhalf : (min r₀ r₁)/2 < r₁ := by linarith
    exact lt_of_le_of_lt (min_le_left _ _) hhalf
  let V : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ Ioo (ζ.2-r) (ζ.2+r)
  let Q : Set (PParabolic.Space n × ℝ) :=
    (D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r) ×ˢ Ioo (ζ.2-r) (ζ.2+r)
  have hQsub : Q ⊆ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ Ioo (ζ.2-r) (ζ.2+r) := by
    rintro z ⟨⟨_,hx⟩,ht⟩
    exact ⟨hx,ht⟩
  have hCubeOpen : IsOpen (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r) := by
    dsimp [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube]
    exact PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hQmeas : MeasurableSet Q := by
    dsimp [Q]
    exact (hD.inter hCubeOpen).measurableSet.prod measurableSet_Ioo
  have hQae : ∀ᵐ z ∂volume.restrict Q,
      F.toFun ζ - 2*ε ≤ u z ∧ u z ≤ F.toFun ζ + 2*ε := by
    have htruncHigh : ∀ᵐ z ∂volume.restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ Ioo (ζ.2-r) (ζ.2+r)),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u (F.toFun ζ + ε) z ≤ ε := by
      exact hupper' () r hr hr0
    have htruncLow : ∀ᵐ z ∂volume.restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube ζ.1 r ×ˢ Ioo (ζ.2-r) (ζ.2+r)),
        (if z.1 ∈ D then max (F.toFun ζ - ε - u z) 0 else 0) ≤ ε := by
      exact hdown' () r hr hr1
    have htruncHighQ := ae_mono (Measure.restrict_mono hQsub le_rfl) htruncHigh
    have htruncLowQ := ae_mono (Measure.restrict_mono hQsub le_rfl) htruncLow
    have hhigh : ∀ᵐ z ∂volume.restrict Q, u z ≤ F.toFun ζ + 2*ε := by
      filter_upwards [htruncHighQ, ae_restrict_mem hQmeas] with z htrunc hzQ
      have hu : z.1 ∈ D := hzQ.1.1
      have hmax : max (u z - (F.toFun ζ + ε)) 0 ≤ ε := by
        simpa [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation, hu] using htrunc
      have := le_trans (le_max_left (u z - (F.toFun ζ + ε)) 0) hmax
      linarith
    have hlow : ∀ᵐ z ∂volume.restrict Q, F.toFun ζ - 2*ε ≤ u z := by
      filter_upwards [htruncLowQ, ae_restrict_mem hQmeas] with z htrunc hzQ
      have hu : z.1 ∈ D := hzQ.1.1
      have hmax : max (F.toFun ζ - ε - u z) 0 ≤ ε := by
        simpa [hu] using htrunc
      have := le_trans (le_max_left (F.toFun ζ - ε - u z) 0) hmax
      linarith
    filter_upwards [hlow, hhigh] with z hlo hhi
    exact ⟨hlo,hhi⟩
  have hVopen : IsOpen V := by
    dsimp [V,PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo
  have hzV : ζ ∈ V := by
    dsimp [V]
    constructor
    · apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff ζ.1 ζ.1 r).2
      intro i
      simp [hr]
    · constructor <;> linarith
  obtain ⟨ρ,hρ,hballV⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hzV)
  let O := Metric.ball ζ ρ ∩ U
  have hOopen : IsOpen O := Metric.isOpen_ball.inter (hD.prod isOpen_Ioo)
  have hOsubU : O ⊆ U := Set.inter_subset_right
  have hOsubQ : O ⊆ Q := by
    rintro z ⟨hzball,hzU⟩
    have hzV' := hballV (Metric.mem_ball.mp hzball)
    exact ⟨⟨hzU.1,hzV'.1⟩,hzV'.2⟩
  have hpoint := dd42_ae_bounds_to_pointwise U O Q hOopen hOsubU hOsubQ
    u v (F.toFun ζ - 2*ε) (F.toFun ζ + 2*ε) hRepAE hRepContinuous hQae
  refine ⟨ρ,hρ,?_⟩
  intro z hzU hdist
  have hzO : z ∈ O := ⟨Metric.mem_ball.mpr hdist, hzU⟩
  have ⟨hlo,hhi⟩ := hpoint z hzO
  rw [abs_le]
  constructor <;> linarith

private theorem dd42_fixed_bottom_boundary_limit
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a H : ℝ) (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hboch : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a (a+H)) u)
    (hRepContinuous : ContinuousOn v
      (PParabolic.spaceTimeCylinder D a (a+H)))
    (hRepAE : v =ᵐ[volume.restrict
      (PParabolic.spaceTimeCylinder D a (a+H))] u)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => S.path.interior t x + F.toFun (x,t.val)))
    (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ closure D) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ z ∈ PParabolic.spaceTimeCylinder D a (a+H),
        dist z (x₀,a) < ρ → |v z - F.toFun (x₀,a)| ≤ 2*ε := by
  classical
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))
  have hDne : D.Nonempty := by
    by_contra hne
    have hEq : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst D
    simp at hx₀
  have hPsub : P ⊆ F.neighborhood := by
    rintro z (hz|hz)
    · exact F.contains ⟨hz.1, by rw [hz.2]; exact ⟨le_rfl, le_add_of_nonneg_right hH.le⟩⟩
    · exact F.contains ⟨frontier_subset_closure hz.1, hz.2⟩
  have hFcontinuous : ContinuousOn F.toFun P :=
    F.smooth.continuousOn.mono hPsub
  let Fseq : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H) := fun _ => F
  let Sseq : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (Fseq j) := fun _ => S
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ P, |(Fseq j).toFun z - F.toFun z| < ε := by
    intro ε hε
    refine ⟨0,?_⟩
    intro j hj z hz
    simpa [Fseq] using hε
  intro ε hε
  let Hpos : 0 < H := hH
  have hbarrier := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_bottom_barrier_sandwich hn p hD hDb hDne Hpos
    F.toFun hFcontinuous Fseq hconv Sseq x₀ hx₀ ε hε
  dsimp only at hbarrier
  rcases hbarrier with ⟨M,r,J,m,K,L,yM,hMpos,hMF,hMS,hr,hcompact,
    hfnear,hconvLate,hFnear,hmpos,hyMP,hyr,hyMQ,hmin,hK,hL,hineq⟩
  obtain ⟨hbarrierLow,hbarrierHigh⟩ := hineq J le_rfl
  have hKpos : 0 < K := by
    have hnum : 0 < 2*M + |F.toFun (x₀,a)| + 1 := by positivity
    exact lt_of_lt_of_le (div_pos hnum hmpos) hK
  have hKnonneg : 0 ≤ K := le_trans
    (div_nonneg (by positivity : 0 ≤ 2*M + |F.toFun (x₀,a)| + 1) hmpos.le) hK
  have hLpos : 0 < L := lt_of_lt_of_le hKpos
    (le_trans (le_max_left K (↑n * (K * (p.val/(p.val-1)))^(p.val-1))) hL)
  have hLnonneg : 0 ≤ L := le_trans hKnonneg
    (le_trans (le_max_left K (↑n * (K * (p.val/(p.val-1)))^(p.val-1))) hL)
  let q : ℝ := p.val/(p.val-1)
  have hq : 1 ≤ q := by
    have hp : 1 < p.val := p.one_lt
    dsimp [q]
    rw [one_le_div (sub_pos.mpr hp)]
    linarith
  let η : ℝ := min 1 (ε/(4*(K+1)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηone : η ≤ 1 := min_le_left _ _
  have hηscale : η ≤ ε/(4*(K+1)) := min_le_right _ _
  have hKη : K*η ≤ ε/4 := by
    have hden : 0 < K+1 := by linarith
    have hfrac : K/(K+1) ≤ 1 := (div_le_one hden).2 (by linarith)
    have hscale : K*η ≤ K*(ε/(4*(K+1))) :=
      mul_le_mul_of_nonneg_left hηscale hKnonneg
    have heq : K*(ε/(4*(K+1))) = (ε/4)*(K/(K+1)) := by
      field_simp
    calc
      K*η ≤ K*(ε/(4*(K+1))) := hscale
      _ = (ε/4)*(K/(K+1)) := heq
      _ ≤ ε/4 := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ ε/4))
  have hLden : 0 < L+1 := by linarith
  let τ : ℝ := min ((a+H-a)/2) (ε/(4*(L+1)))
  have hτ : 0 < τ := by
    have hhalf : 0 < (a+H-a)/2 := by linarith
    dsimp [τ]
    positivity
  have hτend : τ ≤ (a+H-a)/2 := min_le_left _ _
  have hτscale : τ ≤ ε/(4*(L+1)) := min_le_right _ _
  have hLτ : L*τ ≤ ε/4 := by
    have hfrac : L/(L+1) ≤ 1 := (div_le_one hLden).2 (by linarith)
    have hscale : L*τ ≤ L*(ε/(4*(L+1))) :=
      mul_le_mul_of_nonneg_left hτscale hLnonneg
    have heq : L*(ε/(4*(L+1))) = (ε/4)*(L/(L+1)) := by
      field_simp
    calc
      L*τ ≤ L*(ε/(4*(L+1))) := hscale
      _ = (ε/4)*(L/(L+1)) := heq
      _ ≤ ε/4 := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ ε/4))
  have hspaceCont : ContinuousAt
      (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x₀)) x₀ := by
    have hcont : Continuous
        (fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVecL n (x-x₀)‖) := by
      exact continuous_norm.comp
        ((PParabolic.HilbertVec.ofVecL n).continuous.comp
          (continuous_id.sub continuous_const))
    have hAt : ContinuousAt
        (fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVecL n (x-x₀)‖) x₀ :=
      Continuous.continuousAt (x := x₀) hcont
    convert hAt using 1
    ext x
    rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply]
  obtain ⟨δx,hδx,hspace⟩ := Metric.continuousAt_iff.mp hspaceCont η hη
  have hspaceSmall : ∀ x, dist x x₀ < δx →
      PParabolic.spatialLength (x-x₀) < η := by
    intro x hx
    have hdist := hspace hx
    have hzero : PParabolic.spatialLength (x₀-x₀) = 0 := by simp [PParabolic.spatialLength]
    rw [hzero, Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  let ρ : ℝ := min δx τ
  have hρ : 0 < ρ := lt_min hδx hτ
  let U : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder D a (a+H)
  let O : Set (PParabolic.Space n × ℝ) := Metric.ball (x₀,a) ρ ∩ U
  have hUopen : IsOpen U := hD.prod isOpen_Ioo
  have hOopen : IsOpen O := Metric.isOpen_ball.inter hUopen
  have hOmeas : MeasurableSet O := hOopen.measurableSet
  have hOsubU : O ⊆ U := Set.inter_subset_right
  have hBallBarrier : ∀ z ∈ O,
      K*PParabolic.spatialLength (z.1-x₀)^q + L*(z.2-a) < ε/2 := by
    intro z hz
    have hdist : dist z (x₀,a) < ρ := Metric.mem_ball.mp hz.1
    have hdx : dist z.1 x₀ ≤ dist z (x₀,a) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have hdt : dist z.2 a ≤ dist z (x₀,a) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have hlensmall : PParabolic.spatialLength (z.1-x₀) < η :=
      hspaceSmall z.1 (lt_of_le_of_lt hdx (lt_of_lt_of_le hdist (min_le_left _ _)))
    have hlenpos : 0 ≤ PParabolic.spatialLength (z.1-x₀) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      positivity
    have hlenpow : PParabolic.spatialLength (z.1-x₀)^q ≤ PParabolic.spatialLength (z.1-x₀) :=
      Real.rpow_le_self_of_le_one hlenpos (le_trans (le_of_lt hlensmall) hηone) hq
    have htimepos : 0 < z.2-a := by linarith [hz.2.2.1]
    have htime : z.2-a < τ := by
      have hdist' : dist z.2 a < τ :=
        lt_of_le_of_lt hdt (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [Real.dist_eq] at hdist'
      exact (abs_lt.mp hdist').2
    have hspatial : K*PParabolic.spatialLength (z.1-x₀)^q < ε/4 := by
      calc
        K*PParabolic.spatialLength (z.1-x₀)^q ≤ K*PParabolic.spatialLength (z.1-x₀) :=
          mul_le_mul_of_nonneg_left hlenpow hKnonneg
        _ < K*η := mul_lt_mul_of_pos_left hlensmall hKpos
        _ ≤ ε/4 := hKη
    have htimeBound : L*(z.2-a) < ε/4 := by
      calc
        L*(z.2-a) < L*τ := mul_lt_mul_of_pos_left htime hLpos
        _ ≤ ε/4 := hLτ
    linarith
  have hmeasure : (PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H))) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
    simp only [PParabolic.FunctionSpaces.spatialMeasure, U, PParabolic.spaceTimeCylinder,
      Measure.prod_restrict, Measure.volume_eq_prod]
  let fu : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ O then u z else 0
  let gu : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ O then F.toFun (x₀,a)+2*ε else 0
  let fl : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ O then F.toFun (x₀,a)-2*ε else 0
  have humeas : AEStronglyMeasurable u
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H)))) := by
    rw [hmeasure]
    exact hboch.1
  have hfu : AEStronglyMeasurable fu
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H)))) := by
    have hpiece : Measurable (fun z => if z ∈ O then humeas.mk u z else 0) :=
      Measurable.ite hOmeas humeas.stronglyMeasurable_mk.measurable measurable_const
    have hEq : (fun z => if z ∈ O then humeas.mk u z else 0) =ᵐ[
        (PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H)))] fu := by
      filter_upwards [humeas.ae_eq_mk] with z hz
      simp [fu, hz]
    exact hpiece.aestronglyMeasurable.congr hEq
  have hgu : AEStronglyMeasurable gu
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H)))) := by
    exact (Measurable.ite hOmeas measurable_const measurable_const).aestronglyMeasurable
  have hfl : AEStronglyMeasurable fl
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H)))) := by
    exact (Measurable.ite hOmeas measurable_const measurable_const).aestronglyMeasurable
  let hbot := hineq J le_rfl
  have hsecUpperTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, fu (x,t.val) ≤ gu (x,t.val) := by
    filter_upwards [hbarrierHigh,hshare] with t hb hs
    filter_upwards [hb,hs] with x hx hsx
    by_cases hz : (x,(t : ℝ)) ∈ O
    · have hGoal : u (x,(t : ℝ)) ≤ F.toFun (x₀,a)+2*ε := by
        have hsmall := hBallBarrier (x,(t : ℝ)) hz
        have hpath : S.path.interior t x = S.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := rfl
        have hbar : S.path.interior t x + F.toFun (x,(t : ℝ)) ≤
            F.toFun (x₀,a)+ε +
              (K*PParabolic.spatialLength (x-x₀)^q + L*((t : ℝ)-a)) := by
          rw [hpath]
          simpa [Fseq,Sseq,q] using hx
        dsimp [q] at hsmall hbar
        rw [hsx]
        linarith
      simpa [fu, gu, hz] using hGoal
    · simp [fu, gu, hz]
  have hsecUpper : ∀ᵐ t ∂volume.restrict (Ioo a (a+H)),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, fu (x,t) ≤ gu (x,t) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := a+H)
      (P := fun t : ℝ => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, fu (x,t) ≤ gu (x,t))).mp
      hsecUpperTime
  have hsecLowerTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, fl (x,t.val) ≤ fu (x,t.val) := by
    filter_upwards [hbarrierLow,hshare] with t hb hs
    filter_upwards [hb,hs] with x hx hsx
    by_cases hz : (x,(t : ℝ)) ∈ O
    · have hGoal : F.toFun (x₀,a)-2*ε ≤ u (x,(t : ℝ)) := by
        have hsmall := hBallBarrier (x,(t : ℝ)) hz
        have hpath : S.path.interior t x = S.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := rfl
        have hbar : F.toFun (x₀,a)-ε -
            (K*PParabolic.spatialLength (x-x₀)^q + L*((t : ℝ)-a)) ≤
            S.path.interior t x + F.toFun (x,(t : ℝ)) := by
          rw [hpath]
          simpa [Fseq,Sseq,q] using hx
        dsimp [q] at hsmall hbar
        rw [hsx]
        linarith
      simpa [fl, fu, hz] using hGoal
    · simp [fl, fu, hz]
  have hsecLower : ∀ᵐ t ∂volume.restrict (Ioo a (a+H)),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, fl (x,t) ≤ fu (x,t) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := a+H)
      (P := fun t : ℝ => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, fl (x,t) ≤ fu (x,t))).mp
      hsecLowerTime
  have hprodUpper := dd42_ae_product_le_of_sections
    (PParabolic.FunctionSpaces.spatialMeasure D) (volume.restrict (Ioo a (a+H))) fu gu hfu hgu hsecUpper
  have hprodLower := dd42_ae_product_le_of_sections
    (PParabolic.FunctionSpaces.spatialMeasure D) (volume.restrict (Ioo a (a+H))) fl fu hfl hfu hsecLower
  have hprodUpperU : ∀ᵐ z ∂volume.restrict U, fu z ≤ gu z := by
    rw [← hmeasure]
    exact hprodUpper
  have hprodLowerU : ∀ᵐ z ∂volume.restrict U, fl z ≤ fu z := by
    rw [← hmeasure]
    exact hprodLower
  have hOupper : ∀ᵐ z ∂volume.restrict O,
      u z ≤ F.toFun (x₀,a)+2*ε := by
    filter_upwards [ae_mono (Measure.restrict_mono hOsubU le_rfl) hprodUpperU,
      ae_restrict_mem hOmeas] with z hz hzO
    simpa [fu, gu, hzO] using hz
  have hOlower : ∀ᵐ z ∂volume.restrict O,
      F.toFun (x₀,a)-2*ε ≤ u z := by
    filter_upwards [ae_mono (Measure.restrict_mono hOsubU le_rfl) hprodLowerU,
      ae_restrict_mem hOmeas] with z hz hzO
    simpa [fl, fu, hzO] using hz
  have hOall : ∀ᵐ z ∂volume.restrict O,
      F.toFun (x₀,a)-2*ε ≤ u z ∧ u z ≤ F.toFun (x₀,a)+2*ε := by
    filter_upwards [hOlower,hOupper] with z hlo hhi
    exact ⟨hlo,hhi⟩
  have hpoint := dd42_ae_bounds_to_pointwise U O O hOopen hOsubU subset_rfl
    u v (F.toFun (x₀,a)-2*ε) (F.toFun (x₀,a)+2*ε) hRepAE hRepContinuous hOall
  refine ⟨ρ,hρ,?_⟩
  intro z hzU hdist
  have hzO : z ∈ O := ⟨Metric.mem_ball.mpr hdist,hzU⟩
  obtain ⟨hlo,hhi⟩ := hpoint z hzO
  rw [abs_le]
  constructor <;> linarith

/-- For one source energy solution and its smooth lift, the continuous
representative extends to the original closed cylinder with the lift's
boundary values. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd42_representatives
    {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+((b-a)+δ)))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb (show 0 < (b-a)+δ by linarith) F) :
    let H : ℝ := (b-a)+δ
    let T : ℝ := a+H
    let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a T
    let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)
    ∃ u v w : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p U u ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => S.path.interior t x + F.toFun (x,t.val))) ∧
      ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
      (∀ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q U → q =ᵐ[volume.restrict U] u →
        ∀ z ∈ U, v z = q z) ∧
      (∀ z ∈ P, ∀ ε : ℝ, 0 < ε →
        ∃ ρ : ℝ, 0 < ρ ∧
          ∀ y ∈ U, dist y z < ρ → dist (v y) (F.toFun z) < ε) ∧
      ContinuousOn w C ∧
      (∀ z ∈ C, z ∈ U → w z = v z) ∧
      (∀ z ∈ P, w z = F.toFun z) ∧
      (∀ x ∈ D, (x,b) ∈ U) := by
  classical
  let H : ℝ := (b-a)+δ
  let T : ℝ := a+H
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a T
  let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)
  have hH : 0 < H := by dsimp [H]; linarith
  have hT : a < T := by dsimp [T]; linarith
  have hbT : b < T := by dsimp [T,H]; linarith
  let Ucyl : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder D a T
  have henergy := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd34_energy_source_binders hn p hD hDb hH F S
  obtain ⟨wcor,hw,hUrep,d,hd,hderiv,u,rep,grad,hboch,hcoherent,hweak,
    hrepsec,hdecomp,M,hbound⟩ := henergy
  have hFsub : Ucyl ⊆ F.neighborhood := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact F.contains ⟨subset_closure hx, ⟨ht.1.le,ht.2.le⟩⟩
  have hFmeas : AEStronglyMeasurable F.toFun (volume.restrict Ucyl) := by
    exact (F.smooth.continuousOn.mono hFsub).aestronglyMeasurable
      (hD.measurableSet.prod measurableSet_Ioo)
  have hdecompAE :
      (fun z => u z - F.toFun z) =ᵐ[volume.restrict Ucyl] rep := by
    filter_upwards [hdecomp] with z hz
    linarith
  have hrepmeas : AEStronglyMeasurable rep (volume.restrict Ucyl) :=
    (hboch.1.sub hFmeas).congr hdecompAE
  have hmeasure : (PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a T)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict Ucyl := by
    simp only [PParabolic.FunctionSpaces.spatialMeasure, Ucyl, PParabolic.spaceTimeCylinder,
      Measure.prod_restrict, Measure.volume_eq_prod]
  have hdecompSections : ∀ᵐ t ∂volume.restrict (Ioo a T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u (x,t) = F.toFun (x,t) + rep (x,t) := by
    have hprod : ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a T)),
        u z = F.toFun z + rep z := by
      rw [hmeasure]
      exact hdecomp
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have hdecompTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u (x,t.val) = F.toFun (x,t.val) + rep (x,t.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := T)
      (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u (x,t) = F.toFun (x,t) + rep (x,t))).mpr hdecompSections
  have hrepTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep (x,t.val) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (wcor t.val) x :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := T)
      (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (wcor t) x)).mpr hrepsec
  have hpathSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (wcor t.val) x = S.path.interior t x := by
    filter_upwards [hUrep] with t ht
    exact Lp.ext_iff.mp ht
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => S.path.interior t x + F.toFun (x,t.val)) := by
    filter_upwards [hdecompTime,hrepTime,hpathSections] with t hdu hr hp
    filter_upwards [hdu,hr,hp] with x hdu hr hp
    calc
      u (x,t.val) = F.toFun (x,t.val) + rep (x,t.val) := hdu
      _ = F.toFun (x,t.val) + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (wcor t.val) x := by rw [hr]
      _ = F.toFun (x,t.val) + S.path.interior t x := by rw [hp]
      _ = S.path.interior t x + F.toFun (x,t.val) := by ring
  have hlocalBound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ Ucyl →
      ∃ M' : ℝ, 0 ≤ M' ∧
        ∀ᵐ z ∂volume.restrict E, |u z| ≤ M' := by
    intro E hE hEU
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono hEU le_rfl) hbound]
      with z hz
    exact le_trans hz (le_max_left M 0)
  have hUopen : IsOpen Ucyl := hD.prod isOpen_Ioo
  have hIsWeak : PParabolic.IsWeakSolution p Ucyl u :=
    ⟨hboch,grad,hcoherent,hweak⟩
  obtain ⟨v,hvcont,hvae,_hparabolic,hvunique⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_continuous_representative hn p Ucyl hUopen u hIsWeak hlocalBound
  have hlateral (z : PParabolic.Space n × ℝ) (hz : z.1 ∈ frontier D)
      (ha : a < z.2) (ht : z.2 < T) :
      ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ y ∈ Ucyl, dist y z < ρ → |v y - F.toFun z| ≤ 2*ε := by
    exact Wiener.Resolutivity.Dirichlet.dd42_fixed_lateral_boundary_limit hn p lo hi hnondeg hfaces D hDbox hD hDb
      a T hT F u v hboch grad hcoherent hweak M hbound wcor hw S.path hUrep
      d hd hderiv rep hrepmeas hrepsec hdecomp hvcont hvae z hz ha ht
  have hbottom (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ closure D) :
      ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ z ∈ Ucyl, dist z (x₀,a) < ρ →
          |v z - F.toFun (x₀,a)| ≤ 2*ε :=
    Wiener.Resolutivity.Dirichlet.dd42_fixed_bottom_boundary_limit hn p D hD hDb a H hH F S u v hboch
      hvcont hvae hshare x₀ hx₀
  have hCsubF : C ⊆ F.neighborhood := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact F.contains ⟨hx, ⟨ht.1, ht.2.trans hbT.le⟩⟩
  have hFcontC : ContinuousOn F.toFun C := F.smooth.continuousOn.mono hCsubF
  have hcover : ∀ z ∈ C, z ∈ Ucyl ∨ z ∈ P := by
    intro z hz
    rcases lt_or_eq_of_le hz.2.1 with hta|heq
    · by_cases hx : z.1 ∈ D
      · left
        exact ⟨hx, ⟨hta, lt_of_le_of_lt hz.2.2 hbT⟩⟩
      · right
        have hfront : z.1 ∈ frontier D := by
          rw [frontier, hD.interior_eq]
          exact ⟨hz.1,hx⟩
        exact Or.inr ⟨hfront,hz.2⟩
    · right
      left
      exact ⟨hz.1, by simp [heq]⟩
  have hboundary : ∀ z ∈ P, ∀ ε : ℝ, 0 < ε →
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ y ∈ Ucyl, dist y z < ρ → dist (v y) (F.toFun z) < ε := by
    intro z hz ε hε
    rcases hz with ⟨hx,ht⟩ | ⟨hx,ht⟩
    · have hta : z.2 = a := by simpa using ht
      obtain ⟨ρ,hρ,hlim⟩ := hbottom z.1 hx (ε/4) (by linarith)
      refine ⟨ρ,hρ,?_⟩
      intro y hyU hyd
      have hzpair : z = (z.1,a) := by ext <;> simp [hta]
      have hdist : dist y (z.1,a) < ρ := by
        rw [← hzpair]
        exact hyd
      have hlim' := hlim y hyU hdist
      have heqF : F.toFun z = F.toFun (z.1,a) := congrArg F.toFun hzpair
      have habs : |v y - F.toFun z| ≤ ε/2 := by
        rw [heqF]
        nlinarith [hlim']
      rw [Real.dist_eq]
      linarith
    · by_cases hta : z.2 = a
      · obtain ⟨ρ,hρ,hlim⟩ := hbottom z.1
          (frontier_subset_closure hx) (ε/4) (by linarith)
        refine ⟨ρ,hρ,?_⟩
        intro y hyU hyd
        have hzpair : z = (z.1,a) := by ext <;> simp [hta]
        have hdist : dist y (z.1,a) < ρ := by
          rw [← hzpair]
          exact hyd
        have hlim' := hlim y hyU hdist
        have heqF : F.toFun z = F.toFun (z.1,a) := congrArg F.toFun hzpair
        have habs : |v y - F.toFun z| ≤ ε/2 := by
          rw [heqF]
          nlinarith [hlim']
        rw [Real.dist_eq]
        linarith
      · have hta' : a < z.2 := lt_of_le_of_ne ht.1 (Ne.symm hta)
        have hzt : z.2 < T := lt_of_le_of_lt ht.2 hbT
        obtain ⟨ρ,hρ,hlim⟩ := hlateral z hx hta' hzt (ε/4) (by linarith)
        refine ⟨ρ,hρ,?_⟩
        intro y hyU hyd
        have hlim' := hlim y hyU hyd
        have habs : |v y - F.toFun z| ≤ ε/2 := by nlinarith [hlim']
        rw [Real.dist_eq]
        linarith
  obtain ⟨w,hWcont,hWinside,hWoutside⟩ :=
    Wiener.Resolutivity.Dirichlet.dd42_patch_continuousOn C Ucyl P hUopen F.toFun v hFcontC hvcont
      hcover hboundary
  have hPsubsetC : P ⊆ C := by
    rintro z (hz|hz)
    · rcases hz with ⟨hx,ht⟩
      have hta : z.2 = a := by simpa using ht
      exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨frontier_subset_closure hz.1,hz.2⟩
  have hPnotU : ∀ z ∈ P, z ∉ Ucyl := by
    intro z hz hzU
    rcases hz with ⟨_,ht⟩ | ⟨hx,ht⟩
    · have hta : z.2 = a := by simpa using ht
      have hfalse : a < a := by simpa [hta] using hzU.2.1
      exact (lt_irrefl a) hfalse
    · have hxnot : z.1 ∉ D := by
        intro hxD
        have hxI : z.1 ∈ interior D := by simpa [hD.interior_eq] using hxD
        have hfront : z.1 ∉ interior D := by
          have hx' := hx
          rw [frontier, hD.interior_eq] at hx'
          simpa [hD.interior_eq] using hx'.2
        exact hfront hxI
      exact hxnot hzU.1
  have hWboundary : ∀ z ∈ P, w z = F.toFun z := by
    intro z hz
    exact hWoutside z (hPsubsetC hz) (hPnotU z hz)
  refine ⟨u,v,w,hIsWeak,hshare,hvcont,hvae,hvunique,hboundary,hWcont,?_,hWboundary,?_⟩
  · intro z hzC hzU
    exact hWinside z hzC hzU
  · intro x hx
    change x ∈ D ∧ b ∈ Ioo a T
    exact ⟨hx,⟨hab,hbT⟩⟩

end Wiener.Resolutivity.Dirichlet

end
