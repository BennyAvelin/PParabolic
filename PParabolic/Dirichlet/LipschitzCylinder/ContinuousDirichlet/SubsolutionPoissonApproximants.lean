/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Approximation
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SubsolutionPoissonModification
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Existence
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.ExistsUnique
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.PointwiseContraction
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
public import PParabolic.Supersolutions.Majorants
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import Mathlib.Topology.TietzeExtension
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem spatialBox_isConnected_for_approximation {n : ℕ}
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i) :
    IsConnected (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  let E : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hconv : Convex ℝ E := by
    intro x hx y hy r s hr hs hrs
    change ∀ i, lo i < (r • x + s • y) i ∧ (r • x + s • y) i < hi i
    intro i
    change lo i < r * x i + s * y i ∧ r * x i + s * y i < hi i
    have hxl := (hx i).1
    have hyl := (hy i).1
    have hxu := (hx i).2
    have hyu := (hy i).2
    have hlow : 0 < r * (x i-lo i) + s * (y i-lo i) := by
      by_cases hr0 : r = 0
      · subst r
        have hs1 : s = 1 := by linarith
        simp [hs1]
        exact hyl
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        exact add_pos_of_pos_of_nonneg
          (mul_pos hrpos (sub_pos.mpr hxl))
          (mul_nonneg hs (le_of_lt (sub_pos.mpr hyl)))
    have hupp : 0 < r * (hi i-x i) + s * (hi i-y i) := by
      by_cases hr0 : r = 0
      · subst r
        have hs1 : s = 1 := by linarith
        simp [hs1]
        exact hyu
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        exact add_pos_of_pos_of_nonneg
          (mul_pos hrpos (sub_pos.mpr hxu))
          (mul_nonneg hs (le_of_lt (sub_pos.mpr hyu)))
    constructor
    · have heq : r*x i+s*y i = lo i+(r*(x i-lo i)+s*(y i-lo i)) := by
        calc
          r*x i+s*y i = (r+s)*lo i+(r*(x i-lo i)+s*(y i-lo i)) := by ring
          _ = lo i+(r*(x i-lo i)+s*(y i-lo i)) := by rw [hrs]; ring
      rw [heq]
      linarith
    · have heq : hi i = r*x i+s*y i+(r*(hi i-x i)+s*(hi i-y i)) := by
        calc
          hi i = (r+s)*hi i := by rw [hrs]; ring
          _ = r*x i+s*y i+(r*(hi i-x i)+s*(hi i-y i)) := by ring
      rw [heq]
      linarith
  have hne : E.Nonempty := by
    refine ⟨fun i => (lo i + hi i) / 2, ?_⟩
    intro i
    constructor <;> linarith [hbox i]
  exact hconv.isConnected hne

private def lowerSmoothLifting {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (ε : ℝ) : PParabolic.Existence.Replacement.SmoothLifting D a b :=
  { toFun := fun z => F.toFun z-ε
    neighborhood := F.neighborhood
    isOpen := F.isOpen
    contains := F.contains
    smooth := F.smooth.sub contDiffOn_const }

/-- Smooth approximants to the original continuous data on the full closed
active cylinder, chosen below the data on its parabolic boundary. -/
private theorem exists_one_sided_smooth_boundary_approximation {n : ℕ}
    (lo hi : PParabolic.Space n) (_hbox : ∀ i, lo i < hi i)
    (a b δ : ℝ) (hab : a < b) (_hδ : 0 < δ)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b)) :
    ∃ F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (b+δ),
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → (F j).toFun z ≤ v z) ∧
      TendstoUniformlyOn (fun j z => (F j).toFun z) v atTop
        (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) := by
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let K : Set (PParabolic.Space n × ℝ) := closure E ×ˢ Icc a b
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hK : IsCompact K := by
    dsimp [K, E]
    exact PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi |>.prod isCompact_Icc
  have hKclosed : IsClosed K := by
    dsimp [K, E]
    exact isClosed_closure.prod isClosed_Icc
  have hvK : Continuous (fun z : K => v z) :=
    hv.comp_continuous continuous_subtype_val (fun z => z.property)
  obtain ⟨e, hext⟩ := ContinuousMap.exists_extension
    hKclosed.isClosedEmbedding_subtypeVal (ContinuousMap.mk (fun z : K => v z) hvK)
  have heval (z : K) : e z = v z := by
    have h := congrArg (fun f : C(K, ℝ) => f z) hext
    simpa using h
  obtain ⟨L, hL, hKL, _hLuniv⟩ :=
    exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨χ, hχ, hχc, hχL, _hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_interior hKL
  let eFun : PParabolic.Space n × ℝ → ℝ := fun z => e z
  let e0 : PParabolic.Space n × ℝ → ℝ := fun z => χ z * eFun z
  have heFunC : Continuous eFun := e.continuous
  have he0C : Continuous e0 := hχ.continuous.mul heFunC
  have he0c : HasCompactSupport e0 := by
    change HasCompactSupport (χ * eFun)
    exact hχc.mul_right
  have he0support : tsupport e0 ⊆ interior L := tsupport_mul_subset_left.trans hχL
  have he0K (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : e0 z = v z := by
    have hone := hχone.self_of_nhdsSet z hz
    change χ z * eFun z = v z
    rw [hone, one_mul]
    exact heval ⟨z, hz⟩
  have hApprox (j : ℕ) : ∃ G : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ L ∧
        ∀ z, |G z - e0 z| ≤ 1/((j:ℝ)+1) := by
    have hε : 0 < 1/((j:ℝ)+1) := by positivity
    obtain ⟨G, hGd, hGc, hGL, hGerr⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_approximation_in_compact he0C he0c hL he0support hε
    exact ⟨G, hGd, hGc, hGL, hGerr⟩
  choose G hG using hApprox
  let F₀ : ℕ → PParabolic.Existence.Replacement.SmoothLifting E a (b+δ) := fun j =>
    ⟨G j, univ, isOpen_univ, subset_univ _, (hG j).1.contDiffOn⟩
  let F : ℕ → PParabolic.Existence.Replacement.SmoothLifting E a (b+δ) := fun j =>
    lowerSmoothLifting (F₀ j) (1/((j:ℝ)+1))
  have hErr (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) :
      |(F₀ j).toFun z-v z| ≤ 1/((j:ℝ)+1) := by
    change |G j z-v z| ≤ _
    rw [← he0K z hz]
    exact (hG j).2.2.2 z
  have hPsubK : PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b ⊆ K := by
    intro z hz
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have ht' : z.2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [Set.mem_Icc, ht']
      exact ⟨le_rfl, hab.le⟩
    · exact ⟨frontier_subset_closure hlateral.1, hlateral.2⟩
  have hFle : ∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → (F j).toFun z ≤ v z := by
    intro j z hz
    have hApprox := hErr j z (hPsubK hz)
    have hupper := (abs_le.mp hApprox).2
    change (F₀ j).toFun z-1/((j:ℝ)+1) ≤ v z
    linarith
  have hUniform : TendstoUniformlyOn (fun j z => (F j).toFun z) v atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
    filter_upwards [Filter.eventually_atTop.2 ⟨J,fun j hj => hj⟩] with j hj
    intro z hz
    have hsmallIndex : 2/ε < (j:ℝ) := lt_of_lt_of_le hJ (by exact_mod_cast hj)
    have hden : 0 < (j:ℝ)+1 := by positivity
    have hsmall : 2/((j:ℝ)+1) < ε := by
      apply (div_lt_iff₀ hden).2
      have hidx : 2/ε < (j:ℝ)+1 := by linarith
      calc
        2 < ((j:ℝ)+1)*ε := (div_lt_iff₀ hε).mp hidx
        _ = ε*((j:ℝ)+1) := by ring
    have hApprox := hErr j z hz
    have hdiff : |(F j).toFun z-v z| ≤ 2/((j:ℝ)+1) := by
      change |(F₀ j).toFun z-1/((j:ℝ)+1)-v z| ≤ _
      have hrewrite : (F₀ j).toFun z-1/((j:ℝ)+1)-v z =
          ((F₀ j).toFun z-v z)+(-1/((j:ℝ)+1)) := by ring
      calc
        |(F₀ j).toFun z-1/((j:ℝ)+1)-v z| =
            |((F₀ j).toFun z-v z) + (-1/((j:ℝ)+1))| := by rw [hrewrite]
        _ ≤ |(F₀ j).toFun z-v z|+|(-1/((j:ℝ)+1))| := abs_add_le _ _
        _ ≤ 1/((j:ℝ)+1)+1/((j:ℝ)+1) := by
          have hneg : |(-1/((j:ℝ)+1))| = 1/((j:ℝ)+1) := by
            have heq : -1/((j:ℝ)+1) = -(1/((j:ℝ)+1)) := by ring
            rw [heq, abs_neg, abs_of_nonneg (by positivity)]
          rw [hneg]
          exact add_le_add hApprox le_rfl
        _ = 2/((j:ℝ)+1) := by ring
    rw [Real.dist_eq]
    simpa only [abs_sub_comm] using lt_of_le_of_lt hdiff hsmall
  exact ⟨F, hFle, by simpa [E, K] using hUniform⟩

private theorem weakSolutionOn_mono_for_approximants {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSolution p V u := by
  change PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u ∧
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 at hu
  rcases hu with ⟨hLocal, G, hG, hEquation⟩
  change PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u ∧
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
        (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0
  refine ⟨?_, ?_⟩
  · change AEStronglyMeasurable u (volume.restrict V) ∧
      ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ), a < b →
        IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) →
        closure (PParabolic.spaceTimeCylinder D a b) ⊆ V →
          ∃ z : ℝ → PParabolic.Sobolev p hD,
          MemLp z p.q (volume.restrict (Ioo a b)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo a b),
            ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
              fun x => u (x,t)
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD a b hab hcompact hsub
    exact hLocal.2 D hD a b hab hcompact (hsub.trans hVU)
  · refine ⟨G, ?_, ?_⟩
    · change AEStronglyMeasurable G (volume.restrict V) ∧
        ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ), a < b →
          IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) →
          closure (PParabolic.spaceTimeCylinder D a b) ⊆ V →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G
      exact ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl),
        fun D hD a b hab hcompact hsub =>
          hG.2 D hD a b hab hcompact (hsub.trans hVU)⟩
    · intro φ
      let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
        ⟨φ, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
      calc
        (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
            ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro y hy
          exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p u G φ (fun hφ => hy (φ.property.2.2 hφ))
        _ = ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro y hy
          exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p u G φ (fun hφ => hy (hVU (φ.property.2.2 hφ)))
        _ = 0 := hEquation ψ

private theorem spatial_box_lipschitz_for_approximants {n : ℕ}
    (hn : 2 ≤ n) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i) :
    PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  classical
  have hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hi i else lo i) := by
    intro i ⟨j,e⟩ ⟨k,f⟩ heq
    have hj : j = 0 := Fin.eq_zero j
    have hk : k = 0 := Fin.eq_zero k
    subst j
    subst k
    cases e <;> cases f <;> simp_all [ne_of_lt (hbox i), ne_of_gt (hbox i)]
  have hcharts := (PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_affine_charts hn
    (fun _ : Fin 1 => lo) (fun _ : Fin 1 => hi) (fun _ i => hbox i) hfaces).1
  simpa only [iUnion_const] using hcharts

/-- Smooth one-sided boundary traces produce actual continuous closed-cylinder
Dirichlet solutions with their global energy data on the same raw functions. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_subsolution_poisson_dirichlet_approximants {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n))
    (a b : ℝ) (hab : a < b) (lo hi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) (hsubbox : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D)
    (δ : ℝ) (hδ : 0 < δ)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hq : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) q)
    (hqbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z) :
    ∃ (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (b+δ))
      (qj : ℕ → PParabolic.Space n × ℝ → ℝ)
      (Gqj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b → (F j).toFun z ≤ v z) ∧
      TendstoUniformlyOn (fun j z => (F j).toFun z) v atTop
        (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
      (∀ j, ContinuousOn (qj j)
          (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) (qj j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b (qj j) (Gqj j) ∧
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, qj j z = (F j).toFun z) ∧
      TendstoUniformlyOn qj q atTop
        (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let K := closure E ×ˢ Icc a b
  let P := PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hEc : IsConnected E := Wiener.Comparison.spatialBox_isConnected_for_approximation lo hi hbox
  have hEb : Bornology.IsBounded E :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hEl : PParabolic.Analysis.HasLipschitzBoundary E := Wiener.Comparison.spatial_box_lipschitz_for_approximants hn lo hi hbox
  have hEboundary : ContinuousOn v (closure E ×ˢ Icc a b) :=
    hvC.mono (Set.prod_mono (closure_mono hsubbox) subset_rfl)
  obtain ⟨F,hFle,hFuniform⟩ := Wiener.Comparison.exists_one_sided_smooth_boundary_approximation
    lo hi hbox a b δ hab hδ v hEboundary
  have hPsubK : P ⊆ K := by
    intro z hz
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨hx,ht⟩
      have ht' : z.2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [Set.mem_Icc]
      constructor <;> linarith
    · rcases hlateral with ⟨hx,ht⟩
      exact ⟨frontier_subset_closure hx,ht⟩
  have hKextended : K ⊆ closure E ×ˢ Icc a (b+δ) :=
    Set.prod_mono subset_rfl (Icc_subset_Icc le_rfl (le_of_lt (lt_add_of_pos_right b hδ)))
  have hPextended : P ⊆ closure E ×ˢ Icc a (b+δ) := fun z hz =>
    hKextended (hPsubK hz)
  have hBoxEq : PParabolic.Analysis.Comparison.comparisonBox lo hi a b = E ×ˢ Ioo a b := by
    ext z
    rfl
  have hBoxSubExtended : PParabolic.Analysis.Comparison.comparisonBox lo hi a b ⊆ E ×ˢ Ioo a (b+δ) := by
    rw [hBoxEq]
    exact Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl (le_of_lt (lt_add_of_pos_right b hδ)))
  have hOldTop : b < b+δ := lt_add_of_pos_right b hδ
  have hboundaryMeasure : (volume : Measure (PParabolic.Space n × ℝ)).restrict
      (E ×ˢ Ioo a b) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  have hEach : ∀ j : ℕ, ∃ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      ContinuousOn u K ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b u G ∧
      ∀ z ∈ P, u z = (F j).toFun z := by
    intro j
    have hFcontinuous : ContinuousOn (F j).toFun (closure E ×ˢ Icc a (b+δ)) :=
      (F j).smooth.continuousOn.mono (F j).contains
    have hboundaryContinuous : Continuous (fun z : P => (F j).toFun z) :=
      hFcontinuous.comp_continuous continuous_subtype_val (fun z => hPextended z.property)
    obtain ⟨uK,hUniqueData,_hUnique⟩ :=
      PParabolic.existsUnique_continuous_dirichlet_lipschitzCylinder hn p hp hp2 E hE hEc hEb hEl
        a b hab (fun z : P => (F j).toFun z) hboundaryContinuous
    rcases hUniqueData with ⟨hUKboundary,u0,hU0,hU0rep⟩
    have hU0Map : (fun z : K => u0 z) = uK := by
      funext z
      exact hU0rep z
    have hU0C : ContinuousOn u0 K := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun z : K => u0 z)
      rw [hU0Map]
      exact uK.continuous
    have hU0boundary : ∀ z ∈ P, u0 z = (F j).toFun z := by
      intro z hz
      let zK : K := ⟨z,hPsubK hz⟩
      calc
        u0 z = uK zK := hU0rep zK
        _ = (F j).toFun z := hUKboundary zK hz
    obtain ⟨hext,he,Wlift,uLift,hWlift,hLiftC,hLiftWeakExt,
      hLiftSlices,hLiftBoundary⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative hn p hp hp2 E hE hEc hEb hEl
        a b δ hab hδ (F j)
    have hLiftWeak : PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) uLift :=
      Wiener.Comparison.weakSolutionOn_mono_for_approximants p hBoxSubExtended uLift hLiftWeakExt
    have hboundaryZero : ∀ z ∈ P, |u0 z-uLift z| ≤ 0 := by
      intro z hz
      rw [hU0boundary z hz, hLiftBoundary z hz]
      simp
    have hcontract := PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction hn p hp hp2
      E hE hEc hEb hEl a b hab u0 uLift hU0C hLiftC hU0 hLiftWeak 0 hboundaryZero
    have hU0Lift : ∀ z ∈ K, u0 z = uLift z := by
      intro z hz
      have habs := hcontract z hz
      have hzero : |u0 z-uLift z| = 0 := le_antisymm habs (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
    have hpRange :
        (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
      rcases lt_or_gt_of_ne hp2 with hpSmall | hpLarge
      · exact Or.inl ⟨hp,hpSmall⟩
      · exact Or.inr hpLarge
    have hn0 : 0 < (n:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
    have hfrac : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    have heLower : 2*(n:ℝ)/((n:ℝ)+2) < p.val := lt_trans hfrac hp
    obtain ⟨Wcanon,hWcanon,hWunique,_hWcanonData⟩ :=
      PParabolic.Existence.Internal.Replacement.exists_unique_smooth_lifted_solution n hn p hpRange E hE hEb hEl heLower
        a (b+δ) hext (F j) 0
    have hWliftCanon : Wlift = Wcanon := hWunique Wlift hWlift
    obtain ⟨Wfull,U,profile,dual,hWfull,hFull,hForce,hFullSlices⟩ :=
      PParabolic.Dirichlet.Internal.Replacement.exists_smooth_lifted_full_energy_witness n hn p hpRange E hE hEb hEl heLower
        a (b+δ) hext (F j) 0
    have hWfullCanon : Wfull = Wcanon := hWunique Wfull hWfull
    have hWliftFull : Wlift = Wfull := hWliftCanon.trans hWfullCanon.symm
    obtain ⟨uEnergy,GE,hEnergyExtended,_hWeakExtended,hEnergyRep,_hGradientRep⟩ :=
      hFull.toWeakSolutionOn_with_profile hext hForce
    have htime : Ioo a b ⊆ Ioo a (b+δ) := by
      intro t ht
      exact ⟨ht.1,lt_trans ht.2 hOldTop⟩
    have hEnergyShort : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b uEnergy GE :=
      (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergyExtended) subset_rfl htime)
    let energySection (s : ℝ) : Prop :=
      ∀ hs : s ∈ Ioo a (b+δ),
        (fun x => uEnergy (x,s)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (U.interior (⟨s,hs⟩ : PParabolic.FunctionSpaces.Evolution.Time a (b+δ)))
    have hEnergyRepTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ), energySection t.val := by
      filter_upwards [hEnergyRep] with t ht
      intro hs
      have hteq : (⟨t.val,hs⟩ : PParabolic.FunctionSpaces.Evolution.Time a (b+δ)) = t := Subtype.ext rfl
      simpa [hteq] using ht
    have hEnergyRepReal : ∀ᵐ s ∂volume.restrict (Ioo a (b+δ)), energySection s :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mp hEnergyRepTime
    have hEnergyRepRealShort :
        ∀ᵐ s ∂volume.restrict (Ioo a b), energySection s :=
      ae_mono (Measure.restrict_mono htime le_rfl) hEnergyRepReal
    have hEnergyRepShort : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, energySection t.val :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mpr hEnergyRepRealShort
    have hSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => u0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (fun x => uEnergy (x,t.val)) := by
      filter_upwards [hEnergyRepShort] with t ht
      have htExtended : t.val ∈ Ioo a (b+δ) :=
        ⟨t.property.1,lt_trans t.property.2 hOldTop⟩
      let tExtended : PParabolic.FunctionSpaces.Evolution.Time a (b+δ) := ⟨t.val,htExtended⟩
      have hLiftSliceRaw := hLiftSlices (PParabolic.FunctionSpaces.Evolution.Time.toClosed tExtended)
      have hLiftSlice :
          (fun x => uLift (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
            (fun x => Wlift (PParabolic.FunctionSpaces.Evolution.Time.toClosed tExtended) x +
              (F j).toFun (x,t.val)) := by
        simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hLiftSliceRaw
      have hFullSlice := hFullSlices (PParabolic.FunctionSpaces.Evolution.Time.toClosed tExtended)
      have hFullSliceInterior :
          (U.interior tExtended : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
            (fun x => Wfull (PParabolic.FunctionSpaces.Evolution.Time.toClosed tExtended) x +
              (F j).toFun (x,t.val)) := by
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hFullSlice
      have hPathEq :
          (fun x => Wlift (PParabolic.FunctionSpaces.Evolution.Time.toClosed tExtended) x +
              (F j).toFun (x,t.val)) =
            (fun x => Wfull (PParabolic.FunctionSpaces.Evolution.Time.toClosed tExtended) x +
              (F j).toFun (x,t.val)) := by
        funext x
        rw [hWliftFull]
      have hLiftEnergy :
          (fun x => uLift (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
            (fun x => uEnergy (x,t.val)) := by
        calc
          (fun x => uLift (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
              (fun x => Wlift (PParabolic.FunctionSpaces.Evolution.Time.toClosed tExtended) x +
                (F j).toFun (x,t.val)) := hLiftSlice
          _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
              (fun x => Wfull (PParabolic.FunctionSpaces.Evolution.Time.toClosed tExtended) x +
                (F j).toFun (x,t.val)) := Eventually.of_forall (fun x => congrFun hPathEq x)
          _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (U.interior tExtended) := hFullSliceInterior.symm
          _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => uEnergy (x,t.val)) := (ht htExtended).symm
      have hxE : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, x ∈ E := ae_restrict_mem hE.measurableSet
      have hU0Lift : (fun x => u0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          (fun x => uLift (x,t.val)) := by
        filter_upwards [hxE] with x hx
        apply hU0Lift (x,t.val)
        exact ⟨subset_closure hx,⟨le_of_lt t.property.1,le_of_lt t.property.2⟩⟩
      exact hU0Lift.trans hLiftEnergy
    have hu0SM : AEStronglyMeasurable u0
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b) := by
      rw [← hboundaryMeasure]
      simpa [hBoxEq] using hU0.1.1
    have hSectionsReal : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (fun x => u0 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => uEnergy (x,t)) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mp hSections
    have hEnergyAE : u0 =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b] uEnergy :=
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hu0SM
        hEnergyShort.value_memLp.aestronglyMeasurable hSectionsReal
    have hEnergyU0 := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEnergyShort) hEnergyAE.symm Filter.EventuallyEq.rfl)
    exact ⟨u0,GE,hU0C,hU0,hEnergyU0,hU0boundary⟩
  choose qj Gqj hqjC hqj hqjE hqjF using hEach
  have hFuniformK : TendstoUniformlyOn
      (fun j z => (F j).toFun z) v atTop K := by
    simpa [K,E] using hFuniform
  have hFuniformBoundary : TendstoUniformlyOn
      (fun j z => (F j).toFun z) v atTop P := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hFε := (Metric.tendstoUniformlyOn_iff.mp hFuniformK) ε hε
    filter_upwards [hFε] with j hj
    intro z hz
    exact hj z (hPsubK hz)
  have hqjlim : TendstoUniformlyOn qj q atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hFε := (Metric.tendstoUniformlyOn_iff.mp hFuniformBoundary)
      (ε/2) (by linarith)
    filter_upwards [hFε] with j hj
    intro z hz
    have hboundaryEstimate : ∀ z ∈ P, |qj j z-q z| ≤ ε/2 := by
      intro z hzP
      have hFabs : |(F j).toFun z-v z| < ε/2 := by
        simpa only [Real.dist_eq, abs_sub_comm] using hj z hzP
      rw [hqjF j z hzP,hqbd z hzP]
      exact (hFabs.le)
    have hcontract := PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction hn p hp hp2
      E hE hEc hEb hEl a b hab (qj j) q (hqjC j) hqC (hqj j) hq
      (ε/2) hboundaryEstimate
    have hlt : |qj j z-q z| < ε := lt_of_le_of_lt (hcontract z hz) (by linarith)
    simpa only [Real.dist_eq, abs_sub_comm] using hlt
  have hpieces : ∀ j, ContinuousOn (qj j) K ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) (qj j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b (qj j) (Gqj j) ∧
      ∀ z ∈ P, qj j z = (F j).toFun z := by
    intro j
    exact ⟨hqjC j,hqj j,hqjE j,hqjF j⟩
  exact ⟨F,qj,Gqj,hFle,hFuniformK,hpieces,hqjlim⟩

/-- The complete Poisson modification lemma follows from the original
continuous subsolution and continuous Dirichlet solution premises. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.subsolution_poisson_modification_from_original_data {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) (lo hi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) (hsubbox : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hq : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) q)
    (hqbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = v z) :
    (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b, v z ≤ q z) ∧
    ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q)
      (closure D ×ˢ Icc a b) ∧
    PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
      (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q) ∧
    (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z = v z) ∧
    (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a b,
      PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste lo hi a b v q z = q z) ∧
    (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi), q (x,b) = v (x,b)) := by
  obtain ⟨F,qj,Gqj,hFle,_hFuniform,hpieces,hqjlim⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_subsolution_poisson_dirichlet_approximants hn p hp hp2 D
      a b hab lo hi hbox hsubbox 1 one_pos v q hvC hqC hq hqbd
  have hqjC : ∀ j, ContinuousOn (qj j)
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) := fun j => (hpieces j).1
  have hqj : ∀ j, PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) (qj j) := fun j => (hpieces j).2.1
  have hqjE : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b
      (qj j) (Gqj j) := fun j => (hpieces j).2.2.1
  have hqjF : ∀ j z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b →
      qj j z = (F j).toFun z := fun j => (hpieces j).2.2.2
  have hfull := PParabolic.Dirichlet.Internal.Comparison.poisson_modification_full_original_data hn p hp hp2 D hD hDc hDb hDl
    a b hab lo hi hbox hsubbox v hvC hv q hqC hq hqbd
    (fun j => (F j).toFun) qj Gqj hqjC hqj hqjE hFle hqjF hqjlim
  rcases hfull with ⟨hqge,_hbound,_hlim,_hpasted,hPvC,hPvWeak,
    hboundary,hactive,hcorner⟩
  refine ⟨?_,hPvC,hPvWeak,hboundary,hactive,hcorner⟩
  intro z hz
  exact hqge z ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩

end Wiener.Comparison
