/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Elliptic.PoissonTimeData
import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.BottomBarriers
import PParabolic.Analysis.SmoothCompactApproximation
import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.PointwiseContraction
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Approximation
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.BoundaryLimit
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Existence
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener
open scoped Topology
namespace Wiener.Comparison


open MeasureTheory Filter
open Wiener.Replacement Wiener.Evolution
open scoped ENNReal ContDiff

private theorem weakSolutionOn_mono {n : ℕ} (p : PParabolic.Exponent)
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

private theorem equicontinuous_of_uniform_cauchy
    {α : Type*} [PseudoMetricSpace α]
    (u : ℕ → α → ℝ) (hu : ∀ j, Continuous (u j))
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      ∀ x : α, |u i x-u j x| < ε) :
    Equicontinuous (fun j (x : α) => u j x) := by
  intro x
  unfold EquicontinuousAt
  intro W hW
  obtain ⟨ε, hε, hWs⟩ := Metric.uniformity_basis_dist.mem_iff.mp hW
  obtain ⟨J, hJ⟩ := hCauchy (ε/3) (by positivity)
  have hnear (j : ℕ) : ∀ᶠ y : α in 𝓝 x,
      dist (u j x) (u j y) < ε/3 := by
    have ht : Tendsto (u j) (𝓝 x) (𝓝 (u j x)) := (hu j).continuousAt
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/3))]
      with y hy
    simpa only [Metric.mem_ball, dist_comm] using hy
  have hnearBig (j : ℕ) : ∀ᶠ y : α in 𝓝 x,
      dist (u j x) (u j y) < ε := by
    have ht : Tendsto (u j) (𝓝 x) (𝓝 (u j x)) := (hu j).continuousAt
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hε)] with y hy
    simpa only [Metric.mem_ball, dist_comm] using hy
  have hfinite : ∀ m : ℕ, ∀ᶠ y : α in 𝓝 x,
      ∀ j < m, dist (u j x) (u j y) < ε := by
    intro m
    induction m with
    | zero =>
        filter_upwards [] with y
        intro j hj
        exact (Nat.not_lt_zero _ hj).elim
    | succ m ih =>
        filter_upwards [ih, hnearBig m] with y hy hlast
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact hy j h
        · subst j
          exact hlast
  filter_upwards [hfinite J, hnear J] with y hy hclose
  intro j
  apply hWs
  by_cases hj : j < J
  · change dist (u j x) (u j y) < ε
    exact hy j hj
  · have hJj : J ≤ j := Nat.le_of_not_gt hj
    have hcx : dist (u j x) (u J x) < ε/3 := by
      rw [Real.dist_eq]
      exact hJ j hJj J le_rfl x
    have hcy : dist (u J y) (u j y) < ε/3 := by
      rw [Real.dist_eq]
      exact hJ J le_rfl j hJj y
    calc
      dist (u j x) (u j y) ≤
          dist (u j x) (u J x) + dist (u J x) (u j y) := dist_triangle _ _ _
      _ ≤ dist (u j x) (u J x) +
          (dist (u J x) (u J y) + dist (u J y) (u j y)) := by
            have htri := dist_triangle (u J x) (u J y) (u j y)
            nlinarith
      _ < ε/3 + (ε/3 + ε/3) := add_lt_add hcx (add_lt_add hclose hcy)
      _ ≤ ε := by ring_nf; exact le_rfl

section FamilyFromSingle

private theorem exists_closed_cylinder_smooth_solution_family_from_single
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (hSingle : ∀ (F : PParabolic.Existence.Replacement.SmoothLifting D a (b+δ)),
      ∃ (hext : a < b+δ) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
        (W : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) (u : PParabolic.Space n × ℝ → ℝ),
        PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he hext F 0 W ∧
        ContinuousOn u (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) u ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ),
          (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => W t x+F.toFun (x,t.val))) ∧
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
          u z = F.toFun z))
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
    (e : PParabolic.Space n × ℝ → ℝ)
    (_he : ContinuousOn e (closure D ×ˢ Icc a (b+δ)))
    (hF : TendstoUniformlyOn (fun j => (F j).toFun) e atTop
      (closure D ×ˢ Icc a (b+δ))) :
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
        ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), u j z = (F j).toFun z) ∧
      Equicontinuous (fun j (z : closure D ×ˢ Icc a b) => u j z) ∧
      (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
        ∀ z ∈ closure D ×ˢ Icc a b, |u i z-u j z| < ε) := by
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (b+δ)
  let V : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  have hVU : V ⊆ U := by
    intro z hz
    exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 (by linarith)⟩
  have hPsubK (z : P) : (z : PParabolic.Space n × ℝ) ∈ K := by
    change (z : PParabolic.Space n × ℝ) ∈ closure D ×ˢ Icc a b
    rcases z.property with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [ht']
      exact ⟨le_rfl, hab.le⟩
    · exact ⟨frontier_subset_closure hlateral.1, hlateral.2⟩
  have hPsubsetK : P ⊆ K := by
    intro z hz
    exact hPsubK ⟨z, hz⟩
  have hOne (j : ℕ) : ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u K ∧ PParabolic.IsWeakSolution p U u ∧
      ∀ z ∈ P, u z = (F j).toFun z := by
    obtain ⟨_, _, _, u, hsol, huC, huWeak, _, hboundary⟩ := hSingle (F j)
    exact ⟨u, huC, huWeak, hboundary⟩
  choose u huData using hOne
  have hCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      ∀ z ∈ K, |u i z-u j z| < ε := by
    intro ε hε
    have hKlarger : K ⊆ closure D ×ˢ Icc a (b+δ) := by
      rintro z ⟨hx, ht, htb⟩
      exact ⟨hx, ht, htb.trans (by linarith)⟩
    have hFclose : ∀ᶠ j : ℕ in atTop, ∀ z ∈ K,
        dist ((F j).toFun z) (e z) < ε/4 := by
      have h := (Metric.tendstoUniformlyOn_iff.mp hF) (ε/4) (by linarith)
      filter_upwards [h] with j hj
      intro z hz
      simpa only [dist_comm] using hj z (hKlarger hz)
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hFclose
    refine ⟨J, ?_⟩
    intro i hi j hj z hz
    have hbd : ∀ z ∈ P, |u i z-u j z| ≤ ε/2 := by
      intro z hz
      have hzK : z ∈ K := hPsubsetK hz
      have hFi : |u i z-e z| < ε/4 := by
        rw [(huData i).2.2 z hz]
        have hh := hJ i hi z hzK
        rw [Real.dist_eq] at hh
        exact hh
      have hFj : |e z-u j z| < ε/4 := by
        rw [(huData j).2.2 z hz]
        have hh := hJ j hj z hzK
        rw [Real.dist_eq] at hh
        simpa only [abs_sub_comm] using hh
      have habs : |u i z-u j z| < ε/2 := by
        calc
        |u i z-u j z| = |(u i z-e z)+(e z-u j z)| := by congr 1; ring
        _ ≤ |u i z-e z|+|e z-u j z| := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact norm_add_le _ _
        _ < ε/4+ε/4 := add_lt_add hFi hFj
        _ = ε/2 := by ring
      exact habs.le
    have hcontract := PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction
      hn p hp hp2 D hD hDc hDb hDl a b hab (u i) (u j)
      (huData i).1 (huData j).1
      (weakSolutionOn_mono p hVU (u i) (huData i).2.1)
      (weakSolutionOn_mono p hVU (u j) (huData j).2.1) (ε/2) hbd
    exact lt_of_le_of_lt (hcontract z hz) (by linarith)
  have hKcompact : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  have huK (j : ℕ) : Continuous (fun z : K => u j z) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    exact (huData j).1
  have hCauchyK : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      ∀ z : K, |u i z-u j z| < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := hCauchy ε hε
    refine ⟨J, ?_⟩
    intro i hi j hj z
    exact hJ i hi j hj z z.property
  have hequi := equicontinuous_of_uniform_cauchy
    (fun j (z : K) => u j z) huK hCauchyK
  refine ⟨u, ?_, ?_, hCauchy⟩
  · intro j
    exact ⟨(huData j).1, (huData j).2.1,
      (huData j).2.2⟩
  · simpa only [K] using hequi

end FamilyFromSingle

private theorem smooth_family_for_existence {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
    (e : PParabolic.Space n × ℝ → ℝ) (he : ContinuousOn e (closure D ×ˢ Icc a (b+δ)))
    (hF : TendstoUniformlyOn (fun j => (F j).toFun) e atTop
      (closure D ×ˢ Icc a (b+δ))) :
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
        ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), u j z = (F j).toFun z) ∧
      Equicontinuous (fun j (z : closure D ×ˢ Icc a b) => u j z) ∧
      (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
        ∀ z ∈ closure D ×ˢ Icc a b, |u i z-u j z| < ε) := by
  have hSingle : ∀ (F : PParabolic.Existence.Replacement.SmoothLifting D a (b+δ)),
      ∃ (hext : a < b+δ) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
        (W : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) (u : PParabolic.Space n × ℝ → ℝ),
        PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he hext F 0 W ∧
        ContinuousOn u (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) u ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ),
          (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => W t x+F.toFun (x,t.val))) ∧
        (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
          u z = F.toFun z) := by
    intro F
    exact PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative
      hn p hp hp2 D hD hDc hDb hDl a b δ hab hδ F
  exact exists_closed_cylinder_smooth_solution_family_from_single
    hn p hp hp2 D hD hDc hDb hDl a b δ hab hδ hSingle F e he hF

end Wiener.Comparison

noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem uniform_bound_of_uniform_cauchy
    {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    (u : ℕ → α → ℝ) (hu : ∀ j, ContinuousOn (u j) K)
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      ∀ x ∈ K, |u i x-u j x| < ε) :
    ∃ M : ℝ, ∀ j x, x ∈ K → |u j x| ≤ M := by
  have hboundEach (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |u j x| ≤ C := by
    have himage : BddAbove ((fun x : α => |u j x|) '' K) :=
      hK.bddAbove_image ((hu j).abs)
    obtain ⟨C, hC⟩ := himage
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro x hx
    exact le_trans (hC ⟨x, hx, rfl⟩) (le_max_right _ _)
  choose C hCnonneg hC using hboundEach
  obtain ⟨J, hJ⟩ := hCauchy 1 (by norm_num)
  let M := max (∑ j ∈ Finset.range J, C j) (C J+1)
  refine ⟨M, ?_⟩
  intro j x hx
  by_cases hj : j < J
  · have hsum : C j ≤ ∑ k ∈ Finset.range J, C k :=
      Finset.single_le_sum (fun k hk => hCnonneg k) (Finset.mem_range.mpr hj)
    exact le_trans (hC j x hx) (le_trans hsum (le_max_left _ _))
  · have hJj : J ≤ j := Nat.le_of_not_gt hj
    have hdiff := hJ J le_rfl j hJj x hx
    have hdiff' : |u j x-u J x| < 1 := by
      simpa only [abs_sub_comm] using hdiff
    have htriangle : |u j x| ≤ |u j x-u J x|+|u J x| := by
      calc
        |u j x| = |(u j x-u J x)+u J x| := by congr 1; ring
        _ ≤ |u j x-u J x|+|u J x| := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact norm_add_le _ _
    have htail : |u j x| ≤ C J+1 := by linarith [hC J x hx]
    exact le_trans htail (le_max_right _ _)

section ExistenceFromFamily

private theorem exists_continuous_lipschitz_cylinder_solution_from_family_general
    {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (_hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b)
    (hFamily : ∀ (δ : ℝ), 0 < δ →
      ∀ (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (e : PParabolic.Space n × ℝ → ℝ),
        ContinuousOn e (closure D ×ˢ Icc a (b+δ)) →
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ)) →
        ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a b) ∧
            PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
            ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
              u j z = (F j).toFun z) ∧
          Equicontinuous (fun j (z : closure D ×ˢ Icc a b) => u j z) ∧
          (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
            ∀ z ∈ closure D ×ˢ Icc a b, |u i z-u j z| < ε))
    (f : {z : PParabolic.Space n × ℝ // z ∈ (closure D ×ˢ {a}) ∪
      (frontier D ×ˢ Icc a b)} → ℝ)
    (hf : Continuous f) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u ∧
      ∀ z : {z : PParabolic.Space n × ℝ // z ∈ (closure D ×ˢ {a}) ∪
        (frontier D ×ˢ Icc a b)}, u z = f z := by
  let δ : ℝ := 1
  have hδ : 0 < δ := by norm_num [δ]
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let Ue : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (b+δ)
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hVU : U ⊆ Ue := by
    intro z hz
    exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 (by linarith [hδ])⟩
  have hUK : U ⊆ K := by
    rintro z ⟨hx, ht₁, ht₂⟩
    exact ⟨subset_closure hx, ht₁.le, ht₂.le⟩
  have hPsubK (z : P) : (z : PParabolic.Space n × ℝ) ∈ K := by
    change (z : PParabolic.Space n × ℝ) ∈ closure D ×ˢ Icc a b
    rcases z.property with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [ht']
      exact ⟨le_rfl, hab.le⟩
    · exact ⟨frontier_subset_closure hlateral.1, hlateral.2⟩
  have hKlarge : K ⊆ closure D ×ˢ Icc a (b+δ) := by
    rintro z ⟨hx, ht, htb⟩
    exact ⟨hx, ht, htb.trans (by linarith [hδ])⟩
  have hKcompact : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨e, F, heC, heP, _hefreeze, _hApprox, hApproxUniform⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_common_enlarged_smooth_boundary_approximation
      D hD hDc hDb a b δ hab hδ f hf
  have heK : ContinuousOn e (closure D ×ˢ Icc a (b+δ)) := heC.continuousOn
  obtain ⟨u, hData, _hEquicontinuous, hCauchy⟩ :=
    hFamily δ hδ F e heK hApproxUniform
  have hBoundary : TendstoUniformly (fun j (z : P) => u j z) f atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have h := (Metric.tendstoUniformlyOn_iff.mp hApproxUniform) ε hε
    filter_upwards [h] with j hj
    intro z
    calc
      dist (f z) (u j z) = dist (e z) ((F j).toFun z) := by
        rw [heP z, (hData j).2.2 z z.property]
      _ < ε := hj z (hKlarge (hPsubK z))
  obtain ⟨v, hvC, hvUniform, hvBoundary⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_uniform_limit_with_boundary_values
      D hD hDc hDb a b hab f hf u (fun j => (hData j).1) hCauchy hBoundary
  obtain ⟨M, hM⟩ := uniform_bound_of_uniform_cauchy
    hKcompact u (fun j => (hData j).1) hCauchy
  have hbound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |u j z| ≤ M := by
    intro E hE hEU
    refine ⟨M, ?_⟩
    intro j z hz
    exact hM j z (hUK (hEU hz))
  have hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn u v atTop E := by
    intro E hE hEU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have h := (Metric.tendstoUniformlyOn_iff.mp hvUniform) ε hε
    filter_upwards [h] with j hj
    intro z hz
    exact hj z (hUK (hEU hz))
  have hParabolic (j : ℕ) : PParabolic.IsPParabolic p U (u j) := by
    change ContinuousOn (u j) U ∧ PParabolic.IsWeakSolution p U (u j)
    refine ⟨(hData j).1.mono hUK, ?_⟩
    exact weakSolutionOn_mono p hVU (u j) (hData j).2.1
  have hStable := PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit
    hn p U hU u v hParabolic hbound hlim
  refine ⟨v, hvC, hStable.1.2, ?_⟩
  intro z
  exact hvBoundary z

/-- Recover the original helper type by ignoring its nonquadratic hypothesis. -/
private theorem exists_continuous_lipschitz_cylinder_solution_from_family
    {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (_hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b)
    (hFamily : ∀ (δ : ℝ), 0 < δ →
      ∀ (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (e : PParabolic.Space n × ℝ → ℝ),
        ContinuousOn e (closure D ×ˢ Icc a (b+δ)) →
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ)) →
        ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a b) ∧
            PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
            ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
              u j z = (F j).toFun z) ∧
          Equicontinuous (fun j (z : closure D ×ˢ Icc a b) => u j z) ∧
          (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
            ∀ z ∈ closure D ×ˢ Icc a b, |u i z-u j z| < ε))
    (f : {z : PParabolic.Space n × ℝ // z ∈ (closure D ×ˢ {a}) ∪
      (frontier D ×ˢ Icc a b)} → ℝ)
    (hf : Continuous f) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u ∧
      ∀ z : {z : PParabolic.Space n × ℝ // z ∈ (closure D ×ˢ {a}) ∪
        (frontier D ×ˢ Icc a b)}, u z = f z :=
  exists_continuous_lipschitz_cylinder_solution_from_family_general hn p _hp D hD hDc hDb _hDl a b hab hFamily f hf

end ExistenceFromFamily

private theorem continuous_lipschitz_solution_for_uniqueness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) :
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∀ f : P → ℝ, Continuous f → ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u ∧
      ∀ z : P, u z = f z := by
  intro P f hf
  have hSmoothFamily :
      ∀ {n : ℕ} (hn : 2 ≤ n)
        (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
        (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
        (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
        (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (e : PParabolic.Space n × ℝ → ℝ)
        (he : ContinuousOn e (closure D ×ˢ Icc a (b+δ)))
        (hF : TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ))),
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
          ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
            u j z = (F j).toFun z) ∧
        Equicontinuous (fun j (z : closure D ×ˢ Icc a b) => u j z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
          ∀ z ∈ closure D ×ˢ Icc a b, |u i z-u j z| < ε) := by
    exact smooth_family_for_existence
  have hFamily : ∀ (δ : ℝ), 0 < δ →
      ∀ (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (e : PParabolic.Space n × ℝ → ℝ),
        ContinuousOn e (closure D ×ˢ Icc a (b+δ)) →
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ)) →
        ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a b) ∧
            PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
            ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
              u j z = (F j).toFun z) ∧
          Equicontinuous (fun j (z : closure D ×ˢ Icc a b) => u j z) ∧
          (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
            ∀ z ∈ closure D ×ˢ Icc a b, |u i z-u j z| < ε) := by
    intro δ hδ F e he hF
    exact hSmoothFamily hn p hp hp2 D hD hDc hDb hDl a b δ hab hδ F e he hF
  exact exists_continuous_lipschitz_cylinder_solution_from_family
    hn p hp hp2 D hD hDc hDb hDl a b hab hFamily f hf

noncomputable section
open Set Wiener
open scoped Topology

section UniquenessFromExistence

private theorem existsUnique_continuous_lipschitz_cylinder_solution_from_existence
    {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b)
    (hExist : ∀ f : {z : PParabolic.Space n × ℝ // z ∈ (closure D ×ˢ {a}) ∪
        (frontier D ×ˢ Icc a b)} → ℝ,
      Continuous f → ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v ∧
        ∀ z : {z : PParabolic.Space n × ℝ // z ∈ (closure D ×ˢ {a}) ∪
          (frontier D ×ˢ Icc a b)}, v z = f z)
    (f : {z : PParabolic.Space n × ℝ // z ∈ (closure D ×ˢ {a}) ∪
      (frontier D ×ˢ Icc a b)} → ℝ)
    (hf : Continuous f) :
    ∃! u : C(closure D ×ˢ Icc a b, ℝ),
      (∀ (z : closure D ×ˢ Icc a b)
          (hz : (z : PParabolic.Space n × ℝ) ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)),
        u z = f ⟨z, hz⟩) ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v ∧
        ∀ z : closure D ×ˢ Icc a b, v z = u z := by
  obtain ⟨v, hvC, hvWeak, hvBoundary⟩ := hExist f hf
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let u : C(K, ℝ) :=
    ⟨K.domRestrict v, (continuousOn_iff_continuous_domRestrict).mp hvC⟩
  have hPsubK (z : P) : (z : PParabolic.Space n × ℝ) ∈ K := by
    change (z : PParabolic.Space n × ℝ) ∈ closure D ×ˢ Icc a b
    rcases z.property with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [ht']
      exact ⟨le_rfl, hab.le⟩
    · exact ⟨frontier_subset_closure hlateral.1, hlateral.2⟩
  have hvPrimeBoundary (z : P) : v z = f z := hvBoundary z
  have huBoundary :
      ∀ (z : K) (hz : (z : PParabolic.Space n × ℝ) ∈ P), u z = f ⟨z, hz⟩ := by
    intro z hz
    exact hvBoundary ⟨z, hz⟩
  refine ⟨u, ⟨huBoundary, ⟨v, hvWeak, ?_⟩⟩, ?_⟩
  · intro z
    rfl
  · intro u' hu'
    rcases hu' with ⟨hu'Boundary, v', hv'Weak, hv'Eq⟩
    have hv'C : ContinuousOn v' K := by
      apply (continuousOn_iff_continuous_domRestrict).2
      have hEq : K.domRestrict v' = u' := by
        ext z
        exact hv'Eq z
      rw [hEq]
      exact u'.continuous
    have hv'Boundary : ∀ z : P, v' z = f z := by
      intro z
      have hzK : (z : PParabolic.Space n × ℝ) ∈ K := hPsubK z
      let zK : K := ⟨z, hzK⟩
      calc
        v' z = u' zK := hv'Eq zK
        _ = f ⟨z, z.property⟩ := hu'Boundary zK z.property
    have hbd : ∀ z ∈ P, |v z-v' z| ≤ 0 := by
      intro z hz
      rw [hvPrimeBoundary ⟨z, hz⟩, hv'Boundary ⟨z, hz⟩]
      simp
    have hcompare := PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction
      hn p hp hp2 D hD hDc hDb hDl a b hab v v' hvC hv'C hvWeak hv'Weak 0 hbd
    apply ContinuousMap.ext
    intro z
    have hzCmp := hcompare z.val z.property
    have hzEq : v z = v' z := by
      have hzero : |v z-v' z| = 0 := le_antisymm hzCmp (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
    calc
      u' z = v' z := (hv'Eq z).symm
      _ = v z := hzEq.symm
      _ = u z := rfl

end UniquenessFromExistence

theorem _root_.PParabolic.existsUnique_continuous_dirichlet_lipschitzCylinder {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) :
    let K := closure D ×ˢ Icc a b
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∀ f : P → ℝ, Continuous f →
      ∃! u : C(K, ℝ),
        (∀ (z : K) (hz : z.val ∈ P), u z = f ⟨z.val, hz⟩) ∧
        ∃ v : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v ∧
          ∀ z : K, v z = u z := by
  intro K P f hf
  have hExist :
      ∀ f : P → ℝ, Continuous f → ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure D ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v ∧
        ∀ z : P, v z = f z := by
    intro f hf
    exact Wiener.Comparison.continuous_lipschitz_solution_for_uniqueness
      hn p hp hp2 D hD hDc hDb hDl a b hab f hf
  exact Wiener.Comparison.existsUnique_continuous_lipschitz_cylinder_solution_from_existence
    hn p hp hp2 D hD hDc hDb hDl a b hab hExist f hf

end
end Wiener.Comparison
