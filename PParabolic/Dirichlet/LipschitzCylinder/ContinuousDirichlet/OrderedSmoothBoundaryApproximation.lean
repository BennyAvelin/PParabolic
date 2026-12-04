/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.OrderedDirichletSolutionFamilies
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Approximation
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothFamily
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Dirichlet.Comparison.FiniteUnionComparison
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Evolution
open Wiener.Replacement
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem pval_gt_two_n_over_n_plus_two_cmp3 {n : ℕ} (hn : 2 ≤ n)
    {p : PParabolic.Exponent} (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) :
    2*(n:ℝ)/((n:ℝ)+2) < p.val := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hfrac : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  exact hfrac.trans hp

private theorem old_enlarged_time_cmp3 {a b : ℝ} (hab : a < b) : a < b+1 := by
  linarith

private theorem weakSolutionOn_mono_source_cmp3 {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSolution p V u := by
  rcases hu with ⟨hLocal, G, hG, hEquation⟩
  refine ⟨?_, G, ?_, ?_⟩
  · change AEStronglyMeasurable u (volume.restrict V) ∧ _
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD a b hab hcompact hsub
    exact hLocal.2 D hD a b hab hcompact (hsub.trans hVU)
  · change AEStronglyMeasurable G (volume.restrict V) ∧ _
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD a b hab hcompact hsub
    exact hG.2 D hD a b hab hcompact (hsub.trans hVU)
  · intro φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
    calc
      (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y := by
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


/-- The coordinate-box exhaustion and artificial-boundary error estimate are
returned together for the original continuous comparison data. -/
private theorem poisson_box_exhaustion_discrepancy_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (a b : ℝ) (_hab : a < b) (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p
      (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) v)
    (hq : PParabolic.IsWeakSolution p
      (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, v z ≤ q z) :
    ∃ Dseq : ℕ → Set (PParabolic.Space n),
      (∀ j, (Dseq j).Nonempty ∧ IsOpen (Dseq j) ∧
        Bornology.IsBounded (Dseq j) ∧ IsConnected (Dseq j) ∧
        PParabolic.Analysis.HasLipschitzBoundary (Dseq j) ∧
        closure (Dseq j) ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi) ∧
      (∀ K : Set (PParabolic.Space n), IsCompact K → K ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi →
        ∃ J, ∀ j, J ≤ j → K ⊆ Dseq j) ∧
      (∀ K : Set (PParabolic.Space n), IsCompact K → K ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi →
        ∃ J, ∀ j, J ≤ j → Disjoint K (frontier (Dseq j))) ∧
      (∀ ε, 0 < ε → ∃ J, ∀ j, J ≤ j →
        ∀ z ∈ frontier (Dseq j) ×ˢ Icc a b, v z-q z < ε) ∧
      (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b, v z ≤ q z) := by
  classical
  have hne : (PParabolic.Analysis.Comparison.spatialBox lo hi).Nonempty := by
    refine ⟨fun i => (lo i+hi i)/2, ?_⟩
    intro i
    exact ⟨left_lt_add_div_two.mpr (hbox i),add_div_two_lt_right.mpr (hbox i)⟩
  have hpre : IsPreconnected (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
    have hprod := isPreconnected_univ_pi
      (s := fun i : Fin n => Ioo (lo i) (hi i)) (fun _ => isPreconnected_Ioo)
    convert hprod using 1
    ext x
    constructor
    · intro hx i _
      exact hx i
    · intro hx i
      exact hx i (mem_univ i)
  have hconn : IsConnected (PParabolic.Analysis.Comparison.spatialBox lo hi) := ⟨hne,hpre⟩
  obtain ⟨Dseq,hseq,hcofinal,hfront⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_finite_union_lipschitz_inner_exhaustion_source hn
      (fun _ : Fin 1 => lo) (fun _ => hi) (fun _ i => hbox i) (by
        simpa only [iUnion_const] using hconn)
  have hbase : ∀ z ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ {a}) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b), v z ≤ q z := by
    intro z hz
    exact hbd z (by simpa [PParabolic.Analysis.Comparison.comparisonBoundary] using hz)
  refine ⟨Dseq,?_,?_,?_,?_,?_⟩
  · intro j
    simpa only [iUnion_const] using hseq j
  · intro K hKc hKE
    exact hcofinal K hKc (by simpa only [iUnion_const] using hKE)
  · intro K hKc hKE
    exact hfront K hKc (by simpa only [iUnion_const] using hKE)
  · intro ε hε
    let Kε : Set (PParabolic.Space n × ℝ) :=
      (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∩
        (fun z => v z-q z) ⁻¹' Ici ε
    have hKdata : IsCompact Kε ∧ Kε ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioi a := by
      simpa [Kε] using PParabolic.Supersolutions.Internal.Comparison.positive_discrepancy_compact
        (PParabolic.Analysis.Comparison.spatialBox lo hi) (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
        ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
        a b v q hvC hqC hbase ε hε
    obtain ⟨hKε,hKεD⟩ := hKdata
    let S := Prod.fst '' Kε
    have hS : IsCompact S := hKε.image continuous_fst
    have hSE : S ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi := by
      rintro x ⟨z,hz,rfl⟩
      exact (hKεD hz).1
    have hSE' : S ⊆ ⋃ j : Fin 1,
        PParabolic.Analysis.Comparison.spatialBox ((fun _ : Fin 1 => lo) j) ((fun _ => hi) j) := by
      simpa only [iUnion_const] using hSE
    obtain ⟨J,hJ⟩ := hfront S hS hSE'
    refine ⟨J,?_⟩
    intro j hj z hz
    by_contra hnot
    have hlarge : ε ≤ v z-q z := le_of_not_gt hnot
    have hzK : z ∈ Kε := by
      change z ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∩
        (fun y => v y-q y) ⁻¹' Ici ε
      have hclosureE : closure (Dseq j) ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi := by
        simpa only [iUnion_const] using (hseq j).2.2.2.2.2
      exact ⟨⟨subset_closure (hclosureE (frontier_subset_closure hz.1)),hz.2⟩,hlarge⟩
    have hzS : z.1 ∈ S := ⟨z,hzK,rfl⟩
    have hdisj := hJ j hj
    have hzFront : z.1 ∈ frontier (Dseq j) := hz.1
    exact (Set.disjoint_left.mp hdisj) hzS hzFront
  · intro z hz
    obtain ⟨Gq,hGq,hqEquation⟩ := hq.2
    have hqSuper : PParabolic.IsWeakSupersolution p
        (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q :=
      ⟨hq.1,Gq,hGq,fun φ hφ => ge_of_eq (hqEquation φ)⟩
    exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p (PParabolic.Analysis.Comparison.spatialBox lo hi)
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      a b _hab v q hvC hqC hv hqSuper hbd z hz


/-- Ordered continuous boundary data admit common-interval smooth lifting
    sequences whose associated original-data weak-solution families are
    ordered pointwise on the old closed cylinder. -/
private theorem exists_ordered_dirichlet_smooth_approximant_families_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) :
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a b
    ∀ (f g : P → ℝ), Continuous f → Continuous g →
      (∀ z : P, f z ≤ g z) →
      ∃ (eF eH : PParabolic.Space n × ℝ → ℝ) (C : ℝ)
        (F G : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+1))
        (uF uG : ℕ → PParabolic.Space n × ℝ → ℝ)
        (vF vG : PParabolic.Space n × ℝ → ℝ),
        Continuous eF ∧ Continuous eH ∧
        0 ≤ C ∧
        (∀ z ∈ closure D ×ˢ Icc a (b+1), |eH z| ≤ C) ∧
        (∀ z : P, eF z = f z) ∧
        (∀ z : P, eH z = Real.sqrt (g z-f z)) ∧
        (∀ z : P, eF z+(eH z)^2 = g z) ∧
        (∀ j z, z ∈ closure D ×ˢ Icc a (b+1) →
          |(F j).toFun z-eF z| ≤ 1/((j:ℝ)+1)) ∧
        (∀ j z, z ∈ closure D ×ˢ Icc a (b+1) →
          |(G j).toFun z-(eF z+(eH z)^2)| ≤ (2+2*C)/((j:ℝ)+1)) ∧
        (∀ j z, (F j).toFun z ≤ (G j).toFun z) ∧
        (∀ j, ContinuousOn (uF j) K ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+1)) (uF j) ∧
          ∀ z ∈ P, uF j z = (F j).toFun z) ∧
        (∀ j, ContinuousOn (uG j) K ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+1)) (uG j) ∧
          ∀ z ∈ P, uG j z = (G j).toFun z) ∧
        Equicontinuous (fun j (z : K) => uF j z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
          ∀ z ∈ K, |uF i z-uF j z| < ε) ∧
        Equicontinuous (fun j (z : K) => uG j z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
          ∀ z ∈ K, |uG i z-uG j z| < ε) ∧
        (∀ j, ∃ Wj : PParabolic.FunctionSpaces.Evolution.HPath D a (b+1),
          PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb
            (by
              have hfrac : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) := by
                apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
                nlinarith [show 0 < (n:ℝ) by exact_mod_cast (by omega : 0<n)]
              exact hfrac.trans hp)
            (by linarith : a < b+1) (F j) 0 Wj ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            (fun x => uF j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => Wj
                (⟨t.val,le_of_lt t.property.1,
                  le_of_lt (lt_trans t.property.2 (by linarith : b < b+1))⟩ :
                    PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+1)) x+(F j).toFun (x,t.val))) ∧
        (∀ j, ∃ Wj : PParabolic.FunctionSpaces.Evolution.HPath D a (b+1),
          PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb
            (by
              have hfrac : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) := by
                apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
                nlinarith [show 0 < (n:ℝ) by exact_mod_cast (by omega : 0<n)]
              exact hfrac.trans hp)
            (by linarith : a < b+1) (G j) 0 Wj ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            (fun x => uG j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => Wj
                (⟨t.val,le_of_lt t.property.1,
                  le_of_lt (lt_trans t.property.2 (by linarith : b < b+1))⟩ :
                    PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+1)) x+(G j).toFun (x,t.val))) ∧
        ContinuousOn vF K ∧ TendstoUniformlyOn uF vF atTop K ∧
          (∀ z : P, vF z = f z) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) vF ∧
        ContinuousOn vG K ∧ TendstoUniformlyOn uG vG atTop K ∧
          (∀ z : P, vG z = g z) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) vG ∧
        (∀ j z, z ∈ K → uF j z ≤ uG j z) ∧
        (∀ z ∈ K, vF z ≤ vG z) := by
  dsimp only
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  intro f g hf hg hfg
  let δ : ℝ := 1
  have hδ : 0 < δ := by norm_num [δ]
  have hTop : b < b+δ := by linarith
  let d : P → ℝ := fun z => Real.sqrt (max (g z-f z) 0)
  have hd : Continuous d := by fun_prop
  obtain ⟨eF,F,heFC,heFP,_heFfreeze,hFpoint,hFuniformF⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_common_enlarged_smooth_boundary_approximation D hD hDc hDb
      a b δ hab hδ f hf
  obtain ⟨eH,H,heHC,heHP,_heHfreeze,hHpoint,hFuniformH⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_common_enlarged_smooth_boundary_approximation D hD hDc hDb
      a b δ hab hδ d hd
  let eG : PParabolic.Space n × ℝ → ℝ := fun z => eF z+(eH z)^2
  have heGC : Continuous eG := by
    dsimp [eG]
    fun_prop
  let G : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ) := fun j =>
    ⟨fun z => (F j).toFun z+(H j).toFun z*(H j).toFun z,
      (F j).neighborhood ∩ (H j).neighborhood,
      (F j).isOpen.inter (H j).isOpen,
      fun z hz => ⟨(F j).contains hz,(H j).contains hz⟩,
      ((F j).smooth.mono Set.inter_subset_left).add
        (((H j).smooth.mono Set.inter_subset_right).mul
          ((H j).smooth.mono Set.inter_subset_right))⟩
  have hdataOrder (j : ℕ) (z : PParabolic.Space n × ℝ) :
      (F j).toFun z ≤ (G j).toFun z := by
    dsimp [G]
    nlinarith [sq_nonneg ((H j).toFun z)]
  have hroot (z : P) : (Real.sqrt (g z-f z))^2 = g z-f z := by
    have hz : 0 ≤ g z-f z := sub_nonneg.mpr (hfg z)
    exact Real.sq_sqrt hz
  have heHP' (z : P) : eH z = Real.sqrt (g z-f z) := by
    simpa [d, max_eq_left (sub_nonneg.mpr (hfg z))] using heHP z
  have heGP (z : P) : eG z = g z := by
    dsimp [eG]
    rw [heFP z, heHP' z]
    nlinarith [hroot z]
  have hK : IsCompact (closure D ×ˢ Icc a (b+δ)) :=
    hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C,hC0,hC⟩ := PParabolic.Dirichlet.Internal.Comparison.continuousOn_abs_bound hK eH heHC.continuousOn
  have hHbound (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc a (b+δ)) :
      |(H j).toFun z| ≤ C+1 := by
    have herr := hHpoint j z hz
    have hbase := hC z hz
    have hr : 1/((j:ℝ)+1) ≤ 1 := by
      have hj : (1:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast Nat.le_add_left 1 j
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have herrOne : |(H j).toFun z-eH z| ≤ 1 := herr.trans hr
    have htriangle := PParabolic.Dirichlet.Internal.Comparison.abs_add_bound ((H j).toFun z-eH z) (eH z)
    have hrepr : (H j).toFun z = ((H j).toFun z-eH z)+eH z := by ring
    rw [hrepr]
    calc
      |((H j).toFun z-eH z)+eH z| ≤
          |(H j).toFun z-eH z|+|eH z| := htriangle
      _ ≤ 1+C := add_le_add herrOne hbase
      _ = C+1 := by ring
  have hGpoint (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc a (b+δ)) :
      |(G j).toFun z-eG z| ≤ (2+2*C)/((j:ℝ)+1) := by
    have hFj := hFpoint j z hz
    have hHj := hHpoint j z hz
    have hsum : |(H j).toFun z+eH z| ≤ 1+2*C := by
      have htriangle := PParabolic.Dirichlet.Internal.Comparison.abs_add_bound ((H j).toFun z) (eH z)
      calc
        |(H j).toFun z+eH z| ≤ |(H j).toFun z|+|eH z| := htriangle
        _ ≤ (C+1)+C := add_le_add (hHbound j z hz) (hC z hz)
        _ = 1+2*C := by ring
    have hfactor : (G j).toFun z-eG z =
        ((F j).toFun z-eF z)+(((H j).toFun z-eH z)*((H j).toFun z+eH z)) := by
      dsimp [G,eG]
      ring
    have hprod : |(H j).toFun z-eH z| * |(H j).toFun z+eH z| ≤
        1/((j:ℝ)+1)*(1+2*C) := by
      calc
        |(H j).toFun z-eH z| * |(H j).toFun z+eH z| ≤
            1/((j:ℝ)+1) * |(H j).toFun z+eH z| :=
          mul_le_mul_of_nonneg_right hHj (abs_nonneg _)
        _ ≤ 1/((j:ℝ)+1)*(1+2*C) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    rw [hfactor]
    have hfirst := PParabolic.Dirichlet.Internal.Comparison.abs_add_bound
      ((F j).toFun z-eF z) (((H j).toFun z-eH z)*((H j).toFun z+eH z))
    calc
      |((F j).toFun z-eF z)+
          ((H j).toFun z-eH z)*((H j).toFun z+eH z)| ≤
          |(F j).toFun z-eF z|+
            |((H j).toFun z-eH z)*((H j).toFun z+eH z)| := hfirst
      _ = |(F j).toFun z-eF z|+
          (|(H j).toFun z-eH z| * |(H j).toFun z+eH z|) := by rw [abs_mul]
      _ ≤ 1/((j:ℝ)+1)+1/((j:ℝ)+1)*(1+2*C) :=
            add_le_add hFj hprod
      _ = (2+2*C)/((j:ℝ)+1) := by ring
  have hFuniformG : TendstoUniformlyOn (fun j => (G j).toFun) eG atTop
      (closure D ×ˢ Icc a (b+δ)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let B : ℝ := 2+2*C
    have hB : 0 ≤ B := by dsimp [B]; positivity
    obtain ⟨J,hJ⟩ := exists_nat_gt (B/ε)
    refine Filter.eventually_atTop.2 ⟨J,?_⟩
    intro j hj z hz
    have hjcast : J ≤ (j:ℝ) := by exact_mod_cast hj
    have hden : B/ε < (j:ℝ)+1 := by dsimp [B]; linarith
    have hratio : B/((j:ℝ)+1) < ε :=
      (div_lt_iff₀ (by positivity : 0 < (j:ℝ)+1)).2 (by
        have := (div_lt_iff₀ hε).mp hden
        nlinarith)
    have herr := hGpoint j z hz
    rw [Real.dist_eq]
    change |eG z-(G j).toFun z| < ε
    exact lt_of_le_of_lt (by simpa [B, abs_sub_comm] using herr) hratio
  obtain ⟨uF,hUF,hEquiF,hCauchyF⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_solution_family hn p hp hp2 D hD hDc hDb hDl
      a b δ hab hδ F eF heFC.continuousOn hFuniformF
  obtain ⟨uG,hUG,hEquiG,hCauchyG⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_solution_family hn p hp hp2 D hD hDc hDb hDl
      a b δ hab hδ G eG heGC.continuousOn hFuniformG
  have hFU (j : ℕ) : PParabolic.IsWeakSolution p
      (D ×ˢ Ioo a b) (uF j) := by
    apply weakSolutionOn_mono_source_cmp3 p
    · exact Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hTop.le)
    · exact (hUF j).2.1
  have hGU (j : ℕ) : PParabolic.IsWeakSolution p
      (D ×ˢ Ioo a b) (uG j) := by
    apply weakSolutionOn_mono_source_cmp3 p
    · exact Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hTop.le)
    · exact (hUG j).2.1
  have hLiftF (j : ℕ) : ∃ Wj : PParabolic.FunctionSpaces.Evolution.HPath D a (b+1),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb
        (pval_gt_two_n_over_n_plus_two_cmp3 hn hp) (old_enlarged_time_cmp3 hab)
        (F j) 0 Wj ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (fun x => uF j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => Wj
            (⟨t.val,le_of_lt t.property.1,
              le_of_lt (lt_trans t.property.2 (by linarith : b < b+1))⟩ :
                PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+1)) x + (F j).toFun (x,t.val)) := by
    obtain ⟨hext',he',Wj,uLift,hWj,huLiftC,huLiftWeakExt,
      huLiftSlices,huLiftBoundary⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative hn p hp hp2 D
        hD hDc hDb hDl a b 1 hab (by norm_num) (F j)
    let Uold : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
    let Uext : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (b+1)
    have hOldExt : Uold ⊆ Uext := by
      intro z hz
      exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 (by linarith)⟩
    have huWeakOld : PParabolic.IsWeakSolution p Uold (uF j) := by
      apply weakSolutionOn_mono_source_cmp3 p hOldExt
      exact (hUF j).2.1
    have hLiftWeakOld : PParabolic.IsWeakSolution p Uold uLift := by
      apply weakSolutionOn_mono_source_cmp3 p hOldExt
      exact huLiftWeakExt
    have hBoundaryEq : ∀ z ∈ P, uF j z = uLift z := by
      intro z hz
      rw [(hUF j).2.2 z hz,huLiftBoundary z hz]
    have hContract := PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction hn p hp hp2
      D hD hDc hDb hDl a b hab (uF j) uLift (hUF j).1 huLiftC
      huWeakOld hLiftWeakOld 0 (by
        intro z hz
        rw [hBoundaryEq z hz]
        simp)
    have hEq : ∀ z ∈ K, uF j z = uLift z := by
      intro z hz
      have hzero := hContract z hz
      have habs : |uF j z-uLift z| = 0 := le_antisymm hzero (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    refine ⟨Wj,hWj,?_⟩
    intro t
    let tExt : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+1) :=
      ⟨t.val,le_of_lt t.property.1,
        le_of_lt (lt_trans t.property.2 (by linarith : b < b+1))⟩
    have hslice := huLiftSlices tExt
    filter_upwards [hslice,ae_restrict_mem hD.measurableSet] with x hxSlice hxD
    have hxK : (x,t.val) ∈ K :=
      ⟨subset_closure hxD,le_of_lt t.property.1,le_of_lt t.property.2⟩
    calc
      uF j (x,t.val) = uLift (x,t.val) := hEq (x,t.val) hxK
      _ = Wj tExt x+(F j).toFun (x,t.val) := hxSlice
  have hLiftG (j : ℕ) : ∃ Wj : PParabolic.FunctionSpaces.Evolution.HPath D a (b+1),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb
        (pval_gt_two_n_over_n_plus_two_cmp3 hn hp) (old_enlarged_time_cmp3 hab)
        (G j) 0 Wj ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (fun x => uG j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => Wj
            (⟨t.val,le_of_lt t.property.1,
              le_of_lt (lt_trans t.property.2 (by linarith : b < b+1))⟩ :
                PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+1)) x + (G j).toFun (x,t.val)) := by
    obtain ⟨hext',he',Wj,uLift,hWj,huLiftC,huLiftWeakExt,
      huLiftSlices,huLiftBoundary⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative hn p hp hp2 D
        hD hDc hDb hDl a b 1 hab (by norm_num) (G j)
    let Uold : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
    let Uext : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (b+1)
    have hOldExt : Uold ⊆ Uext := by
      intro z hz
      exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 (by linarith)⟩
    have huWeakOld : PParabolic.IsWeakSolution p Uold (uG j) := by
      apply weakSolutionOn_mono_source_cmp3 p hOldExt
      exact (hUG j).2.1
    have hLiftWeakOld : PParabolic.IsWeakSolution p Uold uLift := by
      apply weakSolutionOn_mono_source_cmp3 p hOldExt
      exact huLiftWeakExt
    have hBoundaryEq : ∀ z ∈ P, uG j z = uLift z := by
      intro z hz
      rw [(hUG j).2.2 z hz,huLiftBoundary z hz]
    have hContract := PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction hn p hp hp2
      D hD hDc hDb hDl a b hab (uG j) uLift (hUG j).1 huLiftC
      huWeakOld hLiftWeakOld 0 (by
        intro z hz
        rw [hBoundaryEq z hz]
        simp)
    have hEq : ∀ z ∈ K, uG j z = uLift z := by
      intro z hz
      have hzero := hContract z hz
      have habs : |uG j z-uLift z| = 0 := le_antisymm hzero (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    refine ⟨Wj,hWj,?_⟩
    intro t
    let tExt : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+1) :=
      ⟨t.val,le_of_lt t.property.1,
        le_of_lt (lt_trans t.property.2 (by linarith : b < b+1))⟩
    have hslice := huLiftSlices tExt
    filter_upwards [hslice,ae_restrict_mem hD.measurableSet] with x hxSlice hxD
    have hxK : (x,t.val) ∈ K :=
      ⟨subset_closure hxD,le_of_lt t.property.1,le_of_lt t.property.2⟩
    calc
      uG j (x,t.val) = uLift (x,t.val) := hEq (x,t.val) hxK
      _ = Wj tExt x+(G j).toFun (x,t.val) := hxSlice
  have hFsub (j : ℕ) : PParabolic.IsWeakSubsolution p
      (D ×ˢ Ioo a b) (uF j) := by
    rcases hFU j with ⟨hLocal,G',hG',hEq⟩
    exact ⟨hLocal,G',hG',fun φ hφ => le_of_eq (hEq φ)⟩
  have hGsuper (j : ℕ) : PParabolic.IsWeakSupersolution p
      (D ×ˢ Ioo a b) (uG j) := by
    rcases hGU j with ⟨hLocal,G',hG',hEq⟩
    exact ⟨hLocal,G',hG',fun φ hφ => ge_of_eq (hEq φ)⟩
  have hOrder (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : uF j z ≤ uG j z := by
    have hboundary : ∀ y ∈ P, uF j y ≤ uG j y := by
      intro y hy
      rw [(hUF j).2.2 y hy,(hUG j).2.2 y hy]
      exact hdataOrder j y
    exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hD hDb a b hab (uF j) (uG j)
      (hUF j).1 (hUG j).1
      (hFsub j) (hGsuper j) hboundary z hz
  have hPold (z : P) : (z : PParabolic.Space n × ℝ) ∈ K := by
    rcases z.property with hbottom | hlateral
    · rcases hbottom with ⟨hx,ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
      exact ⟨hx,by rw [ht']; exact ⟨le_rfl,hab.le⟩⟩
    · exact ⟨frontier_subset_closure hlateral.1,hlateral.2⟩
  have hPext (z : P) :
      (z : PParabolic.Space n × ℝ) ∈ closure D ×ˢ Icc a (b+δ) := by
    have h := hPold z
    exact ⟨h.1,⟨h.2.1,h.2.2.trans (by linarith)⟩⟩
  have hBoundaryUniformF : TendstoUniformly (fun j (z : P) => uF j z) f atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hFuniformF ε hε] with j hj
    intro z
    have h := hj (z : PParabolic.Space n × ℝ) (hPext z)
    calc
      dist (f z) (uF j z) = dist (eF z) ((F j).toFun z) := by
        rw [← heFP z,← (hUF j).2.2 z z.property]
      _ < ε := h
  have hBoundaryUniformG : TendstoUniformly (fun j (z : P) => uG j z) g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hFuniformG ε hε] with j hj
    intro z
    have h := hj (z : PParabolic.Space n × ℝ) (hPext z)
    calc
      dist (g z) (uG j z) = dist (eG z) ((G j).toFun z) := by
        rw [← heGP z,← (hUG j).2.2 z z.property]
      _ < ε := h
  obtain ⟨vF,hvFC,hvFUniform,hvFBoundary⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_uniform_limit_with_boundary_values D hD hDc hDb
      a b hab f hf uF (fun j => (hUF j).1) hCauchyF hBoundaryUniformF
  obtain ⟨vG,hvGC,hvGUniform,hvGBoundary⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_uniform_limit_with_boundary_values D hD hDc hDb
      a b hab g hg uG (fun j => (hUG j).1) hCauchyG hBoundaryUniformG
  have hKcompact : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨boundF,hboundF0,hboundF⟩ := PParabolic.Dirichlet.Internal.Comparison.continuous_uniform_limit_sequence_abs_bound
    hKcompact uF vF (fun j => (hUF j).1) hvFC hvFUniform
  obtain ⟨boundG,hboundG0,hboundG⟩ := PParabolic.Dirichlet.Internal.Comparison.continuous_uniform_limit_sequence_abs_bound
    hKcompact uG vG (fun j => (hUG j).1) hvGC hvGUniform
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let Uext : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (b+δ)
  have hUopen : IsOpen U := hD.prod isOpen_Ioo
  have hUextSub : U ⊆ Uext := by
    intro z hz
    exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 hTop⟩
  have hUK : U ⊆ K := by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hFweak : ∀ j, PParabolic.IsWeakSolution p U (uF j) := by
    intro j
    exact weakSolutionOn_mono_source_cmp3 p hUextSub (uF j) ((hUF j).2.1)
  have hGweak : ∀ j, PParabolic.IsWeakSolution p U (uG j) := by
    intro j
    exact weakSolutionOn_mono_source_cmp3 p hUextSub (uG j) ((hUG j).2.1)
  have hFparabolic : ∀ j, PParabolic.IsPParabolic p U (uF j) := by
    intro j
    exact ⟨(hUF j).1.mono hUK,hFweak j⟩
  have hGparabolic : ∀ j, PParabolic.IsPParabolic p U (uG j) := by
    intro j
    exact ⟨(hUG j).1.mono hUK,hGweak j⟩
  have hFbound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |uF j z| ≤ M := by
    intro E hE hEU
    exact ⟨boundF,fun j z hz => hboundF j z (hUK (hEU hz))⟩
  have hGbound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |uG j z| ≤ M := by
    intro E hE hEU
    exact ⟨boundG,fun j z hz => hboundG j z (hUK (hEU hz))⟩
  have hFlocal : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn uF vF atTop E := by
    intro E hE hEU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvFUniform ε hε] with j hj
    intro z hz
    exact hj z (hUK (hEU hz))
  have hGlocal : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn uG vG atTop E := by
    intro E hE hEU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvGUniform ε hε] with j hj
    intro z hz
    exact hj z (hUK (hEU hz))
  have hFlimitWeak := PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit
    hn p U hUopen uF vF hFparabolic hFbound hFlocal
  have hGlimitWeak := PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit
    hn p U hUopen uG vG hGparabolic hGbound hGlocal
  have hLimitOrder (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : vF z ≤ vG z := by
    apply le_of_tendsto_of_tendsto (hvFUniform.tendsto_at hz)
      (hvGUniform.tendsto_at hz)
    exact Filter.Eventually.of_forall (fun j => hOrder j z hz)
  refine ⟨eF,eH,C,F,G,uF,uG,vF,vG,heFC,heHC,hC0,hC,heFP,heHP',heGP,?_,?_,hdataOrder,
    hUF,hUG,hEquiF,hCauchyF,hEquiG,hCauchyG,hLiftF,hLiftG,
    hvFC,hvFUniform,hvFBoundary,hFlimitWeak.1.2,
    hvGC,hvGUniform,hvGBoundary,hGlimitWeak.1.2,hOrder,hLimitOrder⟩
  · intro j z hz
    exact hFpoint j z hz
  · intro j z hz
    exact hGpoint j z hz

end Wiener.Comparison
end
