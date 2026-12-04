/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Comparison.LowerPoissonTail
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.OrderedDirichletSolutionFamilies
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
public import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

private theorem lpm1_box_geometry {n : ℕ} (hn : 2 ≤ n)
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i) :
    IsConnected (PParabolic.Analysis.Comparison.spatialBox a d) ∧ Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox a d) ∧
      PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Analysis.Comparison.spatialBox a d) := by
  classical
  have hne : (PParabolic.Analysis.Comparison.spatialBox a d).Nonempty :=
    ⟨fun i => (a i+d i)/2, fun i =>
      ⟨left_lt_add_div_two.mpr (had i),add_div_two_lt_right.mpr (had i)⟩⟩
  have hpre : IsPreconnected (PParabolic.Analysis.Comparison.spatialBox a d) := by
    have hh := isPreconnected_univ_pi
      (s := fun i : Fin n => Ioo (a i) (d i)) (fun _ => isPreconnected_Ioo)
    convert hh using 1
    ext x
    exact ⟨fun h i _ => h i,fun h i => h i (mem_univ i)⟩
  have hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then d i else a i) := by
    intro i ⟨j,e⟩ ⟨k,f⟩ heq
    have hj : j = 0 := Fin.eq_zero j
    have hk : k = 0 := Fin.eq_zero k
    subst j
    subst k
    cases e <;> cases f <;> simp_all [ne_of_lt (had i),ne_of_gt (had i)]
  have hlip := (PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_affine_charts hn (fun _ : Fin 1 => a)
    (fun _ => d) (fun _ i => had i) hfaces).1
  refine ⟨⟨hne,hpre⟩,(PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).isBounded.subset subset_closure,?_⟩
  simpa only [iUnion_const] using hlip

private theorem lpm1_weak_sub {n : ℕ} {p : PParabolic.Exponent}
    {C : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : PParabolic.IsWeakSolution p C v) :
    PParabolic.IsWeakSubsolution p C v := by
  rcases hv.2 with ⟨G,hG,heq⟩
  exact ⟨hv.1,G,hG,fun φ _ => (heq φ).le⟩

private theorem lpm1_weak_super {n : ℕ} {p : PParabolic.Exponent}
    {C : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : PParabolic.IsWeakSolution p C v) :
    PParabolic.IsWeakSupersolution p C v := by
  rcases hv.2 with ⟨G,hG,heq⟩
  exact ⟨hv.1,G,hG,fun φ _ => (heq φ).ge⟩

private theorem lpm1_dirichlet_order {n : ℕ} (p : PParabolic.Exponent)
    (a d : PParabolic.Space n) (s c : ℝ) (hsc : s < c)
    (v w : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)))
    (hwC : ContinuousOn w (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)))
    (hv : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v)
    (hw : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) w)
    (hbd : ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, v ζ ≤ w ζ) :
    ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), v z ≤ w z := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc] at hvC hwC ⊢
  exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p (PParabolic.Analysis.Comparison.spatialBox a d) (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d)
    ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).isBounded.subset subset_closure)
    s c hsc v w hvC hwC (lpm1_weak_sub hv.2) (lpm1_weak_super hw.2) hbd

private theorem lpm1_boundary_subset_extended_closure {n : ℕ}
    (a d : PParabolic.Space n) {s c : ℝ} (hsc : s < c) :
    PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
  intro z hz
  rcases hz with hz | hz
  · exact ⟨hz.1,by simpa only [mem_singleton_iff.mp hz.2,mem_Icc] using
      (show s ≤ s ∧ s ≤ c from ⟨le_rfl,hsc.le⟩)⟩
  · exact ⟨frontier_subset_closure hz.1,hz.2⟩

private theorem lpm1_pointwise_limit {n : ℕ}
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (C : Set (PParabolic.Space n × ℝ))
    (hmono : ∀ z ∈ C, Monotone (fun k => seq k z))
    (hsup : ∀ z ∈ C, (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal))
    (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
    Tendsto (fun k => seq k z) atTop (𝓝 (h z)) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    have hlt : (r : EReal) < (h z : EReal) := EReal.coe_lt_coe_iff.mpr hr
    rw [hsup z hz] at hlt
    obtain ⟨k,hk⟩ := lt_iSup_iff.mp hlt
    filter_upwards [eventually_ge_atTop k] with j hj
    exact (EReal.coe_lt_coe_iff.mp hk).trans_le (hmono z hz hj)
  · intro r hr
    have hupper (k : ℕ) : seq k z ≤ h z := by
      apply EReal.coe_le_coe_iff.mp
      rw [hsup z hz]
      exact le_iSup (fun j => (seq j z : EReal)) k
    exact Eventually.of_forall (fun k => (hupper k).trans_lt hr)

/-- The continuous Dirichlet approximants in the lower Poisson construction,
their exact boundary data, their monotone comparison, and their source limit. -/
theorem _root_.PParabolic.Perron.Internal.Comparison.exists_lower_poisson_dirichlet_family_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hneU : U.Nonempty) (hbU : Bornology.IsBounded U)
    (hU : IsOpen U) (a d : PParabolic.Space n) (s b : ℝ)
    (had : ∀ i, a i < d i) (hsb : s < b)
    (hQU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |u z| ≤ M) :
    ∃ (c : ℝ) (hsc : s < c) (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty),
      b < c ∧ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U ∧
      ∃ (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
        (hseq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ),
        (∀ k, ContinuousOn (hseq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (hseq k) ∧
          ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
            hseq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, Monotone (fun k => hseq k z)) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c,
          (h z : EReal) = ⨆ k : ℕ, (hseq k z : EReal)) ∧
        ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox a d s c) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) h ∧
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c →
          TendstoUniformlyOn hseq h atTop E) ∧
        (∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c → |hseq k z| ≤ M) ∧
        (∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c → hseq k z ≤ u z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, ∀ k,
          hseq k z ≤ hseq (k+1) z ∧ hseq (k+1) z ≤ u z) ∧
        (∀ k, ∀ v : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) →
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v →
          (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
            v ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ) →
          ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), v z = hseq k z) ∧
        LowerSemicontinuousOn
          (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal)) U ∧
        (∀ z ∈ U, PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z ≤ u z) := by
  classical
  have hUM := hbound
  have hM : 0 ≤ M := by
    obtain ⟨z,hz⟩ := hneU
    exact (abs_nonneg (u z)).trans (hUM z hz)
  let S := {v : PParabolic.Space n × ℝ → ℝ //
    PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)) ∧
      ∃ M : ℝ, ∀ z ∈ U, |v z| ≤ M}
  let w : S := ⟨u,hu,⟨M,hUM⟩⟩
  obtain ⟨c,hsc,hne,hbc,hCU,P,hPw,_horder⟩ :=
    PParabolic.Perron.Internal.Comparison.exists_lower_poisson_modification_with_boundary_and_order hn p hp U hneU hbU hU
      a d s b had hsb hQU
  obtain ⟨hlower,hseq,h,hdata,hmonoSup,hhC,hhP,hPformula,hPsuper,hPbound,hPle,
      _hFront,hPerron⟩ := hPw w
  have hseqUpper (k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c) :
      hseq k z ≤ u z := by
    apply EReal.coe_le_coe_iff.mp
    apply hu.2.2.2 a d s c had hsc hCU (hseq k) (hdata k).1 (hdata k).2.1
    · intro ζ hζ
      rw [(hdata k).2.2 ζ hζ]
      exact EReal.coe_le_coe_iff.mpr
        (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_le a d s c had hsc hne u hlower k ζ hζ)
    · exact hz
  have hseqLower (k : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) : -M ≤ hseq k z := by
    have hboundaryLower : ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, -M ≤ hseq k ζ := by
      intro ζ hζ
      rw [(hdata k).2.2 ζ hζ]
      apply (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s c had hsc hne u hlower k ζ).2
      rintro _ ⟨y,_,rfl⟩
      have hyU : y.val ∈ U := hCU (Wiener.Comparison.lpm1_boundary_subset_extended_closure a d hsc y.property)
      calc
        -M ≤ u y.val := (abs_le.mp (hUM y.val hyU)).1
        _ ≤ _ := le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))
    have hconst : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (fun _ => -M) :=
      PParabolic.Equation.Internal.Comparison.constant_parabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (-M)
    have hcmp := Wiener.Comparison.lpm1_dirichlet_order p a d s c hsc (fun _ => -M) (hseq k)
      continuousOn_const (hdata k).1 hconst (hdata k).2.1 hboundaryLower
    exact hcmp z hz
  have hboxDisplay : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, ∀ k,
      hseq k z ≤ hseq (k+1) z ∧ hseq (k+1) z ≤ u z := by
    intro z hz k
    have hmono := (hmonoSup z hz).1 (Nat.le_succ k)
    exact ⟨hmono,hseqUpper (k+1) z hz⟩
  have hpatchEq (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      P w z = PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z := by
    rw [hPformula z hz]
    rfl
  have hpatchLsc : LowerSemicontinuousOn
      (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal)) U := by
    intro z hz r hr
    have hrP : P w z > r := hpatchEq z hz ▸ hr
    have hev := hPsuper.1 z hz r hrP
    filter_upwards [hev,eventually_mem_nhdsWithin] with y hy hyU
    exact (hpatchEq y hyU).symm ▸ hy
  have hpatchLe : ∀ z ∈ U, PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z ≤ u z := by
    intro z hz
    rw [← hpatchEq z hz]
    exact hPle z hz
  have hlocalUniform (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E)
      (hEU : E ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c) : TendstoUniformlyOn hseq h atTop E := by
    let f : ℕ → E → ℝ := fun k z => hseq k z.1
    let g : E → ℝ := fun z => h z.1
    have hEclosure : E ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := hEU.trans subset_closure
    have hf (k : ℕ) : Continuous (f k) := by
      apply continuousOn_iff_continuous_domRestrict.mp
      exact (hdata k).1.mono hEclosure
    have hg : Continuous g := by
      apply continuousOn_iff_continuous_domRestrict.mp
      exact hhC.mono hEU
    have hm : Monotone f := by
      intro j k hjk z
      exact (hmonoSup z.1 (hEU z.2)).1 hjk
    have hpw (z : E) : Tendsto (fun k => f k z) atTop (𝓝 (g z)) :=
      Wiener.Comparison.lpm1_pointwise_limit hseq h (PParabolic.Analysis.Comparison.comparisonBox a d s c)
        (fun z hz => (hmonoSup z hz).1) (fun z hz => (hmonoSup z hz).2)
        z.1 (hEU z.2)
    have huni := @PParabolic.FunctionSpaces.Internal.tendstoUniformly_of_monotone_or_antitone E
      (inferInstance : TopologicalSpace E) (isCompact_iff_compactSpace.mp hE)
      f g hf (Or.inl hm) hg hpw
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp huni ε hε] with k hk
    intro z hz
    exact hk ⟨z,hz⟩
  have hpLower : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with h | h
    · exact h.1
    · have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hfrac : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
        nlinarith
      exact hfrac.trans h
  have hp2 : p.val ≠ 2 := by
    rcases hp with h | h
    · exact ne_of_lt h.2
    · exact ne_of_gt h
  obtain ⟨hconn,hDb,hDl⟩ := Wiener.Comparison.lpm1_box_geometry hn a d had
  let Pbd : Set (PParabolic.Space n × ℝ) := Set.union
    (closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ {s}) (frontier (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c)
  let K : Set (PParabolic.Space n × ℝ) := closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c
  have hcmpUnique := PParabolic.Dirichlet.Internal.Comparison.exists_ordered_dirichlet_solutions_source hn p hpLower hp2
    (PParabolic.Analysis.Comparison.spatialBox a d) (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d) hconn hDb hDl s c hsc
  dsimp only [Pbd,K] at hcmpUnique
  have hcmpBoundaryEq : PParabolic.Analysis.Comparison.comparisonBoundary a d s c = Pbd := rfl
  have hcmpClosureEq : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) =
      closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c := PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc
  have hseqUnique (k : ℕ) :
      ∀ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) →
        PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v →
        (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
          v ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ) →
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), v z = hseq k z := by
    let bd : Pbd → ℝ := fun ζ =>
      PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ
    have hbdCont : Continuous bd := by
      dsimp [bd]
      exact (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_continuous a d s c had hsc hne u hlower k).comp
        continuous_subtype_val
    have hsolutions := hcmpUnique bd bd hbdCont hbdCont (fun _ => le_rfl)
    rcases hsolutions with ⟨vf,vg,hvfC,hvfWeak,hvfBoundary,hvgC,hvgWeak,
      hvgBoundary,hvfOrder,hvfUnique⟩
    intro v hvC hvWeak hvB z hz
    have hvCK : ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c) := by
      rw [← hcmpClosureEq]
      exact hvC
    have hcmpProd : PParabolic.Analysis.Comparison.comparisonBox a d s c = PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioo s c := by
      ext z
      rcases z with ⟨x,t⟩
      simp [PParabolic.Analysis.Comparison.comparisonBox,PParabolic.Analysis.Comparison.spatialBox]
    have hvWeak' : PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioo s c) v := by
      rw [← hcmpProd]
      exact hvWeak
    have hvB' : ∀ ζ : Pbd, v ζ.val = bd ζ := by
      intro ζ
      exact hvB ζ.val (hcmpBoundaryEq.symm ▸ ζ.property)
    have hseqCK : ContinuousOn (hseq k) (closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c) := by
      rw [← hcmpClosureEq]
      exact (hdata k).1
    have hseqWeak' : PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioo s c) (hseq k) := by
      rw [← hcmpProd]
      exact (hdata k).2.1.2
    have hseqB' : ∀ ζ : Pbd, hseq k ζ.val = bd ζ := by
      intro ζ
      exact (hdata k).2.2 ζ.val (hcmpBoundaryEq.symm ▸ ζ.property)
    have hvEq := hvfUnique v hvCK hvWeak' hvB'
    have hseqEq := hvfUnique (hseq k) hseqCK hseqWeak' hseqB'
    have hzK : z ∈ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c := hcmpClosureEq ▸ hz
    exact (hvEq z hzK).trans (hseqEq z hzK).symm
  refine ⟨c,hsc,hne,hbc,hCU,hlower,hseq,h,?_,?_,?_,hhC,hhP,?_,?_,?_,?_,
    hseqUnique,hpatchLsc,hpatchLe⟩
  · exact hdata
  · exact fun z hz => (hmonoSup z hz).1
  · exact fun z hz => (hmonoSup z hz).2
  · exact hlocalUniform
  · intro k z hz
    exact abs_le.mpr ⟨hseqLower k z (subset_closure hz),
      (hseqUpper k z hz).trans ((abs_le.mp (hUM z (hCU (subset_closure hz)))).2)⟩
  · exact hseqUpper
  · exact hboxDisplay

/-- Boundary lower limits and the two traces used by the source patch.  The
continuous Dirichlet family and every point appearing in these limits are
constructed from the original superparabolic datum. -/
private theorem lower_poisson_boundary_step_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hneU : U.Nonempty) (hbU : Bornology.IsBounded U)
    (hU : IsOpen U) (a d : PParabolic.Space n) (s b : ℝ)
    (had : ∀ i, a i < d i) (hsb : s < b)
    (hQU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (M : ℝ) (hbound : ∀ z ∈ U, |u z| ≤ M) :
    ∃ (c : ℝ) (hsc : s < c) (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty),
      b < c ∧ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U ∧
      ∃ (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
        (hseq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ),
        (∀ k, ContinuousOn (hseq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (hseq k) ∧
          ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
            hseq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, Monotone (fun k => hseq k z)) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c,
          (h z : EReal) = ⨆ k : ℕ, (hseq k z : EReal)) ∧
        ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox a d s c) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) h ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, ∀ k,
          hseq k z ≤ hseq (k+1) z ∧ hseq (k+1) z ≤ u z) ∧
        (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s b,
          (∀ k, Tendsto (fun z => hseq k z)
            (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)
            (𝓝 (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ))) ∧
          (∀ k, (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) ≤
            Filter.liminf (fun z => (h z : EReal))
              (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)) ∧
          (u ζ : EReal) ≤ Filter.liminf (fun z => (h z : EReal))
            (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)) ∧
        (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d,
          Tendsto h (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] (x,b)) (𝓝 (h (x,b))) ∧
          h (x,b) ≤ u (x,b) ∧
          (u (x,b) : EReal) ≤ Filter.liminf
            (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal))
            (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d b c] (x,b)) ∧
          PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u (x,b) = h (x,b)) ∧
        (∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox a d),
          PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u (x,b) = u (x,b) ∧
          (u (x,b) : EReal) ≤ Filter.liminf
            (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal)) (𝓝[U] (x,b))) ∧
        (∀ z, PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z =
          @ite ℝ (z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b)
            (Classical.propDecidable _) (h z) (u z)) ∧
        LowerSemicontinuousOn
          (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal)) U ∧
        (∀ z ∈ U, PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z ≤ u z) := by
  classical
  obtain ⟨c,hsc,hne,hbc,hCU,hlower,hseq,h,
      hdata,hmono,hsup,hhC,hhP,huniform,hboundK,hupper,hdisplay,
      hunique,hlsc,hpatchLe⟩ :=
    PParabolic.Perron.Internal.Comparison.exists_lower_poisson_dirichlet_family_source hn p hp U hneU hbU hU
      a d s b had hsb hQU u hu M hbound
  have hQsubC : PParabolic.Analysis.Comparison.comparisonBox a d s b ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c := by
    intro z hz
    exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 hbc⟩
  have hQsubCclosure : PParabolic.Analysis.Comparison.comparisonBox a d s b ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) :=
    hQsubC.trans subset_closure
  have hQbdryExtended (ζ : PParabolic.Space n × ℝ)
      (hζ : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s b) :
      ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c := by
    rcases hζ with hbottom | hlateral
    · exact Or.inl hbottom
    · exact Or.inr ⟨hlateral.1,hlateral.2.1,hlateral.2.2.trans hbc.le⟩
  have hQbdrySubC : PParabolic.Analysis.Comparison.comparisonBoundary a d s b ⊆
      closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
    intro z hz
    exact lpm1_boundary_subset_extended_closure a d hsc (hQbdryExtended z hz)
  have hQbdrySubU : PParabolic.Analysis.Comparison.comparisonBoundary a d s b ⊆ U := by
    intro z hz
    exact hQU (lpm1_boundary_subset_extended_closure a d hsb hz)
  have hExtBdrySubU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U :=
    (lpm1_boundary_subset_extended_closure a d hsc).trans hCU
  have hlsExt : LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    intro z hz r hr
    have hzU := hExtBdrySubU hz
    have he := hu.1 z hzU (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)
    exact (he.filter_mono (nhdsWithin_mono z hExtBdrySubU)).mono
      (fun _ hh => EReal.coe_lt_coe_iff.mp hh)
  have hseqTendstoQ (ζ : PParabolic.Space n × ℝ)
      (hζ : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s b) (k : ℕ) :
      Tendsto (fun z => hseq k z) (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)
        (𝓝 (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)) := by
    have hζC := hQbdrySubC hζ
    have ht := ((hdata k).1 ζ hζC).mono hQsubCclosure
    change Tendsto (fun z => hseq k z)
      (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) (𝓝 (hseq k ζ)) at ht
    rw [(hdata k).2.2 ζ (hQbdryExtended ζ hζ)] at ht
    exact ht
  have hfixed (ζ : PParabolic.Space n × ℝ) (hζ : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s b) (k : ℕ) :
      (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) ≤
        Filter.liminf (fun z => (h z : EReal))
          (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := by
    have htE : Tendsto (fun z => (hseq k z : EReal))
        (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)
        (𝓝 (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal)) :=
      EReal.tendsto_coe.mpr (hseqTendstoQ ζ hζ k)
    let : NeBot (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (lpm1_boundary_subset_extended_closure a d hsb hζ)
    have hseqLe : ∀ᶠ z in 𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ,
        (hseq k z : EReal) ≤ (h z : EReal) := by
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      rw [hsup z (hQsubC hz)]
      exact le_iSup (fun j => (hseq j z : EReal)) k
    calc
      (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) =
          Filter.liminf (fun z => (hseq k z : EReal))
            (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := htE.liminf_eq.symm
      _ ≤ Filter.liminf (fun z => (h z : EReal))
            (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := Filter.liminf_le_liminf hseqLe
  have huLowerQ (ζ : PParabolic.Space n × ℝ) (hζ : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s b) :
      (u ζ : EReal) ≤ Filter.liminf (fun z => (h z : EReal))
        (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := by
    apply le_of_forall_lt
    intro r hr
    obtain ⟨r0,hr0,hr0u⟩ := EReal.exists_between_coe_real hr
    have hconv := PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto a d s c had hsc hne u hlower
      hlsExt ζ (hQbdryExtended ζ hζ)
    have hev := hconv.eventually (eventually_gt_nhds
      (EReal.coe_lt_coe_iff.mp hr0u))
    obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 hev
    have hminor := hfixed ζ hζ k
    have hr0minor : (r0 : EReal) <
        (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) :=
      EReal.coe_lt_coe_iff.mpr (hk k le_rfl)
    exact (hr0.trans hr0minor).trans_le hminor
  have htopMemC (x : PParabolic.Space n) (hx : x ∈ PParabolic.Analysis.Comparison.spatialBox a d) :
      (x,b) ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c := by
    exact ⟨hx,hsb,hbc⟩
  have htopMemU (x : PParabolic.Space n) (hx : x ∈ PParabolic.Analysis.Comparison.spatialBox a d) : (x,b) ∈ U :=
    hCU (subset_closure (htopMemC x hx))
  have hhLeU (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c) : h z ≤ u z := by
    apply EReal.coe_le_coe_iff.mp
    rw [hsup z hz]
    apply iSup_le
    intro k
    exact EReal.coe_le_coe_iff.mpr (hupper k z hz)
  have htopPast (x : PParabolic.Space n) (hx : x ∈ PParabolic.Analysis.Comparison.spatialBox a d) :
      Tendsto h (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] (x,b)) (𝓝 (h (x,b))) := by
    exact (hhC (x,b) (htopMemC x hx)).mono
      hQsubC
  have hpatchFuture (x : PParabolic.Space n) (hx : x ∈ PParabolic.Analysis.Comparison.spatialBox a d) :
      (u (x,b) : EReal) ≤ Filter.liminf
        (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal))
        (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d b c] (x,b)) := by
    apply le_of_forall_lt
    intro r hr
    obtain ⟨r0,hr0,hr0u⟩ := EReal.exists_between_coe_real hr
    have hζU := htopMemU x hx
    have hev := hu.1 (x,b) hζU (r0 : EReal) hr0u
    have hfutureSubU : PParabolic.Analysis.Comparison.comparisonBox a d b c ⊆ U := by
      intro z hz
      exact hCU (subset_closure ⟨hz.1,lt_trans hsb hz.2.1,hz.2.2⟩)
    have hevFuture := (hev.filter_mono (nhdsWithin_mono (x,b) hfutureSubU))
    let : NeBot (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d b c] (x,b)) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hbc]; exact
          ⟨subset_closure hx,⟨le_rfl,hbc.le⟩⟩)
    have heqFuture : ∀ᶠ z in 𝓝[PParabolic.Analysis.Comparison.comparisonBox a d b c] (x,b),
        PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z = u z := by
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      have hnot : z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := by
        intro ha
        exact not_lt_of_ge ha.2.2 hz.2.1
      simp [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,hnot]
    have hevent : ∀ᶠ z in 𝓝[PParabolic.Analysis.Comparison.comparisonBox a d b c] (x,b),
        (r0 : EReal) ≤ (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal) := by
      filter_upwards [hevFuture,heqFuture] with z hz heq
      rw [heq]
      exact hz.le
    exact hr0.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hevent)
  have hpatchTop (x : PParabolic.Space n) (hx : x ∈ PParabolic.Analysis.Comparison.spatialBox a d) :
      PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u (x,b) = h (x,b) := by
    simp [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch, hx, hsb]
  have hcornerValue (x : PParabolic.Space n) (hx : x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox a d)) :
      PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u (x,b) = u (x,b) := by
    have hxnot : x ∉ PParabolic.Analysis.Comparison.spatialBox a d := by
      rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).frontier_eq] at hx
      exact hx.2
    simp [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,hxnot]
  have hpatchLscCorner (x : PParabolic.Space n) (hx : x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox a d)) :
      (u (x,b) : EReal) ≤ Filter.liminf
        (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal)) (𝓝[U] (x,b)) := by
    have hζU : (x,b) ∈ U := hQU (by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsb]
      exact ⟨frontier_subset_closure hx,⟨hsb.le,le_rfl⟩⟩)
    apply le_of_forall_lt
    intro r hr
    obtain ⟨r0,hr0,hr0u⟩ := EReal.exists_between_coe_real hr
    have hrPatch : (r0 : EReal) < (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u (x,b) : EReal) := by
      rw [hcornerValue x hx]
      exact hr0u
    have hev := hlsc (x,b) hζU (r0 : EReal) hrPatch
    exact hr0.trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
      (hev.mono fun _ hy => hy.le))
  refine ⟨c,hsc,hne,hbc,hCU,hlower,hseq,h, hdata,?_,?_,hhC,hhP,?_,?_,?_,?_,?_,hlsc,hpatchLe⟩
  · exact fun z hz => (hmono z hz)
  · exact hsup
  · exact hdisplay
  · intro ζ hζ
    exact ⟨fun k => hseqTendstoQ ζ hζ k,fun k => hfixed ζ hζ k,huLowerQ ζ hζ⟩
  · intro x hx
    exact ⟨htopPast x hx,(hhLeU (x,b) (htopMemC x hx)),
      hpatchFuture x hx,hpatchTop x hx⟩
  · intro x hx
    exact ⟨hcornerValue x hx,hpatchLscCorner x hx⟩
  · intro z
    rfl

end Wiener.Comparison
end
