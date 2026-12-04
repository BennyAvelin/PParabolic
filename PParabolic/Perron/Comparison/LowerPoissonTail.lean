/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Comparison.BoundaryMetricMinorants
public import PParabolic.Perron.Perron
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularStartingCylinder
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Existence
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

private theorem lowerPoisson_box_geometry {n : ℕ} (hn : 2 ≤ n)
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i) :
    IsConnected (PParabolic.Analysis.Comparison.spatialBox a d) ∧ Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox a d) ∧
      PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Analysis.Comparison.spatialBox a d) := by
  classical
  have hne : (PParabolic.Analysis.Comparison.spatialBox a d).Nonempty :=
    ⟨fun i => (a i+d i)/2, fun i =>
      ⟨left_lt_add_div_two.mpr (had i), add_div_two_lt_right.mpr (had i)⟩⟩
  have hpre : IsPreconnected (PParabolic.Analysis.Comparison.spatialBox a d) := by
    have hh := isPreconnected_univ_pi (s := fun i : Fin n => Ioo (a i) (d i))
      (fun _ => isPreconnected_Ioo)
    convert hh using 1
    ext y
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  have hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then d i else a i) := by
    intro i ⟨j,e⟩ ⟨k,f⟩ heq
    have hj : j = 0 := Fin.eq_zero j
    have hk : k = 0 := Fin.eq_zero k
    subst j
    subst k
    cases e <;> cases f <;> simp_all [ne_of_lt (had i), ne_of_gt (had i)]
  have hlip := (PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_affine_charts hn (fun _ : Fin 1 => a)
    (fun _ : Fin 1 => d) (fun _ i => had i) hfaces).1
  refine ⟨⟨hne,hpre⟩, (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).isBounded.subset subset_closure, ?_⟩
  simpa only [iUnion_const] using hlip

/-- Assuming `hlower` bounds `u` below on the parabolic boundary, each boundary
minorant has a continuous p-parabolic solution on the closed box. -/
private theorem exists_lower_poisson_dirichlet_sequence {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (a d : PParabolic.Space n) (s c : ℝ) (had : ∀ i, a i < d i) (hsc : s < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ) (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c)) :
    ∃ hseq : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ k,
      ContinuousOn (hseq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (hseq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        hseq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ := by
  classical
  have hthreshold : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    linarith
  have hp' : 2*(n:ℝ)/((n:ℝ)+1) < p.val := hp.elim And.left (hthreshold.trans ·)
  have hp2 : p.val ≠ 2 := hp.elim (fun h => ne_of_lt h.2) ne_of_gt
  obtain ⟨hc,hb,hl⟩ := lowerPoisson_box_geometry hn a d had
  have hex (k : ℕ) : ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        v ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ := by
    let g : PParabolic.Analysis.Comparison.comparisonBoundary a d s c → ℝ :=
      fun ζ => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ
    have hg : Continuous g :=
      (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_continuous a d s c had hsc hne u hlower k).comp continuous_subtype_val
    obtain ⟨v,hvC,hvW,hvB⟩ := PParabolic.Dirichlet.Comparison.exists_continuous_lipschitz_cylinder_solution hn p hp' hp2
      (PParabolic.Analysis.Comparison.spatialBox a d) (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d) hc hb hl s c hsc g hg
    have hvC' : ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) := by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
      exact hvC
    refine ⟨v,hvC',⟨hvC'.mono subset_closure,hvW⟩,?_⟩
    intro ζ hζ
    exact hvB ⟨ζ,hζ⟩
  choose hseq hh using hex
  exact ⟨hseq,hh⟩

private theorem lowerPoisson_weak_sub {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSubsolution p U u := by
  obtain ⟨G,hG,heq⟩ := hu.2
  exact ⟨hu.1,G,hG,fun φ _ => (heq φ).le⟩

private theorem lowerPoisson_weak_super {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSupersolution p U u := by
  obtain ⟨G,hG,heq⟩ := hu.2
  exact ⟨hu.1,G,hG,fun φ _ => (heq φ).ge⟩

/-- Assuming `hbd` orders the continuous p-parabolic solutions on the boundary,
the same order holds throughout the closed box. -/
private theorem lower_poisson_dirichlet_order {n : ℕ} (p : PParabolic.Exponent)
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
    s c hsc v w hvC hwC (lowerPoisson_weak_sub hv.2) (lowerPoisson_weak_super hw.2) hbd

/-- Assuming `huv` orders the boundary data and `hf`, `hg` solve the stated
Dirichlet problems with minorant boundary values, the solutions are ordered
when both the index and boundary datum increase. -/
private theorem lower_poisson_minorant_solution_order {n : ℕ} (p : PParabolic.Exponent)
    (a d : PParabolic.Space n) (s c : ℝ) (had : ∀ i, a i < d i) (hsc : s < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (hv : BddBelow (v '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (huv : ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, u ζ ≤ v ζ)
    (j k : ℕ) (hjk : j ≤ k)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hfC : ContinuousOn f (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)))
    (hgC : ContinuousOn g (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)))
    (hf : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) f)
    (hg : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) g)
    (hfb : ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, f ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hu j ζ)
    (hgb : ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, g ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne v hv k ζ) :
    ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), f z ≤ g z := by
  apply lower_poisson_dirichlet_order p a d s c hsc f g hfC hgC hf hg
  intro ζ hζ
  rw [hfb ζ hζ,hgb ζ hζ]
  exact (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_monotone a d s c had hsc hne u hu ζ hjk).trans
    (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_mono_data a d s c had hsc hne u v hu hv huv k ζ)

private theorem lowerPoisson_boundary_subset_closure {n : ℕ}
    (a d : PParabolic.Space n) {s c : ℝ} (hsc : s < c) :
    PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
  intro z hz
  rcases hz with hz | hz
  · exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2,mem_Icc] using
      (show s ≤ s ∧ s ≤ c from ⟨le_rfl,hsc.le⟩)⟩
  · exact ⟨frontier_subset_closure hz.1,hz.2⟩

/-- Assuming `hu` is superparabolic and `hM` bounds it, each p-parabolic
Dirichlet solution with the stated minorant boundary data lies below `u` and
has the same absolute bound. -/
private theorem lower_poisson_dirichlet_bounds {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (a d : PParabolic.Space n) (s c : ℝ)
    (had : ∀ i, a i < d i) (hsc : s < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (M : ℝ) (hM : ∀ z ∈ U, |u z| ≤ M)
    (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (k : ℕ) (f : PParabolic.Space n × ℝ → ℝ)
    (hfC : ContinuousOn f (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)))
    (hf : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) f)
    (hfb : ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
      f ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ) :
    ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, f z ≤ u z ∧ |f z| ≤ M := by
  have hBU := (lowerPoisson_boundary_subset_closure a d hsc).trans hCU
  have hle : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, f z ≤ u z := by
    intro z hz
    apply EReal.coe_le_coe_iff.mp
    apply hu.2.2.2 a d s c had hsc hCU f hfC hf ?_ z hz
    intro ζ hζ
    rw [hfb ζ hζ]
    exact EReal.coe_le_coe_iff.mpr (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_le a d s c had hsc hne u hlower k ζ hζ)
  have hl : ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), -M ≤ f z := by
    apply lower_poisson_dirichlet_order p a d s c hsc (fun _ => -M) f
      continuousOn_const hfC (PParabolic.Equation.Internal.Comparison.constant_parabolic p _ (-M)) hf
    intro ζ hζ
    rw [hfb ζ hζ]
    apply (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_isGLB a d s c had hsc hne u hlower k ζ).2
    rintro _ ⟨y,_,rfl⟩
    exact ((abs_le.mp (hM y (hBU y.property))).1).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)))
  intro z hz
  refine ⟨hle z hz, abs_le.mpr ⟨hl z (subset_closure hz), ?_⟩⟩
  exact (hle z hz).trans ((abs_le.mp (hM z (hCU (subset_closure hz)))).2)

/-- Assuming `hseq` gives p-parabolic solutions, `hmono` orders them pointwise,
and `hbound` gives a common bound, their pointwise supremum has a p-parabolic
representative and the sequence converges to it uniformly on compact subsets. -/
private theorem exists_lower_poisson_monotone_limit {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hseq : ∀ k, PParabolic.IsPParabolic p U (seq k))
    (hmono : ∀ z ∈ U, Monotone (fun k => seq k z))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ k z, z ∈ U → |seq k z| ≤ M) :
    ∃ h : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsPParabolic p U h ∧
      (∀ z ∈ U, (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        TendstoUniformlyOn seq h atTop E) ∧
      ∀ z ∈ U, |h z| ≤ M := by
  obtain ⟨v,h,φ,hv,hφ,_hh,hsub⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hp).2.2.1 U hU seq
      (fun k => (hseq k).2) (fun E hE hEU => ⟨M,hM,fun k =>
        (ae_restrict_mem hE.measurableSet).mono
          (fun z hz => hbound k z (hEU hz))⟩)
  have hveq (k : ℕ) : EqOn (v k) (seq k) U :=
    Measure.eqOn_open_of_ae_eq (hv k).1 hU (hv k).2.1 (hseq k).1
  have hsub' (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U) :
      TendstoUniformlyOn (fun j => seq (φ j)) h atTop E := by
    intro ε hε
    filter_upwards [hsub E hE hEU ε hε] with j hj z hz
    rw [← hveq (φ j) (hEU hz)]
    exact hj z hz
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => seq (φ j) z) atTop (𝓝 (h z)) :=
    (hsub' {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
  have hle (k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : seq k z ≤ h z := by
    apply ge_of_tendsto (hpoint z hz)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with j hj
    exact hmono z hz hj
  have huniform (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U) :
      TendstoUniformlyOn seq h atTop E := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hsub' E hE hEU) ε hε)
    apply Filter.eventually_atTop.mpr
    refine ⟨φ J,fun k hk z hz => ?_⟩
    have hmono' := hmono z (hEU hz) hk
    have hlast := hJ J le_rfl z hz
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hle k z (hEU hz)))]
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hle (φ J) z (hEU hz)))] at hlast
    exact lt_of_le_of_lt (sub_le_sub_left hmono' _) hlast
  have hpar : PParabolic.IsPParabolic p U h :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit hn p U hU seq h hseq
      (fun E _ hEU => ⟨M,fun k z hz => hbound k z (hEU hz)⟩) huniform).1
  refine ⟨h,hpar,?_,huniform,?_⟩
  · intro z hz
    apply le_antisymm
    · apply le_of_tendsto (EReal.tendsto_coe.mpr (hpoint z hz))
      exact Eventually.of_forall (fun j => le_iSup (fun k => (seq k z : EReal)) (φ j))
    · exact iSup_le (fun k => EReal.coe_le_coe_iff.mpr (hle k z hz))
  · intro z hz
    apply le_of_tendsto ((hpoint z hz).abs)
    exact Eventually.of_forall (fun j => hbound (φ j) z hz)

/-- If `heq` identifies `v` and `w` outside the compact set `K` in `U`, they
have the same boundary traces, liminf, and limsup at every point of `∂U`. -/
private theorem lower_poisson_compact_change_boundary {n : ℕ}
    (U K : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (v w : PParabolic.Space n × ℝ → ℝ)
    (heq : ∀ z ∈ U, z ∉ K → v z = w z) :
    ∀ ζ ∈ frontier U,
      v =ᶠ[𝓝[U] ζ] w ∧
      Filter.liminf (fun z => (v z : EReal)) (𝓝[U] ζ) =
        Filter.liminf (fun z => (w z : EReal)) (𝓝[U] ζ) ∧
      Filter.limsup (fun z => (v z : EReal)) (𝓝[U] ζ) =
        Filter.limsup (fun z => (w z : EReal)) (𝓝[U] ζ) := by
  intro ζ hζ
  have hnotU : ζ ∉ U := by
    rw [hU.frontier_eq] at hζ
    exact hζ.2
  have hnotK : ζ ∉ K := fun hz => hnotU (hKU hz)
  have hnear : ∀ᶠ z in 𝓝[U] ζ, z ∉ K :=
    (show ∀ᶠ z in 𝓝 ζ, z ∉ K from
      hK.isClosed.isOpen_compl.mem_nhds hnotK).filter_mono nhdsWithin_le_nhds
  have he : v =ᶠ[𝓝[U] ζ] w := by
    filter_upwards [self_mem_nhdsWithin,hnear] with z hz hzK
    exact heq z hz hzK
  have he' : (fun z => (v z : EReal)) =ᶠ[𝓝[U] ζ] (fun z => (w z : EReal)) :=
    he.mono (fun _ hz => congrArg (fun r : ℝ => (r : EReal)) hz)
  exact ⟨he,Filter.liminf_congr he',Filter.limsup_congr he'⟩

/-- Assuming `hv`, `hb`, and `heq`, changing a superparabolic function on a
compact subset preserves its upper Perron class. -/
private theorem lower_poisson_upperPerronClass_of_compact_change {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U K : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsSuperparabolic p U (fun z => (v z : EReal)))
    (hb : ∃ M : ℝ, ∀ z ∈ U, |v z| ≤ M)
    (heq : ∀ z ∈ U, z ∉ K → v z = w z) :
    ∀ f : C(frontier U, ℝ),
      (fun z => (w z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f →
      (fun z => (v z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f := by
  intro f hw
  obtain ⟨M,hM⟩ := hb
  refine ⟨hv,⟨-M,fun z hz => EReal.coe_le_coe_iff.mpr ((abs_le.mp (hM z hz)).1)⟩,?_⟩
  intro ζ
  rw [(lower_poisson_compact_change_boundary U K hU hK hKU v w heq ζ ζ.property).2.1]
  exact hw.2.2 ζ

/-- Assuming `hu` is superparabolic and `hbound` gives a uniform bound, the
boundary minorants produce continuous p-parabolic solutions with a monotone
limit that lies below `u` and converges uniformly on compact subsets. -/
private theorem exists_lower_poisson_extended_limit {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (a d : PParabolic.Space n) (s c : ℝ)
    (had : ∀ i, a i < d i) (hsc : s < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ z ∈ U, |u z| ≤ M) :
    ∃ (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
      (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ),
      (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
        ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
          seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ) ∧
      (∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), Monotone (fun k => seq k z)) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) h ∧
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c →
        TendstoUniformlyOn seq h atTop E) ∧
      ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, |h z| ≤ M ∧ h z ≤ u z := by
  have hBU := (lowerPoisson_boundary_subset_closure a d hsc).trans hCU
  have hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    refine ⟨-M,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (abs_le.mp (hbound z (hBU hz))).1
  obtain ⟨seq,hseq⟩ := exists_lower_poisson_dirichlet_sequence hn p hp a d s c had hsc hne u hlower
  have hmonoC : ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), Monotone (fun k => seq k z) := by
    intro z hz j k hjk
    exact lower_poisson_minorant_solution_order p a d s c had hsc hne u u hlower hlower
      (fun _ _ => le_rfl) j k hjk (seq j) (seq k) (hseq j).1 (hseq k).1
      (hseq j).2.1 (hseq k).2.1 (hseq j).2.2 (hseq k).2.2 z hz
  have hbseq (k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c) :
      seq k z ≤ u z ∧ |seq k z| ≤ M :=
    lower_poisson_dirichlet_bounds p U a d s c had hsc hne hCU u hu M hbound hlower k
      (seq k) (hseq k).1 (hseq k).2.1 (hseq k).2.2 z hz
  obtain ⟨h,hpar,hsup,huniform,hb⟩ := exists_lower_poisson_monotone_limit hn p hp
    (PParabolic.Analysis.Comparison.comparisonBox a d s c) ((PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo)
    seq (fun k => (hseq k).2.1) (fun z hz => hmonoC z (subset_closure hz))
    M hM (fun k z hz => (hbseq k z hz).2)
  refine ⟨hlower,seq,h,hseq,hmonoC,hsup,hpar,huniform,fun z hz => ⟨hb z hz,?_⟩⟩
  apply EReal.coe_le_coe_iff.mp
  rw [hsup z hz]
  exact iSup_le (fun k => EReal.coe_le_coe_iff.mpr (hbseq k z hz).1)

/-- Assuming `huv` orders the boundary data, `hs` and `ht` give solutions with
the corresponding minorant values, and `hH` and `hG` identify their pointwise
limits, the limits are ordered throughout the box. -/
private theorem lower_poisson_limit_order {n : ℕ} (p : PParabolic.Exponent)
    (a d : PParabolic.Space n) (s c : ℝ) (had : ∀ i, a i < d i) (hsc : s < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (hv : BddBelow (v '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (huv : ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, u ζ ≤ v ζ)
    (seq tseq : ℕ → PParabolic.Space n × ℝ → ℝ) (h g : PParabolic.Space n × ℝ → ℝ)
    (hs : ∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hu k ζ)
    (ht : ∀ k, ContinuousOn (tseq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (tseq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        tseq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne v hv k ζ)
    (hH : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal))
    (hG : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, (g z : EReal) = ⨆ k : ℕ, (tseq k z : EReal)) :
    ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, h z ≤ g z := by
  intro z hz
  apply EReal.coe_le_coe_iff.mp
  rw [hH z hz,hG z hz]
  apply iSup_mono
  intro k
  apply EReal.coe_le_coe_iff.mpr
  exact lower_poisson_minorant_solution_order p a d s c had hsc hne u v hu hv huv k k le_rfl
    (seq k) (tseq k) (hs k).1 (ht k).1 (hs k).2.1 (ht k).2.1
    (hs k).2.2 (ht k).2.2 z (subset_closure hz)

/-- The patch equal to `h` on the active box and to `u` elsewhere. -/
@[expose] def _root_.PParabolic.Perron.Internal.Comparison.lowerPoissonPatch {n : ℕ} (a d : PParabolic.Space n) (s b : ℝ)
    (h u : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  @ite ℝ (z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b) (Classical.propDecidable _) (h z) (u z)

private theorem lowerPoisson_active_subset {n : ℕ} (a d : PParabolic.Space n)
    {s b c : ℝ} (hbc : b < c) :
    PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c := by
  intro z hz
  exact ⟨hz.1,hz.2.1,hz.2.2.trans_lt hbc⟩

private theorem lowerPoisson_active_closed {n : ℕ} (a d : PParabolic.Space n) (s b : ℝ) :
    PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b ⊆ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b := by
  intro z hz
  exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2⟩

private theorem lowerPoisson_closed_subset {n : ℕ} (a d : PParabolic.Space n)
    {s b c : ℝ} (hsc : s < c) (hbc : b < c) :
    closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
  exact prod_mono Subset.rfl (Icc_subset_Icc_right hbc.le)

private theorem lowerPoisson_closed_inactive_boundary {n : ℕ} (a d : PParabolic.Space n)
    {s b c : ℝ} (hbc : b < c) (z : PParabolic.Space n × ℝ)
    (hz : z ∈ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b)
    (ha : z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b) :
    z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c := by
  by_cases hx : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox a d
  · have hts : z.2 = s := le_antisymm
      (le_of_not_gt (fun ht => ha ⟨hx,ht,hz.2.2⟩)) hz.2.1
    exact Or.inl ⟨hz.1,hts⟩
  · exact Or.inr ⟨by rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).frontier_eq]; exact ⟨hz.1,hx⟩,
      hz.2.1,hz.2.2.trans hbc.le⟩

/-- Assuming `hu` is superparabolic, `hdata` gives the continuous minorant
solutions, `hmono` orders them, and `hsup` identifies their limit, the patch on
the closed box equals their supremum, including the initial face and
lateral-top corners. -/
private theorem lower_poisson_patch_supremum_on_closed {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (a d : PParabolic.Space n) (s b c : ℝ)
    (had : ∀ i, a i < d i) (hsc : s < c) (hbc : b < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (hdata : ∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)
    (hmono : ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), Monotone (fun k => seq k z))
    (hsup : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) :
    ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b,
      (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal) = ⨆ k : ℕ, (seq k z : EReal) := by
  have hBU := (lowerPoisson_boundary_subset_closure a d hsc).trans hCU
  have hls : LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    intro z hz q hq
    have he := hu.1 z (hBU hz) (q : EReal) (EReal.coe_lt_coe_iff.mpr hq)
    exact (he.filter_mono (nhdsWithin_mono z hBU)).mono
      (fun _ hh => EReal.coe_lt_coe_iff.mp hh)
  intro z hz
  by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
  · simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_pos ha] using hsup z (lowerPoisson_active_subset a d hbc ha)
  · have hbdy := lowerPoisson_closed_inactive_boundary a d hbc z hz ha
    have ht : Tendsto (fun k => seq k z) atTop (𝓝 (u z)) := by
      have heq : (fun k => seq k z) = (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z) :=
        funext (fun k => (hdata k).2.2 z hbdy)
      rw [heq]
      exact PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto a d s c had hsc hne u hlower hls z hbdy
    simp only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg ha]
    symm
    exact iSup_eq_of_tendsto
      (fun j k hjk => EReal.coe_le_coe_iff.mpr (hmono z (lowerPoisson_closed_subset a d hsc hbc hz) hjk))
      (EReal.tendsto_coe.mpr ht)

/-- Assuming `hu` is superparabolic, `hdata` gives the continuous minorant
solutions, `hmono` orders them, `hsup` identifies their limit, and `hle` bounds
it by `u`, the patch is lower semicontinuous and lies below `u`. -/
private theorem lower_poisson_patch_lowerSemicontinuous {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (a d : PParabolic.Space n) (s b c : ℝ)
    (had : ∀ i, a i < d i) (hsc : s < c) (hbc : b < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (hdata : ∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)
    (hmono : ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), Monotone (fun k => seq k z))
    (hsup : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal))
    (hle : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, h z ≤ u z) :
    LowerSemicontinuousOn (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal)) U ∧
    ∀ z ∈ U, PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z ≤ u z := by
  classical
  let K := closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b
  have hK : IsClosed K := isClosed_closure.prod isClosed_Icc
  have hpatchle (z : PParabolic.Space n × ℝ) : PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z ≤ u z := by
    by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
    · simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_pos ha] using hle z (lowerPoisson_active_subset a d hbc ha)
    · simp only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg ha,le_refl]
  refine ⟨?_,fun z _ => hpatchle z⟩
  intro z hz r hr
  change r < (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal) at hr
  have huw := hu.1 z hz r (hr.trans_le (EReal.coe_le_coe_iff.mpr (hpatchle z)))
  by_cases hzK : z ∈ K
  · have hsp := lower_poisson_patch_supremum_on_closed p U a d s b c had hsc hbc hne hCU
      u hu hlower seq h hdata hmono hsup z hzK
    rw [hsp] at hr
    obtain ⟨k,hk⟩ := lt_iSup_iff.mp hr
    have ht : Tendsto (fun y => (seq k y : EReal))
        (𝓝[closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)] z) (𝓝 (seq k z : EReal)) :=
      EReal.tendsto_coe.mpr ((hdata k).1 z (lowerPoisson_closed_subset a d hsc hbc hzK))
    have hnear : ∀ᶠ y in 𝓝 z, y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) → r < (seq k y : EReal) :=
      eventually_nhdsWithin_iff.mp (ht.eventually (eventually_gt_nhds hk))
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,huw] with y hy hyu
    by_cases ha : y ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
    · have hyC := lowerPoisson_active_subset a d hbc ha
      have hkh : (seq k y : EReal) ≤ (h y : EReal) := by
        rw [hsup y hyC]
        exact le_iSup (fun j => (seq j y : EReal)) k
      simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_pos ha] using (hy (subset_closure hyC)).trans_le hkh
    · simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg ha] using hyu
  · have hnear : ∀ᶠ y in 𝓝[U] z, y ∉ K :=
      (show ∀ᶠ y in 𝓝 z, y ∉ K from hK.isOpen_compl.mem_nhds hzK).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear,huw] with y hy hyu
    have ha : y ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b :=
      fun ha => hy (lowerPoisson_active_closed a d s b ha)
    simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg ha] using hyu

private theorem lowerPoisson_compact_minorant {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (q : PParabolic.Space n × ℝ → ℝ) (seq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hq : ContinuousOn q K) (hs : ∀ k, ContinuousOn (seq k) K)
    (hmono : ∀ z ∈ K, Monotone (fun k => seq k z))
    (hbd : ∀ z ∈ K, (q z : EReal) ≤ ⨆ k : ℕ, (seq k z : EReal))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ z ∈ K, q z-ε < seq N z := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let O : ℕ → Set K := fun k => {z | q z-ε < seq k z}
  have hqK : Continuous (fun z : K => q z) := continuousOn_iff_continuous_domRestrict.mp hq
  have hsK (k : ℕ) : Continuous (fun z : K => seq k z) :=
    continuousOn_iff_continuous_domRestrict.mp (hs k)
  have hO (k : ℕ) : IsOpen (O k) := isOpen_lt (hqK.sub continuous_const) (hsK k)
  have hcover : (univ : Set K) ⊆ ⋃ k, O k := by
    intro z _
    have hh : ((q z-ε : ℝ) : EReal) < ⨆ k : ℕ, (seq k z : EReal) :=
      (EReal.coe_lt_coe_iff.mpr (sub_lt_self (q z) hε)).trans_le (hbd z z.property)
    obtain ⟨k,hk⟩ := lt_iSup_iff.mp hh
    exact mem_iUnion.mpr ⟨k,EReal.coe_lt_coe_iff.mp hk⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover O hO hcover
  refine ⟨I.sup id,fun z hz => ?_⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hI (mem_univ (⟨z,hz⟩ : K)))
  obtain ⟨hkI,hkO⟩ := mem_iUnion.mp hk
  exact hkO.trans_le (hmono z hz (Finset.le_sup (f := id) hkI))

/-- Assuming `hq` is a weak subsolution, `hs` gives continuous weak
supersolutions, `hmono` orders them, `hsup` identifies their limit, and `hbd`
orders `q` on the parabolic boundary, `q` is bounded above by that limit. -/
private theorem lower_poisson_monotone_boundary_comparison {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (q H : PParabolic.Space n × ℝ → ℝ) (seq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hqC : ContinuousOn q (closure D ×ˢ Icc a b))
    (hsC : ∀ k, ContinuousOn (seq k) (closure D ×ˢ Icc a b))
    (hq : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) q)
    (hs : ∀ k, PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) (seq k))
    (hmono : ∀ z ∈ closure D ×ˢ Icc a b, Monotone (fun k => seq k z))
    (hsup : ∀ z ∈ closure D ×ˢ Icc a b, (H z : EReal) = ⨆ k : ℕ, (seq k z : EReal))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), q z ≤ H z) :
    ∀ z ∈ closure D ×ˢ Icc a b, q z ≤ H z := by
  let K := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hK : IsCompact K := (hbD.isCompact_closure.prod isCompact_singleton).union
    ((hbD.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc)
  have hKC : K ⊆ closure D ×ˢ Icc a b := by
    intro z hz
    rcases hz with hz | hz
    · exact ⟨hz.1,by simpa only [mem_singleton_iff.mp hz.2,mem_Icc] using
        (show a ≤ a ∧ a ≤ b from ⟨le_rfl,hab.le⟩)⟩
    · exact ⟨frontier_subset_closure hz.1,hz.2⟩
  intro z hz
  by_contra hnot
  have hgap : H z < q z := lt_of_not_ge hnot
  let ε := (q z-H z)/2
  have hε : 0 < ε := by dsimp only [ε]; linarith only [hgap]
  obtain ⟨N,hN⟩ := lowerPoisson_compact_minorant K hK q seq (hqC.mono hKC)
    (fun k => (hsC k).mono hKC) (fun y hy => hmono y (hKC hy))
    (fun y hy => by rw [← hsup y (hKC hy)]; exact EReal.coe_le_coe_iff.mpr (hbd y hy)) ε hε
  obtain ⟨G,_hG,Hq⟩ := (PParabolic.IsWeakSubsolution.Internal.exists_local_cylinder (hu := hq))
  have hshift : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (fun y => q y-ε) := by
    simpa only [sub_eq_add_neg,PParabolic.spaceTimeCylinder] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.toOpenDomain (h := ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const (h := Hq) (-ε)))))
  have hcomp := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hD hbD a b hab (fun y => q y-ε) (seq N)
    (hqC.sub continuousOn_const) (hsC N) hshift (hs N) (fun y hy => (hN y hy).le) z hz
  have hNH : seq N z ≤ H z := by
    apply EReal.coe_le_coe_iff.mp
    rw [hsup z hz]
    exact le_iSup (fun k => (seq k z : EReal)) N
  dsimp only [ε] at hcomp
  linarith only [hgap,hcomp,hNH]

/-- Assuming `hu` is superparabolic, `hdata` gives the continuous minorant
solutions, `hmono` orders them, `hsup` identifies their limit, and `hle` bounds
it by `u`, the compact-change patch is superparabolic. -/
private theorem lower_poisson_patch_superparabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (a d : PParabolic.Space n) (s b c : ℝ)
    (had : ∀ i, a i < d i) (hsc : s < c) (hbc : b < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (hdata : ∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)
    (hmono : ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), Monotone (fun k => seq k z))
    (hsup : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal))
    (hle : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, h z ≤ u z) :
    PParabolic.IsSuperparabolic p U (fun z => (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z : EReal)) := by
  classical
  obtain ⟨hlsc,hpatchle⟩ := lower_poisson_patch_lowerSemicontinuous p U a d s b c had hsc hbc
    hne hCU u hu hlower seq h hdata hmono hsup hle
  refine ⟨hlsc,fun z _ => EReal.coe_ne_bot (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z),?_,?_⟩
  · intro z hz
    exact subset_closure ⟨hz,EReal.coe_ne_top (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u z)⟩
  · intro lo hi α β hlo hαβ hRU q hqC hqP hqbd z hz
    have hqreal : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi α β,
        q y ≤ PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u y :=
      fun y hy => EReal.coe_le_coe_iff.mp (hqbd y hy)
    have hqu : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi α β, q y ≤ u y := by
      intro y hy
      apply EReal.coe_le_coe_iff.mp
      apply hu.2.2.2 lo hi α β hlo hαβ hRU q hqC hqP ?_ y hy
      intro w hw
      exact (hqbd w hw).trans (EReal.coe_le_coe_iff.mpr
        (hpatchle w (hRU (lowerPoisson_boundary_subset_closure lo hi hαβ hw))))
    apply EReal.coe_le_coe_iff.mpr
    by_cases hzA : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
    · let elo : PParabolic.Space n := fun i => max (a i) (lo i)
      let ehi : PParabolic.Space n := fun i => min (d i) (hi i)
      let E := PParabolic.Analysis.Comparison.spatialBox elo ehi
      let L := max s α
      let T := min b ((z.2+β)/2)
      have hEeq : E = PParabolic.Analysis.Comparison.spatialBox a d ∩ PParabolic.Analysis.Comparison.spatialBox lo hi := by
        ext x
        constructor
        · intro hx
          exact ⟨fun i => ⟨(max_lt_iff.mp (hx i).1).1,(lt_min_iff.mp (hx i).2).1⟩,
            fun i => ⟨(max_lt_iff.mp (hx i).1).2,(lt_min_iff.mp (hx i).2).2⟩⟩
        · rintro ⟨ha,hr⟩ i
          exact ⟨max_lt (ha i).1 (hr i).1,lt_min (ha i).2 (hr i).2⟩
      have hEA : E ⊆ PParabolic.Analysis.Comparison.spatialBox a d := fun x hx => (hEeq ▸ hx).1
      have hER : E ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi := fun x hx => (hEeq ▸ hx).2
      have hzE : z.1 ∈ E := hEeq ▸ ⟨hzA.1,hz.1⟩
      have hzL : L < z.2 := max_lt hzA.2.1 hz.2.1
      have hzT : z.2 ≤ T := le_min hzA.2.2 (by linarith only [hz.2.2])
      have hTβ : T < β := (min_le_right _ _).trans_lt (by linarith only [hz.2.2])
      have hTb : T ≤ b := min_le_left _ _
      have hLT : L < T := hzL.trans_le hzT
      have hEC : closure E ×ˢ Icc L T ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
        rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
        intro y hy
        exact ⟨closure_mono hEA hy.1,(le_max_left s α).trans hy.2.1,
          hy.2.2.trans (hTb.trans hbc.le)⟩
      have hRC : closure E ×ˢ Icc L T ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi α β) := by
        rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hαβ]
        intro y hy
        exact ⟨closure_mono hER hy.1,(le_max_right s α).trans hy.2.1,
          hy.2.2.trans hTβ.le⟩
      have hEK : closure E ×ˢ Icc L T ⊆ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b := by
        intro y hy
        exact ⟨closure_mono hEA hy.1,(le_max_left s α).trans hy.2.1,hy.2.2.trans hTb⟩
      have hECo : E ×ˢ Ioo L T ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c := by
        intro y hy
        exact ⟨hEA hy.1,(le_max_left s α).trans_lt hy.2.1,
          hy.2.2.trans_le (hTb.trans hbc.le)⟩
      have hERo : E ×ˢ Ioo L T ⊆ PParabolic.Analysis.Comparison.comparisonBox lo hi α β := by
        intro y hy
        exact ⟨hER hy.1,(le_max_right s α).trans_lt hy.2.1,hy.2.2.trans hTβ⟩
      have hEB : (closure E ×ˢ {L}) ∪ (frontier E ×ˢ Icc L T) ⊆ closure E ×ˢ Icc L T := by
        intro y hy
        rcases hy with hy | hy
        · exact ⟨hy.1,by simpa only [mem_singleton_iff.mp hy.2,mem_Icc] using
            (show L ≤ L ∧ L ≤ T from ⟨le_rfl,hLT.le⟩)⟩
        · exact ⟨frontier_subset_closure hy.1,hy.2⟩
      have hbd : ∀ y ∈ (closure E ×ˢ {L}) ∪ (frontier E ×ˢ Icc L T),
          q y ≤ PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u y := by
        intro y hy
        have hyI := hEB hy
        have hyA : y.1 ∈ closure (PParabolic.Analysis.Comparison.spatialBox a d) := closure_mono hEA hyI.1
        have hyR : y.1 ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) := closure_mono hER hyI.1
        have hytS : s ≤ y.2 := (le_max_left s α).trans hyI.2.1
        have hytα : α ≤ y.2 := (le_max_right s α).trans hyI.2.1
        have hytβ : y.2 < β := hyI.2.2.trans_lt hTβ
        have hytc : y.2 < c := (hyI.2.2.trans hTb).trans_lt hbc
        have hcase : y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi α β ∨ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c := by
          rcases hy with hy | hy
          · have htime : y.2 = L := mem_singleton_iff.mp hy.2
            by_cases hsα : s ≤ α
            · exact Or.inl (Or.inl ⟨hyR,by simpa only [L,max_eq_right hsα,mem_singleton_iff] using htime⟩)
            · exact Or.inr (Or.inl ⟨hyA,by simpa only [L,max_eq_left (le_of_not_ge hsα),mem_singleton_iff] using htime⟩)
          · have hxnot : y.1 ∉ E := by
              rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen elo ehi).frontier_eq] at hy
              exact hy.1.2
            by_cases hxA : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox a d
            · have hxR : y.1 ∉ PParabolic.Analysis.Comparison.spatialBox lo hi := fun hx => hxnot (hEeq ▸ ⟨hxA,hx⟩)
              exact Or.inl (Or.inr ⟨by rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq]; exact ⟨hyR,hxR⟩,
                hytα,hytβ.le⟩)
            · exact Or.inr (Or.inr ⟨by rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).frontier_eq]; exact ⟨hyA,hxA⟩,
                hytS,hytc.le⟩)
        rcases hcase with hR | hC
        · exact hqreal y hR
        · have hinactive : y ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := by
            intro hactive
            rcases hC with hbot | hlat
            · exact (ne_of_gt hactive.2.1) (mem_singleton_iff.mp hbot.2)
            · rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).frontier_eq] at hlat
              exact hlat.1.2 hactive.1
          have hqU : q y ≤ u y := by
            by_cases hR : y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi α β
            · exact (hqreal y hR).trans (hpatchle y (hRU (hRC hyI)))
            · have hxR : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi := by
                by_contra hxr
                apply hR
                exact Or.inr ⟨by rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq]; exact ⟨hyR,hxr⟩,
                  hytα,hytβ.le⟩
              have htR : α < y.2 := by
                apply lt_of_le_of_ne hytα
                intro heq
                exact hR (Or.inl ⟨hyR,heq.symm⟩)
              exact hqu y ⟨hxR,htR,hytβ⟩
          simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg hinactive] using hqU
      have hsSuper (k : ℕ) : PParabolic.IsWeakSupersolution p (E ×ˢ Ioo L T) (seq k) := by
        have hneg := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k)).mp
          (lowerPoisson_weak_super (hdata k).2.1.2)
        exact (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p (E ×ˢ Ioo L T) (seq k)).mpr ((PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hneg) hECo))
      have hcomp := lower_poisson_monotone_boundary_comparison p E (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen elo ehi)
        ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact elo ehi).isBounded.subset subset_closure) L T hLT
        q (PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b h u) seq (hqC.mono hRC)
        (fun k => (hdata k).1.mono hEC) ((PParabolic.IsWeakSubsolution.Internal.mono_source (hu := (lowerPoisson_weak_sub hqP.2)) hERo))
        hsSuper (fun y hy => hmono y (hEC hy))
        (fun y hy => lower_poisson_patch_supremum_on_closed p U a d s b c had hsc hbc hne hCU
          u hu hlower seq h hdata hmono hsup y (hEK hy)) hbd
      exact hcomp z ⟨subset_closure hzE,hzL.le,hzT⟩
    · simpa only [PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg hzA] using hqu z hz

/-- For every bounded superparabolic function on `U`, there is a common
extension time and a lower-Poisson replacement built from its boundary
minorants. Each replacement is superparabolic, lies below the original
function, preserves its boundary limits and upper Perron class, and is
monotone with respect to the original function. -/
theorem _root_.PParabolic.Perron.Internal.Comparison.exists_lower_poisson_modification_with_boundary_and_order
    {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : ((2*(n : ℝ)/((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val))
    (U : Set (PParabolic.Space n × ℝ)) (_hneU : U.Nonempty)
    (_hbU : Bornology.IsBounded U) (_hU : IsOpen U)
    (a d : PParabolic.Space n) (s b : ℝ) (had : ∀ i, a i < d i) (_hsb : s < b)
    (_hQU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U) :
    let S := {u : PParabolic.Space n × ℝ → ℝ //
      PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
      ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M}
    ∃ (c : ℝ) (hsc : s < c)
      (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty),
      b < c ∧ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U ∧
      ∃ P : S → PParabolic.Space n × ℝ → ℝ,
        (∀ w : S,
          ∃ (hlower : BddBelow (w.val '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
            (hseq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ),
            (∀ k : ℕ,
              ContinuousOn (hseq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
              PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (hseq k) ∧
              ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
                hseq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower k ζ) ∧
            (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c,
              Monotone (fun k => hseq k z) ∧
              (h z : EReal) = ⨆ k : ℕ, (hseq k z : EReal)) ∧
            ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox a d s c) ∧
            PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) h ∧
            (∀ z ∈ U, P w z =
              @ite ℝ (z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b)
                (Classical.propDecidable _) (h z) (w.val z)) ∧
            PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
            (∃ M : ℝ, ∀ z ∈ U, |P w z| ≤ M) ∧
            (∀ z ∈ U, P w z ≤ w.val z) ∧
            (∀ ζ ∈ frontier U,
              P w =ᶠ[𝓝[U] ζ] w.val ∧
              Filter.liminf (fun z => (P w z : EReal)) (𝓝[U] ζ) =
                Filter.liminf (fun z => (w.val z : EReal)) (𝓝[U] ζ) ∧
              Filter.limsup (fun z => (P w z : EReal)) (𝓝[U] ζ) =
                Filter.limsup (fun z => (w.val z : EReal)) (𝓝[U] ζ)) ∧
            (∀ f : C(frontier U, ℝ),
              (fun z => (w.val z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass _hn p U f →
              (fun z => (P w z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass _hn p U f)) ∧
        ∀ w v : S, (∀ z ∈ U, w.val z ≤ v.val z) →
          ∀ z ∈ U, P w z ≤ P v z := by
  classical
  dsimp only
  let S := {u : PParabolic.Space n × ℝ → ℝ //
    PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
    ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M}
  obtain ⟨c,hbc,_hCc,hCU⟩ := PParabolic.Supersolutions.Internal.Comparison.exists_extended_comparisonBox U _hU a d s b _hsb _hQU
  have hsc : s < c := _hsb.trans hbc
  have hmid : (fun i => (a i+d i)/2) ∈ PParabolic.Analysis.Comparison.spatialBox a d :=
    fun i => ⟨left_lt_add_div_two.mpr (had i),add_div_two_lt_right.mpr (had i)⟩
  have hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty :=
    ⟨((fun i => (a i+d i)/2),s),Or.inl ⟨subset_closure hmid,rfl⟩⟩
  have hfamily (w : S) :
      ∃ (hlower : BddBelow (w.val '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
        (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ),
        (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
          ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
            seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower k ζ) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), Monotone (fun k => seq k z)) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) h ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, |h z| ≤ M ∧ h z ≤ w.val z) ∧
        ∀ z ∈ U, |w.val z| ≤ M := by
    obtain ⟨M,hM⟩ := w.property.2
    have hM' : ∀ z ∈ U, |w.val z| ≤ max M 0 :=
      fun z hz => (hM z hz).trans (le_max_left M 0)
    obtain ⟨hlower,seq,h,hd,hm,hs,hp,_huniform,hb⟩ := Wiener.Comparison.exists_lower_poisson_extended_limit
      _hn p _hp U a d s c had hsc hne hCU w.val w.property.1
      (max M 0) (le_max_right M 0) hM'
    exact ⟨hlower,seq,h,max M 0,hd,hm,hs,hp,hb,hM'⟩
  choose hlower seq h M hprop using hfamily
  let P : S → PParabolic.Space n × ℝ → ℝ := fun w => PParabolic.Perron.Internal.Comparison.lowerPoissonPatch a d s b (h w) w.val
  let K := closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b
  have hK : IsCompact K := (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).prod isCompact_Icc
  have hKU : K ⊆ U := (Wiener.Comparison.lowerPoisson_closed_subset a d hsc hbc).trans hCU
  have hsuper (w : S) : PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) := by
    obtain ⟨hd,hm,hs,_hp,hb,_hw⟩ := hprop w
    exact Wiener.Comparison.lower_poisson_patch_superparabolic p U a d s b c had hsc hbc hne hCU w.val
      w.property.1 (hlower w) (seq w) (h w) hd hm hs (fun z hz => (hb z hz).2)
  have hpbound (w : S) : ∃ N : ℝ, ∀ z ∈ U, |P w z| ≤ N := by
    obtain ⟨_hd,_hm,_hs,_hp,hb,hw⟩ := hprop w
    refine ⟨M w,fun z hz => ?_⟩
    by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
    · simpa only [P,PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_pos ha] using
        (hb z (Wiener.Comparison.lowerPoisson_active_subset a d hbc ha)).1
    · simpa only [P,PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg ha] using hw z hz
  have hple (w : S) : ∀ z ∈ U, P w z ≤ w.val z := by
    obtain ⟨_hd,_hm,_hs,_hp,hb,_hw⟩ := hprop w
    intro z _hz
    by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
    · simpa only [P,PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_pos ha] using
        (hb z (Wiener.Comparison.lowerPoisson_active_subset a d hbc ha)).2
    · simp only [P,PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg ha,le_refl]
  have hoff (w : S) : ∀ z ∈ U, z ∉ K → P w z = w.val z := by
    intro z _hz hzK
    have ha : z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := fun ha => hzK (Wiener.Comparison.lowerPoisson_active_closed a d s b ha)
    simp only [P,PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg ha]
  refine ⟨c,hsc,hne,hbc,hCU,P,?_,?_⟩
  · intro w
    obtain ⟨hd,hm,hs,hp,_hb,_hw⟩ := hprop w
    refine ⟨hlower w,seq w,h w,hd,?_,hp.1,hp,?_,hsuper w,hpbound w,hple w,?_,?_⟩
    · intro z hz
      exact ⟨hm z (subset_closure hz),hs z hz⟩
    · intro z _hz
      rfl
    · exact Wiener.Comparison.lower_poisson_compact_change_boundary U K _hU hK hKU (P w) w.val (hoff w)
    · exact Wiener.Comparison.lower_poisson_upperPerronClass_of_compact_change _hn p U K _hU hK hKU
        (P w) w.val (hsuper w) (hpbound w) (hoff w)
  · intro w v huv z hz
    by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
    · obtain ⟨hdw,_hmw,hsw,_hpw,_hbw,_hww⟩ := hprop w
      obtain ⟨hdv,_hmv,hsv,_hpv,_hbv,_hwv⟩ := hprop v
      have hBU := (Wiener.Comparison.lowerPoisson_boundary_subset_closure a d hsc).trans hCU
      have hhv := Wiener.Comparison.lower_poisson_limit_order p a d s c had hsc hne w.val v.val
        (hlower w) (hlower v) (fun ζ hζ => huv ζ (hBU hζ))
        (seq w) (seq v) (h w) (h v) hdw hdv hsw hsv z (Wiener.Comparison.lowerPoisson_active_subset a d hbc ha)
      simpa only [P,PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_pos ha] using hhv
    · simpa only [P,PParabolic.Perron.Internal.Comparison.lowerPoissonPatch,if_neg ha] using huv z hz

end Wiener.Comparison
