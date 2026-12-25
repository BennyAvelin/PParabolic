/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionDirichletComposition
public import PParabolic.Dirichlet.Comparison.FiniteUnionComparison
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.OrderedDirichletSolutionFamilies
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.OrderedSmoothBoundaryApproximation
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.PublicCompositions
import Mathlib.Topology.TietzeExtension
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

/-- A continuous function on a compact closed cylinder has an actual continuous
    L² path on every bounded open spatial subdomain in that cylinder. The path
    represents the original slices, including both closed-time endpoints. -/
private theorem exists_continuous_L2_path_of_continuousOn
    {n : ℕ} (U : Set (PParabolic.Space n)) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (a b : ℝ) (hab : a < b)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (closure U ×ˢ Icc a b)) :
    let two : PParabolic.Exponent := ⟨2, by norm_num⟩
    ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, Lp ℝ two.q (PParabolic.FunctionSpaces.spatialMeasure U)),
      two.q = 2 ∧ ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          (fun x => f (x,t.val)) := by
  let K : Set (PParabolic.Space n × ℝ) := closure U ×ˢ Icc a b
  have hKclosed : IsClosed K := isClosed_closure.prod isClosed_Icc
  have hKcompact : IsCompact K := hUb.isCompact_closure.prod isCompact_Icc
  have hfK : Continuous (fun z : K => f z) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  let fK : C(K,ℝ) := ⟨fun z => f z, hfK⟩
  obtain ⟨E,hExt⟩ := ContinuousMap.exists_extension
    hKclosed.isClosedEmbedding_subtypeVal fK
  have hExtEval (z : K) : E z = f z := by
    have h := congrArg (fun g : C(K,ℝ) => g z) hExt
    simpa [fK] using h
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let clamp : ℝ → ℝ := fun t => max a (min t b)
  have hclamp (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : clamp t.val = t.val := by
    simp [clamp, min_eq_left t.property.2, max_eq_right t.property.1]
  have hclampMem (t : ℝ) : clamp t ∈ Icc a b := by
    constructor
    · exact le_max_left _ _
    · exact max_le hab.le (min_le_right _ _)
  have hclampCont : Continuous clamp :=
    continuous_const.max (continuous_id.min continuous_const)
  let g : ℝ → PParabolic.Space n → ℝ := fun t x => E (x,clamp t)
  have hmemQ (t : ℝ) : MemLp (g t) two.q (PParabolic.FunctionSpaces.spatialMeasure U) := by
    have hcont : Continuous (fun x : PParabolic.Space n => E (x,clamp t)) :=
      E.continuous.comp (continuous_id.prodMk continuous_const)
    exact PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain two hU hUb _ hcont
  have hmem (t : ℝ) : MemLp (g t) 2 (PParabolic.FunctionSpaces.spatialMeasure U) := by
    simpa [two, PParabolic.Exponent.q] using hmemQ t
  obtain ⟨C,hC⟩ := hKcompact.exists_bound_of_continuousOn
    E.continuous.continuousOn
  have hgBound (t : ℝ) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, ‖g t x‖ ≤ max C 0 := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hxK : (x,clamp t) ∈ K := ⟨subset_closure hx,(hclampMem t).1,(hclampMem t).2⟩
    have hnorm : ‖E (x,clamp t)‖ ≤ C := by
      simpa only [Real.norm_eq_abs] using hC (x,clamp t) hxK
    exact hnorm.trans (le_max_left C 0)
  have hgTime (x : PParabolic.Space n) : Continuous (fun t : ℝ => g t x) := by
    exact E.continuous.comp (continuous_const.prodMk hclampCont)
  let L : ℝ → Lp ℝ two.q (PParabolic.FunctionSpaces.spatialMeasure U) := fun t => (hmemQ t).toLp (g t)
  have hLcont : Continuous L :=
    PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded
      (PParabolic.FunctionSpaces.spatialMeasure U) two g hmemQ (max C 0) (le_max_right C 0)
      hgBound (Eventually.of_forall hgTime)
  have hpathCont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => L t.val) :=
    hLcont.comp continuous_subtype_val
  let P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, Lp ℝ two.q (PParabolic.FunctionSpaces.spatialMeasure U)) :=
    ⟨fun t => L t.val, hpathCont⟩
  have htwo : two.q = 2 := by simp [two, PParabolic.Exponent.q]
  refine ⟨P,htwo,?_⟩
  intro t
  filter_upwards [(hmemQ t.val).coeFn_toLp, ae_restrict_mem hU.measurableSet] with x hx hxu
  have hxt : (x,t.val) ∈ K := ⟨subset_closure hxu,t.property.1,t.property.2⟩
  change (L t.val) x = f (x,t.val)
  rw [show L t.val = (hmemQ t.val).toLp (g t.val) from rfl, hx]
  change E (x,clamp t.val) = f (x,t.val)
  rw [hclamp t]
  exact hExtEval ⟨(x,t.val),hxt⟩

/-- The inner exhaustion at thickness `ε` shifts each open box inward by `ε` on
    every coordinate face. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (ε : ℝ) : Set (PParabolic.Space n) :=
  ⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + ε) (fun i => hi j i - ε)

@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (ε : ℝ) (i : Fin n) (q : Fin N × Bool) : ℝ :=
  if q.2 then hi q.1 i - ε else lo q.1 i + ε

/-- Every positive-thickness inner union is contained in the original union. -/
private theorem distinct_box_union_inner_subset {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (ε : ℝ) (hε : 0 < ε) :
    PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j) := by
  intro x hx
  change x ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + ε)
    (fun i => hi j i - ε) at hx
  rcases Set.mem_iUnion.mp hx with ⟨j,hxj⟩
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  intro i
  have hxi := hxj i
  constructor <;> linarith [hxi.1, hxi.2, hε]

/-- The closed inner exhaustion stays compactly contained in the original
    finite union, including every face of each shrunken box. -/
private theorem distinct_box_union_inner_closure_subset {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (ε : ℝ) (hε : 0 < ε) :
    closure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε) ⊆
      ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j) := by
  classical
  change closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + ε)
      (fun i => hi j i - ε)) ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  rw [closure_iUnion_of_finite]
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨j,hxj⟩
  refine Set.mem_iUnion.mpr ⟨j,?_⟩
  intro i
  have hxi := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds
    (fun i => lo j i + ε) (fun i => hi j i - ε) hxj i
  constructor <;> linarith [hxi.1,hxi.2,hε]

/-- Increasing the inward thickness shrinks the box union. -/
private theorem distinct_box_union_inner_antitone {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε₂ ⊆ PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε₁ := by
  intro x hx
  change x ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + ε₂)
    (fun i => hi j i - ε₂) at hx
  rcases Set.mem_iUnion.mp hx with ⟨j,hxj⟩
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  intro i
  have hxi := hxj i
  constructor <;> linarith [hxi.1, hxi.2, hε]

/-- For sufficiently small positive ε every shrunken box remains nonempty
    and all its face coordinates remain pairwise distinct; hence the union is
    still a bounded Lipschitz domain. -/
private theorem exists_small_distinct_box_union_inner_geometry {n N : ℕ}
    (hn : 2 ≤ n) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε < ρ →
      (∀ j i, lo j i + ε < hi j i - ε) ∧
      (∀ i, Function.Injective (fun q : Fin N × Bool =>
        PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q)) ∧
      PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε) := by
  classical
  let boxGood : Set ℝ := {ε | ∀ j i, lo j i + ε < hi j i - ε}
  have hboxOpen : IsOpen boxGood := by
    change IsOpen {ε : ℝ | ∀ j i, lo j i + ε < hi j i - ε}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_iInter_of_finite (fun i => by
      exact isOpen_lt (by fun_prop) (by fun_prop)))
  have hboxZero : (0 : ℝ) ∈ boxGood := by
    change ∀ j i, lo j i + 0 < hi j i - 0
    intro j i
    simpa using hbox j i
  let faceGood : Set ℝ := {ε | ∀ i q r,
    q = r ∨ PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q ≠ PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i r}
  have hfaceOpen : IsOpen faceGood := by
    change IsOpen {ε : ℝ | ∀ i q r, q = r ∨
      PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q ≠ PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i r}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun q =>
      isOpen_iInter_of_finite (fun r => by
        by_cases hqr : q = r
        · simp [hqr]
        · have hq : Continuous (fun ε : ℝ => PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q) := by
            simp [PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace]
            split_ifs <;> fun_prop
          have hr : Continuous (fun ε : ℝ => PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i r) := by
            simp [PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace]
            split_ifs <;> fun_prop
          have hclosed : IsClosed {ε : ℝ |
              PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q = PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i r} :=
            isClosed_eq hq hr
          have hopen := hclosed.isOpen_compl
          have hset : {ε : ℝ | q = r ∨
              PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q ≠ PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i r} =
              {ε : ℝ | PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q ≠
                PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i r} := by
            ext ε
            simp [hqr]
          rw [hset]
          exact hopen)) )
  have hfaceZero : (0 : ℝ) ∈ faceGood := by
    intro i q r
    by_cases hqr : q = r
    · exact Or.inl hqr
    · right
      intro heq
      apply hqr
      apply hfaces i
      simpa [PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace] using heq
  let good : Set ℝ := boxGood ∩ faceGood
  have hgoodOpen : IsOpen good := hboxOpen.inter hfaceOpen
  have hgoodZero : (0 : ℝ) ∈ good := ⟨hboxZero, hfaceZero⟩
  obtain ⟨ρ, hρ, hρgood⟩ := Metric.mem_nhds_iff.mp (hgoodOpen.mem_nhds hgoodZero)
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε hερ
  have hεgood : ε ∈ good := hρgood (by
    change dist ε 0 < ρ
    simpa [Real.dist_eq, abs_of_pos hε] using hερ)
  have hboxε : ∀ j i, lo j i + ε < hi j i - ε := hεgood.1
  have hfacesε : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q) := by
    intro i q r heq
    rcases hεgood.2 i q r with hqr | hneq
    · exact hqr
    · exact False.elim (hneq heq)
  refine ⟨hboxε, hfacesε, ?_⟩
  exact PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
    (fun j i => lo j i + ε) (fun j i => hi j i - ε) hboxε
    (by simpa [PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace] using hfacesε)

/-- Every point of the original union lies in all sufficiently thin inner
    unions, with a positive thickness chosen from one box containing it. -/
private theorem exists_positive_box_union_inner_radius {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n)
    (x : PParabolic.Space n) (hx : x ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ → x ∈ PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε := by
  classical
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
  let gap (i : Fin n) : ℝ := min (x i - lo j i) (hi j i - x i)
  have hgap (i : Fin n) : 0 < gap i := by
    dsimp [gap]
    exact lt_min (sub_pos.mpr (hxj i).1) (sub_pos.mpr (hxj i).2)
  let frac (i : Fin n) : ℝ := gap i / (1 + gap i)
  have hfrac (i : Fin n) : 0 < frac i ∧ frac i ≤ 1 ∧ frac i ≤ gap i := by
    dsimp [frac]
    constructor
    · exact div_pos (hgap i) (by positivity [hgap i])
    constructor
    · rw [div_le_one (by positivity [hgap i])]
      linarith [hgap i]
    · exact div_le_self (hgap i).le (by linarith [hgap i])
  let ρ : ℝ := ∏ i : Fin n, frac i
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact Finset.prod_pos (fun i hi => (hfrac i).1)
  have hprod (i : Fin n) : ρ ≤ frac i := by
    have hrest : (∏ k ∈ Finset.univ.erase i, frac k) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro k hk
        exact (hfrac k).1.le
      · intro k hk
        exact (hfrac k).2.1
    dsimp [ρ]
    rw [← Finset.prod_erase_mul Finset.univ (fun k => frac k)
      (Finset.mem_univ i)]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hrest (hfrac i).1.le)
  have hρgap (i : Fin n) : ρ ≤ gap i :=
    (hprod i).trans (hfrac i).2.2
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε hερ
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  intro i
  have hlower : ρ ≤ x i - lo j i :=
    (hρgap i).trans (min_le_left _ _)
  have hupper : ρ ≤ hi j i - x i :=
    (hρgap i).trans (min_le_right _ _)
  constructor <;> dsimp <;> linarith

/-- Compact subsets of the original union lie in all sufficiently thin
    common-ε inner unions. -/
private theorem compact_subset_eventually_in_distinct_box_union_inner {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (K : Set (PParabolic.Space n))
    (hK : IsCompact K) (hKD : K ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε < ρ →
      K ⊆ PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε := by
  classical
  rcases K.eq_empty_or_nonempty with hEmpty | hKne
  · refine ⟨1, by norm_num, ?_⟩
    intro ε hε hερ x hx
    simp [hEmpty] at hx
  · let X : Type := {x : PParabolic.Space n // x ∈ K}
    have hpoint (x : X) : ∃ ρ : ℝ, 0 < ρ ∧
        (x : PParabolic.Space n) ∈ PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ρ := by
      obtain ⟨r, hr, hsmall⟩ := exists_positive_box_union_inner_radius lo hi x.val (hKD x.property)
      refine ⟨r / 2, by linarith, ?_⟩
      exact hsmall (r/2) (by linarith) (by linarith)
    choose r hr hmem using hpoint
    let U : X → Set (PParabolic.Space n) := fun x => PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (r x)
    have hUopen : ∀ x, IsOpen (U x) := by
      intro x
      change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + r x)
        (fun i => hi j i - r x))
      exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
    have hcover : K ⊆ ⋃ x : X, U x := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩, hmem ⟨x,hx⟩⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUopen hcover
    have hsne : s.Nonempty := by
      obtain ⟨x,hx⟩ := hKne
      have hxcover := hs hx
      rcases Set.mem_iUnion.mp hxcover with ⟨y, hy⟩
      rcases Set.mem_iUnion.mp hy with ⟨hys, _⟩
      exact ⟨y,hys⟩
    let frac (x : X) : ℝ := r x / (1 + r x)
    have hfrac (x : X) : 0 < frac x ∧ frac x ≤ 1 ∧ frac x ≤ r x := by
      dsimp [frac]
      constructor
      · exact div_pos (hr x) (by positivity [hr x])
      constructor
      · rw [div_le_one (by positivity [hr x])]
        linarith [hr x]
      · exact div_le_self (hr x).le (by linarith [hr x])
    let ρ : ℝ := ∏ x ∈ s, frac x
    have hρ : 0 < ρ := by
      dsimp [ρ]
      exact Finset.prod_pos (fun x hx => (hfrac x).1)
    have hprod (x : X) (hx : x ∈ s) : ρ ≤ frac x := by
      have hrest : (∏ y ∈ s.erase x, frac y) ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro y hy
          exact (hfrac y).1.le
        · intro y hy
          exact (hfrac y).2.1
      dsimp [ρ]
      rw [← Finset.prod_erase_mul s (fun y => frac y) hx]
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hrest (hfrac x).1.le)
    have hρr (x : X) (hx : x ∈ s) : ρ ≤ r x :=
      (hprod x hx).trans (hfrac x).2.2
    refine ⟨ρ, hρ, ?_⟩
    intro ε hε hερ x hx
    have hxcover := hs hx
    rcases Set.mem_iUnion.mp hxcover with ⟨y, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hys, hxUy⟩
    have hεr : ε < r y := lt_of_lt_of_le hερ (hρr y hys)
    have hsubset : U y ⊆ PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε := by
      intro z hz
      change z ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + r y)
        (fun i => hi j i - r y) at hz
      rcases Set.mem_iUnion.mp hz with ⟨j,hzj⟩
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      intro i
      have hzi := hzj i
      constructor <;> dsimp <;> linarith [hzi.1, hzi.2, hεr]
    exact hsubset hxUy

/-- The boundaries of the common-ε inner unions approach the original
    boundary uniformly: every inner-boundary point is within any prescribed
    distance of the original boundary for all sufficiently small ε. -/
private theorem distinct_box_union_inner_boundary_tends_to_boundary {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ →
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε),
          ∃ y ∈ frontier D, dist x y < δ := by
  dsimp only
  intro δ hδ
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hDopen : IsOpen D := isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hDbdd : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hDcompact : IsCompact (closure D) := hDbdd.isCompact_closure
  let V : Set (PParabolic.Space n) :=
    ⋃ y : {y : PParabolic.Space n // y ∈ frontier D}, Metric.ball y.1 δ
  have hVopen : IsOpen V := isOpen_iUnion (fun y => Metric.isOpen_ball)
  let K : Set (PParabolic.Space n) := closure D \ V
  have hKclosed : IsClosed K := by
    dsimp [K]
    exact isClosed_closure.inter hVopen.isClosed_compl
  have hKcompact : IsCompact K := hDcompact.of_isClosed_subset hKclosed
    (by intro x hx; exact hx.1)
  have hKD : K ⊆ D := by
    intro x hx
    by_contra hxD
    have hxfront : x ∈ frontier D := by
      rw [hDopen.frontier_eq]
      exact ⟨hx.1, hxD⟩
    have hxV : x ∈ V := by
      refine Set.mem_iUnion.mpr ⟨⟨x,hxfront⟩, ?_⟩
      exact Metric.mem_ball_self hδ
    exact hx.2 hxV
  obtain ⟨ρ, hρ, hinner⟩ :=
    compact_subset_eventually_in_distinct_box_union_inner lo hi K hKcompact hKD
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε hερ x hx
  have hEopen : IsOpen (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε) := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + ε)
      (fun i => hi j i - ε))
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hEsub : PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε ⊆ D := by
    intro z hz
    change z ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + ε)
      (fun i => hi j i - ε) at hz
    rcases Set.mem_iUnion.mp hz with ⟨j,hzj⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    intro i
    have hzi := hzj i
    constructor <;> linarith [hzi.1, hzi.2, hε]
  have hxclosure : x ∈ closure D :=
    (closure_mono hEsub) (frontier_subset_closure hx)
  by_contra hxV
  have hxVnot : x ∉ V := by simpa [V] using hxV
  have hxK : x ∈ K := ⟨hxclosure, hxVnot⟩
  have hxE : x ∈ PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε := hinner ε hε hερ hxK
  have hxfront : x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε) := hx
  rw [hEopen.frontier_eq] at hxfront
  exact hxfront.2 hxE
  
private theorem threshold_lt_two_box1 {n : ℕ} (hn : 2 ≤ n) :
    2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  nlinarith

/-- Assuming `hv` and `hu` are weak solutions and `hbd` orders their boundary
    values, the same order holds throughout the closed cylinder. -/
private theorem distinct_box_union_continuous_weak_order_source {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (huC : ContinuousOn u
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) u)
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b), v z ≤ u z) :
    ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b, v z ≤ u z := by
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hDopen : IsOpen D := isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hDbdd : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hgeometry := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_geometry hn lo hi hbox hfaces
  have hLip : PParabolic.Analysis.HasLipschitzBoundary D := by
    simpa only [D] using hgeometry.1
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with ⟨h, _⟩ | h
    · exact h
    · exact (threshold_lt_two_box1 hn).trans h
  have hp2 : p.val ≠ 2 := by
    rcases hp with ⟨_, h⟩ | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hvSub : PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder D a b) v := by
    have hv' : PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder D a b) v := by
      simpa [PParabolic.spaceTimeCylinder, D] using hv
    rcases hv' with ⟨hlocal, G, hG, heq⟩
    exact ⟨hlocal, G, hG, fun φ _ => (heq φ).le⟩
  have huSuper : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder D a b) u := by
    have hu' : PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder D a b) u := by
      simpa [PParabolic.spaceTimeCylinder, D] using hu
    rcases hu' with ⟨hlocal, G, hG, heq⟩
    exact ⟨hlocal, G, hG, fun φ _ => (heq φ).symm.le⟩
  have hresult := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 D
    hDopen hDbdd hLip a b hab v u (by simpa [D] using hvC)
    (by simpa [D] using huC) hvSub huSuper (by simpa [D] using hbd)
  simpa [D] using hresult.1

/-- Uniform continuity of the two original solutions makes the artificial
    lateral boundary error vanish along the common-ε exhaustion. -/
private theorem exists_artificial_lateral_error_threshold_box_union {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (a b : ℝ) (_hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (huC : ContinuousOn u
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b), v z ≤ u z)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε < ρ →
      ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε), ∀ t ∈ Icc a b,
        v (x,t) ≤ u (x,t)+κ := by
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hDbdd : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hK : IsCompact (closure D ×ˢ Icc a b) := hDbdd.isCompact_closure.prod isCompact_Icc
  let F : PParabolic.Space n × ℝ → ℝ := fun z => v z-u z
  have hFC : ContinuousOn F (closure D ×ˢ Icc a b) := hvC.sub huC
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hFC) κ hκ
  obtain ⟨ρ,hρ,hnear⟩ := distinct_box_union_inner_boundary_tends_to_boundary lo hi δ hδ
  refine ⟨ρ,hρ,?_⟩
  intro ε hε hερ x hx t ht
  obtain ⟨y,hy,hdist⟩ := hnear ε hε hερ x hx
  have hxy : dist (x,t) (y,t) < δ := by simpa using hdist
  have hEsub : PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε ⊆ D :=
    distinct_box_union_inner_subset lo hi ε hε
  have hxDcl : x ∈ closure D :=
    (closure_mono hEsub) (frontier_subset_closure hx)
  have hxK : (x,t) ∈ closure D ×ˢ Icc a b := ⟨hxDcl,ht⟩
  have hyK : (y,t) ∈ closure D ×ˢ Icc a b := ⟨frontier_subset_closure hy,ht⟩
  have hFclose := huniform (x,t) hxK (y,t) hyK hxy
  have hbdlat := hbd (y,t) (Or.inr ⟨hy,ht⟩)
  dsimp only [F] at hFclose
  linarith [abs_lt.mp hFclose]

/-- Uniform continuity at the old bottom slice makes the truncation error
    vanish as δ decreases. -/
private theorem exists_artificial_bottom_error_threshold_box_union {n N : ℕ}
    (lo hi : Fin N → PParabolic.Space n) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (huC : ContinuousOn u
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b), v z ≤ u z)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ < ρ →
      ∀ x ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)),
        v (x,a+δ) ≤ u (x,a+δ)+κ := by
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hDbdd : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hK : IsCompact (closure D ×ˢ Icc a b) := hDbdd.isCompact_closure.prod isCompact_Icc
  let F : PParabolic.Space n × ℝ → ℝ := fun z => v z-u z
  have hFC : ContinuousOn F (closure D ×ˢ Icc a b) := hvC.sub huC
  obtain ⟨ρc,hρc,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hFC) κ hκ
  let ρ := min ρc (b-a)
  have hρ : 0 < ρ := lt_min hρc (sub_pos.mpr hab)
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδρ x hx
  have hδb : δ < b-a := lt_of_lt_of_le hδρ (min_le_right _ _)
  have htime : a+δ ∈ Icc a b := ⟨by linarith,by linarith⟩
  have hxcl : x ∈ closure D := hx
  have hxK : (x,a+δ) ∈ closure D ×ˢ Icc a b := ⟨hxcl,htime.1,htime.2⟩
  have haK : (x,a) ∈ closure D ×ˢ Icc a b := ⟨hxcl,le_rfl,hab.le⟩
  have htimeclose : dist (x,a+δ) (x,a) < ρc := by
    have : dist (x,a+δ) (x,a) = δ := by simp [abs_of_pos hδ]
    rw [this]
    exact lt_of_lt_of_le hδρ (min_le_left _ _)
  have hFclose := huniform (x,a+δ) hxK (x,a) haK htimeclose
  have hbdtop := hbd (x,a) (Or.inl ⟨hx,by simp⟩)
  dsimp only [F] at hFclose
  linarith [abs_lt.mp hFclose]

section
open MeasureTheory
/-- Restriction of an actual weak solution to a smaller open source set. -/
private theorem weak_solution_mono_source_box_union {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSolution p V u := by
  rcases hu with ⟨hLocal,G,hG,hEquation⟩
  refine ⟨?_,G,?_,?_⟩
  · change AEStronglyMeasurable u (volume.restrict V) ∧ _
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩
    intro K hK c d hcd hcompact hsub
    exact hLocal.2 K hK c d hcd hcompact (hsub.trans hVU)
  · change AEStronglyMeasurable G (volume.restrict V) ∧ _
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩
    intro K hK c d hcd hcompact hsub
    exact hG.2 K hK c d hcd hcompact (hsub.trans hVU)
  · intro φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ,φ.property.1,φ.property.2.1,φ.property.2.2.trans hVU⟩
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

/-- A weak supersolution restricts to a smaller open source set. -/
private theorem weak_supersolution_mono_source_box_union {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    : PParabolic.IsWeakSupersolution p V u := by
  rcases hu with ⟨hloc,G,hG,hsign⟩
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u := by
    refine ⟨hloc.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD b c hbc hcompact hsub
    exact hloc.2 D hD b c hbc hcompact (hsub.trans hVU)
  have hcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD b c hbc hcompact hsub
    exact hG.2 D hD b c hbc hcompact (hsub.trans hVU)
  refine ⟨hlocal,G,hcoherent,?_⟩
  intro φ hφ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hVU⟩
  have htr (S : Set (PParabolic.Space n × ℝ)) (hs : tsupport φ.val ⊆ S) :
      (∫ y in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hh => hy (hs hh))
  rw [htr V φ.property.2.2, ← htr U ψ.property.2.2]
  exact hsign ψ hφ
end

/-- On an inner cylinder the full local Dirichlet-order theorem applies after
    shifting the upper solution by the larger artificial-boundary error. -/
private theorem box_union_inner_dirichlet_order_with_errors {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n)
    (a b : ℝ) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (huC : ContinuousOn u
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) u)
    {ε δ η κlat κbot : ℝ}
    (hε : 0 < ε) (hερ : ∃ ρ, ε < ρ ∧
      (∀ j i, lo j i + ε < hi j i - ε) ∧
      (∀ i, Function.Injective (fun q : Fin N × Bool => PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace lo hi ε i q)))
    (hδ : 0 < δ) (hη : 0 < η) (hinterval : a+δ < b-η)
    (hLat : ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε), ∀ t ∈ Icc a b,
      v (x,t) ≤ u (x,t)+κlat)
    (hBot : ∀ x ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)),
      v (x,a+δ) ≤ u (x,a+δ)+κbot) :
    ∀ z ∈ closure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε) ×ˢ Icc (a+δ) (b-η),
      v z ≤ u z + max κlat κbot := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let E : Set (PParabolic.Space n) := PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε
  let α : ℝ := a+δ
  let β : ℝ := b-η
  let κ : ℝ := max κlat κbot
  have hδκ : κlat ≤ κ := le_max_left _ _
  have hbotκ : κbot ≤ κ := le_max_right _ _
  have hEsub : E ⊆ D := distinct_box_union_inner_subset lo hi ε hε
  have hEopen : IsOpen E := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + ε)
      (fun i => hi j i - ε))
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hDbdd : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hEbdd : Bornology.IsBounded E := hDbdd.subset hEsub
  rcases hερ with ⟨_ρ,hερ,hEbox,hEfaces⟩
  have hElip : PParabolic.Analysis.HasLipschitzBoundary E := by
    change PParabolic.Analysis.HasLipschitzBoundary
      (⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i + ε) (fun i => hi j i - ε))
    exact PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
      (fun j i => lo j i + ε) (fun j i => hi j i - ε) hEbox
      (by simpa [PParabolic.Dirichlet.Internal.Comparison.distinctBoxInnerFace] using hEfaces)
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with ⟨h, _⟩ | h
    · exact h
    · exact (threshold_lt_two_box1 hn).trans h
  have hp2 : p.val ≠ 2 := by
    rcases hp with ⟨_, h⟩ | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hvSubD : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v := by
    change PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v at hv
    rcases hv with ⟨hloc,G,hG,heq⟩
    exact ⟨hloc,G,hG,fun φ _ => (heq φ).le⟩
  have huSuperD : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u := by
    change PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u at hu
    rcases hu with ⟨hloc,G,hG,heq⟩
    exact ⟨hloc,G,hG,fun φ _ => (heq φ).symm.le⟩
  have htimeSub : Ioo α β ⊆ Ioo a b := by
    intro t ht
    rcases ht with ⟨htα,htβ⟩
    constructor <;> dsimp [α,β] at * <;> linarith
  have hQsub : E ×ˢ Ioo α β ⊆ D ×ˢ Ioo a b := by
    intro z hz
    exact ⟨hEsub hz.1,htimeSub hz.2⟩
  have hvSubE := (PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hvSubD) hQsub)
  have huSuperCylinder : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder D a b) u := by
    simpa [PParabolic.spaceTimeCylinder] using huSuperD
  have huShiftD : PParabolic.IsWeakSupersolution p
      (D ×ˢ Ioo a b) (fun z => u z+κ) := by
    simpa [PParabolic.spaceTimeCylinder] using
      (PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder huSuperCylinder κ)
  have huShiftE := weak_supersolution_mono_source_box_union hQsub
    (fun z => u z+κ) huShiftD
  have hEclosure : closure E ⊆ closure D := closure_mono hEsub
  have hab : a < b := by linarith [hinterval,hδ,hη]
  have htimeClosed : Icc α β ⊆ Icc a b := by
    intro t ht
    rcases ht with ⟨htα,htβ⟩
    constructor <;> dsimp [α,β] at * <;> linarith [hδ,hη,hab]
  have hvCE : ContinuousOn v (closure E ×ˢ Icc α β) :=
    hvC.mono (Set.prod_mono hEclosure htimeClosed)
  have huCE : ContinuousOn (fun z => u z+κ) (closure E ×ˢ Icc α β) :=
    (huC.mono (Set.prod_mono hEclosure htimeClosed)).add_const κ
  have hbdE : ∀ z ∈ (closure E ×ˢ {α}) ∪ (frontier E ×ˢ Icc α β),
      v z ≤ u z+κ := by
    intro z hz
    rcases hz with hzbot | hzlat
    · rcases z with ⟨x,t⟩
      rcases hzbot with ⟨hx,ht⟩
      have hxD : x ∈ closure D := hEclosure hx
      have h := hBot x hxD
      have ht' : t = α := by simpa using ht
      subst t
      dsimp only [α] at h ⊢
      linarith [hbotκ]
    · rcases z with ⟨x,t⟩
      rcases hzlat with ⟨hx,ht⟩
      have htime : t ∈ Icc a b := htimeClosed ht
      have h := hLat x hx t htime
      linarith [hδκ]
  have hcmp := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 E hEopen
    hEbdd hElip α β (by dsimp [α,β]; linarith [hinterval]) v (fun z => u z+κ)
    hvCE huCE hvSubE huShiftE hbdE
  simpa [E,α,β,κ] using hcmp.1

/-- Local Dirichlet order on any Lipschitz exhaustion stage, using the larger
    of the artificial lateral and bottom discrepancies. -/
private theorem inner_dirichlet_order_with_errors_for_domains {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (D E : Set (PParabolic.Space n))
    (hEopen : IsOpen E) (hEbdd : Bornology.IsBounded E)
    (hElip : PParabolic.Analysis.HasLipschitzBoundary E) (hEsub : E ⊆ D)
    (a b : ℝ) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u)
    {δ η κlat κbot : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hinterval : a+δ < b-η)
    (hLat : ∀ x ∈ frontier E, ∀ t ∈ Icc a b, v (x,t) ≤ u (x,t)+κlat)
    (hBot : ∀ x ∈ closure D, v (x,a+δ) ≤ u (x,a+δ)+κbot) :
    ∀ z ∈ closure E ×ˢ Icc (a+δ) (b-η),
      v z ≤ u z + max κlat κbot := by
  classical
  let α : ℝ := a+δ
  let β : ℝ := b-η
  let κ : ℝ := max κlat κbot
  have hlatκ : κlat ≤ κ := le_max_left _ _
  have hbotκ : κbot ≤ κ := le_max_right _ _
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with ⟨h,_⟩ | h
    · exact h
    · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
      have hthreshold : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        apply (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
        nlinarith
      exact hthreshold.trans h
  have hp2 : p.val ≠ 2 := by
    rcases hp with ⟨_,h⟩ | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hvSubD : PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder D a b) v := by
    have hv' : PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder D a b) v := by
      simpa [PParabolic.spaceTimeCylinder] using hv
    rcases hv' with ⟨hloc,G,hG,heq⟩
    exact ⟨hloc,G,hG,fun φ _ => (heq φ).le⟩
  have huSuperD : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder D a b) u := by
    have hu' : PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder D a b) u := by
      simpa [PParabolic.spaceTimeCylinder] using hu
    rcases hu' with ⟨hloc,G,hG,heq⟩
    exact ⟨hloc,G,hG,fun φ _ => (heq φ).symm.le⟩
  have htimeSub : Ioo α β ⊆ Ioo a b := by
    intro t ht
    rcases ht with ⟨htα,htβ⟩
    constructor <;> dsimp [α,β] at * <;> linarith
  have hQsub : E ×ˢ Ioo α β ⊆ D ×ˢ Ioo a b :=
    Set.prod_mono hEsub htimeSub
  have hvSubE := (PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hvSubD) hQsub)
  have huShiftD : PParabolic.IsWeakSupersolution p
      (D ×ˢ Ioo a b) (fun z => u z+κ) := by
    simpa [PParabolic.spaceTimeCylinder] using
      (PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder huSuperD κ)
  have huShiftE := weak_supersolution_mono_source_box_union hQsub
    (fun z => u z+κ) huShiftD
  have hEclosure : closure E ⊆ closure D := closure_mono hEsub
  have hab : a < b := by linarith [hinterval,hδ,hη]
  have htimeClosed : Icc α β ⊆ Icc a b := by
    intro t ht
    rcases ht with ⟨htα,htβ⟩
    constructor <;> dsimp [α,β] at * <;> linarith [hδ,hη,hab]
  have hvCE : ContinuousOn v (closure E ×ˢ Icc α β) :=
    hvC.mono (Set.prod_mono hEclosure htimeClosed)
  have huCE : ContinuousOn (fun z => u z+κ) (closure E ×ˢ Icc α β) :=
    (huC.mono (Set.prod_mono hEclosure htimeClosed)).add_const κ
  have hbdE : ∀ z ∈ (closure E ×ˢ {α}) ∪ (frontier E ×ˢ Icc α β),
      v z ≤ u z+κ := by
    intro z hz
    rcases hz with hzbot | hzlat
    · rcases z with ⟨x,t⟩
      rcases hzbot with ⟨hx,ht⟩
      have h := hBot x (hEclosure hx)
      have ht' : t = α := by simpa using ht
      subst t
      dsimp only [α] at h ⊢
      linarith [hbotκ]
    · rcases z with ⟨x,t⟩
      rcases hzlat with ⟨hx,ht⟩
      have htime : t ∈ Icc a b := htimeClosed ht
      have h := hLat x hx t htime
      linarith [hlatκ]
  have hcmp := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 E
    hEopen hEbdd hElip α β (by dsimp [α,β]; linarith [hinterval])
    v (fun z => u z+κ) hvCE huCE hvSubE huShiftE hbdE
  simpa [α,β,κ] using hcmp.1

/-- Uniform continuity and boundary nearness make the artificial lateral
    discrepancy vanish for a general exhaustion family. -/
private theorem exists_artificial_lateral_error_threshold_of_boundary_nearness {n : ℕ}
    (D : Set (PParabolic.Space n)) (E : ℝ → Set (PParabolic.Space n))
    (hDbdd : Bornology.IsBounded D)
    (a b : ℝ) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ u z)
    (hsub : ∀ ε : ℝ, 0 < ε → E ε ⊆ D)
    (hnear : ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ →
        ∀ x ∈ frontier (E ε), ∃ y ∈ frontier D, dist x y < r)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε < ρ →
      ∀ x ∈ frontier (E ε), ∀ t ∈ Icc a b, v (x,t) ≤ u (x,t)+κ := by
  let F : PParabolic.Space n × ℝ → ℝ := fun z => v z-u z
  have hK : IsCompact (closure D ×ˢ Icc a b) :=
    hDbdd.isCompact_closure.prod isCompact_Icc
  have hFC : ContinuousOn F (closure D ×ˢ Icc a b) := hvC.sub huC
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hFC) κ hκ
  obtain ⟨ρ,hρ,hboundary⟩ := hnear δ hδ
  refine ⟨ρ,hρ,?_⟩
  intro ε hε hερ x hx t ht
  obtain ⟨y,hy,hdist⟩ := hboundary ε hε hερ x hx
  have hxy : dist (x,t) (y,t) < δ := by simpa using hdist
  have hxK : (x,t) ∈ closure D ×ˢ Icc a b :=
    ⟨closure_mono (hsub ε hε) (frontier_subset_closure hx),ht⟩
  have hyK : (y,t) ∈ closure D ×ˢ Icc a b := ⟨frontier_subset_closure hy,ht⟩
  have hFclose := huniform (x,t) hxK (y,t) hyK hxy
  have hbdlat := hbd (y,t) (Or.inr ⟨hy,ht⟩)
  dsimp only [F] at hFclose
  linarith [abs_lt.mp hFclose]

/-- Uniform continuity at the original bottom slice controls artificial
    truncation errors for any bounded open source domain. -/
private theorem exists_artificial_bottom_error_threshold_of_domain {n : ℕ}
    (D : Set (PParabolic.Space n)) (hDbdd : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ u z)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ < ρ →
      ∀ x ∈ closure D, v (x,a+δ) ≤ u (x,a+δ)+κ := by
  let F : PParabolic.Space n × ℝ → ℝ := fun z => v z-u z
  have hK : IsCompact (closure D ×ˢ Icc a b) := hDbdd.isCompact_closure.prod isCompact_Icc
  have hFC : ContinuousOn F (closure D ×ˢ Icc a b) := hvC.sub huC
  obtain ⟨ρc,hρc,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hFC) κ hκ
  let ρ := min ρc (b-a)
  have hρ : 0 < ρ := lt_min hρc (sub_pos.mpr hab)
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδρ x hx
  have hδb : δ < b-a := lt_of_lt_of_le hδρ (min_le_right _ _)
  have htime : a+δ ∈ Icc a b := ⟨by linarith,by linarith⟩
  have hxK : (x,a+δ) ∈ closure D ×ˢ Icc a b := ⟨hx,htime⟩
  have haK : (x,a) ∈ closure D ×ˢ Icc a b := ⟨hx,le_rfl,hab.le⟩
  have htimeclose : dist (x,a+δ) (x,a) < ρc := by
    have : dist (x,a+δ) (x,a) = δ := by simp [abs_of_pos hδ]
    rw [this]
    exact lt_of_lt_of_le hδρ (min_le_left _ _)
  have hFclose := huniform (x,a+δ) hxK (x,a) haK htimeclose
  have hbdtop := hbd (x,a) (Or.inl ⟨hx,by simp⟩)
  dsimp only [F] at hFclose
  linarith [abs_lt.mp hFclose]

/-- Assuming `hEqui`, `hFpoint`, and `huBoundary` give equicontinuity and
    boundary control of the approximating functions, every boundary point has
    a neighborhood with the stated uniform value bound. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.equicontinuous_dirichlet_family_local_sandwich {n : ℕ}
    {K P : Set (PParabolic.Space n × ℝ)} (u F : ℕ → PParabolic.Space n × ℝ → ℝ)
    (e : PParabolic.Space n × ℝ → ℝ) (f : P → ℝ)
    (hEqui : Equicontinuous (fun j (z : K) => u j z))
    (hPsubK : P ⊆ K)
    (heP : ∀ z : P, e z = f z)
    (hFpoint : ∀ j z, z ∈ K → |F j z-e z| ≤ 1/((j:ℝ)+1))
    (huBoundary : ∀ j z, z ∈ P → u j z = F j z) :
    ∀ (z0 : PParabolic.Space n × ℝ) (hz0 : z0 ∈ P), ∀ ε : ℝ, 0 < ε →
      ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z0 ∧
        ∀ j z, z ∈ K → z ∈ N →
          |u j z-f ⟨z0,hz0⟩| ≤ ε+1/((j:ℝ)+1) := by
  intro z0 hz0 ε hε
  let z0K : K := ⟨z0,hPsubK hz0⟩
  let W : Set (ℝ × ℝ) := {q | dist q.1 q.2 < ε}
  have hW : W ∈ uniformity ℝ := Metric.uniformity_basis_dist.mem_iff.mpr
    ⟨ε,hε,by intro q hq; exact hq⟩
  have hEquiAt := hEqui z0K
  unfold EquicontinuousAt at hEquiAt
  have hevent : ∀ᶠ y : K in 𝓝 z0K,
      ∀ j, dist (u j z0) (u j y) < ε := by
    simpa [W,z0K] using hEquiAt W hW
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hevent
  let N : Set (PParabolic.Space n × ℝ) := Metric.ball z0 r
  have hNopen : IsOpen N := Metric.isOpen_ball
  have hN : N ∈ 𝓝 z0 := Metric.ball_mem_nhds z0 hr
  refine ⟨N,hNopen,hN,?_⟩
  intro j z hzK hzN
  have hzNball : dist z z0 < r := by
    simpa [N] using hzN
  have hzK' : (⟨z,hzK⟩ : K) ∈ Metric.ball z0K r := by
    change dist (⟨z,hzK⟩ : K) z0K < r
    simpa only [Subtype.dist_eq] using hzNball
  have hmod := hball hzK' j
  have hmod' : |u j z-u j z0| < ε := by
    simpa [Real.dist_eq,abs_sub_comm] using hmod
  have hz0K : z0 ∈ K := hPsubK hz0
  have hF : |F j z0-e z0| ≤ 1/((j:ℝ)+1) := hFpoint j z0 hz0K
  have hvalue : |u j z0-f ⟨z0,hz0⟩| ≤ 1/((j:ℝ)+1) := by
    rw [huBoundary j z0 hz0,← heP ⟨z0,hz0⟩]
    exact hF
  calc
    |u j z-f ⟨z0,hz0⟩| = dist (u j z) (f ⟨z0,hz0⟩) := by rw [Real.dist_eq]
    _ ≤ dist (u j z) (u j z0)+dist (u j z0) (f ⟨z0,hz0⟩) := dist_triangle _ _ _
    _ = |u j z-u j z0|+|u j z0-f ⟨z0,hz0⟩| := by
      rw [Real.dist_eq,Real.dist_eq]
    _ ≤ ε+1/((j:ℝ)+1) := add_le_add hmod'.le hvalue

/-- For each continuous boundary value on a connected Lipschitz cylinder,
    there are smooth approximations, corresponding weak solutions, a limit
    solution, and a common neighborhood sandwich at every parabolic-boundary
    point. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_connected_dirichlet_family_with_boundary_sandwich_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) :
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a b
    ∀ f : C(P,ℝ),
      ∃ (δ : ℝ), 0 < δ ∧ ∃
        (hext : a < b+δ) (hTop : b < b+δ)
        (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
        (e : PParabolic.Space n × ℝ → ℝ)
        (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (u : ℕ → PParabolic.Space n × ℝ → ℝ)
        (W : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ))
        (v : PParabolic.Space n × ℝ → ℝ),
        Continuous e ∧
        (∀ z : P, e z = f z) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t) = e (x,b)) ∧
        (∀ j, ∀ z ∈ closure D ×ˢ Icc a (b+δ),
          |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1)) ∧
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ)) ∧
        (∀ j, ContinuousOn (u j) K ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
          ∀ z ∈ P, u j z = (F j).toFun z) ∧
        (∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he hext (F j) 0 (W j)) ∧
        (∀ j (t : PParabolic.FunctionSpaces.Evolution.Time a b),
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => W j
              (⟨t.val,le_of_lt t.property.1,
                le_of_lt (lt_trans t.property.2 hTop)⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) x+
                (F j).toFun (x,t.val))) ∧
        Equicontinuous (fun j (z : K) => u j z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
          ∀ z ∈ K, |u i z-u j z| < ε) ∧
        ContinuousOn v K ∧
        TendstoUniformlyOn u v atTop K ∧
        (∀ z : P, v z = f z) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v ∧
        (∀ (z0 : PParabolic.Space n × ℝ) (hz0 : z0 ∈ P), ∀ ε : ℝ, 0 < ε →
          ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z0 ∧
            ∀ j z, z ∈ K → z ∈ N →
              |u j z-f ⟨z0,hz0⟩| ≤ ε+1/((j:ℝ)+1)) := by
  dsimp only
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  intro f
  obtain ⟨δ,hδ,hext,hTop,he,e,F,u,W,v,heC,heP,heFrozen,hFpoint,hFuniform,
    huData,hLift,hSlices,hEqui,hCauchy,hvC,hvUniform,hvBoundary,hvWeak⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_dirichlet_family_with_boundary_limit_source hn p hp hp2 D hD hDc
      hDb hDl a b hab (fun z => f z) f.continuous
  have hPsubK : P ⊆ K := by
    intro z hz
    rcases hz with hbot | hlat
    · rcases hbot with ⟨hx,ht⟩
      have ht' : z.2 = a := by simpa using ht
      exact ⟨hx,by rw [ht']; exact ⟨le_rfl,hab.le⟩⟩
    · exact ⟨frontier_subset_closure hlat.1,hlat.2⟩
  have hFpointOld : ∀ j z, z ∈ K → |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1) := by
    intro j z hz
    apply hFpoint j z
    exact ⟨hz.1,hz.2.1,le_trans hz.2.2 (by linarith)⟩
  have hSandwich := PParabolic.Dirichlet.Internal.Comparison.equicontinuous_dirichlet_family_local_sandwich
    (K := K) (P := P) u (fun j => (F j).toFun) e f hEqui hPsubK heP
    hFpointOld (fun j z hz => (huData j).2.2 z hz)
  exact ⟨δ,hδ,hext,hTop,he,e,F,u,W,v,heC,heP,heFrozen,hFpoint,hFuniform,
    huData,hLift,hSlices,hEqui,hCauchy,hvC,hvUniform,hvBoundary,hvWeak,hSandwich⟩

/-- Assuming `hv` and `hu` are continuous weak solutions on the finite union
    and `hbd` orders them on its parabolic boundary, the inner domains exhaust
    the union with compact containment and boundary nearness, and the solutions
    obey the stated inner-cylinder comparison with its `k`, `δ`, and `η`
    dependence. -/
private theorem box_union_artificial_errors_source_order {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (huC : ContinuousOn u
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) u)
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b), v z ≤ u z) :
    ∃ ρgeom : ℝ, 0 < ρgeom ∧ ∃ ε : ℕ → ℝ,
      (∀ k, 0 < ε k ∧ ε k < ρgeom ∧
        IsOpen (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) ∧
        PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) ∧
        Bornology.IsBounded (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) ∧
        IsCompact (closure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k))) ∧
        closure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) ⊆
          ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ x ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)), ∃ K : ℕ,
        ∀ k ≥ K, x ∈ PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) ∧
      (∀ r : ℝ, 0 < r → ∃ K : ℕ, ∀ k ≥ K,
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)),
          ∃ y ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)), dist x y < r) ∧
      (∀ k, let two : PParabolic.Exponent := ⟨2, by norm_num⟩
        ∃ Pv Pu : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
            Lp ℝ two.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)))),
          two.q = 2 ∧
          (∀ t, (Pv t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k))] (fun x => v (x,t.val))) ∧
          (∀ t, (Pu t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k))] (fun x => u (x,t.val))) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k) ×ˢ Ioo a b) v ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k) ×ˢ Ioo a b) u) ∧
      (∀ κ : ℝ, 0 < κ → ∃ K : ℕ, ∀ k ≥ K,
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)), ∀ t ∈ Icc a b,
          v (x,t) ≤ u (x,t)+κ) ∧
      (∀ κ : ℝ, 0 < κ → ∃ ρδ : ℝ, 0 < ρδ ∧
        ∀ δ : ℝ, 0 < δ → δ < ρδ →
          ∀ x ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)),
            v (x,a+δ) ≤ u (x,a+δ)+κ) ∧
      (∀ κ : ℝ, 0 < κ → ∃ K : ℕ, ∃ ρδ : ℝ,
        0 < ρδ ∧ ρδ < (b-a)/2 ∧
        ∀ k ≥ K, ∀ δ : ℝ, 0 < δ → δ < ρδ →
          ∃ ρη : ℝ, 0 < ρη ∧
          ∀ η : ℝ, 0 < η → η < ρη →
            ∀ z ∈ closure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) ×ˢ
                Icc (a+δ) (b-η),
              v z ≤ u z+κ) ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        v z ≤ u z) ∧
      ((∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
          (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b), v z = u z) →
        ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
          v z = u z) := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hDbdd : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  obtain ⟨ρgeom,hρgeom,hgeometry⟩ :=
    exists_small_distinct_box_union_inner_geometry hn lo hi hbox hfaces
  have hlatExists (k : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ →
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi ε), ∀ t ∈ Icc a b,
          v (x,t) ≤ u (x,t)+1/((k:ℝ)+1) := by
    have hk : 0 < 1/((k:ℝ)+1) := by positivity
    exact exists_artificial_lateral_error_threshold_box_union
      lo hi a b hab v u hvC huC hbd hk
  choose ρlat hρlat hlat using hlatExists
  let ε : ℕ → ℝ := fun k => min (ρgeom/2)
    (min (ρlat k/2) (1/((k:ℝ)+2)))
  have hεprops (k : ℕ) : 0 < ε k ∧ ε k < ρgeom ∧ ε k < ρlat k ∧
      ε k ≤ 1/((k:ℝ)+2) := by
    have hρg : 0 < ρgeom/2 := by positivity
    have hρk : 0 < ρlat k/2 := by positivity [hρlat k]
    have hrec : 0 < 1/((k:ℝ)+2) := by positivity
    have hpos : 0 < min (ρlat k/2) (1/((k:ℝ)+2)) := lt_min hρk hrec
    refine ⟨lt_min hρg hpos, ?_, ?_, ?_⟩
    · calc
        ε k ≤ ρgeom/2 := min_le_left _ _
        _ < ρgeom := by linarith
    · calc
        ε k ≤ min (ρlat k/2) (1/((k:ℝ)+2)) := min_le_right _ _
        _ ≤ ρlat k/2 := min_le_left _ _
        _ < ρlat k := by linarith [hρlat k]
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hgeomk (k : ℕ) := hgeometry (ε k) (hεprops k).1 (hεprops k).2.1
  have hsubset (k : ℕ) : PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k) ⊆ D :=
    distinct_box_union_inner_subset lo hi (ε k) (hεprops k).1
  have hclosureSubset (k : ℕ) :
      closure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) ⊆ D :=
    distinct_box_union_inner_closure_subset lo hi (ε k) (hεprops k).1
  have hεtendsto : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K,hK⟩ := exists_nat_gt (1/r)
    refine ⟨K,?_⟩
    intro k hk
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hrec : 1/((k:ℝ)+2) < r := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+2)).2
      have hmul : (1:ℝ) < (K:ℝ)*r := (div_lt_iff₀ hr).mp hK
      nlinarith
    have hεr : ε k ≤ 1/((k:ℝ)+2) := (hεprops k).2.2.2
    simpa [Real.dist_eq, abs_of_pos (hεprops k).1] using lt_of_le_of_lt hεr hrec
  have hexhaust (x : PParabolic.Space n) (hx : x ∈ D) :
      ∃ K : ℕ, ∀ k ≥ K, x ∈ PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k) := by
    obtain ⟨r,hr,hpoint⟩ := exists_positive_box_union_inner_radius lo hi x hx
    obtain ⟨K,hK⟩ := exists_nat_gt (1/r)
    refine ⟨K,?_⟩
    intro k hk
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hrec : 1/((k:ℝ)+2) < r := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+2)).2
      have hmul : (1:ℝ) < (K:ℝ)*r := (div_lt_iff₀ hr).mp hK
      nlinarith
    exact hpoint (ε k) (hεprops k).1 (lt_of_le_of_lt (hεprops k).2.2.2 hrec)
  have hboundaryNear (r : ℝ) (hr : 0 < r) :
      ∃ K : ℕ, ∀ k ≥ K,
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)),
          ∃ y ∈ frontier D, dist x y < r := by
    obtain ⟨ρ,hρ,hnear⟩ := distinct_box_union_inner_boundary_tends_to_boundary lo hi r hr
    obtain ⟨K,hK⟩ := exists_nat_gt (1/ρ)
    refine ⟨K,?_⟩
    intro k hk x hx
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hrec : 1/((k:ℝ)+2) < ρ := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+2)).2
      have hmul : (1:ℝ) < (K:ℝ)*ρ := (div_lt_iff₀ hρ).mp hK
      nlinarith
    exact hnear (ε k) (hεprops k).1
      (lt_of_le_of_lt (hεprops k).2.2.2 hrec) x hx
  have hpaths (k : ℕ) :
      let two : PParabolic.Exponent := ⟨2, by norm_num⟩
      ∃ Pv Pu : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
          Lp ℝ two.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)))),
        two.q = 2 ∧
        (∀ t, (Pv t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
            (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k))] (fun x => v (x,t.val))) ∧
        (∀ t, (Pu t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
            (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k))] (fun x => u (x,t.val))) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k) ×ˢ Ioo a b) v ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k) ×ˢ Ioo a b) u := by
    dsimp only
    let E : Set (PParabolic.Space n) := PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)
    have hEopen : IsOpen E := by
      change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i+ε k)
        (fun i => hi j i-ε k))
      exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
    have hEbounded : Bornology.IsBounded E := hDbdd.subset (hsubset k)
    have hEco : closure E ⊆ closure D := closure_mono (hsubset k)
    have hvCE : ContinuousOn v (closure E ×ˢ Icc a b) :=
      hvC.mono (Set.prod_mono hEco (Subset.rfl : Icc a b ⊆ Icc a b))
    have huCE : ContinuousOn u (closure E ×ˢ Icc a b) :=
      huC.mono (Set.prod_mono hEco (Subset.rfl : Icc a b ⊆ Icc a b))
    obtain ⟨Pv,hPv2,hPv⟩ := exists_continuous_L2_path_of_continuousOn
      E hEopen hEbounded a b hab v hvCE
    obtain ⟨Pu,hPu2,hPu⟩ := exists_continuous_L2_path_of_continuousOn
      E hEopen hEbounded a b hab u huCE
    have hQsub : E ×ˢ Ioo a b ⊆ D ×ˢ Ioo a b :=
      Set.prod_mono (hsubset k) (Subset.rfl : Ioo a b ⊆ Ioo a b)
    refine ⟨Pv,Pu,hPv2, hPv, hPu,
      weak_solution_mono_source_box_union hQsub v hv,
      weak_solution_mono_source_box_union hQsub u hu⟩
  have hlatLimit (κ : ℝ) (hκ : 0 < κ) :
      ∃ K : ℕ, ∀ k ≥ K,
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)), ∀ t ∈ Icc a b,
          v (x,t) ≤ u (x,t)+κ := by
    obtain ⟨K,hK⟩ := exists_nat_gt (1/κ)
    refine ⟨K,?_⟩
    intro k hk x hx t ht
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hsmall : 1/((k:ℝ)+1) < κ := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+1)).2
      have hmul : (1:ℝ) < (K:ℝ)*κ := (div_lt_iff₀ hκ).mp hK
      nlinarith
    have herr := hlat k (ε k) (hεprops k).1 (hεprops k).2.2.1 x hx t ht
    linarith
  have hbotLimit (κ : ℝ) (hκ : 0 < κ) :
      ∃ ρδ : ℝ, 0 < ρδ ∧ ∀ δ : ℝ, 0 < δ → δ < ρδ →
        ∀ x ∈ closure D, v (x,a+δ) ≤ u (x,a+δ)+κ :=
    exists_artificial_bottom_error_threshold_box_union lo hi a b hab
      v u hvC huC hbd hκ
  have hordered (κ : ℝ) (hκ : 0 < κ) :
      ∃ K : ℕ, ∃ ρδ : ℝ, 0 < ρδ ∧ ρδ < (b-a)/2 ∧
        ∀ k ≥ K, ∀ δ : ℝ, 0 < δ → δ < ρδ →
          ∃ ρη : ℝ, 0 < ρη ∧
            ∀ η : ℝ, 0 < η → η < ρη →
              ∀ z ∈ closure (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) ×ˢ Icc (a+δ) (b-η),
                v z ≤ u z+κ := by
    obtain ⟨K,hK⟩ := exists_nat_gt (1/κ)
    obtain ⟨ρδ₀,hρδ₀,hbottom⟩ := hbotLimit κ hκ
    let ρδ := min ρδ₀ ((b-a)/4)
    have hρδ : 0 < ρδ := lt_min hρδ₀ (by linarith)
    have hρδsmall : ρδ < (b-a)/2 := by
      calc
        ρδ ≤ (b-a)/4 := min_le_right _ _
        _ < (b-a)/2 := by linarith
    refine ⟨K,ρδ,hρδ,hρδsmall,?_⟩
    intro k hk δ hδ hδρ
    let ρη := (b-a-δ)/2
    have hρη : 0 < ρη := by dsimp [ρη]; linarith
    refine ⟨ρη,hρη,?_⟩
    intro η hη hηρ z hz
    have hinterval : a+δ < b-η := by
      dsimp [ρη] at hηρ
      nlinarith
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hsmall : 1/((k:ℝ)+1) < κ := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+1)).2
      have hmul : (1:ℝ) < (K:ℝ)*κ := (div_lt_iff₀ hκ).mp hK
      nlinarith
    have hgeom := hgeomk k
    have hLat : ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)),
        ∀ t ∈ Icc a b, v (x,t) ≤ u (x,t)+1/((k:ℝ)+1) :=
      hlat k (ε k) (hεprops k).1 (hεprops k).2.2.1
    have hBot : ∀ x ∈ closure D, v (x,a+δ) ≤ u (x,a+δ)+κ :=
      hbottom δ hδ (lt_of_lt_of_le hδρ (min_le_left _ _))
    have hcmp := box_union_inner_dirichlet_order_with_errors hn p hp lo hi
      a b v u hvC huC hv hu (hεprops k).1
      ⟨ρgeom,(hεprops k).2.1,hgeom.1,hgeom.2.1⟩
      hδ hη hinterval hLat hBot
    have hcmpz := hcmp z hz
    have hmax : max (1/((k:ℝ)+1)) κ = κ := max_eq_right hsmall.le
    rw [hmax] at hcmpz
    exact hcmpz
  have horder : ∀ z ∈ closure D ×ˢ Icc a b, v z ≤ u z :=
    distinct_box_union_continuous_weak_order_source hn p hp lo hi hbox hfaces
      a b hab v u hvC huC hv hu hbd
  have hunique :
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z = u z) →
      ∀ z ∈ closure D ×ˢ Icc a b, v z = u z := by
    intro heq z hz
    have hforward := horder z hz
    have hbackward := distinct_box_union_continuous_weak_order_source
      hn p hp lo hi hbox hfaces a b hab u v huC hvC hu hv
      (fun w hw => (heq w hw).symm.le) z hz
    exact le_antisymm hforward hbackward
  refine ⟨ρgeom,hρgeom,ε,?_⟩
  refine ⟨?_,hεtendsto,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    have hEopen : IsOpen (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) := by
      change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun i => lo j i+ε k)
        (fun i => hi j i-ε k))
      exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
    have hEbounded : Bornology.IsBounded (PParabolic.Dirichlet.Internal.Comparison.distinctBoxUnionInner lo hi (ε k)) :=
      hDbdd.subset (hsubset k)
    refine ⟨(hεprops k).1,(hεprops k).2.1,hEopen,?_,hEbounded,
      hEbounded.isCompact_closure,hclosureSubset k⟩
    exact (hgeomk k).2.2
  · intro x hx
    exact hexhaust x hx
  · exact hboundaryNear
  · exact hpaths
  · exact hlatLimit
  · exact hbotLimit
  · exact hordered
  · exact horder
  · exact hunique

/-- Every Lipschitz graph has an explicit open exterior cone. The local
    coordinates and the cone are centered at the prescribed boundary point. -/
private theorem exists_exterior_cone_at_lipschitz_boundary {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : PParabolic.Analysis.HasLipschitzBoundary D)
    (x : PParabolic.Space n) (hx : x ∈ frontier D) :
    ∃ (r : ℝ) (e : PParabolic.HilbertVec n) (K : NNReal), 0 < r ∧ ‖e‖ = 1 ∧
      (∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        (inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) +
            (K:ℝ)*‖PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))‖ < 0 → y ∉ D)) ∧
      ∃ w : PParabolic.HilbertVec n, 0 < ‖w‖ ∧ ‖w‖ < r ∧
        inner ℝ e w + (K:ℝ)*‖PParabolic.Analysis.Internal.tangentialPart e w‖ < 0 := by
  obtain ⟨r,hr,e,he,K,g,hg,hg0,hgraph⟩ := hD x hx
  refine ⟨r,e,K,hr,he,?_⟩
  constructor
  · intro y hy hcone hyD
    have hstrict := (hgraph y hy).mp hyD
    have hLip := hg.dist_le_mul (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) 0
    rw [hg0, dist_zero_right] at hLip
    have hlow : -(K:ℝ)*‖PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))‖ ≤
        g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) := by
      have habs : |g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x)))| ≤
          (K:ℝ)*‖PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))‖ := by
        simpa [Real.dist_eq, Real.norm_eq_abs] using hLip
      nlinarith [abs_le.mp habs]
    have horder : inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) <
        g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) := by linarith
    exact (not_lt_of_ge horder.le) hstrict
  · refine ⟨-((r/2) : ℝ) • e,?_⟩
    have hhalf : 0 < r/2 := by linarith
    have hnorm : ‖-((r/2) : ℝ) • e‖ = r/2 := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_neg (show -(r/2) < 0 by linarith), he]
      ring
    refine ⟨by rw [hnorm]; exact hhalf, ?_, ?_⟩
    · rw [hnorm]
      linarith
    · have hinner : inner ℝ e (-((r/2) : ℝ) • e) = -(r/2) := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, he]
        ring
      have htangent : PParabolic.Analysis.Internal.tangentialPart e (-((r/2) : ℝ) • e) = 0 := by
        change (-((r/2) : ℝ) • e) -
          inner ℝ e (-((r/2) : ℝ) • e) • e = 0
        rw [hinner]
        simp [neg_smul]
      rw [htangent, hinner]
      simp
      linarith

/-- The certified finite box union satisfies the explicit exterior-cone
    condition at every boundary point. -/
private theorem exists_exterior_cone_at_distinct_box_union_boundary {n N : ℕ}
    (hn : 2 ≤ n) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (x : PParabolic.Space n) (hx : x ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :
    ∃ (r : ℝ) (e : PParabolic.HilbertVec n) (K : NNReal), 0 < r ∧ ‖e‖ = 1 ∧
      (∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        (inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) +
            (K:ℝ)*‖PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))‖ < 0 →
          y ∉ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) ∧
      ∃ w : PParabolic.HilbertVec n, 0 < ‖w‖ ∧ ‖w‖ < r ∧
        inner ℝ e w + (K:ℝ)*‖PParabolic.Analysis.Internal.tangentialPart e w‖ < 0 := by
  exact exists_exterior_cone_at_lipschitz_boundary _
    (PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn lo hi hbox hfaces) x hx

/-- The lateral barrier conditions at a boundary point, including the universal
    nonnegative cap. -/
abbrev _root_.PParabolic.Dirichlet.Internal.Comparison.BoxUnionLateralBarrierOutput {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (a d : ℝ) (x0 : PParabolic.Space n) (t0 : ℝ)
    (N : Set (PParabolic.Space n × ℝ)) (M : ℝ) : Prop :=
    ∃ (r : ℝ) (g : PParabolic.Space n → ℝ) (ell : PParabolic.FunctionSpaces.W1pFunction D p.q)
      (v : PParabolic.Space n → ℝ) (A L : ℝ),
      0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g ell ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl ell ∧
      v =ᵐ[MeasureTheory.volume.restrict D] ell.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧ v x0 = 0 ∧
      (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → 1 ≤ v x) ∧
      (∀ (a' d' c ε A' L' t0' : ℝ), a' < d' → 0 ≤ A' → 0 ≤ L' →
        L' ≤ A'^(p.val-1) →
        let upper := fun z : PParabolic.Space n × ℝ => c+ε+A'*v z.1+L'*|z.2-t0'|
        let lower := fun z : PParabolic.Space n × ℝ => c-ε-A'*v z.1-L'*|z.2-t0'|
        let G := fun z : PParabolic.Space n × ℝ => A' • PParabolic.HilbertVec.ofVec (ell.grad z.1)
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' upper G ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' lower (fun z => -G z) ∧
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a' d') upper ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a' d') lower ∧
        Filter.Tendsto upper (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c+ε)) ∧
        Filter.Tendsto lower (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c-ε))) ∧
      0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
      let B := fun z : PParabolic.Space n × ℝ => A*v z.1+L*|z.2-t0|
      ContinuousOn B (closure D ×ˢ Icc a d) ∧ B (x0,t0) = 0 ∧
      (∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z) ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
      (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N, M ≤ B z)

/-- The bottom barrier conditions at a boundary point, including a fixed-
    neighborhood cap. -/
abbrev _root_.PParabolic.Dirichlet.Internal.Comparison.BoxUnionBottomBarrierOutput {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a d : ℝ) (x0 : PParabolic.Space n)
    (N : Set (PParabolic.Space n × ℝ)) (M : ℝ) : Prop :=
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
      let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L
      Continuous B ∧ B (x0,a) = 0 ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
      (∀ z, a ≤ z.2 → 0 ≤ B z) ∧
      (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N, M ≤ B z)

/-- Pointwise barrier data on a component, with the bottom and lateral caps
    distinguished and the neighborhood fixed before the cap parameter. -/
abbrev _root_.PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt {n : ℕ} (p : PParabolic.Exponent)
    (C : Set (PParabolic.Space n)) (hC : IsOpen C) (hCb : Bornology.IsBounded C)
    (hCl : PParabolic.Analysis.HasLipschitzBoundary C) (a d : ℝ) (z : PParabolic.Space n × ℝ)
    (N : Set (PParabolic.Space n × ℝ)) (M : ℝ) : Prop :=
    (z.2 = a ∧ z.1 ∈ closure C ∧
      PParabolic.Dirichlet.Internal.Comparison.BoxUnionBottomBarrierOutput p C a d z.1 N M) ∨
    (z.1 ∈ frontier C ∧ z.2 ∈ Ioo a d ∧
      PParabolic.Dirichlet.Internal.Comparison.BoxUnionLateralBarrierOutput p C hC hCb hCl a d z.1 z.2 N M)

/-- Assuming the boundary cap condition `hcap`, there is a continuous
    nonnegative barrier on the closed cylinder that vanishes at the specified
    boundary point. -/
private theorem box_union_boundary_barrier_profile {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b d : ℝ) (hbd : b < d) (z : PParabolic.Space n × ℝ)
    (N : Set (PParabolic.Space n × ℝ)) (M : ℝ)
    (hcap : PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a d z N M) :
    ∃ B : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn B (closure D ×ˢ Icc a b) ∧ B z = 0 ∧
      (∀ w ∈ closure D ×ˢ Icc a b, 0 ≤ B w) := by
  classical
  rcases hcap with hbottom | hlateral
  · rcases hbottom with ⟨ht, hx, hdata⟩
    rcases hdata with ⟨K,L,hK,hL,hflux,hcont,hzero,hsup,hsub,hnonneg,hcap⟩
    let B : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p z.1 a K L
    refine ⟨B, hcont.continuousOn, ?_, ?_⟩
    · have hpair : z = (z.1,a) := by ext <;> simp [ht]
      rw [hpair]
      simpa [B] using hzero
    · intro w hw
      exact hnonneg w hw.2.1
  · rcases hlateral with ⟨hx, ht, hdata⟩
    rcases hdata with ⟨r,g,ell,v,A,L,hr,hg,hg01,hgnear,hgone,htrace,
      hpoisson,hvae,hvC,hvboundary,hvx0,hvnonneg,hvpos,hvcap,hstrict,
      hA0,hL0,hAL,hBcont,hBzero,hBnonneg,
      hBsup,hBsub,hBdom⟩
    let B : PParabolic.Space n × ℝ → ℝ := fun w => A*v w.1+L*|w.2-z.2|
    have hK : closure D ×ˢ Icc a b ⊆ closure D ×ˢ Icc a d :=
      Set.prod_mono subset_rfl (Icc_subset_Icc le_rfl hbd.le)
    refine ⟨B, hBcont.mono hK, ?_, ?_⟩
    · simpa [B] using hBzero
    · intro w hw
      exact hBnonneg w (hK hw)

/-- Connected Lipschitz-domain approximation family with the actual smooth
    lifts, the common old-top modulus, and the fixed-neighborhood source
    barrier sandwich for every boundary center and cap size. -/
private theorem exists_connected_dirichlet_family_with_source_barrier_sandwich
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : ℝ) (hab : a < b) :
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a b
    ∀ f : C(P,ℝ),
      ∃ (δ : ℝ), 0 < δ ∧ ∃
        (hext : a < b+δ) (hTop : b < b+δ)
        (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
        (e : PParabolic.Space n × ℝ → ℝ)
        (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (u : ℕ → PParabolic.Space n × ℝ → ℝ)
        (W : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ))
        (v : PParabolic.Space n × ℝ → ℝ),
        Continuous e ∧
        (∀ z : P, e z = f z) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t) = e (x,b)) ∧
        (∀ j, ∀ z ∈ closure D ×ˢ Icc a (b+δ),
          |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1)) ∧
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ)) ∧
        (∀ j, ContinuousOn (u j) K ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
          ∀ z ∈ P, u j z = (F j).toFun z) ∧
        (∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he hext (F j) 0 (W j)) ∧
        (∀ j (t : PParabolic.FunctionSpaces.Evolution.Time a b),
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => W j
              (⟨t.val,le_of_lt t.property.1,
                le_of_lt (lt_trans t.property.2 hTop)⟩ :
                  PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) x+
                (F j).toFun (x,t.val))) ∧
        Equicontinuous (fun j (z : K) => u j z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
          ∀ z ∈ K, |u i z-u j z| < ε) ∧
        ContinuousOn v K ∧
        TendstoUniformlyOn u v atTop K ∧
        (∀ z : P, v z = f z) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v ∧
        (∀ (z0 : PParabolic.Space n × ℝ) (hz0 : z0 ∈ P), ∀ ε : ℝ, 0 < ε →
          ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z0 ∧
            ∃ J : ℕ, ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
              PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a (b+δ) z0 N M ∧
              ContinuousOn B K ∧ B z0 = 0 ∧
              (∀ z ∈ K, 0 ≤ B z) ∧
              ∀ j ≥ J, ∀ z, z ∈ K → z ∈ N →
                (f ⟨z0,hz0⟩-ε-B z ≤ u j z ∧
                  u j z ≤ f ⟨z0,hz0⟩+ε+B z)) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ (s : Finset {z : PParabolic.Space n × ℝ // z ∈ P})
            (Nbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Set (PParabolic.Space n × ℝ))
            (Jbar : {z : PParabolic.Space n × ℝ // z ∈ P} → ℕ),
            P ⊆ ⋃ z ∈ s, Nbar z ∧
            (∃ J : ℕ, ∀ z ∈ s, Jbar z ≤ J) ∧
            ∀ z ∈ s, IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
              ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
                PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a (b+δ) z.val (Nbar z) M ∧
                ContinuousOn B K ∧ B z.val = 0 ∧ (∀ w ∈ K, 0 ≤ B w) ∧
                ∀ j ≥ Jbar z, ∀ w, w ∈ K → w ∈ Nbar z →
                  (f ⟨z.val,z.property⟩-ε-B w ≤ u j w ∧
                    u j w ≤ f ⟨z.val,z.property⟩+ε+B w)) := by
  dsimp only
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  intro f
  obtain ⟨δ,hδ,hext,hTop,he,e,F,u,W,v,heC,heP,heFrozen,hFpoint,hFuniform,
    huData,hLift,hSlices,hEqui,hCauchy,hvC,hvUniform,hvBoundary,hvWeak,
    hSandwich⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_connected_dirichlet_family_with_boundary_sandwich_source
      hn p hp hp2 D hD hDc hDb hDl a b hab f
  have hBar (z0 : PParabolic.Space n × ℝ) (hz0 : z0 ∈ P) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z0 ∧
        ∃ J : ℕ, ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
          PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a (b+δ) z0 N M ∧
          ContinuousOn B K ∧ B z0 = 0 ∧ (∀ z ∈ K, 0 ≤ B z) ∧
          ∀ j ≥ J, ∀ z, z ∈ K → z ∈ N →
            (f ⟨z0,hz0⟩-ε-B z ≤ u j z ∧
              u j z ≤ f ⟨z0,hz0⟩+ε+B z) := by
    have hhalf : 0 < ε/2 := by positivity
    obtain ⟨N,hNopen,hN,hlocal⟩ := hSandwich z0 hz0 (ε/2) hhalf
    obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
    have hcap0 := PParabolic.Dirichlet.Internal.Comparison.dirichlet_box_barriers_public_composition
      hn p hp hp2 D hD hDc hDb hDl a (b+δ) (lt_trans hab hTop)
    refine ⟨N,hNopen,hN,J,?_⟩
    intro M
    have hcap : PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a (b+δ) z0 N M := by
      rcases z0 with ⟨x0,t0⟩
      rcases hz0 with hbot | hlat
      · have ht : t0 = a := by simpa using hbot.2
        subst t0
        exact Or.inl ⟨rfl,hbot.1,hcap0.2 x0 hbot.1 N hN M⟩
      · by_cases hta : t0 = a
        · subst t0
          exact Or.inl ⟨rfl,frontier_subset_closure hlat.1,
            hcap0.2 x0 (frontier_subset_closure hlat.1) N hN M⟩
        · have htIcc : t0 ∈ Icc a b := hlat.2
          have hta' : a < t0 := lt_of_le_of_ne htIcc.1 (Ne.symm hta)
          have htd : t0 < b+δ := lt_of_le_of_lt htIcc.2 hTop
          exact Or.inr ⟨hlat.1,⟨hta',htd⟩,
            hcap0.1 x0 hlat.1 t0 ⟨hta',htd⟩ N hN M⟩
    obtain ⟨B,hBcont,hBzero,hBnonneg⟩ :=
      box_union_boundary_barrier_profile p D hD hDb hDl a b (b+δ) hTop
        z0 N M hcap
    refine ⟨B,hcap,hBcont,hBzero,hBnonneg,?_⟩
    intro j hj z hzK hzN
    have hjR : (J:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    have hmul : (2:ℝ) < (J:ℝ)*ε := (div_lt_iff₀ hε).mp hJ
    have hsmall : 1/((j:ℝ)+1) < ε/2 := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (j:ℝ)+1)).2
      nlinarith
    have hrough := hlocal j z hzK hzN
    have hclose : |u j z-f ⟨z0,hz0⟩| ≤ ε := by
      have hle : ε/2+1/((j:ℝ)+1) ≤ ε := by linarith
      exact hrough.trans hle
    have hplus : |u j z-f ⟨z0,hz0⟩| ≤ ε+B z := hclose.trans (by linarith [hBnonneg z hzK])
    have hbounds := abs_le.mp hplus
    constructor <;> linarith
  have hPcompact : IsCompact P := by
    have hDbdd : Bornology.IsBounded D := hDb
    have hfrontCompact : IsCompact (frontier D) :=
      hDbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    change IsCompact ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b))
    exact (hDbdd.isCompact_closure.prod isCompact_singleton).union
      (hfrontCompact.prod isCompact_Icc)
  have hCommon (ε : ℝ) (hε : 0 < ε) :
      ∃ (s : Finset {z : PParabolic.Space n × ℝ // z ∈ P})
        (Nbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Set (PParabolic.Space n × ℝ))
        (Jbar : {z : PParabolic.Space n × ℝ // z ∈ P} → ℕ),
        P ⊆ ⋃ z ∈ s, Nbar z ∧
        (∃ J : ℕ, ∀ z ∈ s, Jbar z ≤ J) ∧
        ∀ z ∈ s, IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
          ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
            PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a (b+δ) z.val (Nbar z) M ∧
            ContinuousOn B K ∧ B z.val = 0 ∧ (∀ w ∈ K, 0 ≤ B w) ∧
            ∀ j ≥ Jbar z, ∀ w, w ∈ K → w ∈ Nbar z →
              (f ⟨z.val,z.property⟩-ε-B w ≤ u j w ∧
                u j w ≤ f ⟨z.val,z.property⟩+ε+B w) := by
    classical
    let PT : Type := {z : PParabolic.Space n × ℝ // z ∈ P}
    have hpoint (z : PT) :
        ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z.val ∧
          ∃ J : ℕ, ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
            PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a (b+δ) z.val N M ∧
            ContinuousOn B K ∧ B z.val = 0 ∧ (∀ w ∈ K, 0 ≤ B w) ∧
            ∀ j ≥ J, ∀ w, w ∈ K → w ∈ N →
              (f ⟨z.val,z.property⟩-ε-B w ≤ u j w ∧
                u j w ≤ f ⟨z.val,z.property⟩+ε+B w) :=
      hBar z.val z.property ε hε
    let Nbar : PT → Set (PParabolic.Space n × ℝ) := fun z => Classical.choose (hpoint z)
    have hspec (z : PT) : IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
        ∃ J : ℕ, ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
          PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a (b+δ) z.val (Nbar z) M ∧
          ContinuousOn B K ∧ B z.val = 0 ∧ (∀ w ∈ K, 0 ≤ B w) ∧
          ∀ j ≥ J, ∀ w, w ∈ K → w ∈ Nbar z →
            (f ⟨z.val,z.property⟩-ε-B w ≤ u j w ∧
              u j w ≤ f ⟨z.val,z.property⟩+ε+B w) :=
      Classical.choose_spec (hpoint z)
    let Jbar : PT → ℕ := fun z => Classical.choose (hspec z).2.2
    have hJbar (z : PT) : ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
        PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a (b+δ) z.val (Nbar z) M ∧
        ContinuousOn B K ∧ B z.val = 0 ∧ (∀ w ∈ K, 0 ≤ B w) ∧
        ∀ j ≥ Jbar z, ∀ w, w ∈ K → w ∈ Nbar z →
          (f ⟨z.val,z.property⟩-ε-B w ≤ u j w ∧
            u j w ≤ f ⟨z.val,z.property⟩+ε+B w) :=
      Classical.choose_spec (hspec z).2.2
    have hfiniteBound : ∀ t : Finset PT, ∃ J : ℕ, ∀ z ∈ t, Jbar z ≤ J := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert z t hz ih =>
          obtain ⟨J,hJ⟩ := ih
          refine ⟨max J (Jbar z),?_⟩
          intro w hw
          rcases Finset.mem_insert.mp hw with hwz | hwt
          · subst w
            exact le_max_right _ _
          · exact (hJ w hwt).trans (le_max_left _ _)
    have hcover : P ⊆ ⋃ z : PT, Nbar z := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
      exact mem_of_mem_nhds (hspec ⟨x,hx⟩).2.1
    obtain ⟨s,hs⟩ := hPcompact.elim_finite_subcover Nbar
      (fun z => (hspec z).1) hcover
    have hJcommon := hfiniteBound s
    refine ⟨s,Nbar,Jbar,hs,hJcommon,?_⟩
    intro z hz
    refine ⟨(hspec z).1,(hspec z).2.1,?_⟩
    intro M
    exact hJbar z M
  refine ⟨δ,hδ,hext,hTop,he,e,F,u,W,v,heC,heP,heFrozen,hFpoint,hFuniform,
    huData,hLift,hSlices,hEqui,hCauchy,hvC,hvUniform,hvBoundary,hvWeak,?_,?_⟩
  · intro z0 hz0 ε hε
    exact hBar z0 hz0 ε hε
  · exact hCommon

/-- Component barrier compositions cover every parabolic-boundary point of
    the source box union. Each neighborhood is chosen before all cap sizes. -/
private theorem distinct_box_union_pointwise_barrier_source {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b d : ℝ) (hab : a < b) (hbd : b < d) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    ∃ (m : ℕ) (C : Fin m → Set (PParabolic.Space n)),
      D = ⋃ j, C j ∧
      (∃ hProps : ∀ j, (C j).Nonempty ∧ IsOpen (C j) ∧
          Bornology.IsBounded (C j) ∧ IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j),
        Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))) ∧
        ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
          ∃ j : Fin m,
            ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z ∧
              ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p (C j)
                (hProps j).2.1 (hProps j).2.2.1 (hProps j).2.2.2.2
                a d z N M) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hgeometry := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components_with_disjoint_closures
    hn lo hi hbox hfaces
  dsimp only [D] at hgeometry
  obtain ⟨m,C,hDunion,hProps,_hComponents,hPair⟩ := hgeometry
  have hDopen : IsOpen D := isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hclosure : closure D = ⋃ j, closure (C j) := by
    change closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = ⋃ j, closure (C j)
    rw [hDunion,closure_iUnion_of_finite]
  refine ⟨m,C,hDunion,hProps,hPair,?_⟩
  intro z hz
  let N0 : Set (PParabolic.Space n × ℝ) := Metric.ball z 1
  have hNopen : IsOpen N0 := Metric.isOpen_ball
  have hN : N0 ∈ 𝓝 z := Metric.ball_mem_nhds z (by norm_num)
  by_cases htime : z.2 = a
  · have hxclD : z.1 ∈ closure D := by
      rcases hz with hbottom | hlateral
      · exact hbottom.1
      · exact frontier_subset_closure hlateral.1
    rw [hclosure] at hxclD
    obtain ⟨j,hxclC⟩ := Set.mem_iUnion.mp hxclD
    have hbar := PParabolic.Dirichlet.Internal.Comparison.dirichlet_box_barriers_public_composition hn p hpLow hp2
      (C j) (hProps j).2.1 (hProps j).2.2.2.1
      (hProps j).2.2.1 (hProps j).2.2.2.2 a d (lt_trans hab hbd)
    have hzpair : z = (z.1,a) := by ext <;> simp [htime]
    have hNbottom : N0 ∈ 𝓝 (z.1,a) := by rw [← hzpair]; exact hN
    refine ⟨j,N0,hNopen,hN,?_⟩
    intro M
    left
    refine ⟨htime,hxclC,?_⟩
    exact hbar.2 z.1 hxclC N0 hNbottom M
  · have hxfrontD : z.1 ∈ frontier D := by
      rcases hz with hbottom | hlateral
      · have ht : z.2 = a := by simpa using hbottom.2
        exact False.elim (htime ht)
      · exact hlateral.1
    have htIcc : z.2 ∈ Icc a b := by
      rcases hz with hbottom | hlateral
      · have ht : z.2 = a := by simpa using hbottom.2
        exact False.elim (htime ht)
      · exact hlateral.2
    have hta : a < z.2 := lt_of_le_of_ne htIcc.1 (Ne.symm htime)
    have htd : z.2 < d := lt_of_le_of_lt htIcc.2 hbd
    have hxclD : z.1 ∈ closure D := frontier_subset_closure hxfrontD
    rw [hclosure] at hxclD
    obtain ⟨j,hxclC⟩ := Set.mem_iUnion.mp hxclD
    have hCopen : IsOpen (C j) := (hProps j).2.1
    have hxnotD : z.1 ∉ D := by
      rw [hDopen.frontier_eq] at hxfrontD
      exact hxfrontD.2
    have hxnotC : z.1 ∉ C j := by
      intro hxC
      have hxD : z.1 ∈ D := by
        change z.1 ∈ ⋃ k, PParabolic.Analysis.Comparison.spatialBox (lo k) (hi k)
        rw [hDunion]
        exact Set.mem_iUnion.mpr ⟨j,hxC⟩
      exact hxnotD hxD
    have hxfrontC : z.1 ∈ frontier (C j) := by
      rw [hCopen.frontier_eq]
      exact ⟨hxclC,hxnotC⟩
    have hbar := PParabolic.Dirichlet.Internal.Comparison.dirichlet_box_barriers_public_composition hn p hpLow hp2
      (C j) (hProps j).2.1 (hProps j).2.2.2.1
      (hProps j).2.2.1 (hProps j).2.2.2.2 a d (lt_trans hab hbd)
    refine ⟨j,N0,hNopen,hN,?_⟩
    intro M
    right
    refine ⟨hxfrontC,⟨hta,htd⟩,?_⟩
    exact hbar.1 z.1 hxfrontC z.2 ⟨hta,htd⟩ N0 hN M

/-- The compact parabolic boundary of the box union has a finite cover by
    neighborhoods with lateral and bottom barrier data. -/
private theorem exists_finite_distinct_box_union_barrier_cover_source {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b d : ℝ) (hab : a < b) (hbd : b < d) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∃ (m : ℕ) (C : Fin m → Set (PParabolic.Space n)),
      D = ⋃ j, C j ∧
      ∃ hProps : ∀ j, (C j).Nonempty ∧ IsOpen (C j) ∧
          Bornology.IsBounded (C j) ∧ IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j),
        Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))) ∧
        ∃ (s : Finset {z : PParabolic.Space n × ℝ // z ∈ P})
          (Nbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Set (PParabolic.Space n × ℝ))
          (jbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Fin m),
          P ⊆ ⋃ z ∈ s, Nbar z ∧
          ∀ z ∈ s, IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
            ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p (C (jbar z))
              (hProps (jbar z)).2.1 (hProps (jbar z)).2.2.1
              (hProps (jbar z)).2.2.2.2 a d z.val (Nbar z) M := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hDbdd : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hDopen : IsOpen D := isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hfrontCompact : IsCompact (frontier D) :=
    hDbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hPcompact : IsCompact P := by
    dsimp [P]
    exact (hDbdd.isCompact_closure.prod isCompact_singleton).union
      (hfrontCompact.prod isCompact_Icc)
  have hpoint := distinct_box_union_pointwise_barrier_source hn p hpLow hp2
    lo hi hbox hfaces a b d hab hbd
  dsimp only [D] at hpoint
  obtain ⟨m,C,hDunion,hProps,hPair,hpoint⟩ := hpoint
  let PT : Type := {z : PParabolic.Space n × ℝ // z ∈ P}
  have hpointPT : ∀ z : PT,
      ∃ j : Fin m, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z.val ∧
        ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p (C j)
          (hProps j).2.1 (hProps j).2.2.1 (hProps j).2.2.2.2 a d z.val N M := by
    intro z
    exact hpoint z.val z.property
  let jbar : PT → Fin m := fun z => Classical.choose (hpointPT z)
  let Nbar : PT → Set (PParabolic.Space n × ℝ) := fun z =>
    Classical.choose (Classical.choose_spec (hpointPT z))
  have hspec (z : PT) : IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
      ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p (C (jbar z))
        (hProps (jbar z)).2.1 (hProps (jbar z)).2.2.1
        (hProps (jbar z)).2.2.2.2 a d z.val (Nbar z) M :=
    Classical.choose_spec (Classical.choose_spec (hpointPT z))
  have hcover : P ⊆ ⋃ z : PT, Nbar z := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    exact mem_of_mem_nhds (hspec ⟨x,hx⟩).2.1
  obtain ⟨s,hs⟩ := hPcompact.elim_finite_subcover Nbar
    (fun z => (hspec z).1) hcover
  refine ⟨m,C,hDunion,hProps,hPair,s,Nbar,jbar,hs,?_⟩
  intro z hz
  exact hspec z

private theorem finite_disjoint_open_closure_intersection_source {n m : ℕ}
    (C : Fin m → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j))) (j : Fin m) :
    (⋃ i, C i) ∩ closure (C j) ⊆ C j := by
  rintro x ⟨hxD,hxj⟩
  obtain ⟨i,hxi⟩ := mem_iUnion.mp hxD
  by_cases hij : i = j
  · simpa [hij] using hxi
  · exact False.elim
      ((Set.disjoint_left.mp ((hdisjoint (Ne.symm hij)).closure_left (hopen i))) hxj hxi)

private theorem finite_disjoint_open_frontier_subset_source {n m : ℕ}
    (C : Fin m → Set (PParabolic.Space n)) (hopen : ∀ j, IsOpen (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j))) (j : Fin m) :
    frontier (C j) ⊆ frontier (⋃ i, C i) := by
  intro x hx
  rw [(hopen j).frontier_eq] at hx
  rw [(isOpen_iUnion hopen).frontier_eq]
  refine ⟨closure_mono (subset_iUnion C j) hx.1,?_⟩
  intro hxD
  exact hx.2 (finite_disjoint_open_closure_intersection_source
    C hopen hdisjoint j ⟨hxD,hx.1⟩)

/-- For finite unions, one componentwise smooth-lift family for the restricted
    data has the displayed fixed-neighborhood barrier sandwich and a finite cap
    cover of the union. -/
private theorem exists_distinct_box_union_barrier_family_source {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b d : ℝ) (hab : a < b) (hbd : b < d) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∃ (m : ℕ) (C : Fin m → Set (PParabolic.Space n)),
      D = ⋃ j, C j ∧
      ∃ hProps : ∀ j, (C j).Nonempty ∧ IsOpen (C j) ∧
          Bornology.IsBounded (C j) ∧ IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j),
        Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))) ∧
        (∃ (s : Finset {z : PParabolic.Space n × ℝ // z ∈ P})
          (Nbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Set (PParabolic.Space n × ℝ))
          (jbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Fin m),
          P ⊆ ⋃ z ∈ s, Nbar z ∧
          ∀ z ∈ s, IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
            ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p (C (jbar z))
              (hProps (jbar z)).2.1 (hProps (jbar z)).2.2.1
              (hProps (jbar z)).2.2.2.2 a d z.val (Nbar z) M) ∧
        (∃ hPj : ∀ j,
            let Pj := (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)
            Pj ⊆ P,
          ∀ f : ContinuousMap (↥P) ℝ,
            ∃ fj : (∀ j : Fin m,
                ContinuousMap (↥((closure (C j) ×ˢ {a}) ∪
                  (frontier (C j) ×ˢ Icc a b))) ℝ),
              (∀ (j : Fin m) (z : ↥((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b))),
                fj j z = f ⟨z.val,hPj j z.property⟩) ∧
              (∀ j : Fin m,
                  ∃ (δ : ℝ), 0 < δ ∧ ∃
                    (hext : a < b+δ) (hTop : b < b+δ)
                    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
                    (e : PParabolic.Space n × ℝ → ℝ)
                    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (C j) a (b+δ))
                    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
                    (W : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (C j) a (b+δ))
                    (v : PParabolic.Space n × ℝ → ℝ),
                    Continuous e ∧
                    (∀ z : ↥((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)), e z = (fj j) z) ∧
                    (∀ x ∈ closure (C j), ∀ t ∈ Icc b (b+δ), e (x,t) = e (x,b)) ∧
                    (∀ i : ℕ, ∀ z ∈ closure (C j) ×ˢ Icc a (b+δ),
                      |(F i).toFun z-e z| ≤ 1/((i:ℝ)+1)) ∧
                    TendstoUniformlyOn (fun i : ℕ => (F i).toFun) e atTop
                      (closure (C j) ×ˢ Icc a (b+δ)) ∧
                    (∀ i : ℕ, ContinuousOn (u i) (closure (C j) ×ˢ Icc a b) ∧
                      PParabolic.IsWeakSolution p ((C j) ×ˢ Ioo a (b+δ)) (u i) ∧
                      ∀ z ∈ (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b), u i z = (F i).toFun z) ∧
                    (∀ i : ℕ, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (hProps j).2.1 (hProps j).2.2.1 he hext (F i) 0 (W i)) ∧
                    (∀ i : ℕ, ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b),
                      (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
                        (fun x => W i
                          (⟨t.val,le_of_lt t.property.1,
                            le_of_lt (lt_trans t.property.2 hTop)⟩ :
                              PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) x + (F i).toFun (x,t.val))) ∧
                    Equicontinuous (fun i : ℕ => fun (z : ↥(closure (C j) ×ˢ Icc a b)) => u i z) ∧
                    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i₁ ≥ J, ∀ i₂ ≥ J,
                      ∀ z ∈ closure (C j) ×ˢ Icc a b, |u i₁ z-u i₂ z| < ε) ∧
                    ContinuousOn v (closure (C j) ×ˢ Icc a b) ∧
                    TendstoUniformlyOn u v atTop (closure (C j) ×ˢ Icc a b) ∧
                    (∀ z : ↥((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)), v z = (fj j) z) ∧
                    PParabolic.IsWeakSolution p ((C j) ×ˢ Ioo a b) v ∧
                    (∀ (z0 : PParabolic.Space n × ℝ) (hz0 : z0 ∈ (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)),
                      ∀ ε : ℝ, 0 < ε →
                        ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z0 ∧
                          ∃ J : ℕ, ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
                            PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p (C j) (hProps j).2.1 (hProps j).2.2.1 (hProps j).2.2.2.2 a (b+δ) z0 N M ∧
                            ContinuousOn B (closure (C j) ×ˢ Icc a b) ∧ B z0 = 0 ∧
                            (∀ z ∈ closure (C j) ×ˢ Icc a b, 0 ≤ B z) ∧
                      ∀ i ≥ J, ∀ z, z ∈ closure (C j) ×ˢ Icc a b → z ∈ N →
                              ((fj j) ⟨z0,hz0⟩-ε-B z ≤ u i z ∧
                                u i z ≤ (fj j) ⟨z0,hz0⟩+ε+B z)) ∧
                    (∀ ε : ℝ, 0 < ε →
                      ∃ (s : Finset {z : PParabolic.Space n × ℝ //
                          z ∈ (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)})
                        (Nbar : {z : PParabolic.Space n × ℝ //
                          z ∈ (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)} → Set (PParabolic.Space n × ℝ))
                        (Jbar : {z : PParabolic.Space n × ℝ //
                          z ∈ (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)} → ℕ),
                        (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b) ⊆
                          ⋃ z ∈ s, Nbar z ∧
                        (∃ J : ℕ, ∀ z ∈ s, Jbar z ≤ J) ∧
                        ∀ z ∈ s, IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
                          ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
                            PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p (C j) (hProps j).2.1 (hProps j).2.2.1 (hProps j).2.2.2.2 a (b+δ) z.val (Nbar z) M ∧
                            ContinuousOn B (closure (C j) ×ˢ Icc a b) ∧ B z.val = 0 ∧
                            (∀ w ∈ closure (C j) ×ˢ Icc a b, 0 ≤ B w) ∧
                            ∀ i ≥ Jbar z, ∀ w, w ∈ closure (C j) ×ˢ Icc a b → w ∈ Nbar z →
                              ((fj j) ⟨z.val,z.property⟩-ε-B w ≤ u i w ∧
                                u i w ≤ (fj j) ⟨z.val,z.property⟩+ε+B w))
)) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with ⟨h,_⟩ | h
    · exact h
    · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
      have hthreshold : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        apply (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
        nlinarith
      exact hthreshold.trans h
  have hp2 : p.val ≠ 2 := by
    rcases hp with ⟨_,h⟩ | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hcover := exists_finite_distinct_box_union_barrier_cover_source
    hn p hpLow hp2 lo hi hbox hfaces a b d hab hbd
  dsimp only [D,P] at hcover
  obtain ⟨m,C,hDunion,hProps,hPair,s,Nbar,jbar,hfinite,hspec⟩ := hcover
  have hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact (hPair hij).mono subset_closure subset_closure
  have hCsubD (j : Fin m) : C j ⊆ D := by
    have h : C j ⊆ ⋃ k, C k := subset_iUnion C j
    rw [← hDunion] at h
    simpa [D] using h
  have hfrontier (j : Fin m) : frontier (C j) ⊆ frontier D := by
    have h := finite_disjoint_open_frontier_subset_source C
      (fun k => (hProps k).2.1) hdisjoint j
    rw [← hDunion] at h
    simpa [D] using h
  have hPj (j : Fin m) :
      (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b) ⊆ P := by
    intro z hz
    rcases hz with hbot | hlat
    · exact Or.inl ⟨closure_mono (hCsubD j) hbot.1,hbot.2⟩
    · exact Or.inr ⟨hfrontier j hlat.1,hlat.2⟩
  refine ⟨m,C,hDunion,hProps,hPair,?_ ,?_⟩
  · exact ⟨s,Nbar,jbar,hfinite,hspec⟩
  · refine ⟨hPj,?_⟩
    intro f
    let Pj (j : Fin m) :=
      (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b)
    let fj : ∀ j, ContinuousMap (↥(Pj j)) ℝ := fun j =>
      ⟨fun z => f ⟨z.val,hPj j z.property⟩,
        f.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun z => hPj j z.property))⟩
    refine ⟨fj,?_ ,?_⟩
    · intro j z
      rfl
    · intro j
      simpa only [Pj] using
        (exists_connected_dirichlet_family_with_source_barrier_sandwich
          hn p hpLow hp2 (C j) (hProps j).2.1 (hProps j).2.2.2.1
          (hProps j).2.2.1 (hProps j).2.2.2.2 a b hab (fj j))


/-- Dirichlet existence and uniqueness on a finite union of coordinate boxes
with distinct faces. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.finite_distinct_box_union_dirichlet_source {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun k : Fin N × Bool =>
      if k.2 then hi k.1 i else lo k.1 i)) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    PParabolic.Analysis.HasLipschitzBoundary D ∧
    (∃ (M : ℕ) (C : Fin M → Set (PParabolic.Space n)), D = ⋃ j, C j ∧
      (∀ j, IsOpen (C j) ∧ Bornology.IsBounded (C j) ∧
        IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j)) ∧
      (∀ j, ∀ x ∈ C j, connectedComponentIn D x = C j) ∧
      Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j)))) ∧
    ∀ (a b : ℝ), a < b →
      let Q := D ×ˢ Ioo a b
      let K := closure D ×ˢ Icc a b
      let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
      (∀ f : C(P, ℝ), ∃ u : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn u K ∧ PParabolic.IsWeakSolution p Q u ∧
        (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), u z = f ⟨z, hz⟩) ∧
        ∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K →
          PParabolic.IsWeakSolution p Q v →
          (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), v z = f ⟨z, hz⟩) →
          ∀ z ∈ K, v z = u z) ∧
      (∀ u v : PParabolic.Space n × ℝ → ℝ, ContinuousOn u K → ContinuousOn v K →
        PParabolic.IsWeakSolution p Q u →
        PParabolic.IsWeakSolution p Q v →
        (∀ z ∈ P, u z ≤ v z) → ∀ z ∈ K, u z ≤ v z) := by
  exact PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_dirichlet_composition hn p hp lo hi hbox hfaces

/-- At a boundary point, every coordinate face equality has the same explicit
    inward sign orientation across the finite family of boxes. -/
private theorem distinct_box_union_boundary_common_direction {n N : ℕ} (hn : 2 ≤ n)
    (lo hi : Fin N → PParabolic.Space n)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (x : PParabolic.Space n) (_hx : x ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :
    ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
      ∀ j i, (x i = lo j i → 0 < e i) ∧ (x i = hi j i → e i < 0) :=
  PParabolic.Dirichlet.Internal.Comparison.distinct_box_faces_common_inward_unit hn lo hi hfaces x



/-- The closed inner coordinate box removed to form a rectangular annulus. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox {n : ℕ} (lo hi : PParabolic.Space n) : Set (PParabolic.Space n) :=
  {x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i}

/-- A rectangular annulus is an open coordinate box with a compact closed
    coordinate box removed. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n) : Set (PParabolic.Space n) :=
  PParabolic.Analysis.Comparison.spatialBox lo hi \ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox innerLo innerHi

/-- The inner annulus at thickness `ε`, obtained by shrinking the outer box and
enlarging the removed inner box. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n) (ε : ℝ) : Set (PParabolic.Space n) :=
  PParabolic.Analysis.Comparison.spatialBox (fun i => lo i + ε) (fun i => hi i - ε) \
    PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox (fun i => innerLo i - ε) (fun i => innerHi i + ε)

private theorem closed_coordinate_box_isClosed {n : ℕ} (lo hi : PParabolic.Space n) :
    IsClosed (PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox lo hi) := by
  change IsClosed {x : PParabolic.Space n | ∀ i, lo i ≤ x i ∧ x i ≤ hi i}
  simp only [ofPred_forall]
  exact isClosed_iInter (fun i =>
    (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const))

private theorem closure_spatialBox_eq_closedCoordinateBox {n : ℕ}
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i) :
    closure (PParabolic.Analysis.Comparison.spatialBox lo hi) = PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox lo hi := by
  apply le_antisymm
  · intro x hx
    exact PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds lo hi hx
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let θ : Fin n → ℝ := fun i => min (1/2) (ε / (2 * (1 + (hi i-lo i))))
    let mid : PParabolic.Space n := fun i => (lo i+hi i)/2
    let y : PParabolic.Space n := fun i => (1-θ i)*x i+θ i*mid i
    have hθ0 (i : Fin n) : 0 < θ i := by
      dsimp [θ]
      exact lt_min (by norm_num) (div_pos hε (by positivity [hbox i]))
    have hθ1 (i : Fin n) : θ i < 1 := by
      dsimp [θ]
      exact (min_le_left _ _).trans_lt (by norm_num)
    have hwidth (i : Fin n) : 0 < hi i-lo i := sub_pos.mpr (hbox i)
    have hmid (i : Fin n) : lo i < mid i ∧ mid i < hi i := by
      dsimp [mid]
      constructor <;> linarith [hbox i]
    have hy (i : Fin n) : lo i < y i ∧ y i < hi i := by
      have hxi := hx i
      have hl₀ : 0 ≤ (1-θ i)*(x i-lo i) :=
        mul_nonneg (by linarith [hθ1 i]) (sub_nonneg.mpr hxi.1)
      have hl₁ : 0 < θ i*(mid i-lo i) :=
        mul_pos (hθ0 i) (sub_pos.mpr (hmid i).1)
      have hu₀ : 0 ≤ (1-θ i)*(hi i-x i) :=
        mul_nonneg (by linarith [hθ1 i]) (sub_nonneg.mpr hxi.2)
      have hu₁ : 0 < θ i*(hi i-mid i) :=
        mul_pos (hθ0 i) (sub_pos.mpr (hmid i).2)
      constructor
      · have heq : y i-lo i = (1-θ i)*(x i-lo i)+θ i*(mid i-lo i) := by
          dsimp [y]
          ring
        linarith [heq,hl₀,hl₁]
      · have heq : hi i-y i = (1-θ i)*(hi i-x i)+θ i*(hi i-mid i) := by
          dsimp [y]
          ring
        linarith [heq,hu₀,hu₁]
    have hcoord (i : Fin n) : dist (x i) (y i) < ε := by
      have hmidbound : |x i-mid i| ≤ hi i-lo i := by
        rw [abs_le]
        constructor <;> dsimp [mid] <;> nlinarith [hx i]
      have hθwidth : θ i * (hi i-lo i) < ε := by
        have hθle : θ i ≤ ε / (2*(1+(hi i-lo i))) := by
          dsimp [θ]
          exact min_le_right _ _
        have hw := hwidth i
        have hden : 0 < 2*(1+(hi i-lo i)) := by positivity
        calc
          θ i * (hi i-lo i) ≤ (ε / (2*(1+(hi i-lo i)))) * (hi i-lo i) :=
            mul_le_mul_of_nonneg_right hθle hw.le
          _ < ε := by
            rw [div_mul_eq_mul_div]
            apply (div_lt_iff₀ hden).2
            nlinarith [hε, hw]
      have heq : x i-y i = θ i*(x i-mid i) := by
        dsimp [y]
        ring
      rw [Real.dist_eq, heq, abs_mul, abs_of_pos (hθ0 i)]
      exact (mul_le_mul_of_nonneg_left hmidbound (le_of_lt (hθ0 i))).trans_lt hθwidth
    refine ⟨y, ?_, ?_⟩
    · intro i
      exact hy i
    · rw [dist_pi_lt_iff hε]
      exact hcoord

theorem _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n) :
    IsOpen (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) := by
  change IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi \ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox innerLo innerHi)
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).inter
    (Wiener.Comparison.closed_coordinate_box_isClosed innerLo innerHi).isOpen_compl


private theorem spatialBox_hasLipschitzBoundary_source {n : ℕ}
    (hn : 2 ≤ n) (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i) :
    PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  let hlo : Fin 1 → PParabolic.Space n := fun _ => lo
  let hhi : Fin 1 → PParabolic.Space n := fun _ => hi
  have hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hhi q.1 i else hlo q.1 i) := by
    intro i q r hqr
    rcases q with ⟨q,qside⟩
    rcases r with ⟨r,rside⟩
    have hq : q = 0 := by omega
    have hr : r = 0 := by omega
    subst q
    subst r
    cases qside <;> cases rside
    · rfl
    · have heq : lo i = hi i := by simpa [hlo,hhi] using hqr
      exact False.elim ((ne_of_lt (hbox i)) heq)
    · have heq : hi i = lo i := by simpa [hlo,hhi] using hqr
      exact False.elim ((ne_of_gt (hbox i)) heq)
    · rfl
  have hsingle : (⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (hlo j) (hhi j)) = PParabolic.Analysis.Comparison.spatialBox lo hi := by
    ext x
    simp [hlo,hhi]
  rw [← hsingle]
  exact PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn hlo hhi (fun j i => hbox i) hfaces

private theorem lipschitzChart_transfer_local_eq {n : ℕ}
    {D E : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D)
    (x : PParabolic.Space n) (hxD : x ∈ frontier D)
    (V : Set (PParabolic.Space n)) (hV : IsOpen V) (hxV : x ∈ V)
    (hEq : ∀ y ∈ V, (y ∈ D ↔ y ∈ E)) :
    ∃ r : ℝ, 0 < r ∧ ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
      ∃ K : NNReal, ∃ g : PParabolic.HilbertVec n → ℝ,
        LipschitzWith K g ∧ g 0 = 0 ∧
          ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
            (y ∈ E ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) <
              inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by
  have hxD' := hxD
  rw [hDopen.frontier_eq] at hxD'
  obtain ⟨hxDcl,hxDnot⟩ := hxD'
  have ⟨rV,hrV,hrVsub⟩ := Metric.isOpen_iff.mp hV x hxV
  have hxEcl : x ∈ closure E := by
    rw [Metric.mem_closure_iff]
    intro ρ hρ
    let δ := min ρ rV
    have hδ : 0 < δ := lt_min hρ hrV
    obtain ⟨y,hyD,hxy⟩ := (Metric.mem_closure_iff.mp hxDcl) δ hδ
    have hxyV : dist x y < rV := lt_of_lt_of_le hxy (min_le_right _ _)
    have hxyρ : dist x y < ρ := lt_of_lt_of_le hxy (min_le_left _ _)
    have hyV : y ∈ V := hrVsub (by
      rw [Metric.mem_ball]
      simpa [dist_comm] using hxyV)
    exact ⟨y,(hEq y hyV).1 hyD,hxyρ⟩
  have hxEnot : x ∉ E := by
    intro hxE
    exact hxDnot ((hEq x hxV).2 hxE)
  obtain ⟨r,hr,e,he,K,g,hg,hg0,hgraph⟩ := hDlip x hxD
  obtain ⟨r',hr',hr'sub⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_euclidean_radius_subset hV hxV
  refine ⟨min r r',lt_min hr hr',e,he,K,g,hg,hg0,?_⟩
  intro y hy
  have hyV := hr'sub y (lt_of_lt_of_le hy (min_le_right _ _))
  exact (hEq y hyV).symm.trans
    (hgraph y (lt_of_lt_of_le hy (min_le_left _ _)))

private theorem closedCoordinateBox_subset_outerBox {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i) :
    PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox innerLo innerHi ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi := by
  intro x hx i
  exact ⟨lt_of_lt_of_le (hcontain i).1 (hx i).1,
    lt_of_le_of_lt (hx i).2 (hcontain i).2⟩

private theorem rectangularAnnulus_bounded {n : ℕ} (lo hi innerLo innerHi : PParabolic.Space n)
    (_hbox : ∀ i, lo i < hi i) :
    Bornology.IsBounded (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) := by
  apply (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset
  intro x hx
  exact subset_closure hx.1

private theorem rectangularAnnulus_frontier_cases {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n)
    (_houter : ∀ i, lo i < hi i) (_hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (x : PParabolic.Space n) (hx : x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi)) :
    x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ∨
      x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox innerLo innerHi) := by
  let O := PParabolic.Analysis.Comparison.spatialBox lo hi
  let C := PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox innerLo innerHi
  let G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
  have hOopen : IsOpen O := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hCclosed : IsClosed C := closed_coordinate_box_isClosed innerLo innerHi
  have hGopen : IsOpen G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi
  have hCsub : C ⊆ O := closedCoordinateBox_subset_outerBox lo hi innerLo innerHi hcontain
  have hx' := hx
  rw [hGopen.frontier_eq] at hx'
  rcases hx' with ⟨hxGcl,hxGnot⟩
  have hxOcl : x ∈ closure O := closure_mono (by
    intro y hy
    exact hy.1) hxGcl
  by_cases hxO : x ∈ O
  · have hxC : x ∈ C := by
      by_contra hxC
      exact hxGnot ⟨hxO,hxC⟩
    have hxCnotInt : x ∉ interior C := by
      intro hxInt
      obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxInt
      obtain ⟨y,hyG,hxy⟩ := (Metric.mem_closure_iff.mp hxGcl) ρ hρ
      have hyball : y ∈ Metric.ball x ρ := by
        rw [Metric.mem_ball]
        simpa [dist_comm] using hxy
      exact hyG.2 (interior_subset (hball hyball))
    right
    rw [hCclosed.frontier_eq]
    exact ⟨hxC,hxCnotInt⟩
  · left
    rw [hOopen.frontier_eq]
    exact ⟨hxOcl,hxO⟩

private theorem hasLipschitzBoundary_compl_closure {n : ℕ}
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) :
    PParabolic.Analysis.HasLipschitzBoundary (closure D)ᶜ := by
  have hEopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  intro x hxE
  have hxE' := hxE
  rw [hEopen.frontier_eq] at hxE'
  obtain ⟨hxEcl,hxEnot⟩ := hxE'
  have hxDcl : x ∈ closure D := by simpa using hxEnot
  have hxDnot : x ∉ D := by
    intro hxD
    obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hDopen x hxD
    obtain ⟨y,hyE,hxy⟩ := (Metric.mem_closure_iff.mp hxEcl) ρ hρ
    have hyD := hball (by
      rw [Metric.mem_ball]
      simpa [dist_comm] using hxy)
    exact hyE (subset_closure hyD)
  have hxD : x ∈ frontier D := by
    rw [hDopen.frontier_eq]
    exact ⟨hxDcl,hxDnot⟩
  obtain ⟨R,hR,e,he,K,g,hg,hg0,hgraph⟩ := hDlip x hxD
  let φ : PParabolic.Space n → ℝ := fun y =>
    inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) -
      g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x)))
  have hφ : Continuous φ := by
    dsimp [φ]
    have hinner : Continuous (fun y : PParabolic.Space n =>
        inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by fun_prop
    have htan : Continuous (fun y : PParabolic.Space n =>
        PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) := by
      change Continuous (fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (y-x) -
        inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) • e)
      fun_prop
    exact hinner.sub (hg.continuous.comp htan)
  have hψ : Continuous (fun y : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVec (y-x)‖) := by
    fun_prop
  refine ⟨R/2,by linarith, -e, by simpa [norm_neg] using he, K,
    fun z => -g z, hg.neg, by simp [hg0],?_⟩
  intro y hy
  let v : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec (y-x)
  let s : ℝ := inner ℝ e v
  let t : PParabolic.HilbertVec n := PParabolic.Analysis.Internal.tangentialPart e v
  have hnotclosure : s < g t → y ∉ closure D := by
    intro hsg hycl
    let V : Set (PParabolic.Space n) := {z | ‖PParabolic.HilbertVec.ofVec (z-x)‖ < R} ∩ {z | φ z < 0}
    have hV : IsOpen V := (isOpen_lt hψ continuous_const).inter
      (isOpen_lt hφ continuous_const)
    have hyV : y ∈ V := by
      constructor
      · exact lt_trans hy (by linarith [hR])
      · have hsg' : inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) <
            g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) := by
          simpa [s,t,v] using hsg
        change inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) -
          g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < 0
        exact sub_neg.mpr hsg'
    obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hV y hyV
    obtain ⟨z,hzD,hyz⟩ := (Metric.mem_closure_iff.mp hycl) ρ hρ
    have hzV : z ∈ V := hball (by
      rw [Metric.mem_ball]
      simpa [dist_comm] using hyz)
    have hzgraph := (hgraph z hzV.1).mp hzD
    have hzphi : inner ℝ e (PParabolic.HilbertVec.ofVec (z-x)) -
        g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (z-x))) < 0 := hzV.2
    linarith
  have hclosure : g t ≤ s → y ∈ closure D := by
    intro hgs
    rw [Metric.mem_closure_iff]
    intro ρ hρ
    let τ : ℝ := min (ρ/2) (R/4)
    have hτ : 0 < τ := by
      dsimp [τ]
      exact lt_min (by linarith) (by linarith [hR])
    have hτρ : τ ≤ ρ/2 := le_trans (min_le_left _ _) le_rfl
    have hτR : τ ≤ R/4 := min_le_right _ _
    let z : PParabolic.Space n := fun i => y i + τ*e i
    have hvec : PParabolic.HilbertVec.ofVec (z-x) = v + τ • e := by
      apply PiLp.ext
      intro i
      change z i-x i = v i+τ*e i
      simp [z,v]
      ring
    have hnorm : ‖PParabolic.HilbertVec.ofVec (z-x)‖ < R := by
      rw [hvec]
      calc
        ‖v+τ • e‖ ≤ ‖v‖ + ‖τ • e‖ := norm_add_le _ _
        _ = ‖v‖ + τ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, he]; ring
        _ < R := by
          calc
            ‖v‖ + τ < R/2 + R/4 := add_lt_add_of_lt_of_le hy hτR
            _ < R := by linarith [hR]
    have ht : PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (z-x)) = t := by
      rw [hvec]
      change v+τ • e-inner ℝ e (v+τ • e) • e = v-inner ℝ e v • e
      rw [inner_add_right,inner_smul_right]
      have hee : inner ℝ e e = 1 := by
        rw [real_inner_self_eq_norm_sq,he]
        norm_num
      rw [hee]
      module
    have hs : inner ℝ e (PParabolic.HilbertVec.ofVec (z-x)) = s+τ := by
      rw [hvec]
      rw [inner_add_right,inner_smul_right]
      have hee : inner ℝ e e = 1 := by
        rw [real_inner_self_eq_norm_sq,he]
        norm_num
      rw [hee]
      simp [s]
    have hzD : z ∈ D := (hgraph z hnorm).mpr (by rw [ht,hs]; linarith)
    refine ⟨z,hzD,?_⟩
    rw [dist_pi_lt_iff hρ]
    intro i
    have hcoordSq : e i ^ 2 ≤ ‖e‖ ^ 2 := by
      calc
        e i ^ 2 ≤ ∑ j ∈ Finset.univ, e j ^ 2 :=
          Finset.single_le_sum (fun j hj => sq_nonneg (e j)) (Finset.mem_univ i)
        _ = ‖e‖ ^ 2 := by simpa using (PParabolic.HilbertVec.norm_sq_eq_sum_sq e).symm
    have hcoordAbs : |e i| ≤ 1 := by
      rw [he] at hcoordSq
      by_contra hnot
      have hlt : 1 < |e i| := lt_of_not_ge hnot
      have hprod : 0 < (|e i|-1)*(|e i|+1) :=
        mul_pos (sub_pos.mpr hlt) (by positivity)
      have hsqabs : (|e i|)^2 = (e i)^2 := sq_abs _
      nlinarith [hcoordSq,hprod,hsqabs]
    have hdi : dist (y i) (z i) < ρ := by
      rw [Real.dist_eq]
      have heq : y i-z i = -(τ*e i) := by dsimp [z]; ring
      rw [heq,abs_neg,abs_mul,abs_of_pos hτ]
      calc
        τ*|e i| ≤ τ*1 := mul_le_mul_of_nonneg_left hcoordAbs hτ.le
        _ = τ := mul_one _
        _ ≤ ρ/2 := hτρ
        _ < ρ := by linarith
    exact hdi
  have hyE : y ∈ (closure D)ᶜ ↔ s < g t := by
    constructor
    · intro hyE
      by_contra hnot
      exact hyE (hclosure (le_of_not_gt hnot))
    · exact hnotclosure
  have htneg : PParabolic.Analysis.Internal.tangentialPart (-e) (PParabolic.HilbertVec.ofVec (y-x)) = t := by
    change PParabolic.HilbertVec.ofVec (y-x) -
      inner ℝ (-e) (PParabolic.HilbertVec.ofVec (y-x)) • (-e) =
      PParabolic.HilbertVec.ofVec (y-x) -
        inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) • e
    rw [inner_neg_left]
    module
  have hsneg : inner ℝ (-e) (PParabolic.HilbertVec.ofVec (y-x)) = -s := by
    change inner ℝ (-e) (PParabolic.HilbertVec.ofVec (y-x)) =
      -inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
    rw [inner_neg_left]
  rw [htneg,hsneg]
  rw [hyE]
  constructor <;> intro h <;> linarith


/-- A rectangular annulus has Lipschitz graph boundary at both the outer
    convex corners and the inner reentrant corners. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary {n : ℕ}
    (hn : 2 ≤ n) (lo hi innerLo innerHi : PParabolic.Space n)
    (houter : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i) :
    PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) := by
  let O := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H := PParabolic.Analysis.Comparison.spatialBox innerLo innerHi
  let C := PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox innerLo innerHi
  let G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
  have hOopen : IsOpen O := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hHopen : IsOpen H := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen innerLo innerHi
  have hCclosed : IsClosed C := Wiener.Comparison.closed_coordinate_box_isClosed innerLo innerHi
  have hGopen : IsOpen G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi
  have hCeq : closure H = C :=
    Wiener.Comparison.closure_spatialBox_eq_closedCoordinateBox innerLo innerHi hinner
  have hCsub : C ⊆ O := Wiener.Comparison.closedCoordinateBox_subset_outerBox lo hi innerLo innerHi hcontain
  have hOlip : PParabolic.Analysis.HasLipschitzBoundary O := Wiener.Comparison.spatialBox_hasLipschitzBoundary_source hn lo hi houter
  have hHlip : PParabolic.Analysis.HasLipschitzBoundary H :=
    Wiener.Comparison.spatialBox_hasLipschitzBoundary_source hn innerLo innerHi hinner
  have hCliplip : PParabolic.Analysis.HasLipschitzBoundary Cᶜ := by
    rw [← hCeq]
    exact Wiener.Comparison.hasLipschitzBoundary_compl_closure hHopen hHlip
  intro x hxG
  rcases Wiener.Comparison.rectangularAnnulus_frontier_cases lo hi innerLo innerHi houter hinner hcontain
      x hxG with hxOuter | hxInner
  · have hxCnot : x ∉ C := by
      intro hxC
      have hxO' : x ∈ O := hCsub hxC
      have hxO'front := hxOuter
      rw [hOopen.frontier_eq] at hxO'front
      exact hxO'front.2 hxO'
    let V := Cᶜ
    have hV : IsOpen V := hCclosed.isOpen_compl
    have hxV : x ∈ V := hxCnot
    have hEq : ∀ y ∈ V, (y ∈ O ↔ y ∈ G) := by
      intro y hy
      constructor
      · exact fun hyO => ⟨hyO,hy⟩
      · exact fun hyG => hyG.1
    exact Wiener.Comparison.lipschitzChart_transfer_local_eq hOopen hOlip x hxOuter V hV hxV hEq
  · have hxCfront := hxInner
    rw [hCclosed.frontier_eq] at hxCfront
    have hxC : x ∈ C := hxCfront.1
    have hxCnotInt : x ∉ interior C := hxCfront.2
    have hHsub : H ⊆ C := by
      intro y hy i
      exact ⟨(hy i).1.le,(hy i).2.le⟩
    have hHintSub : H ⊆ interior C := by
      intro y hy
      apply (mem_interior_iff_mem_nhds).2
      exact Filter.mem_of_superset (hHopen.mem_nhds hy) hHsub
    have hxHnot : x ∉ H := by
      intro hxH
      exact hxCnotInt (hHintSub hxH)
    have hxHcl : x ∈ closure H := by rw [hCeq]; exact hxC
    have hxHfront : x ∈ frontier H := by
      rw [hHopen.frontier_eq]
      exact ⟨hxHcl,hxHnot⟩
    have hxExt : x ∈ frontier Cᶜ := by simpa [frontier_compl] using hxInner
    let V := O
    have hxV : x ∈ V := hCsub hxC
    have hEq : ∀ y ∈ V, (y ∈ Cᶜ ↔ y ∈ G) := by
      intro y hyO
      constructor
      · intro hyC
        exact ⟨hyO,hyC⟩
      · exact fun hyG => hyG.2
    exact Wiener.Comparison.lipschitzChart_transfer_local_eq hCclosed.isOpen_compl hCliplip
      x hxExt V hOopen hxV hEq


/-- The open rectangular wall corresponding to one inner or outer face. -/
def _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower {n : ℕ}
    (lo _hi _innerLo innerHi : PParabolic.Space n) (q : Fin n × Bool) (i : Fin n) : ℝ :=
  if i = q.1 then if q.2 then innerHi i else lo i else lo i

def _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper {n : ℕ}
    (_lo hi innerLo _innerHi : PParabolic.Space n) (q : Fin n × Bool) (i : Fin n) : ℝ :=
  if i = q.1 then if q.2 then hi i else innerLo i else hi i

@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n) (q : Fin n × Bool) : Set (PParabolic.Space n) :=
  PParabolic.Analysis.Comparison.spatialBox (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower lo hi innerLo innerHi q)
    (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper lo hi innerLo innerHi q)

private theorem spatialBox_isConnected_box1c {n : ℕ} (lo hi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) : IsConnected (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  have hne : (PParabolic.Analysis.Comparison.spatialBox lo hi).Nonempty := by
    refine ⟨fun i => (lo i + hi i) / 2, ?_⟩
    intro i
    exact ⟨left_lt_add_div_two.mpr (hbox i), add_div_two_lt_right.mpr (hbox i)⟩
  have hpre : IsPreconnected (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
    have hh := isPreconnected_univ_pi
      (s := fun i : Fin n => Ioo (lo i) (hi i)) (fun _ => isPreconnected_Ioo)
    convert hh using 1
    ext y
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  exact ⟨hne, hpre⟩

private theorem rectangular_annulus_wall_subset {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n)
    (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (q : Fin n × Bool) :
    PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q ⊆
      PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi := by
  intro x hx
  change ∀ i, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower lo hi innerLo innerHi q i < x i ∧
    x i < PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper lo hi innerLo innerHi q i at hx
  have houter : x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi := by
    intro i
    by_cases hqi : i = q.1
    · subst i
      by_cases hs : q.2 = true
      · have hface := hx q.1
        simp [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hs] at hface
        exact ⟨by linarith [hcontain q.1, hinner q.1, hface.1], hface.2⟩
      · have hface := hx q.1
        simp [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hs] at hface
        exact ⟨hface.1, by linarith [hface.2, hinner q.1, (hcontain q.1).2]⟩
    · simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hqi] using hx i
  refine ⟨houter, ?_⟩
  intro hxC
  have hxCi := hxC q.1
  by_cases hs : q.2 = true
  · have hface := hx q.1
    simp [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hs] at hface
    exact (not_le_of_gt hface.1) (hxC q.1).2
  · have hface := hx q.1
    simp [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hs] at hface
    exact (not_le_of_gt hface.2) (hxC q.1).1

private theorem rectangular_annulus_eq_wall_iUnion {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n)
    (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i) :
    PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi =
      ⋃ q : Fin n × Bool, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q := by
  ext x
  constructor
  · intro hx
    have hbad : ∃ i : Fin n, x i < innerLo i ∨ innerHi i < x i := by
      by_contra hno
      have hbounds : ∀ i, innerLo i ≤ x i ∧ x i ≤ innerHi i := by
        intro i
        have hnoi : ¬ (x i < innerLo i ∨ innerHi i < x i) := fun hi => hno ⟨i,hi⟩
        exact ⟨le_of_not_gt (fun hlt => hnoi (Or.inl hlt)),
          le_of_not_gt (fun hgt => hnoi (Or.inr hgt))⟩
      exact hx.2 hbounds
    obtain ⟨i,hi⟩ := hbad
    rcases hi with hlo | hhi
    · refine Set.mem_iUnion.mpr ⟨(i,false), ?_⟩
      change ∀ k, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower lo hi innerLo innerHi (i,false) k < x k ∧
        x k < PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper lo hi innerLo innerHi (i,false) k
      intro k
      by_cases hk : k = i
      · subst k
        simp [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper]
        exact ⟨(hx.1 i).1,hlo⟩
      · simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hk] using hx.1 k
    · refine Set.mem_iUnion.mpr ⟨(i,true), ?_⟩
      change ∀ k, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower lo hi innerLo innerHi (i,true) k < x k ∧
        x k < PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper lo hi innerLo innerHi (i,true) k
      intro k
      by_cases hk : k = i
      · subst k
        simp [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper]
        exact ⟨hhi,(hx.1 i).2⟩
      · simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hk] using hx.1 k
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨q,hq⟩
    exact rectangular_annulus_wall_subset lo hi innerLo innerHi hinner hcontain q hq

private def annulusFaceMidpoint {n : ℕ} (lo hi innerLo innerHi : PParabolic.Space n)
    (q : Fin n × Bool) (i : Fin n) : ℝ :=
  if q.2 then (innerHi i + hi i) / 2 else (lo i + innerLo i) / 2

private def annulusOverlapPoint {n : ℕ} (lo hi innerLo innerHi : PParabolic.Space n)
    (q r : Fin n × Bool) (i : Fin n) : ℝ :=
  if i = q.1 then annulusFaceMidpoint lo hi innerLo innerHi q i
  else if i = r.1 then annulusFaceMidpoint lo hi innerLo innerHi r i
  else (lo i + hi i) / 2

private theorem rectangular_annulus_walls_intersect_of_axis_ne {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (q r : Fin n × Bool) (hqr : q.1 ≠ r.1) :
    ∃ x, x ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q ∧
      x ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi r := by
  let x : PParabolic.Space n := annulusOverlapPoint lo hi innerLo innerHi q r
  have hface (s : Fin n × Bool) (i : Fin n) :
      (if s.2 then innerHi i else lo i) < annulusFaceMidpoint lo hi innerLo innerHi s i ∧
      annulusFaceMidpoint lo hi innerLo innerHi s i < (if s.2 then hi i else innerLo i) := by
    unfold annulusFaceMidpoint
    by_cases hs : s.2
    · simp only [if_pos hs]
      constructor <;> linarith [hcontain i]
    · simp only [if_neg hs]
      constructor <;> linarith [hcontain i]
  have houterFace (s : Fin n × Bool) (i : Fin n) :
      lo i < annulusFaceMidpoint lo hi innerLo innerHi s i ∧
      annulusFaceMidpoint lo hi innerLo innerHi s i < hi i := by
    have hf := hface s i
    by_cases hs : s.2 = true
    · simp [hs] at hf
      exact ⟨lt_trans (lt_trans (hcontain i).1 (hinner i)) hf.1, hf.2⟩
    · simp [hs] at hf
      exact ⟨hf.1, lt_trans (lt_trans hf.2 (hinner i)) (hcontain i).2⟩
  have hout (i : Fin n) : lo i < (lo i + hi i)/2 ∧ (lo i + hi i)/2 < hi i := by
    constructor <;> linarith [hbox i]
  refine ⟨x, ?_, ?_⟩
  · change ∀ i, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower lo hi innerLo innerHi q i < x i ∧
      x i < PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper lo hi innerLo innerHi q i
    intro i
    by_cases hiq : i = q.1
    · subst i
      have hxq : x q.1 = annulusFaceMidpoint lo hi innerLo innerHi q q.1 := by
        simp [x, annulusOverlapPoint]
      rw [hxq]
      simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper] using hface q q.1
    · by_cases hir : i = r.1
      · subst i
        have hnot : r.1 ≠ q.1 := Ne.symm hqr
        have hxr : x r.1 = annulusFaceMidpoint lo hi innerLo innerHi r r.1 := by
          simp [x, annulusOverlapPoint, hnot]
        rw [hxr]
        simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hnot] using
          houterFace r r.1
      · have hxi : x i = (lo i + hi i) / 2 := by
          simp [x, annulusOverlapPoint, hiq, hir]
        rw [hxi]
        simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hiq] using hout i
  · change ∀ i, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower lo hi innerLo innerHi r i < x i ∧
      x i < PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper lo hi innerLo innerHi r i
    intro i
    by_cases hir : i = r.1
    · subst i
      have hxr : x r.1 = annulusFaceMidpoint lo hi innerLo innerHi r r.1 := by
        simp [x, annulusOverlapPoint, Ne.symm hqr]
      rw [hxr]
      simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper] using hface r r.1
    · by_cases hiq : i = q.1
      · subst i
        have hnot : q.1 ≠ r.1 := hqr
        have hxq : x q.1 = annulusFaceMidpoint lo hi innerLo innerHi q q.1 := by
          simp [x, annulusOverlapPoint]
        rw [hxq]
        simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hnot] using
          houterFace q q.1
      · have hxi : x i = (lo i + hi i) / 2 := by
          simp [x, annulusOverlapPoint, hir, hiq]
        rw [hxi]
        simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hir] using hout i


private theorem rectangular_annulus_wall_connected {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (q : Fin n × Bool) :
    IsConnected (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q) := by
  apply spatialBox_isConnected_box1c
  intro i
  by_cases hqi : i = q.1
  · subst i
    by_cases hs : q.2 = true
    · simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hs] using (hcontain q.1).2
    · simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hs] using (hcontain q.1).1
  · simpa [PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallLower, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWallUpper, hqi] using hbox i

/-- The annulus is connected: its open face slabs form a connected wall cover. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isConnected {n : ℕ}
    (hn : 2 ≤ n) (lo hi innerLo innerHi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i) :
    IsConnected (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) := by
  classical
  let Q := Fin n × Bool
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let q0 : Q := (i0,false)
  let qbad : Q := (i0,true)
  let base := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q0
  let others : Finset Q := Finset.univ.erase qbad
  let U (s : Finset Q) : Set (PParabolic.Space n) := base ∪ ⋃ q ∈ s, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q
  have hbase : IsConnected base := Wiener.Comparison.rectangular_annulus_wall_connected lo hi innerLo innerHi hbox hcontain q0
  have hpre : ∀ s : Finset Q, s ⊆ others → IsPreconnected (U s) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa [U] using hbase.2
    | @insert q s hq ih =>
        have hqO : q ∈ others := hs (by simp [hq])
        have hsO : s ⊆ others := by intro r hr; exact hs (Finset.mem_insert_of_mem hr)
        have hOld : IsPreconnected (U s) := ih hsO
        have hhit : ∃ x, x ∈ base ∧ x ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q := by
          by_cases haxis : q.1 ≠ i0
          · obtain ⟨x,hxq,hxbase⟩ := Wiener.Comparison.rectangular_annulus_walls_intersect_of_axis_ne
              lo hi innerLo innerHi hbox hinner hcontain q q0 (by simpa [q0] using haxis)
            exact ⟨x,hxbase,hxq⟩
          · have haxis' : q.1 = i0 := not_not.mp haxis
            have hside : q.2 = false := by
              by_contra hnot
              have ht : q.2 = true := Bool.eq_true_of_not_eq_false hnot
              have hqeq : q = qbad := by ext <;> simp [qbad,haxis',ht]
              exact (Finset.mem_erase.mp hqO).1 hqeq
            have hqeq : q = q0 := by ext <;> simp [q0,haxis',hside]
            subst q
            obtain ⟨x,hx⟩ := hbase.1
            exact ⟨x,hx,hx⟩
        obtain ⟨x,hxbase,hxq⟩ := hhit
        have hqpre := Wiener.Comparison.rectangular_annulus_wall_connected lo hi innerLo innerHi hbox hcontain q
        have hUeq : U (insert q s) = U s ∪ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q := by
          ext x
          simp only [U, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro (hxbase | ⟨r,hr,hrx⟩)
            · exact Or.inl (Or.inl hxbase)
            · have hr' : r ∈ insert q s := by simpa using hr
              rcases Finset.mem_insert.mp hr' with heq | hrs
              · subst r
                exact Or.inr hrx
              · exact Or.inl (Or.inr ⟨r,hrs,hrx⟩)
          · rintro ((hxbase | ⟨r,hrs,hrx⟩) | hrx)
            · exact Or.inl hxbase
            · exact Or.inr ⟨r, Finset.mem_insert_of_mem hrs, hrx⟩
            · exact Or.inr ⟨q,Finset.mem_insert_self _ _,hrx⟩
        rw [hUeq]
        exact hOld.union x (Or.inl hxbase) hxq hqpre.2
  have hpreOthers : IsPreconnected (U others) := hpre others (by intro q hq; exact hq)
  let q1 : Q := (i1, false)
  have hq1axis : q1.1 ≠ qbad.1 := by
    intro h
    have hv : i1.val = i0.val := congrArg Fin.val h
    simp [i1, i0] at hv
  have hq1ne : q1 ≠ qbad := by
    intro heq
    exact hq1axis (congrArg Prod.fst heq)
  have hq1 : q1 ∈ others := Finset.mem_erase.mpr ⟨hq1ne, Finset.mem_univ _⟩
  have hbridge := Wiener.Comparison.rectangular_annulus_walls_intersect_of_axis_ne lo hi innerLo innerHi
    hbox hinner hcontain q1 qbad hq1axis
  obtain ⟨x,hx1,hxbad⟩ := hbridge
  have hxU : x ∈ U others := by right; exact Set.mem_iUnion.mpr ⟨q1, Set.mem_iUnion.mpr ⟨hq1,hx1⟩⟩
  have hbadpre := Wiener.Comparison.rectangular_annulus_wall_connected lo hi innerLo innerHi hbox hcontain qbad
  have hpreAll : IsPreconnected (U others ∪ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi qbad) :=
    hpreOthers.union x hxU hxbad hbadpre.2
  have hUeq : U others ∪ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi qbad =
      ⋃ q : Q, PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusWall lo hi innerLo innerHi q := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · rcases hx with hx | hx
        · exact Set.mem_iUnion.mpr ⟨q0, hx⟩
        · rcases Set.mem_iUnion.mp hx with ⟨q,hq⟩
          rcases Set.mem_iUnion.mp hq with ⟨hqmem,hqx⟩
          exact Set.mem_iUnion.mpr ⟨q,hqx⟩
      · exact Set.mem_iUnion.mpr ⟨qbad,hx⟩
    · intro hx
      obtain ⟨q,hqx⟩ := Set.mem_iUnion.mp hx
      by_cases hq : q = qbad
      · exact Or.inr (by simpa [hq] using hqx)
      · left
        right
        exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hq,Finset.mem_univ _⟩, hqx⟩⟩
  have hGpre : IsPreconnected (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) := by
    rw [Wiener.Comparison.rectangular_annulus_eq_wall_iUnion lo hi innerLo innerHi hinner hcontain, ← hUeq]
    exact hpreAll
  have hne : (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi).Nonempty := by
    obtain ⟨x,hx⟩ := hbase.1
    exact ⟨x,Wiener.Comparison.rectangular_annulus_wall_subset lo hi innerLo innerHi hinner hcontain q0 hx⟩
  exact ⟨hne,hGpre⟩

theorem _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n) :
    Bornology.IsBounded (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) := by
  apply (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset
  intro x hx
  exact subset_closure hx.1

/-- The prescribed annular exhaustion is nested as the collar thickness
    increases. -/
private theorem rectangular_annulus_inner_antitone {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε₂ ⊆
      PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε₁ := by
  intro x hx
  change x ∈ PParabolic.Analysis.Comparison.spatialBox (fun i => lo i+ε₂) (fun i => hi i-ε₂) ∧
    x ∉ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox (fun i => innerLo i-ε₂) (fun i => innerHi i+ε₂) at hx
  change x ∈ PParabolic.Analysis.Comparison.spatialBox (fun i => lo i+ε₁) (fun i => hi i-ε₁) ∧
    x ∉ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox (fun i => innerLo i-ε₁) (fun i => innerHi i+ε₁)
  refine ⟨?_,?_⟩
  · intro i
    constructor <;> have hi' := hx.1 i <;> dsimp at * <;> linarith
  · intro hbox
    apply hx.2
    intro i
    have h := hbox i
    constructor <;> dsimp at * <;> linarith

/-- Every point of the annulus belongs to all sufficiently thin prescribed
    annular collars. -/
private theorem exists_positive_rectangularAnnulus_inner_radius {n : ℕ}
    (lo hi innerLo innerHi x : PParabolic.Space n)
    (hx : x ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε < ρ →
      x ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε := by
  classical
  have houter : ∀ i, lo i < x i ∧ x i < hi i := hx.1
  have hviolate : ∃ i, x i < innerLo i ∨ innerHi i < x i := by
    by_contra hno
    have hinside : x ∈ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox innerLo innerHi := by
      intro i
      have hnot : ¬ (x i < innerLo i ∨ innerHi i < x i) := by
        intro h
        exact hno ⟨i,h⟩
      exact ⟨le_of_not_gt (fun h => hnot (Or.inl h)),
        le_of_not_gt (fun h => hnot (Or.inr h))⟩
    exact hx.2 hinside
  obtain ⟨i₀,hside⟩ := hviolate
  let gap : Fin n → ℝ := fun i => min (x i-lo i) (hi i-x i)
  have hgap (i : Fin n) : 0 < gap i := by
    dsimp [gap]
    exact lt_min (sub_pos.mpr (houter i).1) (sub_pos.mpr (houter i).2)
  let frac : Fin n → ℝ := fun i => gap i/(1+gap i)
  have hfrac (i : Fin n) : 0 < frac i ∧ frac i ≤ 1 ∧ frac i ≤ gap i := by
    dsimp [frac]
    constructor
    · exact div_pos (hgap i) (by positivity [hgap i])
    constructor
    · rw [div_le_one (by positivity [hgap i])]
      linarith [hgap i]
    · exact div_le_self (hgap i).le (by linarith [hgap i])
  let ρouter : ℝ := (∏ i : Fin n, frac i)/2
  have hρouter : 0 < ρouter := by
    dsimp [ρouter]
    apply div_pos
    · exact Finset.prod_pos (fun i hi => (hfrac i).1)
    · norm_num
  have hprod (i : Fin n) : (∏ j : Fin n, frac j) ≤ frac i := by
    have hrest : (∏ j ∈ Finset.univ.erase i, frac j) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro j hj
        exact (hfrac j).1.le
      · intro j hj
        exact (hfrac j).2.1
    rw [← Finset.prod_erase_mul Finset.univ (fun j : Fin n => frac j)
      (Finset.mem_univ i)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrest (hfrac i).1.le
  let ρhole : ℝ := if x i₀ < innerLo i₀ then
    (innerLo i₀-x i₀)/2 else (x i₀-innerHi i₀)/2
  have hρhole : 0 < ρhole := by
    dsimp [ρhole]
    split
    · rename_i h
      exact half_pos (sub_pos.mpr h)
    · rename_i h
      rcases hside with h' | h'
      · exact False.elim (h h')
      · exact half_pos (sub_pos.mpr h')
  let ρ := min ρouter ρhole
  have hρ : 0 < ρ := lt_min hρouter hρhole
  refine ⟨ρ,hρ,?_⟩
  intro ε hε hερ
  change x ∈ PParabolic.Analysis.Comparison.spatialBox (fun i => lo i+ε) (fun i => hi i-ε) ∧
    x ∉ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox (fun i => innerLo i-ε) (fun i => innerHi i+ε)
  refine ⟨?_,?_⟩
  · intro i
    have hprod := hprod i
    have hρi : ρouter ≤ gap i/2 := by
      dsimp [ρouter]
      calc
        (∏ j : Fin n, frac j)/2 ≤ frac i/2 := by linarith
        _ ≤ gap i/2 := by exact div_le_div_of_nonneg_right (hfrac i).2.2 (by norm_num)
    have hεi : ε < gap i := by
      have : ε < ρouter := lt_of_lt_of_le hερ (min_le_left _ _)
      exact lt_of_lt_of_le this (by linarith [hρi])
    have hεleft : ε < x i-lo i := lt_of_lt_of_le hεi (min_le_left _ _)
    have hεright : ε < hi i-x i := lt_of_lt_of_le hεi (min_le_right _ _)
    constructor <;> dsimp <;> linarith [hεleft,hεright]
  · intro hbox
    by_cases hlow : x i₀ < innerLo i₀
    · have hcoord := hbox i₀
      have hgap' : ε < innerLo i₀-x i₀ := by
        have : ε < ρhole := lt_of_lt_of_le hερ (min_le_right _ _)
        dsimp [ρhole] at this
        simp only [if_pos hlow] at this
        linarith
      have hcoord' := hcoord.1
      change innerLo i₀-ε ≤ x i₀ at hcoord'
      linarith
    · have hhigh : innerHi i₀ < x i₀ := by
        rcases hside with h | h
        · exact False.elim (hlow h)
        · exact h
      have hcoord := hbox i₀
      have hgap' : ε < x i₀-innerHi i₀ := by
        have : ε < ρhole := lt_of_lt_of_le hερ (min_le_right _ _)
        dsimp [ρhole] at this
        simp only [if_neg hlow] at this
        linarith
      have hcoord' := hcoord.2
      change x i₀ ≤ innerHi i₀+ε at hcoord'
      linarith

/-- Compact subsets of the original annulus lie in all sufficiently thin
    prescribed annular collars. -/
private theorem compact_subset_eventually_in_rectangularAnnulus_inner {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n) (K : Set (PParabolic.Space n))
    (hK : IsCompact K) (hKG : K ⊆ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε < ρ →
      K ⊆ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε := by
  classical
  rcases K.eq_empty_or_nonempty with hEmpty | hKne
  · refine ⟨1,by norm_num,?_⟩
    intro ε hε hερ x hx
    simp [hEmpty] at hx
  · let X : Type := {x : PParabolic.Space n // x ∈ K}
    have hpoint (x : X) : ∃ ρ : ℝ, 0 < ρ ∧
        (x : PParabolic.Space n) ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ρ := by
      obtain ⟨r,hr,hmem⟩ := exists_positive_rectangularAnnulus_inner_radius
        lo hi innerLo innerHi x.val (hKG x.property)
      refine ⟨r/2,by linarith,?_⟩
      exact hmem (r/2) (by linarith) (by linarith)
    choose r hr hmem using hpoint
    let U : X → Set (PParabolic.Space n) := fun x =>
      PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (r x)
    have hUopen : ∀ x, IsOpen (U x) := by
      intro x
      exact PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen
        (fun i => lo i+r x) (fun i => hi i-r x)
        (fun i => innerLo i-r x) (fun i => innerHi i+r x)
    have hcover : K ⊆ ⋃ x : X, U x := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
    obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hUopen hcover
    have hsne : s.Nonempty := by
      obtain ⟨x,hx⟩ := hKne
      rcases Set.mem_iUnion.mp (hs hx) with ⟨y,hy⟩
      rcases Set.mem_iUnion.mp hy with ⟨hys,_⟩
      exact ⟨y,hys⟩
    let frac (x : X) : ℝ := r x/(1+r x)
    have hfrac (x : X) : 0 < frac x ∧ frac x ≤ 1 ∧ frac x ≤ r x := by
      dsimp [frac]
      constructor
      · exact div_pos (hr x) (by positivity [hr x])
      constructor
      · rw [div_le_one (by positivity [hr x])]
        linarith [hr x]
      · exact div_le_self (hr x).le (by linarith [hr x])
    let ρ : ℝ := ∏ x ∈ s, frac x
    have hρ : 0 < ρ := by
      dsimp [ρ]
      exact Finset.prod_pos (fun x hx => (hfrac x).1)
    have hprod (x : X) (hx : x ∈ s) : ρ ≤ frac x := by
      have hrest : (∏ y ∈ s.erase x, frac y) ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro y hy
          exact (hfrac y).1.le
        · intro y hy
          exact (hfrac y).2.1
      dsimp [ρ]
      rw [← Finset.prod_erase_mul s (fun y => frac y) hx]
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hrest (hfrac x).1.le)
    have hρr (x : X) (hx : x ∈ s) : ρ ≤ r x := (hprod x hx).trans (hfrac x).2.2
    refine ⟨ρ,hρ,?_⟩
    intro ε hε hερ x hx
    rcases Set.mem_iUnion.mp (hs hx) with ⟨y,hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hys,hxy⟩
    have hεr : ε < r y := lt_of_lt_of_le hερ (hρr y hys)
    exact (rectangular_annulus_inner_antitone lo hi innerLo innerHi
      (le_of_lt hεr)) hxy

/-- Boundary points of the prescribed annular exhaustion approach the
    original annular boundary uniformly. -/
private theorem rectangularAnnulus_inner_boundary_tends_to_boundary {n : ℕ}
    (lo hi innerLo innerHi : PParabolic.Space n) :
    let G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ →
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε),
          ∃ y ∈ frontier G, dist x y < δ := by
  dsimp only
  intro δ hδ
  let G : Set (PParabolic.Space n) := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
  let V : Set (PParabolic.Space n) := ⋃ y : {y : PParabolic.Space n // y ∈ frontier G}, Metric.ball y.1 δ
  have hVopen : IsOpen V := isOpen_iUnion (fun y => Metric.isOpen_ball)
  have hGbounded : Bornology.IsBounded G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi
  have hGcompact : IsCompact (closure G) := hGbounded.isCompact_closure
  let K : Set (PParabolic.Space n) := closure G \ V
  have hKclosed : IsClosed K := by
    dsimp [K]
    exact isClosed_closure.inter hVopen.isClosed_compl
  have hKcompact : IsCompact K := hGcompact.of_isClosed_subset hKclosed
    (by intro x hx; exact hx.1)
  have hKsub : K ⊆ G := by
    intro x hx
    by_contra hxG
    have hxfront : x ∈ frontier G := by
      rw [(PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi).frontier_eq]
      exact ⟨hx.1,hxG⟩
    have hxV : x ∈ V := by
      refine Set.mem_iUnion.mpr ⟨⟨x,hxfront⟩,?_⟩
      exact Metric.mem_ball_self hδ
    exact hx.2 hxV
  obtain ⟨ρ,hρ,hinner⟩ := compact_subset_eventually_in_rectangularAnnulus_inner
    lo hi innerLo innerHi K hKcompact hKsub
  have hGεsubset : ∀ ε > 0,
      PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε ⊆ G := by
    intro ε hε x hx
    change x ∈ PParabolic.Analysis.Comparison.spatialBox (fun i => lo i+ε) (fun i => hi i-ε) ∧
      x ∉ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox (fun i => innerLo i-ε) (fun i => innerHi i+ε) at hx
    refine ⟨?_,?_⟩
    · intro i
      constructor <;> have h := hx.1 i <;> dsimp at * <;> linarith
    · intro hC
      apply hx.2
      intro i
      have h := hC i
      constructor <;> dsimp at * <;> linarith
  refine ⟨ρ,hρ,?_⟩
  intro ε hε hερ x hx
  have hxclosure : x ∈ closure G :=
    (closure_mono (hGεsubset ε hε)) (frontier_subset_closure hx)
  by_contra hxV
  have hxK : x ∈ K := ⟨hxclosure,by simpa [V] using hxV⟩
  have hxinner := hinner ε hε hερ hxK
  have hEopen : IsOpen (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε) :=
    PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen (fun i => lo i+ε) (fun i => hi i-ε)
      (fun i => innerLo i-ε) (fun i => innerHi i+ε)
  rw [hEopen.frontier_eq] at hx
  exact hx.2 hxinner

/-- Small collars preserve the annulus' positive face widths and strict
    separation. Their boundaries are Lipschitz, and their closures stay in
    the original annulus. -/
private theorem exists_small_rectangularAnnulus_inner_geometry {n : ℕ}
    (hn : 2 ≤ n) (lo hi innerLo innerHi : PParabolic.Space n)
    (houter : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε < ρ →
      (∀ i, lo i+ε < hi i-ε) ∧
      (∀ i, lo i+ε < innerLo i-ε ∧ innerHi i+ε < hi i-ε) ∧
      PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε) ∧
      PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε ⊆
        PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi ∧
      closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε) ⊆
        PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi := by
  classical
  let margin : Fin n → ℝ := fun i => min (hi i-lo i)
    (min (innerLo i-lo i) (hi i-innerHi i))
  have hmargin (i : Fin n) : 0 < margin i := by
    dsimp [margin]
    exact lt_min (sub_pos.mpr (houter i))
      (lt_min (sub_pos.mpr (hcontain i).1) (sub_pos.mpr (hcontain i).2))
  let frac : Fin n → ℝ := fun i => margin i/(1+margin i)
  have hfrac (i : Fin n) : 0 < frac i ∧ frac i ≤ 1 ∧ frac i ≤ margin i := by
    dsimp [frac]
    constructor
    · exact div_pos (hmargin i) (by positivity [hmargin i])
    constructor
    · rw [div_le_one (by positivity [hmargin i])]
      linarith [hmargin i]
    · exact div_le_self (hmargin i).le (by linarith [hmargin i])
  let ρ : ℝ := (∏ i : Fin n, frac i)/4
  have hρ : 0 < ρ := by
    dsimp [ρ]
    apply div_pos
    · exact Finset.prod_pos (fun i hi => (hfrac i).1)
    · norm_num
  have hprod (i : Fin n) : (∏ j : Fin n, frac j) ≤ frac i := by
    have hrest : (∏ j ∈ Finset.univ.erase i, frac j) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro j hj
        exact (hfrac j).1.le
      · intro j hj
        exact (hfrac j).2.1
    rw [← Finset.prod_erase_mul Finset.univ (fun j : Fin n => frac j)
      (Finset.mem_univ i)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrest (hfrac i).1.le
  refine ⟨ρ,hρ,?_⟩
  intro ε hε hερ
  have hmarginε (i : Fin n) : 2*ε < margin i := by
    have hscale : 4*ε < ∏ j : Fin n, frac j := by
      dsimp [ρ] at hερ
      nlinarith
    have hi := hprod i
    have hif := (hfrac i).2.2
    nlinarith
  have houterε : ∀ i, lo i+ε < hi i-ε := by
    intro i
    have hwidth : margin i ≤ hi i-lo i := (show margin i ≤ hi i-lo i from
      (min_le_left _ _))
    nlinarith [hmarginε i]
  have hseparateε : ∀ i, lo i+ε < innerLo i-ε ∧
      innerHi i+ε < hi i-ε := by
    intro i
    have hleft : margin i ≤ innerLo i-lo i :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hright : margin i ≤ hi i-innerHi i :=
      (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> nlinarith [hmarginε i]
  have hinnerε : ∀ i, innerLo i-ε < innerHi i+ε := by
    intro i
    linarith [hinner i]
  have hLip : PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε) := by
    exact PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn
      (fun i => lo i+ε) (fun i => hi i-ε)
      (fun i => innerLo i-ε) (fun i => innerHi i+ε)
      houterε hinnerε hseparateε
  have hsubset : PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε ⊆
      PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi := by
    intro x hx
    change x ∈ PParabolic.Analysis.Comparison.spatialBox (fun i => lo i+ε) (fun i => hi i-ε) ∧
      x ∉ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox (fun i => innerLo i-ε) (fun i => innerHi i+ε) at hx
    refine ⟨?_,?_⟩
    · intro i
      have h := hx.1 i
      constructor <;> dsimp at * <;> linarith
    · intro hxC
      apply hx.2
      intro i
      have h := hxC i
      constructor <;> dsimp at * <;> linarith
  have hclosure : closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε) ⊆
      PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi := by
    intro x hx
    have hEouter : PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε ⊆
        PParabolic.Analysis.Comparison.spatialBox (fun i => lo i+ε) (fun i => hi i-ε) := by
      intro y hy
      exact hy.1
    have hxouter : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (fun i => lo i+ε) (fun i => hi i-ε)) :=
      (closure_mono hEouter) hx
    have hcoords := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds
      (fun i => lo i+ε) (fun i => hi i-ε) hxouter
    have hxouterD : x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi := by
      intro i
      have h := hcoords i
      constructor <;> linarith [h.1,h.2,hε]
    have hxnotC : x ∉ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox innerLo innerHi := by
      intro hxC
      let V := PParabolic.Analysis.Comparison.spatialBox (fun i => innerLo i-ε) (fun i => innerHi i+ε)
      have hVopen : IsOpen V := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _
      have hxV : x ∈ V := by
        intro i
        have h := hxC i
        constructor <;> dsimp [V] <;> linarith [hε]
      have hdisj : ∀ y, y ∈ V → y ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi ε → False := by
        intro y hyV hyE
        have hyC : y ∈ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox (fun i => innerLo i-ε)
            (fun i => innerHi i+ε) := by
          intro i
          have h := hyV i
          exact ⟨le_of_lt h.1,le_of_lt h.2⟩
        exact hyE.2 hyC
      have hVnhds : V ∈ 𝓝 x := hVopen.mem_nhds hxV
      obtain ⟨y,hyV,hyE⟩ := (mem_closure_iff_nhds.mp hx) V hVnhds
      exact hdisj y hyV hyE
    exact ⟨hxouterD,hxnotC⟩
  exact ⟨houterε,hseparateε,hLip,hsubset,hclosure⟩

/-- Assuming `hv` and `hu` are continuous weak solutions on the rectangular
    annulus and `hbd` orders them on its parabolic boundary, the inner annuli
    exhaust it with compact containment and uniform boundary nearness, and the
    solutions obey the stated ordered `k`/`δ`/`η` comparison. -/
private theorem rectangularAnnulus_artificial_errors_source_order {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi innerLo innerHi : PParabolic.Space n)
    (houter : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (a b : ℝ) (hab : a < b) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v
      (closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) ×ˢ Icc a b))
    (huC : ContinuousOn u
      (closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSolution p
      (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSolution p
      (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi ×ˢ Ioo a b) u)
    (hbd : ∀ z ∈ (closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) ×ˢ {a}) ∪
        (frontier (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) ×ˢ Icc a b), v z ≤ u z) :
    ∃ ρgeom : ℝ, 0 < ρgeom ∧ ∃ ε : ℕ → ℝ,
      (∀ k, 0 < ε k ∧ ε k < ρgeom ∧
        IsOpen (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)) ∧
        PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)) ∧
        PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k) ⊆
          PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi ∧
        closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)) ⊆
          PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi ∧
        Bornology.IsBounded (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)) ∧
        IsCompact (closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)))) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ x ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi, ∃ K : ℕ,
        ∀ k ≥ K, x ∈ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)) ∧
      (∀ r : ℝ, 0 < r → ∃ K : ℕ, ∀ k ≥ K,
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)),
          ∃ y ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi), dist x y < r) ∧
      (∀ k, let two : PParabolic.Exponent := ⟨2, by norm_num⟩
        ∃ Pv Pu : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
            Lp ℝ two.q (PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)))),
          two.q = 2 ∧
          (∀ t, (Pv t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k))]
            (fun x => v (x,t.val))) ∧
          (∀ t, (Pu t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k))]
            (fun x => u (x,t.val))) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k) ×ˢ Ioo a b) v ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k) ×ˢ Ioo a b) u) ∧
      (∀ κ : ℝ, 0 < κ → ∃ K : ℕ, ∀ k ≥ K,
        ∀ x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)),
          ∀ t ∈ Icc a b, v (x,t) ≤ u (x,t)+κ) ∧
      (∀ κ : ℝ, 0 < κ → ∃ ρδ : ℝ, 0 < ρδ ∧
        ∀ δ : ℝ, 0 < δ → δ < ρδ →
          ∀ x ∈ closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi),
            v (x,a+δ) ≤ u (x,a+δ)+κ) ∧
      (∀ κ : ℝ, 0 < κ → ∃ K : ℕ, ∃ ρδ : ℝ,
        0 < ρδ ∧ ρδ < (b-a)/2 ∧
        ∀ k ≥ K, ∀ δ : ℝ, 0 < δ → δ < ρδ →
          ∃ ρη : ℝ, 0 < ρη ∧
          ∀ η : ℝ, 0 < η → η < ρη →
            ∀ z ∈ closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi (ε k)) ×ˢ
                Icc (a+δ) (b-η),
              v z ≤ u z+κ) ∧
      (∀ z ∈ closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) ×ˢ Icc a b,
        v z ≤ u z) ∧
      ((∀ z ∈ (closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) ×ˢ {a}) ∪
          (frontier (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) ×ˢ Icc a b), v z = u z) →
        ∀ z ∈ closure (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi) ×ˢ Icc a b,
          v z = u z) := by
  classical
  let G : Set (PParabolic.Space n) := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
  have hGbdd : Bornology.IsBounded G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi
  have hGopen : IsOpen G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi
  obtain ⟨ρgeom,hρgeom,hgeometry⟩ :=
    exists_small_rectangularAnnulus_inner_geometry hn lo hi innerLo innerHi
      houter hinner hcontain
  have hsubAll (θ : ℝ) (hθ : 0 < θ) :
      PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi θ ⊆ G := by
    intro x hx
    change x ∈ PParabolic.Analysis.Comparison.spatialBox (fun i => lo i+θ) (fun i => hi i-θ) ∧
      x ∉ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox (fun i => innerLo i-θ) (fun i => innerHi i+θ) at hx
    refine ⟨?_,?_⟩
    · intro i
      have h := hx.1 i
      constructor <;> dsimp at * <;> linarith
    · intro hxC
      apply hx.2
      intro i
      have h := hxC i
      constructor <;> dsimp at * <;> linarith
  let Efamily : ℝ → Set (PParabolic.Space n) := fun θ =>
    PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulusInner lo hi innerLo innerHi θ
  have hnear := rectangularAnnulus_inner_boundary_tends_to_boundary
    lo hi innerLo innerHi
  have hlatExists (k : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ θ : ℝ, 0 < θ → θ < ρ →
        ∀ x ∈ frontier (Efamily θ), ∀ t ∈ Icc a b,
          v (x,t) ≤ u (x,t)+1/((k:ℝ)+1) := by
    have hk : 0 < 1/((k:ℝ)+1) := by positivity
    exact exists_artificial_lateral_error_threshold_of_boundary_nearness
      G Efamily hGbdd a b v u hvC huC hbd
      (fun θ hθ => hsubAll θ hθ) hnear hk
  choose ρlat hρlat hlat using hlatExists
  let ε : ℕ → ℝ := fun k => min (ρgeom/2)
    (min (ρlat k/2) (1/((k:ℝ)+2)))
  have hεprops (k : ℕ) : 0 < ε k ∧ ε k < ρgeom ∧ ε k < ρlat k ∧
      ε k ≤ 1/((k:ℝ)+2) := by
    have hρg : 0 < ρgeom/2 := by positivity
    have hρk : 0 < ρlat k/2 := by positivity [hρlat k]
    have hrec : 0 < 1/((k:ℝ)+2) := by positivity
    have hpos : 0 < min (ρlat k/2) (1/((k:ℝ)+2)) := lt_min hρk hrec
    refine ⟨lt_min hρg hpos,?_,?_,?_⟩
    · calc
        ε k ≤ ρgeom/2 := min_le_left _ _
        _ < ρgeom := by linarith
    · calc
        ε k ≤ min (ρlat k/2) (1/((k:ℝ)+2)) := min_le_right _ _
        _ ≤ ρlat k/2 := min_le_left _ _
        _ < ρlat k := by linarith [hρlat k]
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hgeomk (k : ℕ) := hgeometry (ε k) (hεprops k).1 (hεprops k).2.1
  have hEsub (k : ℕ) : Efamily (ε k) ⊆ G := hsubAll (ε k) (hεprops k).1
  have hclosureSub (k : ℕ) : closure (Efamily (ε k)) ⊆ G := (hgeomk k).2.2.2.2
  have hεtendsto : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K,hK⟩ := exists_nat_gt (1/r)
    refine ⟨K,?_⟩
    intro k hk
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hrec : 1/((k:ℝ)+2) < r := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+2)).2
      have hmul : (1:ℝ)<(K:ℝ)*r := (div_lt_iff₀ hr).mp hK
      nlinarith
    simpa [Real.dist_eq,abs_of_pos (hεprops k).1] using
      lt_of_le_of_lt (hεprops k).2.2.2 hrec
  have hexhaust (x : PParabolic.Space n) (hx : x ∈ G) :
      ∃ K : ℕ, ∀ k ≥ K, x ∈ Efamily (ε k) := by
    obtain ⟨r,hr,hpoint⟩ := exists_positive_rectangularAnnulus_inner_radius
      lo hi innerLo innerHi x hx
    obtain ⟨K,hK⟩ := exists_nat_gt (1/r)
    refine ⟨K,?_⟩
    intro k hk
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hrec : 1/((k:ℝ)+2) < r := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+2)).2
      have hmul : (1:ℝ)<(K:ℝ)*r := (div_lt_iff₀ hr).mp hK
      nlinarith
    exact hpoint (ε k) (hεprops k).1
      (lt_of_le_of_lt (hεprops k).2.2.2 hrec)
  have hboundaryNear (r : ℝ) (hr : 0 < r) :
      ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ frontier (Efamily (ε k)),
        ∃ y ∈ frontier G, dist x y < r := by
    obtain ⟨ρ,hρ,hnearε⟩ := hnear r hr
    obtain ⟨K,hK⟩ := exists_nat_gt (1/ρ)
    refine ⟨K,?_⟩
    intro k hk x hx
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hrec : 1/((k:ℝ)+2) < ρ := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+2)).2
      have hmul : (1:ℝ)<(K:ℝ)*ρ := (div_lt_iff₀ hρ).mp hK
      nlinarith
    exact hnearε (ε k) (hεprops k).1
      (lt_of_le_of_lt (hεprops k).2.2.2 hrec) x hx
  have hpaths (k : ℕ) :
      let two : PParabolic.Exponent := ⟨2, by norm_num⟩
      ∃ Pv Pu : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
          Lp ℝ two.q (PParabolic.FunctionSpaces.spatialMeasure (Efamily (ε k)))),
        two.q = 2 ∧
        (∀ t, (Pv t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Efamily (ε k))]
          (fun x => v (x,t.val))) ∧
        (∀ t, (Pu t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Efamily (ε k))]
          (fun x => u (x,t.val))) ∧
        PParabolic.IsWeakSolution p (Efamily (ε k) ×ˢ Ioo a b) v ∧
        PParabolic.IsWeakSolution p (Efamily (ε k) ×ˢ Ioo a b) u := by
    dsimp only
    let E := Efamily (ε k)
    have hEopen : IsOpen E := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen
      (fun i => lo i+ε k) (fun i => hi i-ε k)
      (fun i => innerLo i-ε k) (fun i => innerHi i+ε k)
    have hEbdd : Bornology.IsBounded E := hGbdd.subset (hEsub k)
    have hEco : closure E ⊆ closure G := closure_mono (hEsub k)
    have hvCE : ContinuousOn v (closure E ×ˢ Icc a b) :=
      hvC.mono (Set.prod_mono hEco (Subset.rfl : Icc a b ⊆ Icc a b))
    have huCE : ContinuousOn u (closure E ×ˢ Icc a b) :=
      huC.mono (Set.prod_mono hEco (Subset.rfl : Icc a b ⊆ Icc a b))
    obtain ⟨Pv,hPv2,hPv⟩ := exists_continuous_L2_path_of_continuousOn
      E hEopen hEbdd a b hab v hvCE
    obtain ⟨Pu,hPu2,hPu⟩ := exists_continuous_L2_path_of_continuousOn
      E hEopen hEbdd a b hab u huCE
    have hQsub : E ×ˢ Ioo a b ⊆ G ×ˢ Ioo a b :=
      Set.prod_mono (hEsub k) (Subset.rfl : Ioo a b ⊆ Ioo a b)
    refine ⟨Pv,Pu,hPv2,hPv,hPu,
      weak_solution_mono_source_box_union hQsub v hv,
      weak_solution_mono_source_box_union hQsub u hu⟩
  have hlatLimit (κ : ℝ) (hκ : 0 < κ) :
      ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ frontier (Efamily (ε k)),
        ∀ t ∈ Icc a b, v (x,t) ≤ u (x,t)+κ := by
    obtain ⟨K,hK⟩ := exists_nat_gt (1/κ)
    refine ⟨K,?_⟩
    intro k hk x hx t ht
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hsmall : 1/((k:ℝ)+1) < κ := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).2
      have hmul : (1:ℝ)<(K:ℝ)*κ := (div_lt_iff₀ hκ).mp hK
      nlinarith
    have herr := hlat k (ε k) (hεprops k).1 (hεprops k).2.2.1 x hx t ht
    linarith
  have hbotLimit (κ : ℝ) (hκ : 0 < κ) :
      ∃ ρδ : ℝ, 0 < ρδ ∧ ∀ δ : ℝ, 0 < δ → δ < ρδ →
        ∀ x ∈ closure G, v (x,a+δ) ≤ u (x,a+δ)+κ :=
    exists_artificial_bottom_error_threshold_of_domain G hGbdd a b hab v u
      hvC huC hbd hκ
  have hordered (κ : ℝ) (hκ : 0 < κ) :
      ∃ K : ℕ, ∃ ρδ : ℝ, 0 < ρδ ∧ ρδ < (b-a)/2 ∧
        ∀ k ≥ K, ∀ δ : ℝ, 0 < δ → δ < ρδ →
          ∃ ρη : ℝ, 0 < ρη ∧
            ∀ η : ℝ, 0 < η → η < ρη →
              ∀ z ∈ closure (Efamily (ε k)) ×ˢ Icc (a+δ) (b-η),
                v z ≤ u z+κ := by
    obtain ⟨K,hK⟩ := exists_nat_gt (1/κ)
    obtain ⟨ρδ₀,hρδ₀,hbottom⟩ := hbotLimit κ hκ
    let ρδ := min ρδ₀ ((b-a)/4)
    have hρδ : 0 < ρδ := lt_min hρδ₀ (by linarith)
    have hρδsmall : ρδ < (b-a)/2 := by
      calc
        ρδ ≤ (b-a)/4 := min_le_right _ _
        _ < (b-a)/2 := by linarith
    refine ⟨K,ρδ,hρδ,hρδsmall,?_⟩
    intro k hk δ hδ hδρ
    let ρη := (b-a-δ)/2
    have hρη : 0 < ρη := by dsimp [ρη]; linarith
    refine ⟨ρη,hρη,?_⟩
    intro η hη hηρ z hz
    have hinterval : a+δ < b-η := by
      dsimp [ρη] at hηρ
      nlinarith
    have hkR : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hsmall : 1/((k:ℝ)+1) < κ := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).2
      have hmul : (1:ℝ)<(K:ℝ)*κ := (div_lt_iff₀ hκ).mp hK
      nlinarith
    have hgeom := hgeomk k
    have hLat : ∀ x ∈ frontier (Efamily (ε k)),
        ∀ t ∈ Icc a b, v (x,t) ≤ u (x,t)+1/((k:ℝ)+1) :=
      hlat k (ε k) (hεprops k).1 (hεprops k).2.2.1
    have hBot : ∀ x ∈ closure G, v (x,a+δ) ≤ u (x,a+δ)+κ :=
      hbottom δ hδ (lt_of_lt_of_le hδρ (min_le_left _ _))
    have hEopen : IsOpen (Efamily (ε k)) := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen
      (fun i => lo i+ε k) (fun i => hi i-ε k)
      (fun i => innerLo i-ε k) (fun i => innerHi i+ε k)
    have hcmp := inner_dirichlet_order_with_errors_for_domains hn p hp G
      (Efamily (ε k)) hEopen
      (hGbdd.subset (hEsub k)) hgeom.2.2.1 (hEsub k)
      a b v u hvC huC hv hu hδ hη hinterval hLat hBot
    have hcmpz := hcmp z hz
    rw [max_eq_right hsmall.le] at hcmpz
    exact hcmpz
  have hGlip : PParabolic.Analysis.HasLipschitzBoundary G :=
    PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi
      houter hinner hcontain
  have hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with ⟨h,_⟩ | h
    · exact h
    · exact (threshold_lt_two_box1 hn).trans h
  have hp2 : p.val ≠ 2 := by
    rcases hp with ⟨_,h⟩ | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hvSub : PParabolic.IsWeakSubsolution p (G ×ˢ Ioo a b) v := by
    have hv' : PParabolic.IsWeakSolution p (G ×ˢ Ioo a b) v := by
      simpa [G] using hv
    rcases hv' with ⟨hLocal,Gv,hGv,hEq⟩
    exact ⟨hLocal,Gv,hGv,fun φ _ => (hEq φ).le⟩
  have huSuper : PParabolic.IsWeakSupersolution p (G ×ˢ Ioo a b) u := by
    have hu' : PParabolic.IsWeakSolution p (G ×ˢ Ioo a b) u := by
      simpa [G] using hu
    rcases hu' with ⟨hLocal,Gu,hGu,hEq⟩
    exact ⟨hLocal,Gu,hGu,fun φ _ => (hEq φ).symm.le⟩
  have hcmp := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 G hGopen
    hGbdd hGlip a b hab v u hvC huC hvSub huSuper hbd
  have horder : ∀ z ∈ closure G ×ˢ Icc a b, v z ≤ u z := hcmp.1
  have hunique :
      (∀ z ∈ (closure G ×ˢ {a}) ∪ (frontier G ×ˢ Icc a b), v z = u z) →
      ∀ z ∈ closure G ×ˢ Icc a b, v z = u z := by
    intro heq z hz
    exact hcmp.2 hv hu heq z hz
  refine ⟨ρgeom,hρgeom,ε,?_⟩
  refine ⟨?_,hεtendsto,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    rcases hgeomk k with ⟨houterε,hseparateε,hLip,hsub,hclosed⟩
    have hEopen : IsOpen (Efamily (ε k)) := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen
      (fun i => lo i+ε k) (fun i => hi i-ε k)
      (fun i => innerLo i-ε k) (fun i => innerHi i+ε k)
    have hEbounded : Bornology.IsBounded (Efamily (ε k)) :=
      hGbdd.subset (hEsub k)
    exact ⟨(hεprops k).1,(hεprops k).2.1,hEopen,hLip,hsub,hclosed,
      hEbounded,hEbounded.isCompact_closure⟩
  · intro x hx
    exact hexhaust x hx
  · exact hboundaryNear
  · exact hpaths
  · exact hlatLimit
  · exact hbotLimit
  · exact hordered
  · exact horder
  · exact hunique


/-- Explicit exterior-cone data at every rectangular-annulus boundary point. -/
private theorem exists_exterior_cone_at_rectangularAnnulus_boundary {n : ℕ}
    (hn : 2 ≤ n) (lo hi innerLo innerHi : PParabolic.Space n)
    (houter : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (x : PParabolic.Space n) (hx : x ∈ frontier (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi)) :
    ∃ (r : ℝ) (e : PParabolic.HilbertVec n) (K : NNReal), 0 < r ∧ ‖e‖ = 1 ∧
      (∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        (inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)) +
            (K:ℝ)*‖PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))‖ < 0 →
          y ∉ PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi)) ∧
      ∃ w : PParabolic.HilbertVec n, 0 < ‖w‖ ∧ ‖w‖ < r ∧
        inner ℝ e w + (K:ℝ)*‖PParabolic.Analysis.Internal.tangentialPart e w‖ < 0 := by
  exact exists_exterior_cone_at_lipschitz_boundary _
    (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi
      houter hinner hcontain) x hx

/-- The class-B annulus Dirichlet theorem, including existence, uniqueness,
    and order for continuous parabolic-boundary data. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_dirichlet_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi innerLo innerHi : PParabolic.Space n)
    (houter : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i) :
    let D := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
    ∀ (a b : ℝ), a < b →
      let Q := D ×ˢ Ioo a b
      let K := closure D ×ˢ Icc a b
      let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
      (∀ f : C(P, ℝ), ∃ u : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn u K ∧ PParabolic.IsWeakSolution p Q u ∧
        (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), u z = f ⟨z, hz⟩) ∧
        ∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K →
          PParabolic.IsWeakSolution p Q v →
          (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), v z = f ⟨z, hz⟩) →
          ∀ z ∈ K, v z = u z) ∧
      (∀ u v : PParabolic.Space n × ℝ → ℝ, ContinuousOn u K → ContinuousOn v K →
        PParabolic.IsWeakSolution p Q u →
        PParabolic.IsWeakSolution p Q v →
        (∀ z ∈ P, u z ≤ v z) → ∀ z ∈ K, u z ≤ v z) := by
  dsimp only
  let G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
  have hGopen : IsOpen G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi
  have hGbounded : Bornology.IsBounded G := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi
  have hGconnected : IsConnected G :=
    PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isConnected hn lo hi innerLo innerHi houter hinner hcontain
  have hGlip : PParabolic.Analysis.HasLipschitzBoundary G :=
    PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi houter hinner hcontain
  have hresult (a b : ℝ) (hab : a < b) :=
    PParabolic.Dirichlet.Internal.Comparison.finite_disjoint_lipschitz_dirichlet_source hn p hp
      (fun _ : Fin 1 => G) (fun _ => hGopen) (fun _ => hGbounded)
      (fun _ => hGconnected) (fun _ => hGlip)
      (by
        intro i j hij
        have hi : i = 0 := Fin.eq_zero i
        have hj : j = 0 := Fin.eq_zero j
        subst i
        subst j
        exact False.elim (hij rfl)) a b hab
  have hsingle : (⋃ j : Fin 1, G) = G := by
    ext x
    simp
  intro a b hab
  have hres := hresult a b hab
  rw [hsingle] at hres
  simpa only [G] using hres


/-- Pointwise bottom or lateral barrier-sandwich data on the class-B
    parabolic boundary. The neighborhood is fixed before every cap size. -/
private theorem rectangularAnnulus_pointwise_barrier_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (lo hi innerLo innerHi : PParabolic.Space n)
    (houter : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (a b d : ℝ) (hab : a < b) (hbd : b < d) :
    let D := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∀ z ∈ P, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z ∧
      ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi)
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi)
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi houter hinner hcontain)
        a d z N M := by
  dsimp only
  intro z hz
  let D := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
  let N0 : Set (PParabolic.Space n × ℝ) := Metric.ball z 1
  have hNopen : IsOpen N0 := Metric.isOpen_ball
  have hN : N0 ∈ 𝓝 z := Metric.ball_mem_nhds z (by norm_num)
  have hbar := PParabolic.Dirichlet.Internal.Comparison.dirichlet_box_barriers_public_composition hn p hpLow hp2
    D (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi)
    (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isConnected hn lo hi innerLo innerHi houter hinner hcontain)
    (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi)
    (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi houter hinner hcontain)
    a d (lt_trans hab hbd)
  by_cases htime : z.2 = a
  · have hxcl : z.1 ∈ closure D := by
      rcases hz with hbottom | hlateral
      · exact hbottom.1
      · exact frontier_subset_closure hlateral.1
    have hzpair : z = (z.1,a) := by ext <;> simp [htime]
    have hNbottom : N0 ∈ 𝓝 (z.1,a) := by rw [← hzpair]; exact hN
    refine ⟨N0,hNopen,hN,?_⟩
    intro M
    left
    exact ⟨htime,hxcl,hbar.2 z.1 hxcl N0 hNbottom M⟩
  · have hxfront : z.1 ∈ frontier D := by
      rcases hz with hbottom | hlateral
      · have ht : z.2 = a := by simpa using hbottom.2
        exact False.elim (htime ht)
      · exact hlateral.1
    have htIcc : z.2 ∈ Icc a b := by
      rcases hz with hbottom | hlateral
      · have ht : z.2 = a := by simpa using hbottom.2
        exact False.elim (htime ht)
      · exact hlateral.2
    have hta : a < z.2 := lt_of_le_of_ne htIcc.1 (Ne.symm htime)
    have htd : z.2 < d := lt_of_le_of_lt htIcc.2 hbd
    refine ⟨N0,hNopen,hN,?_⟩
    intro M
    right
    exact ⟨hxfront,⟨hta,htd⟩,hbar.1 z.1 hxfront z.2 ⟨hta,htd⟩ N0 hN M⟩

/-- Compactness upgrades the pointwise annulus barrier neighborhoods to one
    finite common cover retaining the complete source cap conclusions. -/
private theorem exists_finite_rectangularAnnulus_barrier_cover_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (lo hi innerLo innerHi : PParabolic.Space n)
    (houter : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (a b d : ℝ) (hab : a < b) (hbd : b < d) :
    let D := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∃ (s : Finset {z : PParabolic.Space n × ℝ // z ∈ P})
      (Nbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Set (PParabolic.Space n × ℝ)),
      P ⊆ ⋃ z ∈ s, Nbar z ∧
      ∀ z ∈ s, IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
        ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D
          (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi)
          (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi)
          (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi houter hinner hcontain)
          a d z.val (Nbar z) M := by
  classical
  dsimp only
  let D := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hDbdd : Bornology.IsBounded D := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi
  have hfrontCompact : IsCompact (frontier D) :=
    hDbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hPcompact : IsCompact P := by
    dsimp [P]
    exact (hDbdd.isCompact_closure.prod isCompact_singleton).union
      (hfrontCompact.prod isCompact_Icc)
  have hpoint := rectangularAnnulus_pointwise_barrier_source hn p hpLow hp2
    lo hi innerLo innerHi houter hinner hcontain a b d hab hbd
  dsimp only [D, P] at hpoint
  let PT : Type := {z : PParabolic.Space n × ℝ // z ∈ P}
  have hpointPT : ∀ z : PT, ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z.val ∧
      ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi)
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi)
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi houter hinner hcontain)
        a d z.val N M := by
    intro z
    exact hpoint z.val z.property
  let Nbar : PT → Set (PParabolic.Space n × ℝ) := fun z => Classical.choose (hpointPT z)
  have hspec (z : PT) : IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
      ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi)
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi)
        (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi houter hinner hcontain)
        a d z.val (Nbar z) M := Classical.choose_spec (hpointPT z)
  have hcover : P ⊆ ⋃ z : PT, Nbar z := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    exact mem_of_mem_nhds (hspec ⟨x,hx⟩).2.1
  obtain ⟨s,hs⟩ := hPcompact.elim_finite_subcover Nbar
    (fun z => (hspec z).1) hcover
  refine ⟨s,Nbar,hs,?_⟩
  intro z hz
  exact hspec z

/-- The class-B barrier row: the full continuous-data approximation family
    and its fixed-neighborhood sandwich are paired with the common finite cap
    cover on the same annulus cylinder. -/
private theorem rectangularAnnulus_barrier_family_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi innerLo innerHi : PParabolic.Space n)
    (houter : ∀ i, lo i < hi i) (hinner : ∀ i, innerLo i < innerHi i)
    (hcontain : ∀ i, lo i < innerLo i ∧ innerHi i < hi i)
    (a b d : ℝ) (hab : a < b) (hbd : b < d) :
    let D := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    (∀ f : C(P,ℝ),
        ∃ (δ : ℝ), 0 < δ ∧ ∃
          (hext : a < b+δ) (hTop : b < b+δ)
          (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
          (e : PParabolic.Space n × ℝ → ℝ)
          (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
          (u : ℕ → PParabolic.Space n × ℝ → ℝ)
          (W : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ))
          (v : PParabolic.Space n × ℝ → ℝ),
          Continuous e ∧
          (∀ z : ↥((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)), e z = f z) ∧
          (∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t) = e (x,b)) ∧
          (∀ j, ∀ z ∈ closure D ×ˢ Icc a (b+δ),
            |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1)) ∧
          TendstoUniformlyOn (fun j => (F j).toFun) e atTop
            (closure D ×ˢ Icc a (b+δ)) ∧
          (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a b) ∧
            PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
            ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), u j z = (F j).toFun z) ∧
          (∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi) (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi) he hext (F j) 0 (W j)) ∧
          (∀ j (t : PParabolic.FunctionSpaces.Evolution.Time a b),
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => W j
                (⟨t.val,le_of_lt t.property.1,
                  le_of_lt (lt_trans t.property.2 hTop)⟩ :
                    PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) x + (F j).toFun (x,t.val))) ∧
          Equicontinuous (fun j (z : ↥(closure D ×ˢ Icc a b)) => u j z) ∧
          (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
            ∀ z ∈ closure D ×ˢ Icc a b, |u i z-u j z| < ε) ∧
          ContinuousOn v (closure D ×ˢ Icc a b) ∧
          TendstoUniformlyOn u v atTop (closure D ×ˢ Icc a b) ∧
          (∀ z : ↥((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)), v z = f z) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v ∧
          (∀ (z0 : PParabolic.Space n × ℝ) (hz0 : z0 ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)),
            ∀ ε : ℝ, 0 < ε →
              ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ N ∈ 𝓝 z0 ∧
                ∃ J : ℕ, ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
                  PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi) (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi) (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi houter hinner hcontain) a (b+δ) z0 N M ∧
                  ContinuousOn B (closure D ×ˢ Icc a b) ∧ B z0 = 0 ∧
                  (∀ z ∈ closure D ×ˢ Icc a b, 0 ≤ B z) ∧
                  ∀ j ≥ J, ∀ z, z ∈ closure D ×ˢ Icc a b → z ∈ N →
                    (f ⟨z0,hz0⟩-ε-B z ≤ u j z ∧
                      u j z ≤ f ⟨z0,hz0⟩+ε+B z)) ∧
          (∀ ε : ℝ, 0 < ε →
            ∃ (s : Finset {z : PParabolic.Space n × ℝ //
                z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)})
              (Nbar : {z : PParabolic.Space n × ℝ //
                z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)} → Set (PParabolic.Space n × ℝ))
              (Jbar : {z : PParabolic.Space n × ℝ //
                z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)} → ℕ),
              (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b) ⊆
                ⋃ z ∈ s, Nbar z ∧
              (∃ J : ℕ, ∀ z ∈ s, Jbar z ≤ J) ∧
              ∀ z ∈ s, IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
                ∀ M : ℝ, ∃ B : PParabolic.Space n × ℝ → ℝ,
                  PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi) (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi) (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi houter hinner hcontain) a (b+δ) z.val (Nbar z) M ∧
                  ContinuousOn B (closure D ×ˢ Icc a b) ∧ B z.val = 0 ∧
                  (∀ w ∈ closure D ×ˢ Icc a b, 0 ≤ B w) ∧
                  ∀ j ≥ Jbar z, ∀ w, w ∈ closure D ×ˢ Icc a b → w ∈ Nbar z →
                    (f ⟨z.val,z.property⟩-ε-B w ≤ u j w ∧
                      u j w ≤ f ⟨z.val,z.property⟩+ε+B w))
) ∧
    (∃ (s : Finset {z : PParabolic.Space n × ℝ // z ∈ P})
      (Nbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Set (PParabolic.Space n × ℝ)),
      P ⊆ ⋃ z ∈ s, Nbar z ∧
      ∀ z ∈ s, IsOpen (Nbar z) ∧ Nbar z ∈ 𝓝 z.val ∧
        ∀ M : ℝ, PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D
          (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi)
          (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi)
          (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi
            houter hinner hcontain) a d z.val (Nbar z) M) := by
  dsimp only
  let D := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus lo hi innerLo innerHi
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with ⟨h,_⟩ | h
    · exact h
    · have hthreshold : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        apply (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
        nlinarith
      exact hthreshold.trans h
  have hp2 : p.val ≠ 2 := by
    rcases hp with ⟨_,h⟩ | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  constructor
  · intro f
    exact exists_connected_dirichlet_family_with_source_barrier_sandwich
      hn p hpLow hp2 D (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isOpen lo hi innerLo innerHi)
      (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isConnected hn lo hi innerLo innerHi houter hinner hcontain)
      (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_isBounded lo hi innerLo innerHi)
      (PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_hasLipschitzBoundary hn lo hi innerLo innerHi
        houter hinner hcontain) a b hab f
  · exact exists_finite_rectangularAnnulus_barrier_cover_source
      hn p hpLow hp2 lo hi innerLo innerHi houter hinner hcontain a b d hab hbd

end Wiener.Comparison
end
public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
private theorem weakSolutionOn_mono_boxUnion {n : ℕ} (p : PParabolic.Exponent)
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


private theorem equicontinuous_of_uniform_cauchy_boxUnion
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


/-- Smooth boundary approximation does not require the union to be connected. -/
private theorem exists_common_enlarged_smooth_boundary_approximation_for_union
    {n : ℕ} (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (a b δ : ℝ) (hab : a < b) (_hδ : 0 < δ) :
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a (b+δ)
    ∀ f : P → ℝ, Continuous f →
      ∃ (e : PParabolic.Space n × ℝ → ℝ) (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ)),
        Continuous e ∧ (∀ z : P, e z = f z) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t) = e (x,b)) ∧
        (∀ j, ∀ z ∈ K, |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1)) ∧
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop K := by
  dsimp only
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (b+δ)
  intro f hf
  have hP : IsClosed P := by
    dsimp [P]
    exact (isClosed_closure.prod isClosed_singleton).union
      (isClosed_frontier.prod isClosed_Icc)
  have hK : IsCompact K := by
    dsimp [K]
    exact hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨E,hExt⟩ := ContinuousMap.exists_extension
    hP.isClosedEmbedding_subtypeVal (ContinuousMap.mk f hf)
  have hExtEval (z : P) : E z = f z := by
    have h := congrArg (fun g : C(P,ℝ) => g z) hExt
    simpa using h
  let clamp : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,min z.2 b)
  have hclamp : Continuous clamp :=
    continuous_fst.prodMk (continuous_snd.min continuous_const)
  let e : PParabolic.Space n × ℝ → ℝ := fun z => E (clamp z)
  have heC : Continuous e := E.continuous.comp hclamp
  have heOnP : ∀ z : P, e z = f z := by
    intro z
    have hcz : clamp z = z := by
      rcases z.property with hbottom | hlat
      · rcases hbottom with ⟨_,ht⟩
        have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
        ext <;> simp [clamp,ht',hab.le]
      · rcases hlat with ⟨_,ht⟩
        simp [clamp,min_eq_left ht.2]
    change E (clamp z) = f z
    rw [hcz]
    exact hExtEval z
  have heFrozen : ∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t)=e (x,b) := by
    intro x hx t ht
    simp [e,clamp,min_eq_right ht.1]
  obtain ⟨L,hL,hKL,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨χ,hχ,hχc,hχL,_hχ01,hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_interior hKL
  let e0 : PParabolic.Space n × ℝ → ℝ := fun z => χ z*e z
  have he0C : Continuous e0 := hχ.continuous.mul heC
  have he0c : HasCompactSupport e0 := by
    change HasCompactSupport (χ*e)
    exact hχc.mul_right
  have he0support : tsupport e0 ⊆ interior L :=
    tsupport_mul_subset_left.trans hχL
  have he0K (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : e0 z=e z := by
    have hone := hχone.self_of_nhdsSet z hz
    simp [e0,hone]
  have hApprox (j : ℕ) : ∃ G : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ L ∧
        ∀ z, |G z-e0 z| ≤ 1/((j:ℝ)+1) := by
    have hε : 0 < 1/((j:ℝ)+1) := by positivity
    obtain ⟨G,hGd,hGc,hGL,hGerr⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_approximation_in_compact he0C he0c hL he0support hε
    exact ⟨G,hGd,hGc,hGL,hGerr⟩
  choose G hG using hApprox
  let F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ) := fun j =>
    ⟨G j,univ,isOpen_univ,subset_univ _,(hG j).1.contDiffOn⟩
  have hPoint : ∀ j, ∀ z ∈ K, |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1) := by
    intro j z hz
    change |G j z-e z| ≤ 1/((j:ℝ)+1)
    rw [← he0K z hz]
    exact (hG j).2.2.2 z
  have hUniform : TendstoUniformlyOn (fun j => (F j).toFun) e atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨J,hJ⟩ := exists_nat_gt (1/ε)
    refine Filter.eventually_atTop.2 ⟨J,?_⟩
    intro j hj z hz
    have hj' : 1/ε < (j:ℝ) := lt_of_lt_of_le hJ (by exact_mod_cast hj)
    have hj'' : 1/ε < (j:ℝ)+1 := by linarith
    have hjε : 1/((j:ℝ)+1)<ε :=
      (div_lt_iff₀ (by positivity : (0:ℝ)<(j:ℝ)+1)).2 (by
        nlinarith [((div_lt_iff₀ hε).mp hj'')])
    have h := hPoint j z hz
    rw [Real.dist_eq]
    change |e z-G j z|<ε
    exact lt_of_le_of_lt (by rw [abs_sub_comm]; exact h) hjε
  exact ⟨e,F,heC,heOnP,heFrozen,hPoint,hUniform⟩

end Wiener.Comparison

namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff

private theorem exists_uniform_limit_of_uniform_cauchy_union
    {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (u : ℕ → α → ℝ) (hu : ∀ j, Continuous (u j))
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ i ≥ J, ∀ j ≥ J, ∀ z : α, |u i z-u j z|<ε) :
    ∃ v : C(α,ℝ), TendstoUniformly (fun j z => u j z) v atTop := by
  let cseq : ℕ → C(α,ℝ) := fun j => ⟨u j,hu j⟩
  have hcseq : CauchySeq cseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨J,hJ⟩ := hCauchy (ε/2) (by linarith)
    refine ⟨J,?_⟩
    intro i hi j hj
    rw [ContinuousMap.dist_lt_iff (by linarith : 0<ε)]
    intro z
    rw [Real.dist_eq]
    exact lt_trans (hJ i hi j hj z) (by linarith)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hcseq
  exact ⟨v,(ContinuousMap.tendsto_iff_tendstoUniformly).mp hv⟩

/-- One smooth lifting and solution family is constructed on the whole
    distinct-face finite union. Its approximating solutions are continuous on
    the common enlarged cylinder, including a neighborhood of the old top. -/
private theorem exists_distinct_box_union_common_dirichlet_family_source
    {n N : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1)<p.val) (hp2 : p.val ≠ 2)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a<b) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a b
    ∀ f : C(P,ℝ),
      ∃ (δ : ℝ), 0<δ ∧ ∃ (e : PParabolic.Space n × ℝ → ℝ)
        (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (u : ℕ → PParabolic.Space n × ℝ → ℝ) (v : PParabolic.Space n × ℝ → ℝ),
        a<b+δ ∧ Continuous e ∧ (∀ z : P, e z=f z) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t)=e (x,b)) ∧
        (∀ j z, z ∈ closure D ×ˢ Icc a (b+δ) →
          |(F j).toFun z-e z|≤1/((j:ℝ)+1)) ∧
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ)) ∧
        (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a (b+δ)) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
          ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b+δ)),
            u j z=(F j).toFun z) ∧
        Equicontinuous (fun j (z : K) => u j z) ∧
        (∀ ε : ℝ, 0<ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
          ∀ z ∈ K, |u i z-u j z|<ε) ∧
        ContinuousOn v K ∧ TendstoUniformlyOn u v atTop K ∧
        (∀ z : P, v z=f z) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  intro f
  let δ : ℝ := 1
  have hδ : 0<δ := by norm_num [δ]
  have hext : a<b+δ := by dsimp [δ]; linarith
  have hDopen : IsOpen D := isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hDb : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  obtain ⟨e,F,heC,heP,heFrozen,hFpoint,hFuniform⟩ :=
    exists_common_enlarged_smooth_boundary_approximation_for_union D hDopen hDb
      a b δ hab hδ f f.continuous
  obtain ⟨M,C,hDunion,hProps,_hComponent,hPair⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components_with_disjoint_closures hn lo hi hbox hfaces
  have hopen : ∀ j, IsOpen (C j) := fun j => (hProps j).2.1
  have hbounded : ∀ j, Bornology.IsBounded (C j) := fun j => (hProps j).2.2.1
  have hconnected : ∀ j, IsConnected (C j) := fun j => (hProps j).2.2.2.1
  have hlip : ∀ j, PParabolic.Analysis.HasLipschitzBoundary (C j) := fun j => (hProps j).2.2.2.2
  have hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact (hPair hij).mono subset_closure subset_closure
  have hpRange : (2*(n:ℝ)/((n:ℝ)+1)<p.val ∧ p.val<2) ∨ 2<p.val := by
    rcases lt_or_gt_of_ne hp2 with hpSmall | hpLarge
    · exact Or.inl ⟨hp,hpSmall⟩
    · exact Or.inr hpLarge
  have hDir := PParabolic.Dirichlet.Internal.Comparison.finite_disjoint_lipschitz_dirichlet_source hn p hpRange C
    hopen hbounded hconnected hlip hdisjoint a (b+δ) hext
  rw [← hDunion] at hDir
  let Pe : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b+δ))
  let Ke : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (b+δ)
  have hOne (j : ℕ) : ∃ w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn w Ke ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) w ∧
      ∀ z ∈ Pe, w z=(F j).toFun z := by
    have hPeKe (z : Pe) : (z : PParabolic.Space n × ℝ) ∈ Ke := by
      rcases z.property with hbottom | hlat
      · rcases hbottom with ⟨hx,ht⟩
        have ht' : (z : PParabolic.Space n × ℝ).2 = a := by simpa using ht
        refine ⟨hx,?_⟩
        rw [ht']
        exact ⟨le_rfl,hext.le⟩
      · exact ⟨frontier_subset_closure hlat.1,
          ⟨hlat.2.1,le_trans hlat.2.2 (by linarith)⟩⟩
    have hFcont : ContinuousOn (F j).toFun Pe :=
      (F j).smooth.continuousOn.mono fun z hz => (F j).contains (hPeKe ⟨z,hz⟩)
    let fj : C(Pe,ℝ) :=
      ⟨fun z => (F j).toFun z,
        continuousOn_iff_continuous_domRestrict.mp hFcont⟩
    obtain ⟨w,hwC,hwWeak,hwBdry,_huniq⟩ := hDir.1 fj
    refine ⟨w,hwC,hwWeak,?_⟩
    intro z hz
    have hh := hwBdry z hz
    change w z = (F j).toFun z at hh
    exact hh
  choose u huData using hOne
  have hPeSubKe (z : Pe) : (z : PParabolic.Space n × ℝ) ∈ Ke := by
    rcases z.property with hbottom | hlat
    · rcases hbottom with ⟨hx,ht⟩
      have ht' : (z : PParabolic.Space n × ℝ).2=a := by simpa using ht
      refine ⟨hx,?_⟩
      rw [ht']
      exact ⟨le_rfl,hext.le⟩
    · exact ⟨frontier_subset_closure hlat.1,
        ⟨hlat.2.1,le_trans hlat.2.2 (by linarith)⟩⟩
  have hPtoPe : P ⊆ Pe := by
    intro z hz
    rcases hz with hbottom | hlat
    · exact Or.inl hbottom
    · exact Or.inr ⟨hlat.1,hlat.2.1,le_trans hlat.2.2 (by linarith)⟩
  have hU : IsOpen (D ×ˢ Ioo a b) := hDopen.prod isOpen_Ioo
  have hOldSubExt : D ×ˢ Ioo a b ⊆ D ×ˢ Ioo a (b+δ) := by
    intro z hz
    exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 (by linarith)⟩
  have hKcompact : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  have hKtoKe : K ⊆ Ke := by
    rintro z ⟨hx,ht,htb⟩
    exact ⟨hx,ht,le_trans htb (by linarith)⟩
  have huOldData (j : ℕ) : ContinuousOn (u j) K ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) (u j) := by
    refine ⟨(huData j).1.mono hKtoKe,weakSolutionOn_mono_boxUnion p hOldSubExt (u j) (huData j).2.1⟩
  have hboundaryApprox (i j : ℕ) (z : P) :
      |u i z-u j z| ≤ 1/((i:ℝ)+1)+1/((j:ℝ)+1) := by
    have hzPe : (z : PParabolic.Space n × ℝ) ∈ Pe := hPtoPe z.property
    have hiB := (huData i).2.2 z hzPe
    have hjB := (huData j).2.2 z hzPe
    have hzi : (z : PParabolic.Space n × ℝ) ∈ closure D ×ˢ Icc a (b+δ) := hPeSubKe ⟨z,hzPe⟩
    have hFi := hFpoint i z hzi
    have hFj := hFpoint j z hzi
    rw [hiB,hjB]
    calc
      |(F i).toFun z-(F j).toFun z| =
          |((F i).toFun z-e z)+(e z-(F j).toFun z)| := by congr 1; ring
      _ ≤ |(F i).toFun z-e z|+|e z-(F j).toFun z| := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact norm_add_le _ _
      _ ≤ 1/((i:ℝ)+1)+1/((j:ℝ)+1) := add_le_add hFi (by simpa [abs_sub_comm] using hFj)
  have toSub (w : PParabolic.Space n × ℝ → ℝ)
      (hw : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w) :
      PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) w := by
    have hw' : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w := by
      simpa [PParabolic.spaceTimeCylinder] using hw
    rcases hw' with ⟨hLocal,G,hG,hEq⟩
    exact ⟨hLocal,G,hG,fun φ hφ => (hEq φ).le⟩
  have toSuper (w : PParabolic.Space n × ℝ → ℝ)
      (hw : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w) :
      PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) w := by
    have hw' : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) w := by
      simpa [PParabolic.spaceTimeCylinder] using hw
    rcases hw' with ⟨hLocal,G,hG,hEq⟩
    exact ⟨hLocal,G,hG,fun φ hφ => (hEq φ).symm.le⟩
  have hCauchy : ∀ ε : ℝ, 0<ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      ∀ z ∈ K, |u i z-u j z|<ε := by
    intro ε hε
    obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
    refine ⟨J,?_⟩
    intro i hi j hj z hz
    let r : ℝ := 1/((i:ℝ)+1)+1/((j:ℝ)+1)
    have hJmul : (2:ℝ)<(J:ℝ)*ε := (div_lt_iff₀ hε).mp hJ
    have hiR : (J:ℝ)≤(i:ℝ) := by exact_mod_cast hi
    have hjR : (J:ℝ)≤(j:ℝ) := by exact_mod_cast hj
    have hr : r<ε := by
      dsimp [r]
      have h1 : 1/((i:ℝ)+1)≤1/((J:ℝ)+1) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith
      have h2 : 1/((j:ℝ)+1)≤1/((J:ℝ)+1) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith
      have hJrec : 2/((J:ℝ)+1)<ε := by
        apply (div_lt_iff₀ (by positivity : (0:ℝ)<(J:ℝ)+1)).2
        nlinarith
      calc
        r ≤ 1/((J:ℝ)+1)+1/((J:ℝ)+1) := by dsimp [r]; exact add_le_add h1 h2
        _ = 2/((J:ℝ)+1) := by ring
        _ < ε := hJrec
    have hbdUp : ∀ y ∈ P, u i y≤u j y+r := by
      intro y hy
      have h := hboundaryApprox i j ⟨y,hy⟩
      have hle := (abs_le.mp h).2
      dsimp [r]
      linarith
    have hbdDown : ∀ y ∈ P, u j y≤u i y+r := by
      intro y hy
      have h := hboundaryApprox j i ⟨y,hy⟩
      have hle := (abs_le.mp h).2
      dsimp [r]
      have habs := hboundaryApprox i j ⟨y,hy⟩
      have hleft := (abs_le.mp habs).1
      linarith
    have hshiftC (j : ℕ) : ContinuousOn (fun y => u j y+r) K :=
      (huOldData j).1.add continuousOn_const
    have hUp := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDb a b hab
      (u i) (fun y => u j y+r) (huOldData i).1 (hshiftC j)
      (toSub (u i) (huOldData i).2)
      (PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder (toSuper (u j) (huOldData j).2) r)
      hbdUp
    have hDown := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDb a b hab
      (u j) (fun y => u i y+r) (huOldData j).1 (hshiftC i)
      (toSub (u j) (huOldData j).2)
      (PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder (toSuper (u i) (huOldData i).2) r)
      hbdDown
    have hle1 := hUp z hz
    have hle2 := hDown z hz
    have habs : |u i z-u j z|≤r := by
      apply abs_le.mpr
      constructor <;> dsimp [r] at * <;> linarith
    exact lt_of_le_of_lt habs hr
  let Ksub : Type := {z : PParabolic.Space n × ℝ // z∈K}
  have hKsubcompact : CompactSpace Ksub := isCompact_iff_compactSpace.mp hKcompact
  let uK : ℕ → Ksub → ℝ := fun j z => u j z
  have huK : ∀ j, Continuous (uK j) := by
    intro j
    exact (continuousOn_iff_continuous_domRestrict).mp (huOldData j).1
  have hCauchyK : ∀ ε : ℝ, 0<ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      ∀ z : Ksub, |uK i z-uK j z|<ε := by
    intro ε hε
    obtain ⟨J,hJ⟩ := hCauchy ε hε
    exact ⟨J,by intro i hi j hj z; exact hJ i hi j hj z z.property⟩
  have hEqui : Equicontinuous (fun j (z : Ksub) => uK j z) :=
    equicontinuous_of_uniform_cauchy_boxUnion uK huK hCauchyK
  obtain ⟨vK,hvUniform⟩ := @exists_uniform_limit_of_uniform_cauchy_union Ksub _
    hKsubcompact uK huK hCauchyK
  obtain ⟨V,hExt⟩ := ContinuousMap.exists_extension
    (isClosed_closure.prod isClosed_Icc).isClosedEmbedding_subtypeVal vK
  let v : PParabolic.Space n × ℝ → ℝ := V
  have hvEq (z : Ksub) : v z = vK z := by
    have h := congrArg (fun g : C(Ksub,ℝ) => g z) hExt
    simpa [v] using h
  have hvC : ContinuousOn v K := V.continuous.continuousOn
  have hvUniformOn : TendstoUniformlyOn u v atTop K := by
    intro ε hε
    filter_upwards [hvUniform ε hε] with j hj
    intro z hz
    simpa [uK,hvEq ⟨z,hz⟩] using hj ⟨z,hz⟩
  have hvBoundary : ∀ z : P, v z=f z := by
    intro z
    have hzK : (z : PParabolic.Space n × ℝ)∈K := by
      rcases z.property with hbottom | hlat
      · rcases hbottom with ⟨hx,ht⟩
        have ht' : (z : PParabolic.Space n × ℝ).2=a := by simpa using ht
        refine ⟨hx,?_⟩
        rw [ht']
        exact ⟨le_rfl,hab.le⟩
      · exact ⟨frontier_subset_closure hlat.1,hlat.2⟩
    have hlimU : Tendsto (fun j => u j z) atTop (𝓝 (v z)) :=
      hvUniformOn.tendsto_at hzK
    have hzExt : (z : PParabolic.Space n × ℝ) ∈ closure D ×ˢ Icc a (b+δ) := by
      exact ⟨hzK.1,hzK.2.1,le_trans hzK.2.2 (by linarith)⟩
    have hlimF : Tendsto (fun j => (F j).toFun z) atTop (𝓝 (f z)) := by
      have ht := hFuniform.tendsto_at hzExt
      simpa only [heP z] using ht
    have hEqBoundary (j : ℕ) : u j z=(F j).toFun z :=
      (huData j).2.2 z (by
        rcases z.property with hb | hl
        · rcases hb with ⟨hx,ht⟩
          have ht' : (z : PParabolic.Space n × ℝ).2=a := by simpa using ht
          exact Or.inl ⟨hx,by rw [ht']; simp⟩
        · exact Or.inr ⟨hl.1,hl.2.1,le_trans hl.2.2 (by linarith)⟩)
    have hlimU' : Tendsto (fun j => (F j).toFun z) atTop (𝓝 (v z)) := by
      simpa only [hEqBoundary] using hlimU
    exact tendsto_nhds_unique hlimU' hlimF
  have hweakOld : ∀ j, PParabolic.IsWeakSolution p
      (D ×ˢ Ioo a b) (u j) := fun j => (huOldData j).2
  have hparabolic : ∀ j, PParabolic.IsPParabolic p
      (D ×ˢ Ioo a b) (u j) := by
    intro j
    change ContinuousOn (u j) (D ×ˢ Ioo a b) ∧ _
    exact ⟨(huOldData j).1.mono (by
      intro z hz
      exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩),hweakOld j⟩
  have hKbound := PParabolic.Dirichlet.Internal.Comparison.continuous_uniform_limit_sequence_abs_bound hKcompact u v
    (fun j => (huOldData j).1) hvC hvUniformOn
  have hUniformLocal : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E →
      E ⊆ D ×ˢ Ioo a b → TendstoUniformlyOn u v atTop E := by
    intro E hE hEU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvUniformOn ε hε] with j hj
    intro z hz
    exact hj z (by
      have hzK : z∈K := ⟨subset_closure (hEU hz).1,(hEU hz).2.1.le,(hEU hz).2.2.le⟩
      exact hzK)
  have hBoundLocal : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E →
      E ⊆ D ×ˢ Ioo a b → ∃ M : ℝ, ∀ j, ∀ z ∈ E, |u j z|≤M := by
    intro E hE hEU
    obtain ⟨B,hB0,hB⟩ := hKbound
    exact ⟨B,fun j z hz => hB j z (by
      have hzK : z∈K := ⟨subset_closure (hEU hz).1,(hEU hz).2.1.le,(hEU hz).2.2.le⟩
      exact hzK)⟩
  have hlimit := PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit
    hn p (D ×ˢ Ioo a b) hU u v hparabolic hBoundLocal hUniformLocal
  refine ⟨δ,hδ,e,F,u,v,hext,heC,heP,heFrozen,hFpoint,hFuniform,?_,hEqui,?_,hvC,hvUniformOn,hvBoundary,?_⟩
  · intro j
    exact huData j
  · exact hCauchy
  · exact hlimit.1.2

end Wiener.Comparison

end

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff

private theorem weak_solution_sub_for_box_union {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u) :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) u := by
  have hu' : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u := by
    simpa [PParabolic.spaceTimeCylinder] using hu
  rcases hu' with ⟨hl,G,hG,hEq⟩
  exact ⟨hl,G,hG,fun φ _ => (hEq φ).le⟩

private theorem weak_solution_super_for_box_union {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u) :
    PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) u := by
  have hu' : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u := by
    simpa [PParabolic.spaceTimeCylinder] using hu
  rcases hu' with ⟨hl,G,hG,hEq⟩
  exact ⟨hl,G,hG,fun φ _ => (hEq φ).symm.le⟩

/-- The one global smooth boundary datum and continuous solution agree on each
component with the lifted energy construction on the common interval. -/
private theorem finite_component_lifted_slice_agreement {n m : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (C : Fin m → Set (PParabolic.Space n))
    (hD : D = ⋃ j, C j)
    (hProps : ∀ j, IsOpen (C j) ∧ Bornology.IsBounded (C j) ∧
      IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (b+δ)) (u : PParabolic.Space n × ℝ → ℝ)
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (huW : PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) u)
    (huB : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), u z = F.toFun z) :
    ∃ (hext : a < b+δ) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (Fc : ∀ j, PParabolic.Existence.Replacement.SmoothLifting (C j) a (b+δ))
      (W : ∀ j, PParabolic.FunctionSpaces.Evolution.HPath (C j) a (b+δ)),
      (∀ j, (Fc j).toFun = F.toFun) ∧
      (∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (hProps j).1 (hProps j).2.1
        he hext (Fc j) 0 (W j)) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
          (fun x => W j ⟨t.val,t.property.1,
            le_trans t.property.2 (le_of_lt (lt_add_of_pos_right b hδ))⟩ x + F.toFun (x,t.val))) := by
  classical
  have hext : a < b+δ := lt_trans hab (lt_add_of_pos_right b hδ)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    apply lt_trans _ hp
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hsub (j : Fin m) : C j ⊆ D := by
    rw [hD]
    exact subset_iUnion C j
  have hfront (j : Fin m) : frontier (C j) ⊆ frontier D := by
    rw [hD]
    exact finite_disjoint_open_frontier_subset_source C (fun i => (hProps i).1) hdisjoint j
  have hPj (j : Fin m) :
      (closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a b) ⊆
        (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b) := by
    intro z hz
    rcases hz with hbot | hlat
    · exact Or.inl ⟨closure_mono (hsub j) hbot.1,hbot.2⟩
    · exact Or.inr ⟨hfront j hlat.1,hlat.2⟩
  let Fc : ∀ j, PParabolic.Existence.Replacement.SmoothLifting (C j) a (b+δ) := fun j =>
    ⟨F.toFun,F.neighborhood,F.isOpen,
      fun z hz => F.contains ⟨closure_mono (hsub j) hz.1,hz.2⟩,F.smooth⟩
  have hOne (j : Fin m) : ∃ W : PParabolic.FunctionSpaces.Evolution.HPath (C j) a (b+δ),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (hProps j).1 (hProps j).2.1 he hext (Fc j) 0 W ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
          (fun x => W ⟨t.val,t.property.1,
            le_trans t.property.2 (le_of_lt (lt_add_of_pos_right b hδ))⟩ x + F.toFun (x,t.val)) := by
    obtain ⟨hext',he',W,v,hW,hvC,hvW,hvSlice,hvB⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative hn p hp hp2 (C j)
        (hProps j).1 (hProps j).2.2.1 (hProps j).2.1 (hProps j).2.2.2
        a b δ hab hδ (Fc j)
    have hKsub : closure (C j) ×ˢ Icc a b ⊆ closure D ×ˢ Icc a b :=
      Set.prod_mono (closure_mono (hsub j)) subset_rfl
    have hUsub : C j ×ˢ Ioo a b ⊆ D ×ˢ Ioo a (b+δ) := by
      intro z hz
      exact ⟨hsub j hz.1,hz.2.1,lt_trans hz.2.2 (lt_add_of_pos_right b hδ)⟩
    have hVsub : C j ×ˢ Ioo a b ⊆ C j ×ˢ Ioo a (b+δ) := by
      intro z hz
      exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 (lt_add_of_pos_right b hδ)⟩
    have huOld := weakSolutionOn_mono_boxUnion p hUsub u huW
    have hvOld := weakSolutionOn_mono_boxUnion p hVsub v hvW
    have hbd (z : PParabolic.Space n × ℝ) (hz : z ∈ (closure (C j) ×ˢ {a}) ∪
        (frontier (C j) ×ˢ Icc a b)) : u z = v z := by
      rw [huB z (hPj j hz),hvB z hz]
    have huv := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p (C j) (hProps j).1 (hProps j).2.1
      a b hab u v (huC.mono hKsub) hvC
      (weak_solution_sub_for_box_union p (C j) a b u huOld)
      (weak_solution_super_for_box_union p (C j) a b v hvOld)
      (fun z hz => (hbd z hz).le)
    have hvu := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p (C j) (hProps j).1 (hProps j).2.1
      a b hab v u hvC (huC.mono hKsub)
      (weak_solution_sub_for_box_union p (C j) a b v hvOld)
      (weak_solution_super_for_box_union p (C j) a b u huOld)
      (fun z hz => (hbd z hz).symm.le)
    have hEq (z : PParabolic.Space n × ℝ) (hz : z ∈ closure (C j) ×ˢ Icc a b) : u z = v z :=
      le_antisymm (huv z hz) (hvu z hz)
    refine ⟨W,hW,?_⟩
    intro t
    have hs := hvSlice ⟨t.val,t.property.1,
      le_trans t.property.2 (le_of_lt (lt_add_of_pos_right b hδ))⟩
    filter_upwards [hs,ae_restrict_mem (hProps j).1.measurableSet] with x hx hxC
    have hux : u (x,t.val) = v (x,t.val) :=
      hEq (x,t.val) ⟨subset_closure hxC,t.property.1,t.property.2⟩
    simpa only [Fc] using hux.trans hx
  choose W hW hSlices using hOne
  exact ⟨hext,he,Fc,W,fun _ => rfl,hW,hSlices⟩

end Wiener.Comparison
end

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff

/-- The function returned here is the actual bottom or lateral cap. Its
coefficient conditions, equations, and complementary-boundary domination
are asserted for that very function. -/
private theorem box_union_boundary_cap_with_formula {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a d : ℝ) (z : PParabolic.Space n × ℝ) (N : Set (PParabolic.Space n × ℝ)) (M : ℝ)
    (hcap : PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p D hD hDb hDl a d z N M) :
    ∃ B : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn B (closure D ×ˢ Icc a d) ∧ B z = 0 ∧
      (∀ w ∈ closure D ×ˢ Icc a d, 0 ≤ B w) ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun w => -B w) ∧
      (∀ w ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N, M ≤ B w) ∧
      ((z.2 = a ∧ ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
          (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
          B = PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p z.1 a K L) ∨
        (z.1 ∈ frontier D ∧ z.2 ∈ Ioo a d ∧
          ∃ (r : ℝ) (g : PParabolic.Space n → ℝ) (ell : PParabolic.FunctionSpaces.W1pFunction D p.q)
            (v : PParabolic.Space n → ℝ) (A L : ℝ),
            0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
            (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
            (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-z.1) < s → g x = 0) ∧
            (∀ x, r ≤ PParabolic.spatialLength (x-z.1) → g x = 1) ∧
            PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g ell ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl ell ∧
            v =ᵐ[volume.restrict D] ell.toFun ∧ ContinuousOn v (closure D) ∧
            (∀ x ∈ frontier D, v x = g x) ∧ v z.1 = 0 ∧
            (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x) ∧
            (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-z.1) → 1 ≤ v x) ∧
            (∀ (a' d' c' ε' A' L' t0' : ℝ), a' < d' → 0 ≤ A' → 0 ≤ L' →
              L' ≤ A'^(p.val-1) →
              let upper := fun w : PParabolic.Space n × ℝ => c'+ε'+A'*v w.1+L'*|w.2-t0'|
              let lower := fun w : PParabolic.Space n × ℝ => c'-ε'-A'*v w.1-L'*|w.2-t0'|
              let G := fun w : PParabolic.Space n × ℝ => A' • PParabolic.HilbertVec.ofVec (ell.grad w.1)
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' upper G ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' lower (fun w => -G w) ∧
              PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a' d') upper ∧
              PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a' d') lower ∧
              Filter.Tendsto upper (𝓝[closure D ×ˢ Icc a' d'] (z.1,t0')) (𝓝 (c'+ε')) ∧
              Filter.Tendsto lower (𝓝[closure D ×ˢ Icc a' d'] (z.1,t0')) (𝓝 (c'-ε'))) ∧
            0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
            B = fun w => A*v w.1+L*|w.2-z.2|)) := by
  classical
  rcases hcap with ⟨ht,hx,hdata⟩ | ⟨hx,ht,hdata⟩
  · rcases hdata with ⟨K,L,hK,hL,hflux,hcont,hzero,hsup,hsub,hnonneg,hdom⟩
    let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p z.1 a K L
    have hBz : B z = 0 := by
      have hpair : z = (z.1,a) := by ext <;> simp [ht]
      rw [hpair]
      exact hzero
    refine ⟨B,hcont.continuousOn,hBz,?_,hsup,hsub,hdom,?_⟩
    · intro w hw
      exact hnonneg w hw.2.1
    · exact Or.inl ⟨ht,K,L,hK,hL,hflux,rfl⟩
  · rcases hdata with ⟨r,g,ell,v,A,L,hr,hg,hg01,hgnear,hgone,htrace,
      hpoisson,hvae,hvC,hvboundary,hvx0,hvnonneg,hvpos,hvcap,hstrict,
      hA0,hL0,hAL,hBcont,hBzero,hBnonneg,hBsup,hBsub,hBdom⟩
    let B : PParabolic.Space n × ℝ → ℝ := fun w => A*v w.1+L*|w.2-z.2|
    exact ⟨B,hBcont,hBzero,hBnonneg,hBsup,hBsub,hBdom,
      Or.inr ⟨hx,ht,r,g,ell,v,A,L,hr,hg,hg01,hgnear,hgone,htrace,
        hpoisson,hvae,hvC,hvboundary,hvx0,hvnonneg,hvpos,hvcap,hstrict,
        hA0,hL0,hAL,rfl⟩⟩

end Wiener.Comparison
end

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff

/-- A component cap controls the common global family in a neighborhood which
meets no other component. The cap dominates a positive prescribed data bound
at an actual point of its complementary parabolic boundary. -/
private theorem finite_union_cap_sandwich_at_point {n m : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (C : Fin m → Set (PParabolic.Space n)) (hD : D = ⋃ j, C j)
    (hProps : ∀ j, (C j).Nonempty ∧ IsOpen (C j) ∧ Bornology.IsBounded (C j) ∧
      IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j))
    (hPair : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))))
    (a b d : ℝ) (hab : a<b) (hbd : b<d)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ)
    (hz : z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b))
    (c ε T : ℝ) (hT : 0 ≤ T) (J : ℕ)
    (N0 : Set (PParabolic.Space n × ℝ)) (hN0open : IsOpen N0) (hN0 : N0 ∈ 𝓝 z)
    (hlocal : ∀ i ≥ J, ∀ w ∈ closure D ×ˢ Icc a b, w ∈ N0 → |u i w-c| ≤ ε) :
    ∃ (j : Fin m) (N : Set (PParabolic.Space n × ℝ)) (B : PParabolic.Space n × ℝ → ℝ),
      IsOpen N ∧ N ∈ 𝓝 z ∧
      ContinuousOn B (closure (C j) ×ˢ Icc a d) ∧ B z = 0 ∧
      (∀ w ∈ closure (C j) ×ˢ Icc a d, 0 ≤ B w) ∧
      PParabolic.IsWeakSupersolution p ((C j) ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p ((C j) ×ˢ Ioo a d) (fun w => -B w) ∧
      (∀ w ∈ ((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a d)) \ N,
        2*T+1 ≤ B w) ∧
      (∃ w ∈ ((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a d)) \ N,
        2*T+1 ≤ B w) ∧ B ≠ (fun _ => 0) ∧
      (∀ w ∈ closure D ×ˢ Icc a b, w ∈ N →
        w ∈ closure (C j) ×ˢ Icc a d) ∧
      ((z.2 = a ∧ ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
          (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
          B = PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p z.1 a K L) ∨
        (z.1 ∈ frontier (C j) ∧ z.2 ∈ Ioo a d ∧
          ∃ (r : ℝ) (g : PParabolic.Space n → ℝ) (ell : PParabolic.FunctionSpaces.W1pFunction (C j) p.q)
            (v : PParabolic.Space n → ℝ) (A L : ℝ),
            0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
            (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
            (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-z.1) < s → g x = 0) ∧
            (∀ x, r ≤ PParabolic.spatialLength (x-z.1) → g x = 1) ∧
            PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p (C j) g ell ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p (C j) (hProps j).2.1 (hProps j).2.2.1 (hProps j).2.2.2.2 ell ∧
            v =ᵐ[volume.restrict (C j)] ell.toFun ∧ ContinuousOn v (closure (C j)) ∧
            (∀ x ∈ frontier (C j), v x = g x) ∧ v z.1 = 0 ∧
            (∀ x ∈ closure (C j), 0 ≤ v x) ∧ (∀ x ∈ (C j), 0 < v x) ∧
            (∀ x ∈ frontier (C j), r ≤ PParabolic.spatialLength (x-z.1) → 1 ≤ v x) ∧
            (∀ (a' d' c' ε' A' L' t0' : ℝ), a' < d' → 0 ≤ A' → 0 ≤ L' →
              L' ≤ A'^(p.val-1) →
              let upper := fun w : PParabolic.Space n × ℝ => c'+ε'+A'*v w.1+L'*|w.2-t0'|
              let lower := fun w : PParabolic.Space n × ℝ => c'-ε'-A'*v w.1-L'*|w.2-t0'|
              let G := fun w : PParabolic.Space n × ℝ => A' • PParabolic.HilbertVec.ofVec (ell.grad w.1)
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (C j) a' d' upper G ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (C j) a' d' lower (fun w => -G w) ∧
              PParabolic.IsWeakSupersolution p ((C j) ×ˢ Ioo a' d') upper ∧
              PParabolic.IsWeakSubsolution p ((C j) ×ˢ Ioo a' d') lower ∧
              Filter.Tendsto upper (𝓝[closure (C j) ×ˢ Icc a' d'] (z.1,t0')) (𝓝 (c'+ε')) ∧
              Filter.Tendsto lower (𝓝[closure (C j) ×ˢ Icc a' d'] (z.1,t0')) (𝓝 (c'-ε'))) ∧
            0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
            B = fun w => A*v w.1+L*|w.2-z.2|)) ∧
      (∀ i ≥ J, ∀ w ∈ closure D ×ˢ Icc a b, w ∈ N →
        c-ε-B w ≤ u i w ∧ u i w ≤ c+ε+B w) := by
  classical
  have hDopen : IsOpen D := by rw [hD]; exact isOpen_iUnion (fun j => (hProps j).2.1)
  have hclosure : closure D = ⋃ j, closure (C j) := by rw [hD,closure_iUnion_of_finite]
  have hzcl : z.1 ∈ closure D := by
    rcases hz with hb | hl
    · exact hb.1
    · exact frontier_subset_closure hl.1
  rw [hclosure] at hzcl
  obtain ⟨j,hzj⟩ := mem_iUnion.mp hzcl
  let s : Finset (Fin m) := Finset.univ.erase j
  let U : Set (PParabolic.Space n) := (⋃ k ∈ s, closure (C k))ᶜ
  have hUopen : IsOpen U := (isClosed_biUnion_finset (fun _ _ => isClosed_closure)).isOpen_compl
  have hzU : z.1 ∈ U := by
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨hks,hzk⟩ := mem_iUnion.mp hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hks).1
    exact Set.disjoint_left.mp (hPair hkj.symm) hzj hzk
  have hzt : z.2 < d := by
    rcases hz with hb | hl
    · have ht : z.2=a := by simpa using hb.2
      rw [ht]
      exact lt_trans hab hbd
    · exact lt_of_le_of_lt hl.2.2 hbd
  let N : Set (PParabolic.Space n × ℝ) := N0 ∩ (U ×ˢ univ) ∩ {w | w.2 < d}
  have hNopen : IsOpen N :=
    (hN0open.inter (hUopen.prod isOpen_univ)).inter (isOpen_lt continuous_snd continuous_const)
  have hzN : z ∈ N := ⟨⟨mem_of_mem_nhds hN0,hzU,mem_univ _⟩,hzt⟩
  have hN : N ∈ 𝓝 z := hNopen.mem_nhds hzN
  have hCsub : C j ⊆ D := by rw [hD]; exact subset_iUnion C j
  have hcap0 := PParabolic.Dirichlet.Internal.Comparison.dirichlet_box_barriers_public_composition hn p hp hp2
    (C j) (hProps j).2.1 (hProps j).2.2.2.1 (hProps j).2.2.1
    (hProps j).2.2.2.2 a d (lt_trans hab hbd)
  have hcap : PParabolic.Dirichlet.Internal.Comparison.BoxUnionBoundaryBarrierAt p (C j) (hProps j).2.1
      (hProps j).2.2.1 (hProps j).2.2.2.2 a d z N (2*T+1) := by
    by_cases hza : z.2=a
    · have hzpair : z = (z.1,a) := by ext <;> simp [hza]
      have hN' : N ∈ 𝓝 (z.1,a) := by rw [← hzpair]; exact hN
      exact Or.inl ⟨hza,hzj,hcap0.2 z.1 hzj N hN' (2*T+1)⟩
    · have hlat : z.1 ∈ frontier D ∧ z.2 ∈ Icc a b := by
        rcases hz with hb | hl
        · have ht : z.2=a := by simpa using hb.2
          exact False.elim (hza ht)
        · exact hl
      have hznotD : z.1 ∉ D := by
        rw [hDopen.frontier_eq] at hlat
        exact hlat.1.2
      have hznotC : z.1 ∉ C j := fun h => hznotD (hCsub h)
      have hzfront : z.1 ∈ frontier (C j) := by
        rw [(hProps j).2.1.frontier_eq]
        exact ⟨hzj,hznotC⟩
      have hta : a < z.2 := lt_of_le_of_ne hlat.2.1 (Ne.symm hza)
      exact Or.inr ⟨hzfront,⟨hta,hzt⟩,
        hcap0.1 z.1 hzfront z.2 ⟨hta,hzt⟩ N hN (2*T+1)⟩
  obtain ⟨B,hBC,hBZ,hBN,hBS,hBs,hDom,hFormula⟩ :=
    box_union_boundary_cap_with_formula p (C j) (hProps j).2.1 (hProps j).2.2.1
      (hProps j).2.2.2.2 a d z N (2*T+1) hcap
  have hKin : ∀ w ∈ closure D ×ˢ Icc a b, w ∈ N →
      w ∈ closure (C j) ×ˢ Icc a d := by
    intro w hw hwN
    have hwU : w.1 ∈ U := hwN.1.2.1
    have hx : w.1 ∈ ⋃ k, closure (C k) := hclosure ▸ hw.1
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have hj : k=j := by
      by_contra hkj
      exact hwU (mem_iUnion.mpr ⟨k,mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hkj,Finset.mem_univ _⟩,hk⟩⟩)
    subst k
    exact ⟨hk,hw.2.1,le_trans hw.2.2 hbd.le⟩
  have hne : C j ≠ univ := by
    let _ : NeZero n := ⟨by omega⟩
    intro h
    have hu : Bornology.IsBounded (univ : Set (PParabolic.Space n)) := by rw [← h]; exact (hProps j).2.2.1
    exact NormedSpace.unbounded_univ ℝ (PParabolic.Space n) hu
  obtain ⟨x,hx⟩ := (hProps j).1
  obtain ⟨y,hy,_hby⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
  have hw : (y,d) ∈ ((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a d)) \ N := by
    refine ⟨Or.inr ⟨hy,le_of_lt (lt_trans hab hbd),le_rfl⟩,?_⟩
    intro h
    exact (lt_irrefl d) h.2
  have hBne : B ≠ (fun _ => 0) := by
    intro heq
    have h := hDom (y,d) hw
    rw [heq] at h
    simp only at h
    linarith
  refine ⟨j,N,B,hNopen,hN,hBC,hBZ,hBN,hBS,hBs,hDom,⟨(y,d),hw,hDom _ hw⟩,hBne,hKin,hFormula,?_⟩
  intro i hi w hwK hwN
  have h := abs_le.mp (hlocal i hi w hwK hwN.1.1)
  have hB := hBN w (hKin w hwK hwN)
  constructor <;> linarith

end Wiener.Comparison
end

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff BigOperators

private theorem finite_union_component_closure_restrict {n m : ℕ}
    (C : Fin m → Set (PParabolic.Space n)) (D : Set (PParabolic.Space n)) (hD : D = ⋃ j, C j)
    (hdisj : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))))
    (j : Fin m) : D ∩ closure (C j) ⊆ C j := by
  rintro x ⟨hxD,hxj⟩
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (hD ▸ hxD)
  by_cases hij : i = j
  · simpa [hij] using hxi
  · exact False.elim ((Set.disjoint_left.mp (hdisj (Ne.symm hij))) hxj
      (subset_closure hxi))

/-- A zero-trace class on a separated component is the restriction of a
zero-trace class on the union. This approximation-defined direction allows
the energy profiles on the components to be combined. -/
private theorem finite_union_component_dirichlet_restriction_exists {n m : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (C : Fin m → Set (PParabolic.Space n))
    (D : Set (PParabolic.Space n)) (hD : D = ⋃ j, C j)
    (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))))
    (hbounded : Bornology.IsBounded D) (j : Fin m)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (by rw [hD]; exact isOpen_iUnion hopen) hbounded) :
    ∃ z : PParabolic.FunctionSpaces.DirichletSpace hn p (hopen j) ((hbounded.subset (by rw [hD]; exact subset_iUnion C j))),
      (z.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (v.scalarLp : PParabolic.Space n → ℝ) ∧
      (z.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
  classical
  let hDopen : IsOpen D := by rw [hD]; exact isOpen_iUnion hopen
  let hCsub : C j ⊆ D := by rw [hD]; exact subset_iUnion C j
  let hDb : Bornology.IsBounded D := hbounded
  obtain ⟨w,hwv,hwg⟩ := v.toClass.property
  have hDcl : D ∩ closure (C j) ⊆ C j :=
    finite_union_component_closure_restrict C D hD hdisj j
  have hvalmem : MemLp (w.toW1pFunction.toFun) p.q (volume.restrict (C j)) :=
    w.toW1pFunction.memLp.mono_measure (Measure.restrict_mono hCsub le_rfl)
  have hgradmem (i : Fin n) :
      MemLp (fun x => w.toW1pFunction.grad x i) p.q (volume.restrict (C j)) :=
    (w.toW1pFunction.gradMemLp i).mono_measure (Measure.restrict_mono hCsub le_rfl)
  have hCut (k : ℕ) : ∃ χ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ C j ∧ ∀ᶠ x in 𝓝ˢ (tsupport (w.approx k) ∩ closure (C j)), χ x=1 := by
    let K : Set (PParabolic.Space n) := tsupport (w.approx k)
    have hK : IsCompact K := (w.approx_hasCompactSupport k).isCompact
    have hKC : IsCompact (K ∩ closure (C j)) := hK.inter_right isClosed_closure
    have hKCsub : K ∩ closure (C j) ⊆ C j := by
      rintro x ⟨hxK,hxC⟩
      exact hDcl ⟨w.approx_support_subset k hxK,hxC⟩
    obtain ⟨χ,hχ,hχc,hχs,_,hχone⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKC (hopen j) hKCsub
    exact ⟨χ,hχ,hχc,hχs,hχone⟩
  choose χ hχ hχc hχs hχone using hCut
  let ψ (k : ℕ) : PParabolic.Space n → ℝ := χ k * w.approx k
  have hψsmooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := by
    exact (hχ k).mul (w.approx_smooth k)
  have hψcompact (k : ℕ) : HasCompactSupport (ψ k) := by
    exact (hχc k).mul_right
  have hψsupport (k : ℕ) : tsupport (ψ k) ⊆ C j := by
    exact tsupport_mul_subset_left.trans (hχs k)
  have hψvalue (k : ℕ) (x : PParabolic.Space n) (hx : x ∈ C j) : ψ k x = w.approx k x := by
    classical
    change χ k x * w.approx k x = _
    by_cases hxK : x ∈ tsupport (w.approx k)
    · have hone : χ k x = 1 :=
        subset_of_mem_nhdsSet (hχone k) ⟨hxK,subset_closure hx⟩
      simp [hone]
    · have hz : w.approx k x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [hz]
  have hψgrad (k : ℕ) (x : PParabolic.Space n) (hx : x ∈ C j) (i : Fin n) :
      (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
        (fderiv ℝ (w.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    classical
    change (fderiv ℝ (χ k * w.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    have hmul (y : PParabolic.Space n) :
        (fderiv ℝ (χ k * w.approx k) y) (PParabolic.FunctionSpaces.Internal.basisVec i) =
          (fderiv ℝ (χ k) y) (PParabolic.FunctionSpaces.Internal.basisVec i) * w.approx k y +
            χ k y * (fderiv ℝ (w.approx k) y) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        rw [fderiv_mul ((hχ k).differentiable (by norm_num)).differentiableAt
          ((w.approx_smooth k).differentiable (by norm_num) |>.differentiableAt)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
    by_cases hxK : x ∈ tsupport (w.approx k)
    · have hone : χ k x = 1 :=
        subset_of_mem_nhdsSet (hχone k) ⟨hxK,subset_closure hx⟩
      have hchi : (fderiv ℝ (χ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
        have heq : χ k =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
          (eventually_nhdsSet_iff_forall.mp (hχone k)) x ⟨hxK,subset_closure hx⟩
        rw [heq.fderiv_eq, fderiv_const_apply, zero_apply]
      rw [hmul,hchi,hone]
      simp
    · have hzero : w.approx k x = 0 := image_eq_zero_of_notMem_tsupport hxK
      have hderzero : (fderiv ℝ (w.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y =>
          (fderiv ℝ (w.approx k) y) (PParabolic.FunctionSpaces.Internal.basisVec i))
          (fun hs => hxK ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) hs))
      rw [hmul,hzero,hderzero]
      simp
  have hvalConv : Tendsto (fun k => eLpNorm
      (fun x => ψ k x-w.toW1pFunction.toFun x) p.q (volume.restrict (C j)))
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      w.tendsto_approx (fun _ => bot_le)
    intro k
    have hae : (fun x => ψ k x-w.toW1pFunction.toFun x) =ᵐ[volume.restrict (C j)]
        (fun x => w.approx k x-w.toW1pFunction.toFun x) := by
      filter_upwards [ae_restrict_mem (hopen j).measurableSet] with x hx
      rw [hψvalue k x hx]
    change eLpNorm (fun x => ψ k x-w.toW1pFunction.toFun x) p.q
        (volume.restrict (C j)) ≤
      eLpNorm (fun x => w.approx k x-w.toW1pFunction.toFun x) p.q
        (volume.restrict D)
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hCsub le_rfl)
  have hgradConv (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-w.toW1pFunction.grad x i)
      p.q (volume.restrict (C j))) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (w.tendsto_approx_grad i) (fun _ => bot_le)
    intro k
    have hae : (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-w.toW1pFunction.grad x i)
        =ᵐ[volume.restrict (C j)]
          (fun x => (fderiv ℝ (w.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-w.toW1pFunction.grad x i) := by
      filter_upwards [ae_restrict_mem (hopen j).measurableSet] with x hx
      rw [hψgrad k x hx i]
    change eLpNorm (fun x => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-w.toW1pFunction.grad x i)
        p.q (volume.restrict (C j)) ≤
      eLpNorm (fun x => (fderiv ℝ (w.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-w.toW1pFunction.grad x i)
        p.q (volume.restrict D)
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hCsub le_rfl)
  let seq : ℕ → PParabolic.FunctionSpaces.W10pFunction (C j) p.q := fun k =>
    { toW1pFunction :=
        { toFun := ψ k
          grad := fun x i => (fderiv ℝ (ψ k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)
          memLp := (hψsmooth k).continuous.memLp_of_hasCompactSupport (hψcompact k)
          gradMemLp := fun i => (((hψsmooth k).continuous_fderiv (by norm_num)).clm_apply
            continuous_const).memLp_of_hasCompactSupport
              ((hψcompact k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))
          hasWeakGradient := by
            apply PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ (C j))
            intro i
            exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ
              ((hψsmooth k).of_le (by norm_num)) }
      approx := fun _ => ψ k
      approx_smooth := fun _ => hψsmooth k
      approx_hasCompactSupport := fun _ => hψcompact k
      approx_support_subset := fun _ => hψsupport k
      tendsto_approx := by
        simpa only [sub_self, eLpNorm_zero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0))
      tendsto_approx_grad := fun _ => by
        simpa only [fderiv_zero, zero_apply, sub_self, eLpNorm_zero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0)) }
  obtain ⟨wC,hwCval,hwCgrad⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p
    hvalmem (fun i => hgradmem i) seq hvalConv hgradConv
  let valC := hvalmem.toLp w.toW1pFunction.toFun
  have hgradLp : MemLp (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
      p.q (PParabolic.FunctionSpaces.spatialMeasure (C j)) := (Lp.memLp v.gradientLp).mono_measure
        (Measure.restrict_mono hCsub le_rfl)
  let gradC := hgradLp.toLp (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p (C j) := WithLp.toLp p.q (valC,gradC)
  have hpair : PParabolic.FunctionSpaces.Internal.IsZeroTracePair p (C j) pair := by
    refine ⟨wC, ?_, ?_⟩
    · change (valC : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)] wC.toW1pFunction.toFun
      exact hvalmem.coeFn_toLp.trans
        (Eventually.of_forall fun x => (congrFun hwCval x).symm)
    · change (gradC : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (fun x => PParabolic.HilbertVec.ofVec (wC.toW1pFunction.grad x))
      filter_upwards [hgradLp.coeFn_toLp,
        ae_mono (Measure.restrict_mono hCsub le_rfl) hwg] with x hx hg
      change gradC x = (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x at hx
      change (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x =
        PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) at hg
      rw [hx,hg,hwCgrad]
  let z : PParabolic.FunctionSpaces.DirichletSpace hn p (hopen j)
      ((hbounded.subset (by rw [hD]; exact subset_iUnion C j))) :=
    PParabolic.FunctionSpaces.DirichletSpace.fromClass ⟨pair,hpair⟩
  refine ⟨z, ?_, ?_⟩
  · change (valC : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)] (v.scalarLp : PParabolic.Space n → ℝ)
    filter_upwards [hvalmem.coeFn_toLp,hwv.filter_mono
      (ae_mono (Measure.restrict_mono hCsub le_rfl))] with x hx hvx
    change (v.scalarLp : PParabolic.Space n → ℝ) x = w.toW1pFunction.toFun x at hvx
    rw [hx,hvx]
  · change (gradC : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
      (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
    exact hgradLp.coeFn_toLp

end Wiener.Comparison
end

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff BigOperators

/-- Restriction to a separated component is a contraction of the actual
zero-trace Dirichlet spaces. -/
private noncomputable def finite_union_component_restrictCLM {n m : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (C : Fin m → Set (PParabolic.Space n))
    (D : Set (PParabolic.Space n)) (hD : D = ⋃ j, C j)
    (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))))
    (hbounded : Bornology.IsBounded D) (j : Fin m) :
    PParabolic.FunctionSpaces.DirichletSpace hn p (by rw [hD]; exact isOpen_iUnion hopen) hbounded →L[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p (hopen j)
        (hbounded.subset (by rw [hD]; exact subset_iUnion C j)) := by
  classical
  let hCsub : C j ⊆ D := by rw [hD]; exact subset_iUnion C j
  let Rfun := fun v : PParabolic.FunctionSpaces.DirichletSpace hn p (by rw [hD]; exact isOpen_iUnion hopen) hbounded =>
    Classical.choose (finite_union_component_dirichlet_restriction_exists
      hn p C D hD hopen hdisj hbounded j v)
  have hRfun (v : PParabolic.FunctionSpaces.DirichletSpace hn p (by rw [hD]; exact isOpen_iUnion hopen) hbounded) :=
    Classical.choose_spec (finite_union_component_dirichlet_restriction_exists
      hn p C D hD hopen hdisj hbounded j v)
  have hRs (v : PParabolic.FunctionSpaces.DirichletSpace hn p (by rw [hD]; exact isOpen_iUnion hopen) hbounded) :
      (Rfun v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)] (v.scalarLp : PParabolic.Space n → ℝ) :=
    (hRfun v).1
  have hRg (v : PParabolic.FunctionSpaces.DirichletSpace hn p (by rw [hD]; exact isOpen_iUnion hopen) hbounded) :
      (Rfun v).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)] (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) :=
    (hRfun v).2
  refine LinearMap.mkContinuous
    { toFun := Rfun
      map_add' := by
        intro u v
        apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
        apply Lp.ext
        filter_upwards [hRs (u+v), hRs u, hRs v,
          ae_mono (Measure.restrict_mono hCsub le_rfl)
            (Lp.coeFn_add u.scalarLp v.scalarLp),
          Lp.coeFn_add (Rfun u).scalarLp (Rfun v).scalarLp] with
            x hsum hu hv haddUV haddR
        change (Rfun (u+v)).scalarLp x = (Rfun u + Rfun v).scalarLp x
        calc
          (Rfun (u+v)).scalarLp x = (u+v).scalarLp x := hsum
          _ = u.scalarLp x + v.scalarLp x := haddUV
          _ = (Rfun u).scalarLp x + (Rfun v).scalarLp x := by rw [← hu, ← hv]
          _ = (Rfun u + Rfun v).scalarLp x := haddR.symm
      map_smul' := by
        intro c u
        apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
        apply Lp.ext
        filter_upwards [hRs (c • u), hRs u,
          ae_mono (Measure.restrict_mono hCsub le_rfl)
            (Lp.coeFn_smul c u.scalarLp),
          Lp.coeFn_smul c (Rfun u).scalarLp] with x hcu hu hsmulU hsmulR
        change (Rfun (c • u)).scalarLp x = (c • Rfun u).scalarLp x
        calc
          (Rfun (c • u)).scalarLp x = (c • u).scalarLp x := hcu
          _ = (c • u.scalarLp) x := by rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul]
          _ = c * u.scalarLp x := hsmulU
          _ = c * (Rfun u).scalarLp x := by rw [← hu]
          _ = (c • (Rfun u).scalarLp) x := hsmulR.symm
          _ = (c • Rfun u).scalarLp x := by rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul] }
    1 (fun v => by
      change ‖Rfun v‖ ≤ (1 : ℝ) * ‖v‖
      rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient (Rfun v),
        PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient v, Lp.norm_def, Lp.norm_def]
      rw [one_mul]
      apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top v.gradientLp)
      rw [eLpNorm_congr_ae (hRg v)]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hCsub le_rfl))

private theorem finite_union_component_restrictCLM_spec {n m : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (C : Fin m → Set (PParabolic.Space n))
    (D : Set (PParabolic.Space n)) (hD : D = ⋃ j, C j)
    (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))))
    (hbounded : Bornology.IsBounded D) (j : Fin m)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (by rw [hD]; exact isOpen_iUnion hopen) hbounded) :
    ((finite_union_component_restrictCLM hn p C D hD hopen hdisj hbounded j v).scalarLp :
      PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)] (v.scalarLp : PParabolic.Space n → ℝ) ∧
    ((finite_union_component_restrictCLM hn p C D hD hopen hdisj hbounded j v).gradientLp :
      PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
  change (Classical.choose (finite_union_component_dirichlet_restriction_exists
      hn p C D hD hopen hdisj hbounded j v)).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (v.scalarLp : PParabolic.Space n → ℝ) ∧
    (Classical.choose (finite_union_component_dirichlet_restriction_exists
      hn p C D hD hopen hdisj hbounded j v)).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
  exact Classical.choose_spec (finite_union_component_dirichlet_restriction_exists
    hn p C D hD hopen hdisj hbounded j v)

/-- Restriction of the literal lifted energy solution to a component, with
    the H path restricted as an actual L2 class. -/
private theorem smoothLiftedSolution_restrict {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) {D U : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUD : U ⊆ D)
    (R : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hU hUb)
    (hRs : ∀ v, (R v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (v.scalarLp : PParabolic.Space n → ℝ))
    (hRg : ∀ v, (R v).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
      (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n))
    {a b : ℝ} (hab : a < b) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (FU : PParabolic.Existence.Replacement.SmoothLifting U a b)
    (hFU : FU.toFun = F.toFun) (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hW : PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he hab F 0 W) :
    PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hU hUb he hab FU 0
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD W) := by
  classical
  rcases hW with ⟨w,e,f,hwMem,heMem,hfMem,hshare,hder,hinit,hfRep,hflux⟩
  let E := PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hn := hn) (p := p)
    (hoU := hU) (hbU := hUb) (hoD := hD) (hbD := hDb) hUD
  let Tdual := PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual
    (hn := hn) (p := p) (hoU := hU) (hbU := hUb) (hoD := hD) (hbD := hDb) hUD
  let wU : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hU hUb := fun t => R (w t)
  let eU : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU hUb := fun t => Tdual (e t)
  let fU : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU hUb := fun t => Tdual (f t)
  have hprofile : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (R v)) he) =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)) := by
    intro v
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae he (R v), hRs v,
      ae_mono (Measure.restrict_mono hUD le_rfl)
        (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae he v),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))]
      with x h1 h2 h3 h4
    rw [h1, h2, h3.symm, h4.symm]
  have hwU : MemLp wU p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    exact R.comp_memLp' hwMem
  have heUmem : MemLp eU p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    exact Tdual.comp_memLp' heMem
  have hfUmem : MemLp fU p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    exact Tdual.comp_memLp' hfMem
  have hshareU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (wU t)) he) =
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD W).interior t := by
    filter_upwards [hshare] with t ht
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (R (w t))) he) =
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (W.interior t)
    rw [hprofile, ht]
  have hderU : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hU hUb he
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD W) eU := by
    intro v φ hφ hcompact hsupport
    have hglobal := hder (E v) φ hφ hcompact hsupport
    change _ = -(∫ t, eU t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    calc
      (∫ t, inner ℝ
          ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD W).interior t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t, inner ℝ (W.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (E v)) he)) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
            apply integral_congr_ae
            exact Eventually.of_forall fun t => congrArg (fun x : ℝ => x * deriv φ t.val)
              (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension
                (hn := hn) (p := p) (hoU := hU) (hbU := hUb)
                (hoD := hD) (hbD := hDb) he hUD (W.interior t) v)
      _ = -(∫ t, e t (E v) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hglobal
      _ = -(∫ t, eU t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by rfl
  have hinitU :
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD W)
        (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 := by
    change PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (W (PParabolic.FunctionSpaces.Evolution.initialTime hab)) = 0
    rw [hinit]
    simp
  have hfRepU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p hU hUb,
      Integrable (fun x : U => PParabolic.Existence.Internal.Replacement.liftingTimeDerivative FU x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure U hU) ∧
      fU t v = ∫ x : U, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative FU x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure U hU := by
    filter_upwards [hfRep] with t ht
    intro v
    let dG : PParabolic.Space n → ℝ := fun x => deriv (fun s => F.toFun (x,s)) t.val
    let dU : PParabolic.Space n → ℝ := fun x => deriv (fun s => FU.toFun (x,s)) t.val
    have hdGU (x : PParabolic.Space n) : dU x = dG x := by
      simp only [dU,dG,hFU]
    let gG : PParabolic.Space n → ℝ := fun x => dG x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (E v)) he x)
    let gU : PParabolic.Space n → ℝ := fun x => dU x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x)
    have houter : gG =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator gU := by
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_toValueLp_ae hUD he v] with x hx
      change dG x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (E v)) he x) = U.indicator gU x
      rw [hx]
      by_cases hxU : x ∈ U
      · simp only [Set.indicator_of_mem hxU]
        change dG x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x) = dU x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x)
        rw [hdGU x]
      · simp [hxU]
    have hGlobalInt : Integrable gG (PParabolic.FunctionSpaces.spatialMeasure D) := by
      have hSubInt : Integrable (fun x : D => gG x.val) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) := by
        simpa [PParabolic.Existence.Internal.Replacement.liftingTimeDerivative,dG,gG,PParabolic.FunctionSpaces.Evolution.Time.toClosed] using (ht (E v)).1
      exact (PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff hD gG).mpr hSubInt
    have hLocalInt : Integrable gU (PParabolic.FunctionSpaces.spatialMeasure U) := by
      have hRestrict := hGlobalInt.mono_measure (Measure.restrict_mono hUD le_rfl)
      have houterU : gG =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] gU := by
        filter_upwards [ae_mono (Measure.restrict_mono hUD le_rfl) houter,
          ae_restrict_mem hU.measurableSet] with x hx hxU
        rw [hx]
        simp only [Set.indicator_of_mem hxU]
      change Integrable gG (volume.restrict U) at hRestrict
      change gG =ᵐ[volume.restrict U] gU at houterU
      exact hRestrict.congr houterU
    have hIntegral :
        (∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (E v)) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) =
        ∫ x : U, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative FU x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure U hU := by
      calc
        _ = ∫ x, gG x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          change (∫ x : D, gG x.val ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) = _
          exact PParabolic.Existence.Internal.Replacement.integral_liftingDomain hD gG
        _ = ∫ x, gU x ∂PParabolic.FunctionSpaces.spatialMeasure U :=
          PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator
            hU hUD houter
        _ = _ := by
          symm
          exact PParabolic.Existence.Internal.Replacement.integral_liftingDomain hU gU
    refine ⟨(PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff hU gU).mp hLocalInt, ?_⟩
    change f t (E v) = _
    calc
      f t (E v) = ∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (E v)) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD := (ht (E v)).2
      _ = ∫ x : U, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative FU x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure U hU := hIntegral
  have hfluxU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p hU hUb,
      Integrable (fun x : U => inner ℝ
        (PParabolic.Equation.pFlux p ((wU t).gradientLp x.val + PParabolic.Existence.Internal.Replacement.liftingGradient FU x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
        (v.gradientLp x.val)) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure U hU) ∧
      eU t v + (∫ x : U, inner ℝ
        (PParabolic.Equation.pFlux p ((wU t).gradientLp x.val + PParabolic.Existence.Internal.Replacement.liftingGradient FU x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
        (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure U hU) = -fU t v := by
    filter_upwards [hflux] with t ht
    intro v
    let gradG : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (fun i =>
      fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y,(PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)) x (Pi.single i 1))
    let gradU : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (fun i =>
      fderiv ℝ (fun y : PParabolic.Space n => FU.toFun (y,(PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)) x (Pi.single i 1))
    have hgradFU (x : PParabolic.Space n) : gradU x = gradG x := by
      simp only [gradU,gradG,hFU]
    let gG : PParabolic.Space n → ℝ := fun x => inner ℝ
      (PParabolic.Equation.pFlux p ((w t).gradientLp x + gradG x)) ((E v).gradientLp x)
    let gU : PParabolic.Space n → ℝ := fun x => inner ℝ
      (PParabolic.Equation.pFlux p ((R (w t)).gradientLp x + gradU x)) (v.gradientLp x)
    have hRgradInd : U.indicator (fun x => (R (w t)).gradientLp x) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] U.indicator (fun x => (w t).gradientLp x) :=
      PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (hoU := hU) (hRg (w t))
    have houter : gG =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator gU := by
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_gradientLp_ae hUD v,
        hRgradInd] with x hv hw
      change inner ℝ (PParabolic.Equation.pFlux p ((w t).gradientLp x + gradG x))
          ((E v).gradientLp x) = U.indicator gU x
      by_cases hxU : x ∈ U
      · have hv' : (E v).gradientLp x = v.gradientLp x := by
          simpa [hxU] using hv
        have hw' : (R (w t)).gradientLp x = (w t).gradientLp x := by
          simpa [hxU] using hw
        rw [Set.indicator_of_mem hxU]
        change inner ℝ (PParabolic.Equation.pFlux p ((w t).gradientLp x + gradG x))
          ((E v).gradientLp x) =
          inner ℝ (PParabolic.Equation.pFlux p ((R (w t)).gradientLp x + gradU x))
            (v.gradientLp x)
        rw [hgradFU x, hw', hv']
      · have hv' : (E v).gradientLp x = 0 := by
          simpa [hxU] using hv
        rw [Set.indicator_of_notMem hxU]
        rw [hv']
        simp
    have hGlobalInt : Integrable gG (PParabolic.FunctionSpaces.spatialMeasure D) := by
      have hSubInt : Integrable (fun x : D => gG x.val) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) := by
        simpa [PParabolic.Existence.Internal.Replacement.liftingGradient,gradG,gG,PParabolic.FunctionSpaces.Evolution.Time.toClosed] using (ht (E v)).1
      exact (PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff hD gG).mpr hSubInt
    have hLocalInt : Integrable gU (PParabolic.FunctionSpaces.spatialMeasure U) := by
      have hRestrict := hGlobalInt.mono_measure (Measure.restrict_mono hUD le_rfl)
      have houterU : gG =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] gU := by
        filter_upwards [ae_mono (Measure.restrict_mono hUD le_rfl) houter,
          ae_restrict_mem hU.measurableSet] with x hx hxU
        rw [hx]
        simp only [Set.indicator_of_mem hxU]
      change Integrable gG (volume.restrict U) at hRestrict
      change gG =ᵐ[volume.restrict U] gU at houterU
      exact hRestrict.congr houterU
    have hIntegral :
        (∫ x : D, inner ℝ
          (PParabolic.Equation.pFlux p ((w t).gradientLp x.val + PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          ((E v).gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) =
        ∫ x : U, inner ℝ
          (PParabolic.Equation.pFlux p ((R (w t)).gradientLp x.val + PParabolic.Existence.Internal.Replacement.liftingGradient FU x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure U hU := by
      calc
        _ = ∫ x, gG x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          change (∫ x : D, gG x.val ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) = _
          exact PParabolic.Existence.Internal.Replacement.integral_liftingDomain hD gG
        _ = ∫ x, gU x ∂PParabolic.FunctionSpaces.spatialMeasure U :=
          PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator
            hU hUD houter
        _ = _ := by
          symm
          exact PParabolic.Existence.Internal.Replacement.integral_liftingDomain hU gU
    refine ⟨(PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff hU gU).mp hLocalInt, ?_⟩
    have hGlobal := (ht (E v)).2
    change e t (E v) + _ = -f t (E v)
    rw [hIntegral] at hGlobal
    exact hGlobal
  exact ⟨wU,eU,fU,hwU,heUmem,hfUmem,hshareU,hderU,hinitU,hfRepU,hfluxU⟩

end Wiener.Comparison
end


public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff

open scoped BigOperators

private theorem smooth_lifted_solution_congr_function {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {a d : ℝ} (had : a < d)
    (F G : PParabolic.Existence.Replacement.SmoothLifting D a d) (hFG : F.toFun = G.toFun)
    (q : PParabolic.FunctionSpaces.ValueLp D) (W : PParabolic.FunctionSpaces.Evolution.HPath D a d)
    (hW : PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he had F q W) :
    PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he had G q W := by
  simpa only [PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative, PParabolic.Existence.Internal.Replacement.liftingGradient, hFG] using hW

private theorem finite_union_component_slices_glue {n m : ℕ}
    (D : Set (PParabolic.Space n)) (C : Fin m → Set (PParabolic.Space n)) (hD : D = ⋃ j, C j)
    (hopen : ∀ j, IsOpen (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (u F : PParabolic.Space n → ℝ) (W : Fin m → PParabolic.Space n → ℝ)
    (hslices : ∀ j, u =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)] (fun x => W j x+F x)) :
    u =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => (∑ j, (C j).indicator (W j) x)+F x) := by
  classical
  have heq (j : Fin m) : u =ᵐ[volume.restrict (C j)]
      (fun x => (∑ k, (C k).indicator (W k) x)+F x) := by
    filter_upwards [hslices j,ae_restrict_mem (hopen j).measurableSet] with x hx hxC
    have hsum : (∑ k, (C k).indicator (W k) x) = W j x := by
      rw [Finset.sum_eq_single j]
      · simp [hxC]
      · intro k _hk hkj
        have hxnot : x ∉ C k := fun hxk => Set.disjoint_left.mp (hdisjoint hkj) hxk hxC
        simp [hxnot]
      · simp
    simpa only [hsum] using hx
  change u =ᵐ[volume.restrict D] _
  rw [hD]
  exact (ae_eq_restrict_iUnion_iff _ _ _).mpr heq

private theorem continuous_closed_cylinder_has_HPath {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a d : ℝ) (had : a < d) (g : PParabolic.Space n × ℝ → ℝ)
    (hg : ContinuousOn g (closure D ×ˢ Icc a d)) :
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a d, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d,
      (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g (x,t.val)) := by
  obtain ⟨V,hq,hV⟩ := exists_continuous_L2_path_of_continuousOn D hD hDb a d had g hg
  have hAdapt {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q=2)
      (V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a d, Lp ℝ q (PParabolic.FunctionSpaces.spatialMeasure D)))
      (hV : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d,
        (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g (x,t.val))) :
      ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a d, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d,
        (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g (x,t.val)) := by
    subst q
    exact ⟨V,hV⟩
  exact hAdapt hq V hV

private theorem lifted_slice_identity_all_closed {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a d : ℝ) (had : a < d) (F : PParabolic.Existence.Replacement.SmoothLifting D a d) (W : PParabolic.FunctionSpaces.Evolution.HPath D a d)
    (u : PParabolic.Space n × ℝ → ℝ) (huC : ContinuousOn u (closure D ×ˢ Icc a d))
    (hslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a d,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + F.toFun (x,t.val))) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => W t x + F.toFun (x,t.val)) := by
  have hPath (g : PParabolic.Space n × ℝ → ℝ) (hg : ContinuousOn g (closure D ×ˢ Icc a d)) :
      ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a d, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d,
        (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g (x,t.val)) := by
    obtain ⟨V,hq,hV⟩ := exists_continuous_L2_path_of_continuousOn D hD hDb a d had g hg
    have hAdapt {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q=2)
        (V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a d, Lp ℝ q (PParabolic.FunctionSpaces.spatialMeasure D)))
        (hV : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d,
          (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g (x,t.val))) :
        ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a d, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d,
          (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g (x,t.val)) := by
      subst q
      exact ⟨V,hV⟩
    exact hAdapt hq V hV
  have huPath := hPath u huC
  have hFC : ContinuousOn F.toFun (closure D ×ˢ Icc a d) :=
    F.smooth.continuousOn.mono F.contains
  have hFPath := hPath F.toFun hFC
  obtain ⟨U,hU⟩ := huPath
  obtain ⟨V,hV⟩ := hFPath
  have hInterior (t : PParabolic.FunctionSpaces.Evolution.Time a d) : U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)+V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    apply Lp.ext
    filter_upwards [hU (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),hV (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),hslice t,
      Lp.coeFn_add (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))] with x hu hv hs hadd
    simp only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] at hu hv
    simp only [Pi.add_apply] at hadd
    calc
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x = u (x,t.val) := hu
      _ = W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + F.toFun (x,t.val) := hs
      _ = W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := by rw [hv]
      _ = (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)+V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x := hadd.symm
  have hPaths : U = W+V := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq had U (W+V)
    (Filter.Eventually.of_forall (fun t => hInterior t))
  intro t
  have hEval : U t = W t+V t := by
    have h := congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath D a d => P t) hPaths
    simpa only [ContinuousMap.add_apply] using h
  filter_upwards [hU t,hV t,Lp.coeFn_add (W t) (V t)] with x hu hv hadd
  have hValue : U t x = (W t+V t) x := congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => q x) hEval
  simp only [Pi.add_apply] at hadd
  rw [hadd,hv] at hValue
  exact hu.symm.trans hValue

private theorem finite_component_lifted_slice_at_time {n m : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (C : Fin m → Set (PParabolic.Space n)) (hD : D = ⋃ j, C j)
    (hProps : ∀ j, IsOpen (C j) ∧ Bornology.IsBounded (C j) ∧
      IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (a τ σ d : ℝ) (hτσ : τ+σ = d) (hτ : a < τ) (hσ : 0 < σ)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hext : a < d)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a d) (u : PParabolic.Space n × ℝ → ℝ)
    (huC : ContinuousOn u (closure D ×ˢ Icc a d))
    (huW : PParabolic.IsWeakSolution p (D ×ˢ Ioo a d) u)
    (huB : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d), u z=F.toFun z)
    (Fc : ∀ j, PParabolic.Existence.Replacement.SmoothLifting (C j) a d) (W : ∀ j, PParabolic.FunctionSpaces.Evolution.HPath (C j) a d)
    (hFc : ∀ j, (Fc j).toFun=F.toFun)
    (hW : ∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (hProps j).1 (hProps j).2.1
      he hext (Fc j) 0 (W j)) :
    ∀ j, (fun x => u (x,τ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
      (fun x => W j ⟨τ,hτ.le,by linarith⟩ x + F.toFun (x,τ)) := by
  classical
  subst d
  have htd : τ < τ+σ := lt_add_of_pos_right τ hσ
  have hKsub : closure D ×ˢ Icc a τ ⊆ closure D ×ˢ Icc a (τ+σ) :=
    Set.prod_mono subset_rfl (Icc_subset_Icc le_rfl htd.le)
  have hBsub : (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a τ) ⊆
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (τ+σ)) := by
    intro z hz
    rcases hz with hb | hl
    · exact Or.inl hb
    · exact Or.inr ⟨hl.1,hl.2.1,le_trans hl.2.2 htd.le⟩
  obtain ⟨hext',he',Fct,Wt,hFct,hWt,hSlices⟩ :=
    finite_component_lifted_slice_agreement hn p hp hp2 D C hD hProps hdisjoint
      a τ σ hτ hσ F u (huC.mono hKsub) huW (fun z hz => huB z (hBsub hz))
  intro j
  have hfun : (Fct j).toFun = (Fc j).toFun := (hFct j).trans (hFc j).symm
  have hWt' : PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (hProps j).1 (hProps j).2.1
      he hext (Fc j) 0 (Wt j) :=
    smooth_lifted_solution_congr_function hn p (hProps j).1 (hProps j).2.1
      he hext (Fct j) (Fc j) hfun 0 (Wt j) (hWt j)
  have hEq : Wt j = W j := PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution.eq he hext hWt' (hW j)
  let t0 : PParabolic.FunctionSpaces.Evolution.ClosedTime a τ := ⟨τ,hτ.le,le_rfl⟩
  have hs := hSlices j t0
  simpa only [hEq,t0] using hs

/-- A single global approximation family, its lifted energy paths and slice
identity on the entire union, and a finite cover by actual data-bounded caps. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_distinct_box_union_common_lifted_family_source
    {n N : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let K := closure D ×ˢ Icc a b
    ∀ f : C(P,ℝ),
      ∃ (δ : ℝ), 0 < δ ∧ ∃ (e : PParabolic.Space n × ℝ → ℝ)
        (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
        (u : ℕ → PParabolic.Space n × ℝ → ℝ) (v : PParabolic.Space n × ℝ → ℝ),
        a < b+δ ∧ Continuous e ∧ (∀ z : P, e z=f z) ∧
        (∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), e (x,t)=e (x,b)) ∧
        (∀ j z, z ∈ closure D ×ˢ Icc a (b+δ) →
          |(F j).toFun z-e z| ≤ 1/((j:ℝ)+1)) ∧
        TendstoUniformlyOn (fun j => (F j).toFun) e atTop
          (closure D ×ˢ Icc a (b+δ)) ∧
        (∀ j, ContinuousOn (u j) (closure D ×ˢ Icc a (b+δ)) ∧
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) (u j) ∧
          ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b+δ)),
            u j z=(F j).toFun z) ∧
        Equicontinuous (fun j (z : K) => u j z) ∧
        (∀ ε : ℝ, 0<ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
          ∀ z ∈ K, |u i z-u j z| < ε) ∧
        ContinuousOn v K ∧ TendstoUniformlyOn u v atTop K ∧
        (∀ z : P, v z=f z) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v ∧
        (∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w K →
          PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w →
          (∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), w z=f ⟨z,hz⟩) → ∀ z ∈ K, w z=v z) ∧
        ∃ (m : ℕ) (C : Fin m → Set (PParabolic.Space n)), D = ⋃ j, C j ∧
          ∃ hProps : ∀ j, (C j).Nonempty ∧ IsOpen (C j) ∧
              Bornology.IsBounded (C j) ∧ IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j),
          Pairwise (fun i j => Disjoint (closure (C i)) (closure (C j))) ∧
          ∃ (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hext : a < b+δ)
            (hTop : b < b+δ) (Fc : ℕ → ∀ j, PParabolic.Existence.Replacement.SmoothLifting (C j) a (b+δ))
            (W : ℕ → ∀ j, PParabolic.FunctionSpaces.Evolution.HPath (C j) a (b+δ))
            (WG : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)),
            (∀ i j, (Fc i j).toFun = (F i).toFun) ∧
            (∀ i j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (hProps j).2.1 (hProps j).2.2.1
              he hext (Fc i j) 0 (W i j)) ∧
            (∀ i, WG i (PParabolic.FunctionSpaces.Evolution.initialTime hext) = 0) ∧
            (∀ i, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p
              (isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j)))
              (Bornology.isBounded_iUnion.mpr (fun j =>
                (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure))
              he hext (F i) 0 (WG i)) ∧
            (∀ i (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)),
              (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                (fun x => WG i t x + (F i).toFun (x,t.val))) ∧
            (∀ i (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)),
              (WG i t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                (fun x => ∑ j, (C j).indicator (fun y => W i j t y) x)) ∧
            (∀ i j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
              (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
                (fun x => W i j ⟨t.val,t.property.1,
                  le_trans t.property.2 hTop.le⟩ x +
                    (F i).toFun (x,t.val))) ∧
            (∀ i j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)),
              (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
                (fun x => W i j t x + (F i).toFun (x,t.val))) ∧
            (∀ i (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)),
              (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                (fun x => (∑ j, (C j).indicator
                  (fun y => W i j t y) x) + (F i).toFun (x,t.val))) ∧
            (∀ i (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
              (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                (fun x => (∑ j, (C j).indicator
                  (fun y => W i j ⟨t.val,t.property.1,
                    le_trans t.property.2 hTop.le⟩ y) x) +
                    (F i).toFun (x,t.val))) ∧
            (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
              (∀ i w, w ∈ closure D ×ˢ Icc a (b+δ) → |(F i).toFun w| ≤ T) ∧
              (∀ z : P, |f z| ≤ T) ∧
              ∃ (J : ℕ) (s : Finset {z : PParabolic.Space n × ℝ // z ∈ P})
                (Nbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Set (PParabolic.Space n × ℝ))
                (jbar : {z : PParabolic.Space n × ℝ // z ∈ P} → Fin m)
                (Bbar : {z : PParabolic.Space n × ℝ // z ∈ P} → PParabolic.Space n × ℝ → ℝ),
                P ⊆ ⋃ z ∈ s, Nbar z ∧
                ∀ z ∈ s,
                  let j := jbar z
                  let N := Nbar z
                  let B := Bbar z
                  IsOpen N ∧ N ∈ 𝓝 z.val ∧
                  ContinuousOn B (closure (C j) ×ˢ Icc a (b+δ)) ∧ B z.val = 0 ∧
                  (∀ w ∈ closure (C j) ×ˢ Icc a (b+δ), 0 ≤ B w) ∧
                  PParabolic.IsWeakSupersolution p ((C j) ×ˢ Ioo a (b+δ)) B ∧
                  PParabolic.IsWeakSubsolution p ((C j) ×ˢ Ioo a (b+δ)) (fun w => -B w) ∧
                  (∀ w ∈ ((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a (b+δ))) \ N,
                    2*T+1 ≤ B w) ∧
                  (∃ w ∈ ((closure (C j) ×ˢ {a}) ∪ (frontier (C j) ×ˢ Icc a (b+δ))) \ N,
                    2*T+1 ≤ B w) ∧ B ≠ (fun _ => 0) ∧
                  (∀ w ∈ K, w ∈ N → w ∈ closure (C j) ×ˢ Icc a (b+δ)) ∧
                  ((z.val.2 = a ∧ ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
                      (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
                      B = PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p z.val.1 a K L) ∨
                    (z.val.1 ∈ frontier (C j) ∧ z.val.2 ∈ Ioo a (b+δ) ∧
                      ∃ (r : ℝ) (g : PParabolic.Space n → ℝ) (ell : PParabolic.FunctionSpaces.W1pFunction (C j) p.q)
            (v : PParabolic.Space n → ℝ) (A L : ℝ),
            0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
            (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
            (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-z.val.1) < s → g x = 0) ∧
            (∀ x, r ≤ PParabolic.spatialLength (x-z.val.1) → g x = 1) ∧
            PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p (C j) g ell ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p (C j) (hProps j).2.1 (hProps j).2.2.1 (hProps j).2.2.2.2 ell ∧
            v =ᵐ[volume.restrict (C j)] ell.toFun ∧ ContinuousOn v (closure (C j)) ∧
            (∀ x ∈ frontier (C j), v x = g x) ∧ v z.val.1 = 0 ∧
            (∀ x ∈ closure (C j), 0 ≤ v x) ∧ (∀ x ∈ (C j), 0 < v x) ∧
            (∀ x ∈ frontier (C j), r ≤ PParabolic.spatialLength (x-z.val.1) → 1 ≤ v x) ∧
            (∀ (a' d' c' ε' A' L' t0' : ℝ), a' < d' → 0 ≤ A' → 0 ≤ L' →
              L' ≤ A'^(p.val-1) →
              let upper := fun w : PParabolic.Space n × ℝ => c'+ε'+A'*v w.1+L'*|w.2-t0'|
              let lower := fun w : PParabolic.Space n × ℝ => c'-ε'-A'*v w.1-L'*|w.2-t0'|
              let G := fun w : PParabolic.Space n × ℝ => A' • PParabolic.HilbertVec.ofVec (ell.grad w.1)
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (C j) a' d' upper G ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (C j) a' d' lower (fun w => -G w) ∧
              PParabolic.IsWeakSupersolution p ((C j) ×ˢ Ioo a' d') upper ∧
              PParabolic.IsWeakSubsolution p ((C j) ×ˢ Ioo a' d') lower ∧
              Filter.Tendsto upper (𝓝[closure (C j) ×ˢ Icc a' d'] (z.val.1,t0')) (𝓝 (c'+ε')) ∧
              Filter.Tendsto lower (𝓝[closure (C j) ×ˢ Icc a' d'] (z.val.1,t0')) (𝓝 (c'-ε'))) ∧
            0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
            B = fun w => A*v w.1+L*|w.2-z.val.2|)) ∧
                  (∀ i ≥ J, ∀ w ∈ K, w ∈ N →
                    f z-ε-B w ≤ u i w ∧ u i w ≤ f z+ε+B w)) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  intro f
  obtain ⟨δ,hδ,e,F,u,v,hext,heC,heP,heFrozen,hFpoint,hFuniform,huData,
    hEqui,hCauchy,hvC,hvUniform,hvBoundary,hvWeak⟩ :=
    Wiener.Comparison.exists_distinct_box_union_common_dirichlet_family_source hn p hp hp2
      lo hi hbox hfaces a b hab f
  obtain ⟨m,C,hDunion,hProps,_hcomponent,hPair⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_components_with_disjoint_closures hn lo hi hbox hfaces
  have hSlim : ∀ j, IsOpen (C j) ∧ Bornology.IsBounded (C j) ∧
      IsConnected (C j) ∧ PParabolic.Analysis.HasLipschitzBoundary (C j) :=
    fun j => (hProps j).2
  have hDisjoint : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact (hPair hij).mono subset_closure subset_closure
  have hKext : K ⊆ closure D ×ˢ Icc a (b+δ) := by
    rintro z ⟨hx,hta,htb⟩
    exact ⟨hx,hta,le_trans htb (le_of_lt (lt_add_of_pos_right b hδ))⟩
  have hPext : P ⊆ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a (b+δ)) := by
    intro z hz
    rcases hz with hb | hl
    · exact Or.inl hb
    · exact Or.inr ⟨hl.1,hl.2.1,le_trans hl.2.2 (le_of_lt (lt_add_of_pos_right b hδ))⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have he : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    apply lt_trans _ hp
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hOne (i : ℕ) : ∃ (Fc : ∀ j, PParabolic.Existence.Replacement.SmoothLifting (C j) a (b+δ))
      (W : ∀ j, PParabolic.FunctionSpaces.Evolution.HPath (C j) a (b+δ)),
      (∀ j, (Fc j).toFun = (F i).toFun) ∧
      (∀ j, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (hProps j).2.1 (hProps j).2.2.1
        he hext (Fc j) 0 (W j)) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
        (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
          (fun x => W j ⟨t.val,t.property.1,
            le_trans t.property.2 (le_of_lt (lt_add_of_pos_right b hδ))⟩ x + (F i).toFun (x,t.val))) := by
    obtain ⟨hext',he',Fc,W,hFc,hW,hSlices⟩ :=
      Wiener.Comparison.finite_component_lifted_slice_agreement hn p hp hp2 D C hDunion hSlim hDisjoint
        a b δ hab hδ (F i) (u i) ((huData i).1.mono hKext) (huData i).2.1
        (fun z hz => (huData i).2.2 z (hPext hz))
    exact ⟨Fc,W,hFc,hW,hSlices⟩
  choose Fc W hFc hW hSlices using hOne
  have hDb : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun j =>
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hDopen : IsOpen D := isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hUnique (w : PParabolic.Space n × ℝ → ℝ) (hwC : ContinuousOn w K)
      (hwW : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w)
      (hwB : ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), w z = f ⟨z,hz⟩) :
      ∀ z ∈ K, w z = v z := by
    have hbd (z : PParabolic.Space n × ℝ) (hz : z ∈ P) : w z = v z :=
      (hwB z hz).trans (hvBoundary ⟨z,hz⟩).symm
    have hwv := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDb a b hab w v hwC hvC
      (Wiener.Comparison.weak_solution_sub_for_box_union p D a b w hwW)
      (Wiener.Comparison.weak_solution_super_for_box_union p D a b v hvWeak)
      (fun z hz => (hbd z hz).le)
    have hvw := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D hDopen hDb a b hab v w hvC hwC
      (Wiener.Comparison.weak_solution_sub_for_box_union p D a b v hvWeak)
      (Wiener.Comparison.weak_solution_super_for_box_union p D a b w hwW)
      (fun z hz => (hbd z hz).symm.le)
    intro z hz
    exact le_antisymm (hwv z hz) (hvw z hz)
  have hExtendedSlices (i : ℕ) (j : Fin m) (t : PParabolic.FunctionSpaces.Evolution.Time a (b+δ)) :
      (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (fun x => W i j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F i).toFun (x,t.val)) := by
    have hτσ : t.val+((b+δ)-t.val) = b+δ := by ring
    have hσ : 0 < (b+δ)-t.val := sub_pos.mpr t.property.2
    have hs := Wiener.Comparison.finite_component_lifted_slice_at_time hn p hp hp2 D C hDunion hSlim
      hDisjoint a t.val ((b+δ)-t.val) (b+δ) hτσ t.property.1 hσ he hext
      (F i) (u i) (huData i).1 (huData i).2.1 (huData i).2.2
      (Fc i) (W i) (hFc i) (hW i) j
    simpa only [PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hs
  have hCsub (j : Fin m) : C j ⊆ D := by
    change C j ⊆ ⋃ k, PParabolic.Analysis.Comparison.spatialBox (lo k) (hi k)
    rw [hDunion]
    exact subset_iUnion C j
  have hClosedExtendedSlices (i : ℕ) (j : Fin m) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) :
      (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (fun x => W i j t x + (F i).toFun (x,t.val)) := by
    have hKsub : closure (C j) ×ˢ Icc a (b+δ) ⊆ closure D ×ˢ Icc a (b+δ) :=
      Set.prod_mono (closure_mono (hCsub j)) subset_rfl
    have hs := Wiener.Comparison.lifted_slice_identity_all_closed (C j) (hProps j).2.1 (hProps j).2.2.1
      a (b+δ) hext (Fc i j) (W i j) (u i) ((huData i).1.mono hKsub)
      (by intro t; simpa only [hFc i j] using hExtendedSlices i j t)
    simpa only [hFc i j] using hs t
  have hClosedExtendedGlobalSlices (i : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) :
      (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (∑ j, (C j).indicator (fun y => W i j t y) x) +
          (F i).toFun (x,t.val)) :=
    Wiener.Comparison.finite_union_component_slices_glue D C hDunion (fun j => (hProps j).2.1)
      hDisjoint (fun x => u i (x,t.val)) (fun x => (F i).toFun (x,t.val))
      (fun j x => W i j t x) (fun j => hClosedExtendedSlices i j t)
  have hGlobalPathOne (i : ℕ) : ∃ WG : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ),
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ),
        (WG t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => u i (x,t.val) - (F i).toFun (x,t.val)) := by
    have hFC : ContinuousOn (F i).toFun (closure D ×ˢ Icc a (b+δ)) :=
      (F i).smooth.continuousOn.mono (F i).contains
    exact Wiener.Comparison.continuous_closed_cylinder_has_HPath D hDopen hDb a (b+δ) hext
      (fun w => u i w - (F i).toFun w) ((huData i).1.sub hFC)
  choose WG hWG using hGlobalPathOne
  have hWGzero (i : ℕ) : WG i (PParabolic.FunctionSpaces.Evolution.initialTime hext) = 0 := by
    apply Lp.ext
    filter_upwards [hWG i (PParabolic.FunctionSpaces.Evolution.initialTime hext),ae_restrict_mem hDopen.measurableSet,
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hxD hzero
    have hbd := (huData i).2.2 (x,a) (Or.inl ⟨subset_closure hxD,by simp⟩)
    have hx' : WG i (PParabolic.FunctionSpaces.Evolution.initialTime hext) x = u i (x,a) - (F i).toFun (x,a) := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using hx
    simp only [Pi.zero_apply] at hzero
    rw [hx',hbd,sub_self,hzero]
  have hWGidentity (i : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) :
      (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => WG i t x + (F i).toFun (x,t.val)) := by
    filter_upwards [hWG i t] with x hx
    change WG i t x = u i (x,t.val)-(F i).toFun (x,t.val) at hx
    linarith
  have hWGglue (i : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) :
      (WG i t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => ∑ j, (C j).indicator (fun y => W i j t y) x) := by
    filter_upwards [hWG i t,hClosedExtendedGlobalSlices i t] with x hx hs
    change WG i t x = u i (x,t.val)-(F i).toFun (x,t.val) at hx
    change u i (x,t.val) = (∑ j, (C j).indicator (fun y => W i j t y) x) +
      (F i).toFun (x,t.val) at hs
    linarith
  have hGlobalSlices (i : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
      (fun x => u i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (∑ j, (C j).indicator
          (fun y => W i j ⟨t.val,t.property.1,
            le_trans t.property.2 (le_of_lt (lt_add_of_pos_right b hδ))⟩ y) x) +
            (F i).toFun (x,t.val)) :=
    Wiener.Comparison.finite_union_component_slices_glue D C hDunion (fun j => (hProps j).2.1)
      hDisjoint (fun x => u i (x,t.val)) (fun x => (F i).toFun (x,t.val))
      (fun j x => W i j ⟨t.val,t.property.1,
        le_trans t.property.2 (le_of_lt (lt_add_of_pos_right b hδ))⟩ x)
      (fun j => hSlices i j t)
  have hpRangeGlobal :
      (2*(n:ℝ)/((n:ℝ)+1)<p.val ∧ p.val<2) ∨ 2<p.val := by
    rcases lt_or_gt_of_ne hp2 with hpSmall | hpLarge
    · exact Or.inl ⟨hp,hpSmall⟩
    · exact Or.inr hpLarge
  have hDlip := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn lo hi hbox hfaces
  have hCanonical (i : ℕ) : ∃ W0 : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hDopen hDb he hext (F i) 0 W0 := by
    obtain ⟨W0,hW0,_hUnique,_hData⟩ := PParabolic.Existence.Internal.Replacement.exists_unique_smooth_lifted_solution
      n hn p hpRangeGlobal D hDopen hDb hDlip he a (b+δ) hext (F i) 0
    exact ⟨W0,hW0⟩
  choose W0 hW0 using hCanonical
  let Rj : ∀ j : Fin m,
      PParabolic.FunctionSpaces.DirichletSpace hn p hDopen hDb →L[ℝ]
        PParabolic.FunctionSpaces.DirichletSpace hn p (hProps j).2.1 (hProps j).2.2.1 := fun j =>
    Wiener.Comparison.finite_union_component_restrictCLM hn p C D hDunion
      (fun j => (hProps j).2.1) hPair hDb j
  have hRjS (j : Fin m) (z : PParabolic.FunctionSpaces.DirichletSpace hn p hDopen hDb) :
      (Rj j z).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)] (z.scalarLp : PParabolic.Space n → ℝ) := by
    simpa only [Rj] using
      (Wiener.Comparison.finite_union_component_restrictCLM_spec hn p C D hDunion
        (fun j => (hProps j).2.1) hPair hDb j z).1
  have hRjG (j : Fin m) (z : PParabolic.FunctionSpaces.DirichletSpace hn p hDopen hDb) :
      (Rj j z).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (z.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
    simpa only [Rj] using
      (Wiener.Comparison.finite_union_component_restrictCLM_spec hn p C D hDunion
        (fun j => (hProps j).2.1) hPair hDb j z).2
  have hCanonicalOnComponent (i : ℕ) (j : Fin m) :
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p (hProps j).2.1 (hProps j).2.2.1 he hext
        (Fc i j) 0 (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath
          (hCsub j) (W0 i)) :=
    Wiener.Comparison.smoothLiftedSolution_restrict hn p hDopen hDb (hProps j).2.1
      (hProps j).2.2.1 (hCsub j) (Rj j) (hRjS j) (hRjG j)
      hext he (F i) (Fc i j) (hFc i j) (W0 i) (hW0 i)
  have hCanonicalPathComponent (i : ℕ) (j : Fin m) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (hCsub j) (W0 i) = W i j :=
    PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution.eq he hext (hCanonicalOnComponent i j) (hW i j)
  have hCanonicalSlices (i : ℕ) (j : Fin m) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) :
      (fun x => (W0 i t : PParabolic.FunctionSpaces.ValueLp D) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (C j)]
        (fun x => W i j t x) := by
    have heval := congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (C j) a (b+δ) => P t)
      (hCanonicalPathComponent i j)
    have hfn :
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue (hCsub j) (W0 i t) :
            PParabolic.Space n → ℝ) = (W i j t : PParabolic.Space n → ℝ) := congrArg
      (fun z : PParabolic.FunctionSpaces.ValueLp (C j) => (z : PParabolic.Space n → ℝ)) heval
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae
      (hCsub j) (W0 i t)] with x hx
    exact hx.symm.trans (congrFun hfn x)
  have hCanonicalGlue (i : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) :
      (fun x => (W0 i t : PParabolic.FunctionSpaces.ValueLp D) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => ∑ j, (C j).indicator (fun y => W i j t y) x) := by
    have h := Wiener.Comparison.finite_union_component_slices_glue D C hDunion
      (fun j => (hProps j).2.1) hDisjoint (W0 i t) (fun _ => 0)
      (fun j x => W i j t x) (fun j => by
        simpa using hCanonicalSlices i j t)
    filter_upwards [h] with x hx
    simpa using hx
  have hCanonicalEqWG (i : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ)) :
      (W0 i t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (WG i t : PParabolic.Space n → ℝ) := by
    filter_upwards [hCanonicalGlue i t,hWGglue i t] with x hstar hglobal
    change (W0 i t : PParabolic.Space n → ℝ) x = _ at hstar
    change (WG i t : PParabolic.Space n → ℝ) x = _ at hglobal
    rw [hstar,hglobal]
  have hCanonicalEqWGPath (i : ℕ) : W0 i = WG i := by
    ext t
    exact hCanonicalEqWG i t
  have hSmoothWG (i : ℕ) :
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hDopen hDb he hext (F i) 0 (WG i) := by
    rw [← hCanonicalEqWGPath i]
    exact hW0 i
  refine ⟨δ,hδ,e,F,u,v,hext,heC,heP,heFrozen,hFpoint,hFuniform,huData,
    hEqui,hCauchy,hvC,hvUniform,hvBoundary,hvWeak,hUnique,m,C,hDunion,hProps,hPair,
    he,hext,lt_add_of_pos_right b hδ,Fc,W,WG,hFc,hW,hWGzero,hSmoothWG,hWGidentity,hWGglue,
    hSlices,hClosedExtendedSlices,hClosedExtendedGlobalSlices,hGlobalSlices,?_⟩
  have hPsubK : P ⊆ K := by
    intro z hz
    rcases hz with hb | hl
    · have ht : z.2=a := by simpa using hb.2
      exact ⟨hb.1,by rw [ht]; exact ⟨le_rfl,hab.le⟩⟩
    · exact ⟨frontier_subset_closure hl.1,hl.2⟩
  have hKcompact : IsCompact (closure D ×ˢ Icc a (b+δ)) :=
    hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨R,hR⟩ := hKcompact.exists_bound_of_continuousOn heC.continuousOn
  let T : ℝ := max R 0+1
  have hT : 0 < T := by dsimp [T]; linarith [le_max_right R 0]
  have heBound (w : PParabolic.Space n × ℝ) (hw : w ∈ closure D ×ˢ Icc a (b+δ)) :
      |e w| ≤ R := by simpa only [Real.norm_eq_abs] using hR w hw
  have hBoundF : ∀ i w, w ∈ closure D ×ˢ Icc a (b+δ) → |(F i).toFun w| ≤ T := by
    intro i w hw
    have hrec : 1/((i:ℝ)+1) ≤ 1 := by
      apply (div_le_one (by positivity : (0:ℝ)<(i:ℝ)+1)).2
      nlinarith [show (0:ℝ) ≤ (i:ℝ) by positivity]
    calc
      |(F i).toFun w| = |((F i).toFun w-e w)+e w| := by congr 1; ring
      _ ≤ |(F i).toFun w-e w|+|e w| := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact norm_add_le _ _
      _ ≤ 1/((i:ℝ)+1)+R := add_le_add (hFpoint i w hw) (heBound w hw)
      _ ≤ T := by dsimp [T]; linarith [le_max_left R 0]
  have hBoundf : ∀ z : P, |f z| ≤ T := by
    intro z
    have hz := hKext (hPsubK z.property)
    have h := heBound z hz
    rw [heP z] at h
    exact h.trans (by dsimp [T]; linarith [le_max_left R 0])
  have hFpointOld : ∀ i w, w ∈ K → |(F i).toFun w-e w| ≤ 1/((i:ℝ)+1) :=
    fun i w hw => hFpoint i w (hKext hw)
  have huB : ∀ i w, w ∈ P → u i w=(F i).toFun w :=
    fun i w hw => (huData i).2.2 w (hPext hw)
  have hSand := PParabolic.Dirichlet.Internal.Comparison.equicontinuous_dirichlet_family_local_sandwich
    (K := K) (P := P) u (fun i => (F i).toFun) e f hEqui hPsubK heP hFpointOld huB
  have hPcompact : IsCompact P := by
    have hfrontCompact : IsCompact (frontier D) :=
      hDb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    change IsCompact ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b))
    exact (hDb.isCompact_closure.prod isCompact_singleton).union
      (hfrontCompact.prod isCompact_Icc)
  intro ε hε
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
  let PT : Type := {z : PParabolic.Space n × ℝ // z ∈ P}
  have hLocal (z : PT) : ∃ N0 : Set (PParabolic.Space n × ℝ),
      IsOpen N0 ∧ N0 ∈ 𝓝 z.val ∧
      ∀ i ≥ J, ∀ w ∈ K, w ∈ N0 → |u i w-f z| ≤ ε := by
    obtain ⟨N0,hO,hN,hnear⟩ := hSand z.val z.property (ε/2) (by positivity)
    refine ⟨N0,hO,hN,?_⟩
    intro i hi w hw hwN
    have hiR : (J:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
    have hmul : (2:ℝ) < (J:ℝ)*ε := (div_lt_iff₀ hε).mp hJ
    have hsmall : 1/((i:ℝ)+1) < ε/2 := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<(i:ℝ)+1)).2
      nlinarith
    have hh := hnear i w hw hwN
    exact hh.trans (by linarith)
  let N0 : PT → Set (PParabolic.Space n × ℝ) := fun z => Classical.choose (hLocal z)
  have hN0 (z : PT) := Classical.choose_spec (hLocal z)
  let hpnt (z : PT) := Wiener.Comparison.finite_union_cap_sandwich_at_point hn p hp hp2 D C hDunion
    hProps hPair a b (b+δ) hab (lt_add_of_pos_right b hδ) u z.val z.property
    (f z) ε T hT.le J (N0 z) (hN0 z).1 (hN0 z).2.1 (hN0 z).2.2
  choose jbar Nbar Bbar hOpen hN hBC hBZ hBN hBS hBs hDom hWitness hBne hKin hFormula hBound using hpnt
  have hcover : P ⊆ ⋃ z : PT, Nbar z := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,mem_of_mem_nhds (hN ⟨w,hw⟩)⟩
  obtain ⟨s,hs⟩ := hPcompact.elim_finite_subcover Nbar hOpen hcover
  refine ⟨T,hT,hBoundF,hBoundf,J,s,Nbar,jbar,Bbar,hs,?_⟩
  intro z hz
  exact ⟨hOpen z,hN z,hBC z,hBZ z,hBN z,hBS z,hBs z,hDom z,
    hWitness z,hBne z,hKin z,hFormula z,hBound z⟩

end Wiener.Comparison
end
