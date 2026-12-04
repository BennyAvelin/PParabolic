/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.BoxOperator
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.DomainLocality
public import PParabolic.Equation.Weak.Affine.OpenDomainAddConstant
public import PParabolic.Equation.Weak.SignAndConstants
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxDirichlet
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.RecurrentBoxes
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.WeakPasting
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.Locality.OpenCover
public import Mathlib.Topology.Algebra.WithZeroTopology

import PParabolic.Analysis.Measure.CoordinateHyperplanes
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shrinking strip replacements and weak-supersolution gluing across a coordinate plane.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set Filter Classical MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

/-- (manuscript, “Superparabolic functions”): The lower endpoint of the selected
coordinate strip.
-/
public def stripLo {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (i : Fin n) (r δ : ℝ) :
    PParabolic.Space n :=
  Function.update B.outerLo i (r - δ)

/-- (manuscript, “Superparabolic functions”): The upper endpoint of the selected
coordinate strip.
-/
public def stripHi {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (i : Fin n) (r δ : ℝ) :
    PParabolic.Space n :=
  Function.update B.outerHi i (r + δ)

/-- (manuscript, “Superparabolic functions”): The minimum of the two signed offsets
from the plane to the outer faces. It is positive when the plane lies strictly
between those faces.
-/
public def stripMargin {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (i : Fin n) (r : ℝ) : ℝ :=
  min (r - B.outerLo i) (B.outerHi i - r)

/-- (manuscript, “Superparabolic functions”): The selected strip width at index `k`.
For an interior plane, these widths are positive, strictly decreasing, and tend to
zero.
-/
public def stripWidth {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (i : Fin n) (r : ℝ) (k : ℕ) : ℝ :=
  stripMargin B i r / ((k : ℝ) + 2)

/-- (manuscript, “Superparabolic functions”): Strip face data inherit continuity and
bounds from the outer closed cylinder.
-/
public theorem strip_face_subset_outer_closed {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (lo hi : PParabolic.Space n) (hsp :
      PParabolic.Analysis.Comparison.spatialBox lo hi ⊆
        PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) :
    PParabolic.Analysis.Comparison.comparisonBoundary lo hi
        B.bottomTime B.topTime ⊆ outerClosed B := by
  have hface := PParabolic.Dirichlet.Comparison.parabolicFace_subset_closedComparisonBox lo hi B.bottomTime B.topTime B.timePositive
  intro y hy
  rw [outerClosed_eq_closedCylinder]
  have hy' := hface hy
  have hy'' : y ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
      Icc B.bottomTime B.topTime := by
    simpa [PParabolic.Dirichlet.Comparison.closedComparisonBox,
      PParabolic.Analysis.Comparison.spatialBox] using hy'
  rcases hy'' with ⟨hx, ht⟩
  exact ⟨(closure_mono hsp) hx, ht⟩

/-- (manuscript, “Superparabolic functions”): Order against the two constants preserves
the input’s fixed frame bounds.
-/
public theorem strip_replacement_bounds {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (lo hi : PParabolic.Space n) (hwidth : ∀ j, lo j < hi j)
    (hsp : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆
      PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
    (hvface : ContinuousOn v
      (PParabolic.Analysis.Comparison.comparisonBoundary lo hi
        B.bottomTime B.topTime)) :
    ∀ y ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox lo hi
        B.bottomTime B.topTime,
      B.lowerBound ≤ PParabolic.Dirichlet.Comparison.boxDirichletSolution
        hn p lo hi hwidth B.bottomTime B.topTime B.timePositive v y ∧
      PParabolic.Dirichlet.Comparison.boxDirichletSolution
        hn p lo hi hwidth B.bottomTime B.topTime B.timePositive v y ≤ B.upperBound := by
  classical
  have hfaceClosed := strip_face_subset_outer_closed B lo hi hsp
  have hvbounds (y : PParabolic.Space n × ℝ)
      (hy : y ∈ PParabolic.Analysis.Comparison.comparisonBoundary
        lo hi B.bottomTime B.topTime) :
      B.lowerBound ≤ v y ∧ v y ≤ B.upperBound := B.bounds_on_outerClosed y (hfaceClosed hy)
  let fₗ : PParabolic.Space n × ℝ → ℝ := fun _ => B.lowerBound
  let fᵤ : PParabolic.Space n × ℝ → ℝ := fun _ => B.upperBound
  have hfaceₗ : ContinuousOn fₗ
      (PParabolic.Analysis.Comparison.comparisonBoundary lo hi
        B.bottomTime B.topTime) := continuousOn_const
  have hfaceᵤ : ContinuousOn fᵤ
      (PParabolic.Analysis.Comparison.comparisonBoundary lo hi
        B.bottomTime B.topTime) := continuousOn_const
  have hfaceₗv : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary
      lo hi B.bottomTime B.topTime, fₗ y ≤ v y := by
    intro y hy
    exact hvbounds y hy |>.1
  have hvfaceᵤ : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary
      lo hi B.bottomTime B.topTime, v y ≤ fᵤ y := by
    intro y hy
    exact hvbounds y hy |>.2
  have hlow := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec
    hn p lo hi hwidth B.bottomTime B.topTime B.timePositive fₗ hfaceₗ
  have hupp := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec
    hn p lo hi hwidth B.bottomTime B.topTime B.timePositive fᵤ hfaceᵤ
  have hmid := PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec
    hn p lo hi hwidth B.bottomTime B.topTime B.timePositive v hvface
  let qₗ := PParabolic.Dirichlet.Comparison.boxDirichletSolution
    hn p lo hi hwidth B.bottomTime B.topTime B.timePositive fₗ
  let qᵤ := PParabolic.Dirichlet.Comparison.boxDirichletSolution
    hn p lo hi hwidth B.bottomTime B.topTime B.timePositive fᵤ
  let q := PParabolic.Dirichlet.Comparison.boxDirichletSolution
    hn p lo hi hwidth B.bottomTime B.topTime B.timePositive v
  have hqₗ_eq : ∀ y ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox
      lo hi B.bottomTime B.topTime, qₗ y = B.lowerBound := by
    intro y hy
    have hconst : PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox
          lo hi B.bottomTime B.topTime) fₗ := by
      exact PParabolic.Equation.Internal.Comparison.constant_parabolic p _ B.lowerBound
    have h := hlow.2.2.2.1 fₗ continuousOn_const hconst.2
      (by intro x hx; rfl) y hy
    simpa [qₗ, fₗ] using h
  have hqᵤ_eq : ∀ y ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox
      lo hi B.bottomTime B.topTime, qᵤ y = B.upperBound := by
    intro y hy
    have hconst : PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox
          lo hi B.bottomTime B.topTime) fᵤ := by
      exact PParabolic.Equation.Internal.Comparison.constant_parabolic p _ B.upperBound
    have h := hupp.2.2.2.1 fᵤ continuousOn_const hconst.2
      (by intro x hx; rfl) y hy
    simpa [qᵤ, fᵤ] using h
  intro y hy
  have hlowOrder := hlow.2.2.2.2 v hvface hfaceₗv y hy
  have huppOrder := hmid.2.2.2.2 fᵤ hfaceᵤ hvfaceᵤ y hy
  constructor
  · calc
      B.lowerBound = qₗ y := (hqₗ_eq y hy).symm
      _ ≤ q y := hlowOrder
  · calc
      q y ≤ qᵤ y := huppOrder
      _ = B.upperBound := hqᵤ_eq y hy

/-- (manuscript, “Superparabolic functions”): One shrinking family of genuine Dirichlet
solutions around an interior coordinate plane, with proper-truncation comparison,
one common numerical range, and its fixed strip patch.
-/
public structure ThinStripReplacement {n : ℕ}
    {U : Set (Space n × ℝ)} {v : Space n × ℝ → ℝ} {z : Space n × ℝ}
    (hn : 1 ≤ n) (p : Exponent)
    (B : LocalBoxFrame U v z) (i : Fin n) (r : ℝ) where
  /-- The same positive width is used by the strip and replacement at each index. -/
  width : ℕ → ℝ
  /-- Lower coordinate corner of the selected strip. -/
  stripLo : ℕ → Space n
  /-- Upper coordinate corner of the selected strip. -/
  stripHi : ℕ → Space n
  /-- The canonical Dirichlet replacement with the original data on the strip faces. -/
  replacement : ℕ → Space n × ℝ → ℝ
  /-- The fixed patch equal to the replacement inside the open strip and to `v`
  outside.
  -/
  patch : ℕ → Space n × ℝ → ℝ
  width_pos : ∀ k, 0 < width k
  width_left_margin : ∀ k, width k < r - B.outerLo i
  width_right_margin : ∀ k, width k < B.outerHi i - r
  width_succ_lt : ∀ k, width (k + 1) < width k
  width_tendsto_zero : Tendsto width atTop (𝓝 0)
  strip_box_width : ∀ k j, stripLo k j < stripHi k j
  strip_contains_plane : ∀ k, stripLo k i < r ∧ r < stripHi k i
  strip_subset_outer : ∀ k,
    Analysis.Comparison.spatialBox (stripLo k) (stripHi k) ⊆
      Analysis.Comparison.spatialBox B.outerLo B.outerHi
  strip_lo_eq : ∀ k, stripLo k = Function.update B.outerLo i (r - width k)
  strip_hi_eq : ∀ k, stripHi k = Function.update B.outerHi i (r + width k)
  replacement_is_dd6 : ∀ k,
    replacement k = PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p
      (stripLo k) (stripHi k) (strip_box_width k) B.bottomTime B.topTime B.timePositive v
  replacement_continuous : ∀ k, ContinuousOn (replacement k)
    (PParabolic.Dirichlet.Comparison.closedComparisonBox (stripLo k) (stripHi k)
      B.bottomTime B.topTime)
  replacement_weak_solution : ∀ k,
    IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox (stripLo k) (stripHi k)
      B.bottomTime B.topTime) (replacement k)
  replacement_matches_faces : ∀ k y,
    y ∈ PParabolic.Analysis.Comparison.comparisonBoundary (stripLo k) (stripHi k)
      B.bottomTime B.topTime → replacement k y = v y
  replacement_below_before_top : ∀ k y,
    y ∈ Analysis.Comparison.comparisonBox (stripLo k) (stripHi k)
      B.bottomTime B.topTime → y.2 < B.topTime → replacement k y ≤ v y
  replacement_common_bound : ∀ k y,
    y ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox (stripLo k) (stripHi k)
      B.bottomTime B.topTime →
      B.lowerBound ≤ replacement k y ∧ replacement k y ≤ B.upperBound
  patch_eq_replacement : ∀ k y,
    y ∈ Analysis.Comparison.comparisonBox (stripLo k) (stripHi k)
      B.bottomTime B.topTime → patch k y = replacement k y
  patch_eq_input_outside : ∀ k y,
    y ∉ Analysis.Comparison.comparisonBox (stripLo k) (stripHi k)
      B.bottomTime B.topTime → patch k y = v y
  patch_definition : ∀ k y,
    patch k y = if y ∈ Analysis.Comparison.comparisonBox (stripLo k) (stripHi k)
      B.bottomTime B.topTime then replacement k y else v y



/-- (manuscript, “Superparabolic functions”): Choose one shrinking strip family and its
fixed Dirichlet replacements around the plane `xᵢ = r`, compare each replacement
with the continuous superparabolic input before the working top, and keep the same
frame bounds for all widths.
-/
public def thinStripReplacement {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) {U : Set (Space n × ℝ)}
    {v : Space n × ℝ → ℝ} {z : Space n × ℝ}
    (B : LocalBoxFrame U v z)
    (i : Fin n) (r : ℝ)
    (hplane : B.outerLo i < r ∧ r < B.outerHi i)
    (hvC : ContinuousOn v (outerClosed B))
    (hv : IsSuperparabolic p U (fun y => (v y : EReal))) :
    ThinStripReplacement hn p B i r := by
  classical
  let margin := stripMargin B i r
  let width : ℕ → ℝ := stripWidth B i r
  let lo : ℕ → Space n := fun k =>
    stripLo B i r (width k)
  let hi : ℕ → Space n := fun k =>
    stripHi B i r (width k)
  have hmargin : 0 < margin := by
    dsimp [margin, stripMargin]
    exact lt_min (by linarith [hplane.1]) (by linarith [hplane.2])
  have hwidthPos : ∀ k, 0 < width k := by
    intro k
    dsimp [width, stripWidth]
    positivity
  have hwidthLeft : ∀ k, width k < r - B.outerLo i := by
    intro k
    have hd : 1 < (k : ℝ) + 2 := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hsmall : margin / ((k : ℝ) + 2) < margin := div_lt_self hmargin hd
    calc
      width k = margin / ((k : ℝ) + 2) := by
        simp [width, stripWidth, margin,
          stripMargin]
      _ < margin := hsmall
      _ ≤ r - B.outerLo i := by
        change min (r - B.outerLo i) (B.outerHi i - r) ≤ r - B.outerLo i
        exact min_le_left _ _
  have hwidthRight : ∀ k, width k < B.outerHi i - r := by
    intro k
    have hd : 1 < (k : ℝ) + 2 := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hsmall : margin / ((k : ℝ) + 2) < margin := div_lt_self hmargin hd
    calc
      width k = margin / ((k : ℝ) + 2) := by
        simp [width, stripWidth, margin,
          stripMargin]
      _ < margin := hsmall
      _ ≤ B.outerHi i - r := by
        change min (r - B.outerLo i) (B.outerHi i - r) ≤ B.outerHi i - r
        exact min_le_right _ _
  have hwidthSucc : ∀ k, width (k + 1) < width k := by
    intro k
    dsimp [width, stripWidth]
    have hden : 0 < (k : ℝ) + 2 := by positivity
    have hden' : 0 < ((k + 1 : ℕ) : ℝ) + 2 := by positivity
    have hklt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self k
    have hdenLt : (k : ℝ) + 2 < ((k + 1 : ℕ) : ℝ) + 2 := by linarith
    exact (div_lt_div_iff₀ hden' hden).2 (by nlinarith [hmargin, hdenLt])
  have hden : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop := by
    simpa using tendsto_atTop_add_const_right atTop (2 : ℝ)
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
  have hwidthZero : Tendsto width atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    have hmul := (tendsto_const_nhds (x := margin)).mul hinv
    convert hmul using 1 <;> ext k <;>
      simp [width, stripWidth, margin,
        stripMargin, div_eq_mul_inv]
  have hstripWidth : ∀ k j, lo k j < hi k j := by
    intro k j
    by_cases hji : j = i
    · subst j
      simp [lo, hi, stripLo,
        stripHi]
      linarith [hwidthPos k]
    · simp [lo, hi, stripLo,
        stripHi, hji]
      exact B.outerPositiveWidth j
  have hplaneStrip : ∀ k, lo k i < r ∧ r < hi k i := by
    intro k
    constructor
    · simp [lo, stripLo]
      linarith [hwidthPos k]
    · simp [hi, stripHi]
      linarith [hwidthPos k]
  have hstripSubset : ∀ k,
      Analysis.Comparison.spatialBox (lo k) (hi k) ⊆
        Analysis.Comparison.spatialBox B.outerLo B.outerHi := by
    intro k x hx j
    by_cases hji : j = i
    · subst j
      have hx' := hx i
      simp [lo, hi, stripLo,
        stripHi] at hx'
      constructor <;> linarith [hwidthLeft k, hwidthRight k]
    · have hx' := hx j
      simp [lo, hi, stripLo,
        stripHi, hji] at hx'
      exact hx'
  let replacement : ℕ → Space n × ℝ → ℝ := fun k =>
    PParabolic.Dirichlet.Comparison.boxDirichletSolution hn p (lo k) (hi k)
      (hstripWidth k) B.bottomTime B.topTime B.timePositive v
  let patch : ℕ → Space n × ℝ → ℝ := fun k y =>
    if y ∈ Analysis.Comparison.comparisonBox (lo k) (hi k) B.bottomTime B.topTime
    then replacement k y else v y
  have hfaceCont : ∀ k, ContinuousOn v
      (PParabolic.Analysis.Comparison.comparisonBoundary (lo k) (hi k)
        B.bottomTime B.topTime) := by
    intro k
    apply hvC.mono
    exact strip_face_subset_outer_closed B
      (lo k) (hi k) (hstripSubset k)
  have hdirichlet := fun k => PParabolic.Dirichlet.Comparison.boxDirichletSolution_spec
    hn p (lo k) (hi k) (hstripWidth k) B.bottomTime B.topTime B.timePositive v (hfaceCont k)
  have hfaceEq : ∀ k y,
      y ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo k) (hi k)
        B.bottomTime B.topTime → replacement k y = v y := by
    intro k y hy
    exact (hdirichlet k).2.2.1 y hy
  have hreplaceCont : ∀ k, ContinuousOn (replacement k)
      (PParabolic.Dirichlet.Comparison.closedComparisonBox (lo k) (hi k)
        B.bottomTime B.topTime) := fun k => (hdirichlet k).1
  have hreplaceWeak : ∀ k,
      IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox (lo k) (hi k)
        B.bottomTime B.topTime) (replacement k) := fun k => (hdirichlet k).2.1
  have hreplaceBounds : ∀ k y,
      y ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox (lo k) (hi k)
        B.bottomTime B.topTime →
      B.lowerBound ≤ replacement k y ∧ replacement k y ≤ B.upperBound := by
    intro k y hy
    have h := strip_replacement_bounds hn p B
      (lo k) (hi k) (hstripWidth k) (hstripSubset k) (hfaceCont k) y hy
    simpa [replacement] using h
  have hreplacementBelow : ∀ k y,
      y ∈ Analysis.Comparison.comparisonBox (lo k) (hi k)
        B.bottomTime B.topTime → y.2 < B.topTime → replacement k y ≤ v y := by
    intro k y hy hytop
    obtain ⟨τ, hyτ, hτtop⟩ := exists_between hy.2.2
    let Q := Analysis.Comparison.comparisonBox (lo k) (hi k) B.bottomTime τ
    have hτbottom : B.bottomTime < τ := hy.2.1.trans hyτ
    have hQbox : Q ⊆ outerClosed B := by
      intro w hw
      rw [outerClosed_eq_closedCylinder]
      rcases w with ⟨x, t⟩
      change x ∈ Analysis.Comparison.spatialBox (lo k) (hi k) ∧
        B.bottomTime < t ∧ t < τ at hw
      rcases hw with ⟨hx, ht⟩
      refine ⟨subset_closure (hstripSubset k hx), ?_, ?_⟩
      · exact le_of_lt ht.1
      · exact le_trans (le_of_lt ht.2) hτtop.le
    have hQclosure : closure Q ⊆ U := by
      exact (closure_minimal hQbox isClosed_closure).trans B.outerClosed_subset_U
    have hqtruncCont : ContinuousOn (replacement k) (closure Q) := by
      apply hreplaceCont k |>.mono
      exact PParabolic.Dirichlet.Comparison.closure_truncatedBox_subset_closedComparisonBox
        (lo k) (hi k) B.bottomTime B.topTime τ hτbottom hτtop
    have hQsubset : Q ⊆ PParabolic.Analysis.Comparison.comparisonBox
        (lo k) (hi k) B.bottomTime B.topTime := by
      rintro ⟨x, t⟩ ⟨hx, hbt, ht⟩
      exact ⟨hx, hbt, ht.trans hτtop⟩
    have hqweak : IsWeakSolution p Q (replacement k) :=
      (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.1 p (replacement k)
        hQsubset (hreplaceWeak k)
    have hqpara : IsPParabolic p Q (replacement k) :=
      ⟨hqtruncCont.mono subset_closure, hqweak⟩
    have hfaceSubset : Analysis.Comparison.comparisonBoundary (lo k) (hi k)
        B.bottomTime τ ⊆ PParabolic.Analysis.Comparison.comparisonBoundary (lo k) (hi k)
          B.bottomTime B.topTime := by
      change (closure (Analysis.Comparison.spatialBox (lo k) (hi k)) ×ˢ
          {B.bottomTime} ∪ frontier (Analysis.Comparison.spatialBox (lo k) (hi k)) ×ˢ
          Icc B.bottomTime τ) ⊆
        (closure (Analysis.Comparison.spatialBox (lo k) (hi k)) ×ˢ
          {B.bottomTime} ∪ frontier (Analysis.Comparison.spatialBox (lo k) (hi k)) ×ˢ
          Icc B.bottomTime B.topTime)
      apply union_subset
      · exact Set.subset_union_left
      · exact (Set.prod_mono subset_rfl (Icc_subset_Icc le_rfl hτtop.le)).trans
          Set.subset_union_right
    have hboundary : ∀ w ∈ Analysis.Comparison.comparisonBoundary (lo k) (hi k)
        B.bottomTime τ, ((replacement k w : ℝ) : EReal) ≤ (v w : EReal) := by
      intro w hw
      have heq := hfaceEq k w (hfaceSubset hw)
      simp [heq]
    have hyQ : y ∈ Q := by
      change y.1 ∈ Analysis.Comparison.spatialBox (lo k) (hi k) ∧
        B.bottomTime < y.2 ∧ y.2 < τ
      change y.1 ∈ Analysis.Comparison.spatialBox (lo k) (hi k) ∧
        B.bottomTime < y.2 ∧ y.2 < B.topTime at hy
      exact ⟨hy.1, hy.2.1, hyτ⟩
    have hcompare := hv.2.2.2 (lo k) (hi k) B.bottomTime τ (hstripWidth k)
      hτbottom hQclosure (replacement k) hqtruncCont hqpara hboundary y hyQ
    exact (EReal.coe_le_coe_iff.mp hcompare)
  have hpatchEq : ∀ k y,
      y ∈ Analysis.Comparison.comparisonBox (lo k) (hi k) B.bottomTime B.topTime →
      patch k y = replacement k y := by
    intro k y hy
    simp [patch, hy]
  have hpatchOutside : ∀ k y,
      y ∉ Analysis.Comparison.comparisonBox (lo k) (hi k) B.bottomTime B.topTime →
      patch k y = v y := by
    intro k y hy
    simp [patch, hy]
  refine ⟨width, lo, hi, replacement, patch, hwidthPos, hwidthLeft, hwidthRight,
    hwidthSucc, hwidthZero, hstripWidth, hplaneStrip, hstripSubset,
    (fun _ => rfl), (fun _ => rfl), ?_, ?_, ?_, ?_,
    hreplacementBelow, hreplaceBounds, hpatchEq, hpatchOutside, ?_⟩
  · intro k
    rfl
  · exact hreplaceCont
  · exact hreplaceWeak
  · exact hfaceEq
  · intro k y
    by_cases hy : y ∈ Analysis.Comparison.comparisonBox (lo k) (hi k)
      B.bottomTime B.topTime
    · simp [patch, hy]
    · simp [patch, hy]


private theorem left_open {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (i : Fin n) (r : ℝ) :
    IsOpen (outerOpen B ∩ {y | y.1 i < r}) := by
  have hcoord : Continuous (fun y : PParabolic.Space n × ℝ => y.1 i) :=
    (continuous_apply i).comp continuous_fst
  exact (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B).inter (isOpen_Iio.preimage hcoord)

private theorem right_open {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {v : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (B : LocalBoxFrame U v z) (i : Fin n) (r : ℝ) :
    IsOpen (outerOpen B ∩ {y | r < y.1 i}) := by
  have hcoord : Continuous (fun y : PParabolic.Space n × ℝ => y.1 i) :=
    (continuous_apply i).comp continuous_fst
  exact (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B).inter (isOpen_Ioi.preimage hcoord)

private theorem strip_open {n : ℕ} (lo hi : PParabolic.Space n) (s T : ℝ) :
    IsOpen (PParabolic.Analysis.Comparison.comparisonBox lo hi s T) := by
  rw [PParabolic.Analysis.Comparison.comparisonBox]
  change IsOpen (Analysis.Comparison.spatialBox lo hi ×ˢ Ioo s T)
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo

private theorem patch_weak_on_half {n : ℕ} (hn : 1 ≤ n)
    (p : Exponent) {U : Set (Space n × ℝ)} {v : Space n × ℝ → ℝ}
    {z₀ : Space n × ℝ} (B : LocalBoxFrame U v z₀)
    (i : Fin n) (r : ℝ)
    (R : ThinStripReplacement hn p B i r)
    {O : Set (Space n × ℝ)} (hOopen : IsOpen O)
    (hOouter : O ⊆ outerOpen B)
    (hweak : IsWeakSupersolution p O v)
    (hvC : ContinuousOn v (outerClosed B))
    (k : ℕ) : IsWeakSupersolution p O (R.patch k) := by
  let lo := R.stripLo k
  let hi := R.stripHi k
  let q := R.replacement k
  let M := max |B.lowerBound| |B.upperBound|
  have hMlo : |B.lowerBound| ≤ M := by
    dsimp [M]
    exact le_max_left _ _
  have hMhi : |B.upperBound| ≤ M := by
    dsimp [M]
    exact le_max_right _ _
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hMlo
  have hOsub : O ⊆ Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ
      Ioo B.bottomTime B.topTime := by
    have houter : outerOpen B =
        Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ
          Ioo B.bottomTime B.topTime := by
      change Analysis.Comparison.comparisonBox B.outerLo B.outerHi
        B.bottomTime B.topTime = _
      exact PParabolic.Analysis.Comparison.comparisonBox_eq_prod_Ioo _ _ _ _
    rw [← houter]
    exact hOouter
  have hvOn : ContinuousOn v O := hvC.mono (fun y hy => subset_closure (hOouter hy))
  have hvBound : ∀ y ∈ O, |v y| ≤ M := by
    intro y hy
    exact PParabolic.Analysis.Comparison.abs_le_of_abs_le_endpoints hMlo hMhi
      (B.bounds_on_outerClosed y (subset_closure (hOouter hy))).1
      (B.bounds_on_outerClosed y (subset_closure (hOouter hy))).2
  have hqC : ContinuousOn q
      (closure (Analysis.Comparison.spatialBox lo hi) ×ˢ Icc B.bottomTime B.topTime) := by
    simpa [lo, hi, q, PParabolic.Dirichlet.Comparison.closedComparisonBox, PParabolic.Analysis.Comparison.spatialBox] using
      R.replacement_continuous k
  have hqWeak : IsWeakSolution p (spaceTimeCylinder
      (Analysis.Comparison.spatialBox lo hi) B.bottomTime B.topTime) q := by
    change IsWeakSolution p
      (Analysis.Comparison.spatialBox lo hi ×ˢ Ioo B.bottomTime B.topTime) q
    rw [← PParabolic.Analysis.Comparison.comparisonBox_eq_prod_Ioo lo hi B.bottomTime B.topTime]
    simpa [lo, hi, q, PParabolic.Analysis.Comparison.comparisonBox] using R.replacement_weak_solution k
  have hqBound : ∀ y ∈ closure (Analysis.Comparison.spatialBox lo hi) ×ˢ
      Icc B.bottomTime B.topTime, |q y| ≤ M := by
    intro y hy
    have hy' : y ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox lo hi B.bottomTime B.topTime := by
      simpa [PParabolic.Dirichlet.Comparison.closedComparisonBox, PParabolic.Analysis.Comparison.spatialBox] using hy
    rcases R.replacement_common_bound k y hy' with ⟨hlo, hhi⟩
    exact PParabolic.Analysis.Comparison.abs_le_of_abs_le_endpoints hMlo hMhi hlo hhi
  have hpaste := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.weak_signs_of_paste_of_boundary_order hn p B lo hi B.bottomTime
    (R.strip_subset_outer k) le_rfl B.timePositive hOopen hOsub hvOn hqC hqWeak
    M hM hvBound hqBound
  have hface : ∀ y ∈ O, y ∈ Analysis.Comparison.comparisonBoundary lo hi
      B.bottomTime B.topTime → v y ≤ q y := by
    intro y _ hy
    change v y ≤ R.replacement k y
    rw [R.replacement_matches_faces k y hy]
  have hmin : IsWeakSupersolution p O
      (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi B.bottomTime B.topTime v q) :=
    hpaste.2 hweak hface
  have hEqPoint : ∀ y ∈ O,
      PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi B.bottomTime B.topTime v q y = R.patch k y := by
    intro y hy
    have hyOuter : y ∈ outerOpen B := hOouter hy
    change y.1 ∈ Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
      B.bottomTime < y.2 ∧ y.2 < B.topTime at hyOuter
    by_cases hactive : y.1 ∈ Analysis.Comparison.spatialBox lo hi ∧
        y.2 ∈ Ioc B.bottomTime B.topTime
    · have hbox : y ∈ Analysis.Comparison.comparisonBox lo hi B.bottomTime B.topTime :=
        ⟨hactive.1, hyOuter.2.1, hyOuter.2.2⟩
      have hqle := R.replacement_below_before_top k y hbox hyOuter.2.2
      rw [PParabolic.Supersolutions.Comparison.minClosedTopPaste, if_pos hactive, min_eq_right hqle]
      exact (R.patch_eq_replacement k y hbox).symm
    · have hnotspatial : y.1 ∉ Analysis.Comparison.spatialBox lo hi := by
        intro hspatial
        apply hactive
        exact ⟨hspatial, ⟨hyOuter.2.1, hyOuter.2.2.le⟩⟩
      have hnotbox : y ∉ Analysis.Comparison.comparisonBox lo hi
          B.bottomTime B.topTime := fun hybox => hnotspatial hybox.1
      rw [PParabolic.Supersolutions.Comparison.minClosedTopPaste, if_neg hactive]
      exact (R.patch_eq_input_outside k y hnotbox).symm
  have hEq : (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi B.bottomTime B.topTime v q) =ᵐ[
      volume.restrict O] R.patch k := by
    apply (ae_restrict_iff' hOopen.measurableSet).2
    filter_upwards with y
    intro hy
    exact hEqPoint y hy
  exact (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.1 p
    (PParabolic.Supersolutions.Comparison.minClosedTopPaste lo hi B.bottomTime B.topTime v q) (R.patch k) hmin hEq

private theorem weak_solution_to_super {n : ℕ} (p : Exponent)
    {O : Set (Space n × ℝ)} {q : Space n × ℝ → ℝ}
    (h : IsWeakSolution p O q) : IsWeakSupersolution p O q := by
  rcases h with ⟨hboch, G, hG, heq⟩
  exact ⟨hboch, G, hG, fun φ _ => (heq φ).symm.le⟩



/-- (manuscript, “Superparabolic functions”): For each fixed thin-strip replacement,
paste by the exact minimum on each weak half-domain, then use weak locality across
the two halves and the homogeneous open strip to obtain weak supersolution patches
on the full working interior.
-/
public theorem isWeakSupersolution_strip_patch_of_weak_on_halves {n : ℕ} (hn : 1 ≤ n)
    (p : Exponent) {U : Set (Space n × ℝ)} {v : Space n × ℝ → ℝ}
    {z₀ : Space n × ℝ} (B : LocalBoxFrame U v z₀)
    (i : Fin n) (r : ℝ)
    (R : ThinStripReplacement hn p B i r)
    (hvC : ContinuousOn v (outerClosed B))
    (hleft : IsWeakSupersolution p
      (outerOpen B ∩ {y | y.1 i < r}) v)
    (hright : IsWeakSupersolution p
      (outerOpen B ∩ {y | r < y.1 i}) v) :
    ∀ k, IsWeakSupersolution p
        (outerOpen B ∩ {y | y.1 i < r}) (R.patch k) ∧
      IsWeakSupersolution p
        (outerOpen B ∩ {y | r < y.1 i}) (R.patch k) ∧
      IsWeakSupersolution p (outerOpen B) (R.patch k) := by
  intro k
  have hleftOpen := left_open B i r
  have hrightOpen := right_open B i r
  have hstripOpen := strip_open
    (R.stripLo k) (R.stripHi k) B.bottomTime B.topTime
  have hweakLeft := patch_weak_on_half hn p B i r R
    hleftOpen (fun _ hy => hy.1) hleft hvC k
  have hweakRight := patch_weak_on_half hn p B i r R
    hrightOpen (fun _ hy => hy.1) hright hvC k
  let S := PParabolic.Analysis.Comparison.comparisonBox (R.stripLo k) (R.stripHi k)
      B.bottomTime B.topTime
  have hstripSubset : S ⊆ outerOpen B := by
    intro y hy
    change y.1 ∈ Analysis.Comparison.spatialBox (R.stripLo k) (R.stripHi k) ∧
      B.bottomTime < y.2 ∧ y.2 < B.topTime at hy
    exact ⟨R.strip_subset_outer k hy.1, hy.2.1, hy.2.2⟩
  have hpatchEq : (R.patch k) =ᵐ[volume.restrict S] R.replacement k := by
    apply (ae_restrict_iff' hstripOpen.measurableSet).2
    filter_upwards with y
    intro hy
    have hy' : y ∈ Analysis.Comparison.comparisonBox
        (R.stripLo k) (R.stripHi k) B.bottomTime B.topTime := by
      simpa [S, PParabolic.Analysis.Comparison.comparisonBox, Analysis.Comparison.comparisonBox] using hy
    exact R.patch_eq_replacement k y hy'
  have hstripSuper : IsWeakSupersolution p S (R.patch k) :=
    (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.1 p (R.replacement k) (R.patch k)
      (weak_solution_to_super p
        (R.replacement_weak_solution k)) hpatchEq.symm
  let C : Unit ⊕ (Unit ⊕ Unit) → Set (Space n × ℝ) := fun a =>
    match a with
    | Sum.inl _ => outerOpen B ∩ {y | y.1 i < r}
    | Sum.inr (Sum.inl _) => outerOpen B ∩ {y | r < y.1 i}
    | Sum.inr (Sum.inr _) => S
  have hCopen : ∀ a, IsOpen (C a) := by
    intro a
    cases a with
    | inl _ => dsimp [C]; exact hleftOpen
    | inr a => cases a with
      | inl _ => dsimp [C]; exact hrightOpen
      | inr _ => dsimp [C]; exact hstripOpen
  have hCU : ∀ a, C a ⊆ outerOpen B := by
    intro a
    cases a with
    | inl _ => dsimp [C]; exact fun _ hy => hy.1
    | inr a => cases a with
      | inl _ => dsimp [C]; exact fun _ hy => hy.1
      | inr _ => dsimp [C]; exact hstripSubset
  have hcover : outerOpen B ⊆ ⋃ a, C a := by
    intro y hy
    change y.1 ∈ Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
      B.bottomTime < y.2 ∧ y.2 < B.topTime at hy
    by_cases hleftCoord : y.1 i < r
    · exact mem_iUnion.mpr ⟨Sum.inl (), by
        dsimp [C]
        exact ⟨hy, hleftCoord⟩⟩
    · by_cases hrightCoord : r < y.1 i
      · exact mem_iUnion.mpr ⟨Sum.inr (Sum.inl ()), by
          dsimp [C]
          exact ⟨hy, hrightCoord⟩⟩
      · have heq : y.1 i = r := le_antisymm (le_of_not_gt hrightCoord)
          (le_of_not_gt hleftCoord)
        have hstripSpatial : y.1 ∈ Analysis.Comparison.spatialBox
            (R.stripLo k) (R.stripHi k) := by
          intro j
          by_cases hji : j = i
          · subst j
            rcases R.strip_contains_plane k with ⟨hlo, hhi⟩
            simpa [heq] using And.intro hlo hhi
          · have hcoord := hy.1 j
            rw [R.strip_lo_eq k, R.strip_hi_eq k]
            simpa [Function.update_of_ne hji] using hcoord
        have hstrip : y ∈ S := by
          change y.1 ∈ Analysis.Comparison.spatialBox (R.stripLo k) (R.stripHi k) ∧
            B.bottomTime < y.2 ∧ y.2 < B.topTime
          exact ⟨hstripSpatial, hy.2.1, hy.2.2⟩
        exact mem_iUnion.mpr ⟨Sum.inr (Sum.inr ()), by
          dsimp [C]
          exact hstrip⟩
  have hbound : ∀ y ∈ outerOpen B, |R.patch k y| ≤
      max |B.lowerBound| |B.upperBound| := by
    have hMlo : |B.lowerBound| ≤ max |B.lowerBound| |B.upperBound| := le_max_left _ _
    have hMhi : |B.upperBound| ≤ max |B.lowerBound| |B.upperBound| := le_max_right _ _
    intro y hy
    by_cases hinside : y ∈ Analysis.Comparison.comparisonBox
        (R.stripLo k) (R.stripHi k) B.bottomTime B.topTime
    · have hyClosed : y ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox
          (R.stripLo k) (R.stripHi k) B.bottomTime B.topTime := by
        change y.1 ∈ closure (Analysis.Comparison.spatialBox
          (R.stripLo k) (R.stripHi k)) ∧
            y.2 ∈ Icc B.bottomTime B.topTime
        exact ⟨subset_closure hinside.1, hinside.2.1.le, hinside.2.2.le⟩
      rw [R.patch_definition k y, if_pos hinside]
      rcases R.replacement_common_bound k y hyClosed with ⟨hlo, hhi⟩
      exact PParabolic.Analysis.Comparison.abs_le_of_abs_le_endpoints
        hMlo hMhi hlo hhi
    · rw [R.patch_definition k y, if_neg hinside]
      have hyClosed := B.bounds_on_outerClosed y (subset_closure hy)
      exact PParabolic.Analysis.Comparison.abs_le_of_abs_le_endpoints
        hMlo hMhi hyClosed.1 hyClosed.2
  have hloc : ∀ y ∈ outerOpen B,
      ∃ V : Set (Space n × ℝ), V ∈ 𝓝 y ∧ ∃ M : ℝ,
        ∀ w ∈ V ∩ outerOpen B, |R.patch k w| ≤ M := by
    intro y hy
    exact ⟨univ, Filter.univ_mem, max |B.lowerBound| |B.upperBound|,
      fun w hw => hbound w hw.2⟩
  have hweakCover : ∀ a, IsWeakSupersolution p (C a) (R.patch k) := by
    intro a
    cases a with
    | inl _ => dsimp [C]; exact hweakLeft
    | inr a => cases a with
      | inl _ => dsimp [C]; exact hweakRight
      | inr _ => dsimp [C]; exact hstripSuper
  have hrawCover : ∀ a, ∃ G : Space n × ℝ → HilbertVec n,
      IsWeakSupersolutionWith p (C a) (R.patch k) G := by
    intro a
    exact (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p (C a) (hCopen a) (R.patch k)).mp (hweakCover a)
  choose G hG using hrawCover
  have hwhole := (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.2.2.2.2.2.2.1 p
    (R.patch k) (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B) hloc C
    hCopen hCU hcover G hG
  exact ⟨hweakLeft, hweakRight, hwhole⟩


/-- (manuscript, `full:dirichlet-lifting`): Pass the fixed shrinking strip patches to
the bounded weak supersolution limit to glue weak membership across one coordinate
plane.
-/
public theorem isWeakSupersolution_of_weak_off_coordinate_plane {n : ℕ} (hn : 1 ≤ n)
    (p : Exponent) {U : Set (Space n × ℝ)} {v : Space n × ℝ → ℝ}
    {z₀ : Space n × ℝ} (B : LocalBoxFrame U v z₀)
    (i : Fin n) (r : ℝ)
    (hplane : B.outerLo i < r ∧ r < B.outerHi i)
    (hvC : ContinuousOn v (outerClosed B))
    (hv : IsSuperparabolic p U (fun y => (v y : EReal)))
    (hleft : IsWeakSupersolution p
      (outerOpen B ∩ {y | y.1 i < r}) v)
    (hright : IsWeakSupersolution p
      (outerOpen B ∩ {y | r < y.1 i}) v) :
    IsWeakSupersolution p (outerOpen B) v := by
  classical
  let R := thinStripReplacement hn p B i r hplane hvC hv
  let O := outerOpen B
  let M := max |B.lowerBound| |B.upperBound|
  let c := M + 1
  let height := 2 * M + 1
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hOopen : IsOpen O := by
    dsimp [O]
    exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B
  have hOcyl : O = spaceTimeCylinder (Analysis.Comparison.spatialBox B.outerLo B.outerHi)
      B.bottomTime B.topTime := by
    dsimp [O, outerOpen]
    exact PParabolic.Analysis.Comparison.comparisonBox_eq_prod_Ioo
      B.outerLo B.outerHi B.bottomTime B.topTime
  have hpatchBound (k : ℕ) (z : Space n × ℝ) (hz : z ∈ O) :
      |R.patch k z| ≤ M := by
    have hMlo : |B.lowerBound| ≤ M := le_max_left _ _
    have hMhi : |B.upperBound| ≤ M := le_max_right _ _
    by_cases hinside : z ∈ Analysis.Comparison.comparisonBox
        (R.stripLo k) (R.stripHi k) B.bottomTime B.topTime
    · rw [R.patch_definition k z, if_pos hinside]
      have hzclosed : z ∈ PParabolic.Dirichlet.Comparison.closedComparisonBox
          (R.stripLo k) (R.stripHi k) B.bottomTime B.topTime := by
        change z.1 ∈ closure (Analysis.Comparison.spatialBox (R.stripLo k) (R.stripHi k)) ∧
          z.2 ∈ Icc B.bottomTime B.topTime
        exact ⟨subset_closure hinside.1, hinside.2.1.le, hinside.2.2.le⟩
      obtain ⟨hlo, hhi⟩ := R.replacement_common_bound k z hzclosed
      exact PParabolic.Analysis.Comparison.abs_le_of_abs_le_endpoints
        hMlo hMhi hlo hhi
    · rw [R.patch_definition k z, if_neg hinside]
      exact PParabolic.Analysis.Comparison.abs_le_of_abs_le_endpoints
        hMlo hMhi
        (B.bounds_on_outerClosed z (subset_closure hz)).1
        (B.bounds_on_outerClosed z (subset_closure hz)).2
  have hpatchWeak (k : ℕ) : IsWeakSupersolution p O (R.patch k) := by
    exact (isWeakSupersolution_strip_patch_of_weak_on_halves hn p B i r R hvC hleft hright k).2.2
  let G : ℕ → Space n × ℝ → HilbertVec n := fun k =>
    Classical.choose ((Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p O hOopen (R.patch k)).mp (hpatchWeak k))
  have hG (k : ℕ) : IsWeakSupersolutionWith p O (R.patch k) (G k) :=
    Classical.choose_spec ((Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p O hOopen (R.patch k)).mp (hpatchWeak k))
  let shifted : ℕ → Space n × ℝ → ℝ := fun k z => R.patch k z + c
  let shiftedG : ℕ → Space n × ℝ → HilbertVec n := G
  have hshiftedG (k : ℕ) : IsWeakSupersolutionWith p O (shifted k) (shiftedG k) := by
    have hG' : IsWeakSupersolutionWith p
        (spaceTimeCylinder (Analysis.Comparison.spatialBox B.outerLo B.outerHi)
          B.bottomTime B.topTime) (R.patch k) (G k) := by
      rw [← hOcyl]
      exact hG k
    have h := (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.2.2.2.1 c hG'
    rw [← hOcyl] at h
    simpa only [shifted, shiftedG, G] using h
  have hbounds (k : ℕ) : ∀ᵐ z ∂volume.restrict O,
      0 ≤ shifted k z ∧ shifted k z ≤ height := by
    apply (ae_restrict_iff' hOopen.measurableSet).2
    filter_upwards with z hz
    have h := hpatchBound k z hz
    have habs := abs_le.mp h
    dsimp [shifted, c, height]
    constructor <;> linarith [habs.1, habs.2, hM_nonneg]
  have hplane_ae : ∀ᵐ z : Space n × ℝ ∂volume, z.1 i ≠ r := by
    rw [ae_iff]
    simpa only [not_ne_iff] using
      PParabolic.Analysis.volume_spacetime_coordinate_hyperplane i r
  have hlimit : ∀ᵐ z ∂volume.restrict O,
      Tendsto (fun k => shifted k z) atTop (𝓝 (v z + c)) := by
    apply (ae_restrict_iff' hOopen.measurableSet).2
    filter_upwards [hplane_ae] with z hzplane
    intro hzO
    have hdist : 0 < |z.1 i - r| := abs_pos.mpr (sub_ne_zero.mpr hzplane)
    have hevent : ∀ᶠ k : ℕ in atTop, R.width k < |z.1 i - r| :=
      R.width_tendsto_zero.eventually (Iio_mem_nhds hdist)
    have heq : (fun k : ℕ => shifted k z) =ᶠ[atTop] fun _ => v z + c := by
      filter_upwards [hevent] with k hk
      have hnotstrip : z.1 ∉ Analysis.Comparison.spatialBox (R.stripLo k) (R.stripHi k) := by
        intro hx
        have hcoord := hx i
        rw [R.strip_lo_eq k, R.strip_hi_eq k] at hcoord
        rw [Function.update_self, Function.update_self] at hcoord
        have hbetween : -R.width k < z.1 i - r ∧ z.1 i - r < R.width k := by
          constructor <;> linarith [hcoord.1, hcoord.2]
        have habs : |z.1 i - r| < R.width k := (abs_lt).2 hbetween
        exact (not_lt_of_ge (le_of_lt hk)) habs
      have hnotbox : z ∉ Analysis.Comparison.comparisonBox
          (R.stripLo k) (R.stripHi k) B.bottomTime B.topTime :=
        fun hz => hnotstrip hz.1
      simp only [shifted, R.patch_eq_input_outside k z hnotbox]
    have hconst : Tendsto (fun _ : ℕ => v z + c) atTop (𝓝 (v z + c)) :=
      tendsto_const_nhds
    exact hconst.congr' heq.symm
  obtain ⟨Glim, hlimitRaw, _⟩ :=
    Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general
      hn p O hOopen height shifted shiftedG (fun z => v z + c)
      hshiftedG hbounds hlimit
  have hraw : IsWeakSupersolutionWith p O v Glim := by
    have hlimitCyl : IsWeakSupersolutionWith p
        (spaceTimeCylinder (Analysis.Comparison.spatialBox B.outerLo B.outerHi)
          B.bottomTime B.topTime) (fun z => v z + c) Glim := by
      rw [← hOcyl]
      exact hlimitRaw
    have hminus := (PParabolic.Equation.weak_equation_locality.{0, 0, 0}).2.2.2.2.2.2.1 (-c) hlimitCyl
    rw [← hOcyl] at hminus
    simpa [add_assoc] using hminus
  exact (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
    p O hOopen v).mpr ⟨Glim, hraw⟩


end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
