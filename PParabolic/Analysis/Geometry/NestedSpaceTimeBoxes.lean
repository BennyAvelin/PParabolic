/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Equation.Weak.RawCoherentAdapters
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts

/-! Euclidean geometry and nested comparison boxes in space-time. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Analysis.Internal.Comparison

abbrev SpaceTime (n : ℕ) := Space n × ℝ

/-- The true Euclidean distance in space-time, transported to `Space n × ℝ`.
-/
def euclideanSpaceTimeDistance {n : ℕ} (z w : SpaceTime n) : ℝ :=
  dist (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n z)
    (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n w)

/-- The closed Euclidean ball in space-time. -/
def euclideanClosedSpaceTimeBall {n : ℕ} (z : SpaceTime n) (r : ℝ) : Set (SpaceTime n) :=
  {w | euclideanSpaceTimeDistance z w ≤ r}

/-- An open coordinate space-time box centered at `z` with common radius `r`.
-/
def openSpaceTimeBox {n : ℕ} (z : SpaceTime n) (r : ℝ) : Set (SpaceTime n) :=
  Analysis.Comparison.comparisonBox (fun i => z.1 i - r) (fun i => z.1 i + r)
    (z.2 - r) (z.2 + r)

/-- The explicit outer box `O_ji`, with coordinate and time radii `4q_j`.
-/
def outerOpenSpaceTimeBox {n : ℕ} (z : SpaceTime n) (q : ℝ) : Set (SpaceTime n) :=
  openSpaceTimeBox z (4 * q)

/-- The explicit comparison box `Q_ji`, with coordinate and time radii `2q_j`.
-/
def middleOpenSpaceTimeBox {n : ℕ} (z : SpaceTime n) (q : ℝ) : Set (SpaceTime n) :=
  openSpaceTimeBox z (2 * q)

/-- The explicit box `C_ji`, with spatial radius `2q_j` and time interval
`(t_ji - 2q_j, t_ji + 3q_j)`. -/
def skewedMiddleSpaceTimeBox {n : ℕ} (z : SpaceTime n) (q : ℝ) : Set (SpaceTime n) :=
  Analysis.Comparison.comparisonBox (fun i => z.1 i - 2 * q) (fun i => z.1 i + 2 * q)
    (z.2 - 2 * q) (z.2 + 3 * q)

/-- The explicit closed coordinate box `E_ji` of radius `q_j`.
-/
def innerClosedSpaceTimeBox {n : ℕ} (z : SpaceTime n) (q : ℝ) : Set (SpaceTime n) :=
  {w | (∀ i, z.1 i - q ≤ w.1 i ∧ w.1 i ≤ z.1 i + q) ∧
    z.2 - q ≤ w.2 ∧ w.2 ≤ z.2 + q}

/-- The true Euclidean distance is comparable to the default product maximum
distance. -/
theorem euclideanSpaceTimeDistance_le_and_ge {n : ℕ}
    (z w : SpaceTime n) :
    dist z w ≤ euclideanSpaceTimeDistance z w ∧
      euclideanSpaceTimeDistance z w ≤ Real.sqrt ((n : ℝ) + 1) * dist z w := by
  have hd : euclideanSpaceTimeDistance z w =
      Real.sqrt (PParabolic.spatialLength (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := by
    rw [euclideanSpaceTimeDistance, WithLp.prod_dist_eq_of_L2]
    change Real.sqrt (dist (HilbertVec.ofVec z.1) (HilbertVec.ofVec w.1) ^ 2 +
      dist z.2 w.2 ^ 2) = _
    have hvec : HilbertVec.ofVec z.1 - HilbertVec.ofVec w.1 =
        HilbertVec.ofVec (z.1 - w.1) := by
      apply PiLp.ext
      intro i
      rfl
    rw [dist_eq_norm, Real.dist_eq, hvec, sq_abs,
      PParabolic.Analysis.spatialLength_eq_norm]
  rw [hd]
  let d : ℝ := max ‖z.1 - w.1‖ |z.2 - w.2|
  have hdnonneg : 0 ≤ d := by positivity
  have hsp : ‖z.1 - w.1‖ ≤ d := by dsimp [d]; exact le_max_left _ _
  have ht : |z.2 - w.2| ≤ d := by dsimp [d]; exact le_max_right _ _
  have hcoord (i : Fin n) : (z.1 i - w.1 i) ^ 2 ≤ d ^ 2 := by
    have hnorm : ‖(z.1 - w.1) i‖ ≤ ‖z.1 - w.1‖ := norm_le_pi_norm _ i
    have habs : |z.1 i - w.1 i| ≤ d := by
      calc
        |z.1 i - w.1 i| = ‖(z.1 - w.1) i‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖z.1 - w.1‖ := hnorm
        _ ≤ d := hsp
    have hsquare := (sq_le_sq₀ (abs_nonneg _) hdnonneg).2 habs
    simpa only [sq_abs] using hsquare
  have htime : (z.2 - w.2) ^ 2 ≤ d ^ 2 := by
    have hsquare := (sq_le_sq₀ (abs_nonneg _) hdnonneg).2 ht
    simpa only [sq_abs] using hsquare
  have hsum : (∑ i : Fin n, (z.1 i - w.1 i) ^ 2) + (z.2 - w.2) ^ 2 ≤
      ((n : ℝ) + 1) * d ^ 2 := by
    calc
      (∑ i : Fin n, (z.1 i - w.1 i) ^ 2) + (z.2 - w.2) ^ 2 ≤
          (∑ _i : Fin n, d ^ 2) + d ^ 2 := by
            exact add_le_add (Finset.sum_le_sum fun i _ => hcoord i) htime
      _ = ((n : ℝ) + 1) * d ^ 2 := by simp [Finset.sum_const]; ring
  have hspatial_sq : PParabolic.spatialLength (z.1 - w.1) ^ 2 =
      ∑ i : Fin n, (z.1 i - w.1 i) ^ 2 := by
    rw [PParabolic.spatialLength]
    rw [Real.sq_sqrt]
    · rfl
    · positivity
  have hleft : d ≤ Real.sqrt (PParabolic.spatialLength (z.1 - w.1) ^ 2 +
      (z.2 - w.2) ^ 2) := by
    apply max_le
    · have hsqrt : ‖z.1 - w.1‖ ≤ Real.sqrt (∑ i : Fin n, (z.1 i - w.1 i) ^ 2) := by
        apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
        intro i
        have hi : (z.1 i - w.1 i) ^ 2 ≤ ∑ k : Fin n, (z.1 k - w.1 k) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (z.1 k - w.1 k)) (Finset.mem_univ i)
        calc
          ‖(z.1 - w.1) i‖ = |z.1 i - w.1 i| := by rw [Real.norm_eq_abs]; rfl
          _ = Real.sqrt ((z.1 i - w.1 i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (∑ k : Fin n, (z.1 k - w.1 k) ^ 2) := Real.sqrt_le_sqrt hi
      rw [hspatial_sq]
      exact hsqrt.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    · apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
      have hsq : |z.2 - w.2| ^ 2 ≤
          Real.sqrt (PParabolic.spatialLength (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        rw [sq_abs]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact hsq
  have hright : Real.sqrt (PParabolic.spatialLength (z.1 - w.1) ^ 2 +
      (z.2 - w.2) ^ 2) ≤ Real.sqrt ((n : ℝ) + 1) * d := by
    have hrad : PParabolic.spatialLength (z.1 - w.1) ^ 2 +
        (z.2 - w.2) ^ 2 ≤ ((n : ℝ) + 1) * d ^ 2 := by
      simpa [hspatial_sq] using hsum
    have hmul : Real.sqrt (((n : ℝ) + 1) * d ^ 2) = Real.sqrt ((n : ℝ) + 1) * d := by
      rw [Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hdnonneg]
    calc
      _ ≤ Real.sqrt (((n : ℝ) + 1) * d ^ 2) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt ((n : ℝ) + 1) * d := hmul
  have hmax : dist z w = d := by
    dsimp [d]
    rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
  constructor
  · rw [hmax]
    exact hleft
  · calc
      Real.sqrt (PParabolic.spatialLength (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ≤
          Real.sqrt ((n : ℝ) + 1) * d := hright
      _ = Real.sqrt ((n : ℝ) + 1) * dist z w := by rw [← hmax]

private theorem closure_outerOpenSpaceTimeBox_coordinate_bounds {n : ℕ} (z : SpaceTime n) {q : ℝ}
    (hq : 0 < q) {w : SpaceTime n} (hw : w ∈ closure (outerOpenSpaceTimeBox z q)) :
    (∀ i, |w.1 i - z.1 i| ≤ 4 * q) ∧ |w.2 - z.2| ≤ 4 * q := by
  have htime : z.2 - 4 * q < z.2 + 4 * q := by linarith
  rw [outerOpenSpaceTimeBox, openSpaceTimeBox,
    PParabolic.Equation.Internal.Comparison.comparisonBox_closure _ _ htime] at hw
  rcases hw with ⟨hwx, hwt⟩
  have hcoord := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds
    (fun i => z.1 i - 4 * q) (fun i => z.1 i + 4 * q) hwx
  constructor
  · intro i
    rw [abs_le]
    constructor <;> linarith [(hcoord i).1, (hcoord i).2]
  · rw [mem_Icc] at hwt
    rw [abs_le]
    constructor <;> linarith

private theorem isCompact_closure_outerOpenSpaceTimeBox {n : ℕ} (z : SpaceTime n) {q : ℝ}
    (hq : 0 < q) : IsCompact (closure (outerOpenSpaceTimeBox z q)) := by
  have htime : z.2 - 4 * q < z.2 + 4 * q := by linarith
  rw [outerOpenSpaceTimeBox, openSpaceTimeBox,
    PParabolic.Equation.Internal.Comparison.comparisonBox_closure _ _ htime]
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact _ _).prod
    isCompact_Icc

private theorem innerClosedSpaceTimeBox_subset_middleOpenSpaceTimeBox {n : ℕ} (z : SpaceTime n) {q : ℝ}
    (hq : 0 < q) : innerClosedSpaceTimeBox z q ⊆ middleOpenSpaceTimeBox z q := by
  intro y hy
  change (∀ i, z.1 i - q ≤ y.1 i ∧ y.1 i ≤ z.1 i + q) ∧
    z.2 - q ≤ y.2 ∧ y.2 ≤ z.2 + q at hy
  change (∀ i, z.1 i - 2 * q < y.1 i ∧ y.1 i < z.1 i + 2 * q) ∧
    z.2 - 2 * q < y.2 ∧ y.2 < z.2 + 2 * q
  constructor
  · intro i
    exact ⟨by linarith [(hy.1 i).1], by linarith [(hy.1 i).2]⟩
  · exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩

private theorem closure_skewedMiddleSpaceTimeBox_subset_outerOpenSpaceTimeBox {n : ℕ} (z : SpaceTime n) {q : ℝ}
    (hq : 0 < q) : closure (skewedMiddleSpaceTimeBox z q) ⊆ outerOpenSpaceTimeBox z q := by
  have htime : z.2 - 2 * q < z.2 + 3 * q := by linarith
  intro y hy
  rw [skewedMiddleSpaceTimeBox,
    PParabolic.Equation.Internal.Comparison.comparisonBox_closure _ _ htime] at hy
  rcases hy with ⟨hyx, hyt⟩
  have hcoord := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds
    (fun i => z.1 i - 2 * q) (fun i => z.1 i + 2 * q) hyx
  change (∀ i, z.1 i - 4 * q < y.1 i ∧ y.1 i < z.1 i + 4 * q) ∧
    z.2 - 4 * q < y.2 ∧ y.2 < z.2 + 4 * q
  constructor
  · intro i
    exact ⟨by linarith [(hcoord i).1], by linarith [(hcoord i).2]⟩
  · rw [mem_Icc] at hyt
    exact ⟨by linarith, by linarith⟩

private theorem exists_finite_spaceTimeBall_cover {n : ℕ} {K₀ : Set (SpaceTime n)}
    (hK : IsCompact K₀) {q : ℝ} (hq : 0 < q) :
    ∃ I : Finset (SpaceTime n), (I : Set (SpaceTime n)) ⊆ K₀ ∧
      K₀ ⊆ ⋃ c ∈ (I : Set (SpaceTime n)),
        Analysis.Internal.Comparison.spaceTimeBall c (q / 2) := by
  have hcover : K₀ ⊆ ⋃ c ∈ K₀, Analysis.Internal.Comparison.spaceTimeBall c (q / 2) := by
    intro z hz
    simp only [mem_iUnion]
    exact ⟨z, hz, Analysis.Internal.Comparison.mem_spaceTimeBall_self z (half_pos hq)⟩
  obtain ⟨s, hsK, hsfin, hscover⟩ := hK.elim_finite_subcover_image
    (b := K₀) (c := fun c => Analysis.Internal.Comparison.spaceTimeBall c (q / 2))
    (fun c _ => Analysis.Internal.Comparison.isOpen_spaceTimeBall c (q / 2)) hcover
  refine ⟨hsfin.toFinset, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hsK
  · simpa only [Set.Finite.coe_toFinset] using hscover

/-- A reusable, fixed family of Euclidean scales, finite centers, and the
explicit boxes used to cover compact subsets of an open space-time set. -/
structure NestedSpaceTimeBoxCover {n : ℕ}
    (Ω K₀ : Set (SpaceTime n)) where
  /-- The positive common neighborhood radius.
-/
  Rstar : ℝ
  /-- Positivity of the common neighborhood radius. -/
  Rstar_pos : 0 < Rstar
  /-- Compactness of one fixed Euclidean neighborhood. -/
  compactNeighborhood : IsCompact (Metric.cthickening (2 * Rstar)
    (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n '' K₀))
  /-- Containment of the fixed compact neighborhood in the open set.
-/
  compactNeighborhood_subset : Metric.cthickening (2 * Rstar)
    (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n '' K₀) ⊆
      Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n '' Ω
  /-- Every closed Euclidean `Rstar` ball centered on `K₀` lies in `Ω`.
-/
  euclideanNeighborhood_subset : ∀ c ∈ K₀, ∀ y,
    euclideanSpaceTimeDistance c y ≤ Rstar → y ∈ Ω
  /-- The prescribed dyadic Euclidean radius `rho_j`. -/
  rho : ℕ → ℝ
  /-- The prescribed coordinate-box scale `q_j`. -/
  q : ℕ → ℝ
  /-- Exact formula for `rho_j`. -/
  rho_formula : ∀ j, rho j = Rstar / (2 : ℝ) ^ (j + 1)
  /-- Exact formula for `q_j`. -/
  q_formula : ∀ j, q j = rho j / (5 * Real.sqrt ((n : ℝ) + 1))
  /-- Positivity of every `rho_j`. -/
  rho_pos : ∀ j, 0 < rho j
  /-- Positivity of every `q_j`. -/
  q_pos : ∀ j, 0 < q j
  /-- One finite set of centers per scale. -/
  centers : ℕ → Finset (SpaceTime n)
  /-- Every selected center belongs to `K₀`. -/
  centers_subset : ∀ j, (centers j : Set (SpaceTime n)) ⊆ K₀
  /-- The radius-`q_j/2` Euclidean balls cover `K₀`. -/
  cover : ∀ j, K₀ ⊆ ⋃ c ∈ (centers j : Set (SpaceTime n)),
    Analysis.Internal.Comparison.spaceTimeBall c (q j / 2)
  /-- Compact containment of every explicit outer box `O_ji`.
-/
  O_compact_contained : ∀ j, ∀ c ∈ (centers j : Set (SpaceTime n)),
    IsCompact (closure (outerOpenSpaceTimeBox c (q j))) ∧
      closure (outerOpenSpaceTimeBox c (q j)) ⊆ Ω
  /-- The explicit closed box `E_ji` lies in `Q_ji`. -/
  E_subset_Q : ∀ j, ∀ c ∈ (centers j : Set (SpaceTime n)),
    innerClosedSpaceTimeBox c (q j) ⊆ middleOpenSpaceTimeBox c (q j)
  /-- The closure of explicit `C_ji` lies in `O_ji`. -/
  closure_C_subset_O : ∀ j, ∀ c ∈ (centers j : Set (SpaceTime n)),
    closure (skewedMiddleSpaceTimeBox c (q j)) ⊆ outerOpenSpaceTimeBox c (q j)
  /-- The closure of a covering center’s outer box lies in the closed Euclidean
  `rho_j` ball around each point of its cover ball.
-/
  O_closure_in_cover_ball : ∀ j, ∀ c ∈ (centers j : Set (SpaceTime n)),
    ∀ z ∈ Analysis.Internal.Comparison.spaceTimeBall c (q j / 2),
      closure (outerOpenSpaceTimeBox c (q j)) ⊆
        euclideanClosedSpaceTimeBall z (rho j)

/-- For every compact `K₀` contained in an open `Ω`, construct one positive
Euclidean neighborhood radius, the prescribed scales `rho_j` and `q_j`,
and finite center sets whose explicit boxes satisfy the containments in
`NestedSpaceTimeBoxCover`. The boxes provide a nested Euclidean cover of the
compact set. -/
theorem exists_nestedSpaceTimeBoxCover {n : ℕ}
    (Ω K₀ : Set (SpaceTime n)) (hΩ : IsOpen Ω)
    (hK₀ : IsCompact K₀) (hK₀Ω : K₀ ⊆ Ω) :
    Nonempty (NestedSpaceTimeBoxCover Ω K₀) := by
  classical
  let H := Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n
  let Kₑ := H '' K₀
  let Ωₑ := H '' Ω
  have hKₑ : IsCompact Kₑ := hK₀.image H.continuous
  have hΩₑ : IsOpen Ωₑ := H.isOpenMap Ω hΩ
  have hKₑΩₑ : Kₑ ⊆ Ωₑ := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hK₀Ω hx, rfl⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hKₑ.exists_cthickening_subset_open hΩₑ hKₑΩₑ
  let Rstar : ℝ := δ / 2
  have hRstar : 0 < Rstar := by dsimp [Rstar]; linarith
  have h2R : 2 * Rstar = δ := by dsimp [Rstar]; ring
  have hLcompact : IsCompact (Metric.cthickening (2 * Rstar) Kₑ) := by
    rw [h2R]
    exact hKₑ.cthickening
  have hLΩ : Metric.cthickening (2 * Rstar) Kₑ ⊆ Ωₑ := by
    rw [h2R]
    exact hδΩ
  have hRleδ : Rstar ≤ δ := by nlinarith [h2R, hRstar]
  have hEuclideanNeighborhood : ∀ c ∈ K₀, ∀ y,
      euclideanSpaceTimeDistance c y ≤ Rstar → y ∈ Ω := by
    intro c hc y hy
    have hdist : dist (H y) (H c) ≤ δ := by
      calc
        dist (H y) (H c) = euclideanSpaceTimeDistance c y := by
          rw [dist_comm]
          rfl
        _ ≤ Rstar := hy
        _ ≤ δ := hRleδ
    have hct : H y ∈ Metric.cthickening δ Kₑ :=
      Metric.mem_cthickening_of_dist_le (H y) (H c) δ Kₑ ⟨c, hc, rfl⟩ hdist
    have hyₑ : H y ∈ Ωₑ := hδΩ hct
    rcases hyₑ with ⟨x, hx, hxy⟩
    exact H.injective hxy ▸ hx
  let rho : ℕ → ℝ := fun j => Rstar / (2 : ℝ) ^ (j + 1)
  let q : ℕ → ℝ := fun j => rho j / (5 * Real.sqrt ((n : ℝ) + 1))
  have hroot : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hrootSq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hrootHalf : 1 / 2 < Real.sqrt ((n : ℝ) + 1) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith [hrootSq]
  have hrho (j : ℕ) : 0 < rho j := by
    dsimp [rho]
    exact div_pos hRstar (by positivity)
  have hq (j : ℕ) : 0 < q j := by
    dsimp [q]
    exact div_pos (hrho j) (mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)))
  have hrho_le (j : ℕ) : rho j ≤ Rstar := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    dsimp [rho]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (le_of_lt hRstar) (sub_nonneg.mpr hpow)]
  have hscale (j : ℕ) : 5 * Real.sqrt ((n : ℝ) + 1) * q j = rho j := by
    dsimp [q]
    field_simp [ne_of_gt hroot]
  have hfour (j : ℕ) : 4 * Real.sqrt ((n : ℝ) + 1) * q j =
      (4 / 5 : ℝ) * rho j := by
    rw [← hscale j]
    ring
  have hfour_lt_R (j : ℕ) : 4 * Real.sqrt ((n : ℝ) + 1) * q j < Rstar := by
    rw [hfour j]
    calc
      (4 / 5 : ℝ) * rho j ≤ (4 / 5 : ℝ) * Rstar :=
        mul_le_mul_of_nonneg_left (hrho_le j) (by norm_num)
      _ < Rstar := by nlinarith [hRstar]
  have hgap (j : ℕ) : 4 * Real.sqrt ((n : ℝ) + 1) * q j + q j / 2 < rho j := by
    rw [← hscale j]
    have hprod : 0 < q j * (Real.sqrt ((n : ℝ) + 1) - 1 / 2) :=
      mul_pos (hq j) (sub_pos.mpr hrootHalf)
    nlinarith [hprod]
  have hcenters : ∀ j : ℕ, ∃ I : Finset (SpaceTime n),
      (I : Set (SpaceTime n)) ⊆ K₀ ∧
        K₀ ⊆ ⋃ c ∈ (I : Set (SpaceTime n)),
          Analysis.Internal.Comparison.spaceTimeBall c (q j / 2) := by
    intro j
    exact exists_finite_spaceTimeBall_cover hK₀ (hq j)
  choose centers hcenters_subset hcover using hcenters
  have hOmax (j : ℕ) (c : SpaceTime n)
      {y : SpaceTime n} (hy : y ∈ closure (outerOpenSpaceTimeBox c (q j))) :
      dist y c ≤ 4 * q j := by
    have hcoord := closure_outerOpenSpaceTimeBox_coordinate_bounds c (hq j) hy
    rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      simpa [Pi.sub_apply, Real.norm_eq_abs] using hcoord.1 i
    · exact hcoord.2
  have hOeuclidean (j : ℕ) (c : SpaceTime n)
      {y : SpaceTime n} (hy : y ∈ closure (outerOpenSpaceTimeBox c (q j))) :
      euclideanSpaceTimeDistance c y ≤ 4 * Real.sqrt ((n : ℝ) + 1) * q j := by
    calc
      euclideanSpaceTimeDistance c y = euclideanSpaceTimeDistance y c := by
        simp [euclideanSpaceTimeDistance, dist_comm]
      _ ≤ Real.sqrt ((n : ℝ) + 1) * dist y c :=
        (euclideanSpaceTimeDistance_le_and_ge y c).2
      _ ≤ Real.sqrt ((n : ℝ) + 1) * (4 * q j) :=
        mul_le_mul_of_nonneg_left (hOmax j c hy) (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt ((n : ℝ) + 1) * q j := by ring
  refine ⟨{
    Rstar := Rstar
    Rstar_pos := hRstar
    compactNeighborhood := hLcompact
    compactNeighborhood_subset := hLΩ
    euclideanNeighborhood_subset := hEuclideanNeighborhood
    rho := rho
    q := q
    rho_formula := fun _ => rfl
    q_formula := fun _ => rfl
    rho_pos := hrho
    q_pos := hq
    centers := centers
    centers_subset := hcenters_subset
    cover := hcover
    O_compact_contained := ?_
    E_subset_Q := ?_
    closure_C_subset_O := ?_
    O_closure_in_cover_ball := ?_
  }⟩
  · intro j c hc
    constructor
    · exact isCompact_closure_outerOpenSpaceTimeBox c (hq j)
    · intro y hy
      apply hEuclideanNeighborhood c (hcenters_subset j hc) y
      exact (hOeuclidean j c hy).trans_lt (hfour_lt_R j) |>.le
  · intro j c hc
    exact innerClosedSpaceTimeBox_subset_middleOpenSpaceTimeBox c (hq j)
  · intro j c hc
    exact closure_skewedMiddleSpaceTimeBox_subset_outerOpenSpaceTimeBox c (hq j)
  · intro j c hc z hz y hy
    have hcz : euclideanSpaceTimeDistance c z < q j / 2 := by
      rw [Analysis.Internal.Comparison.spaceTimeBall_eq_preimage] at hz
      have hz' : dist (H c) (H z) < q j / 2 := by
        simpa only [mem_preimage, Metric.mem_ball, dist_comm] using hz
      simpa [euclideanSpaceTimeDistance] using hz'
    have htriangle : euclideanSpaceTimeDistance z y ≤
        euclideanSpaceTimeDistance c z + euclideanSpaceTimeDistance c y := by
      calc
        euclideanSpaceTimeDistance z y =
            dist (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n z)
              (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n y) := rfl
        _ ≤ dist (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n z)
              (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n c) +
            dist (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n c)
              (Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n y) := dist_triangle _ _ _
        _ = euclideanSpaceTimeDistance c z + euclideanSpaceTimeDistance c y := by
          simp [euclideanSpaceTimeDistance, dist_comm]
    have hsum : euclideanSpaceTimeDistance c z + euclideanSpaceTimeDistance c y < rho j := by
      have hyc := hOeuclidean j c hy
      linarith [hcz, hyc, hgap j]
    have hzy : euclideanSpaceTimeDistance z y < rho j := lt_of_le_of_lt htriangle hsum
    exact hzy.le


theorem exists_comparisonBox_cover {n : ℕ}
    (W : Set (Space n × ℝ)) (hW : IsOpen W) (z : Space n × ℝ) (hz : z ∈ W) :
    ∃ a d : Space n, ∃ s t : ℝ,
      (∀ i, a i < d i) ∧ s < t ∧
      z ∈ Analysis.Comparison.comparisonBox a d s t ∧
      closure (Analysis.Comparison.comparisonBox a d s t) ⊆ W ∧
      IsCompact (closure (Analysis.Comparison.comparisonBox a d s t)) := by
  classical
  rcases z with ⟨x, t₀⟩
  have hnhds : W ∈ 𝓝 (x, t₀) := hW.mem_nhds hz
  rw [nhds_prod_eq] at hnhds
  obtain ⟨Vx, hVx, Vt, hVt, hrect⟩ := Filter.mem_prod_iff.mp hnhds
  have hVxPi : Vx ∈ Filter.pi fun i : Fin n => 𝓝 (x i) := by
    simpa only [nhds_pi] using hVx
  obtain ⟨I, hIfinite, V, hV, hIpi⟩ := Filter.mem_pi.mp hVxPi
  let ρ : Fin n → ℝ := fun i => Classical.choose (Metric.mem_nhds_iff.mp (hV i))
  have hρ (i : Fin n) : 0 < ρ i ∧ Metric.ball (x i) (ρ i) ⊆ V i :=
    Classical.choose_spec (Metric.mem_nhds_iff.mp (hV i))
  let τ : ℝ := Classical.choose (Metric.mem_nhds_iff.mp hVt)
  have hτ : 0 < τ ∧ Metric.ball t₀ τ ⊆ Vt :=
    Classical.choose_spec (Metric.mem_nhds_iff.mp hVt)
  let a : Space n := fun i => x i - ρ i / 2
  let d : Space n := fun i => x i + ρ i / 2
  let s : ℝ := t₀ - τ / 2
  let t : ℝ := t₀ + τ / 2
  have had (i : Fin n) : a i < d i := by
    dsimp [a, d]
    linarith [(hρ i).1]
  have hst : s < t := by
    dsimp [s, t]
    linarith [hτ.1]
  have hzBox : (x, t₀) ∈ Analysis.Comparison.comparisonBox a d s t := by
    simp only [Analysis.Comparison.comparisonBox, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      constructor <;> dsimp [a, d] <;> linarith [(hρ i).1]
    · dsimp [s]
      linarith [hτ.1]
    · dsimp [t]
      linarith [hτ.1]
  let C : Set (Space n) := Set.pi Set.univ fun i => Icc (a i) (d i)
  have hCclosed : IsClosed C := isClosed_set_pi (by
    intro i hi
    exact isClosed_Icc)
  have hspatial : Analysis.Comparison.spatialBox a d ⊆ C := by
    intro y hy i hi
    exact ⟨(hy i).1.le, (hy i).2.le⟩
  have hspatialClosure : closure (Analysis.Comparison.spatialBox a d) ⊆ C :=
    closure_minimal hspatial hCclosed
  have hcoordBall (y : Space n) (hy : y ∈ closure (Analysis.Comparison.spatialBox a d))
      (i : Fin n) : y i ∈ Metric.ball (x i) (ρ i) := by
    have hbounds : a i ≤ y i ∧ y i ≤ d i := by
      simpa [C] using hspatialClosure hy i (mem_univ i)
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : |y i - x i| ≤ ρ i / 2 := by
      apply abs_le.mpr
      constructor <;> dsimp [a, d] at hbounds ⊢ <;> linarith
    exact lt_of_le_of_lt hdist (by linarith [(hρ i).1])
  have hspatialVx (y : Space n) (hy : y ∈ closure (Analysis.Comparison.spatialBox a d)) :
      y ∈ Vx := by
    apply hIpi
    intro i hi
    exact (hρ i).2 (hcoordBall y hy i)
  have htimeVt (r : ℝ) (hr : r ∈ Icc s t) : r ∈ Vt := by
    apply hτ.2
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : |r - t₀| ≤ τ / 2 := by
      apply abs_le.mpr
      constructor
      · have hlow : t₀ - τ / 2 ≤ r := by simpa [s] using hr.1
        linarith
      · have hupp : r ≤ t₀ + τ / 2 := by simpa [t] using hr.2
        linarith
    exact lt_of_le_of_lt hdist (by linarith [hτ.1])
  have hclosure : closure (Analysis.Comparison.comparisonBox a d s t) ⊆ W := by
    rw [Equation.Internal.Comparison.comparisonBox_closure a d hst]
    intro y hy
    exact hrect ⟨hspatialVx y.1 hy.1, htimeVt y.2 hy.2⟩
  have hcompact : IsCompact (closure (Analysis.Comparison.comparisonBox a d s t)) := by
    rw [Equation.Internal.Comparison.comparisonBox_closure a d hst]
    exact (Equation.Internal.Comparison.spatialBox_closure_isCompact a d).prod isCompact_Icc
  exact ⟨a, d, s, t, had, hst, hzBox, hclosure, hcompact⟩

end PParabolic.Analysis.Internal.Comparison

end
