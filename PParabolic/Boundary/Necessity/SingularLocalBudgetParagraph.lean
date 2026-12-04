/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RegularizedPenaltyInnerCover
public import PParabolic.Boundary.Necessity.SingularLocalBudgetRestrictionUse
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Capacity
open scoped Topology ENNReal
namespace Wiener.Necessity



/-- The cover sums only indices present in the finite obstacle collection. -/
private theorem regularized_present_density_inner_cover {n : ℕ}
    (base : ℤ) (p K : ℝ) (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (I : Finset ℕ)
    (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hOmeas : ∀ i, MeasurableSet (O i))
    (hOtime : ∀ i z, z ∈ O i →
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base + (i+1)) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime (base + (i+1)) / 2))
    (hLspace : ∀ i z, z ∈ L i →
      3 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i / 4 < PParabolic.spatialLength z.1)
    (hLtime : ∀ i z, z ∈ L i →
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base + (i+1)) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime (base + (i+1)) / 2))
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Integrable f (volume.prod volume))
    (hf0 : ∀ z, 0 ≤ f z)
    (hfsupport : ∀ z, f z ≠ 0 → ∃ i ∈ I, z ∈ O i ∪ L i) :
    let r : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) (base + j)
    ∀ j, (∫ z in PParabolic.euclideanBall (r j) ×ˢ
        Ioo (-4 * PParabolic.Capacity.Necessity.dyadicTime (base + j)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (base + j)), f z
          ∂(volume.prod volume)) ≤
      ∑ i ∈ (Finset.Icc (j-2) j).filter (fun i => i ∈ I),
        ∫ z in O i, f z ∂(volume.prod volume) := by
  classical
  let O' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => if i ∈ I then O i else ∅
  have hmeas (i : ℕ) : MeasurableSet (O' i) := by
    dsimp [O']
    split
    · exact hOmeas i
    · exact MeasurableSet.empty
  have htime (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O' i) :
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base + (i+1)) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime (base + (i+1)) / 2) := by
    by_cases hi : i ∈ I
    · exact hOtime i z (by simpa [O', hi] using hz)
    · simp [O', hi] at hz
  have hsupport (z : PParabolic.Space n × ℝ) (hz : f z ≠ 0) :
      ∃ i ∈ I, z ∈ O' i ∪ L i := by
    obtain ⟨i, hi, ho | hl⟩ := hfsupport z hz
    · exact ⟨i, hi, Or.inl (by simpa [O', hi] using ho)⟩
    · exact ⟨i, hi, Or.inr hl⟩
  have hh := PParabolic.Boundary.Internal.Necessity.regularized_iteration_density_inner_cover_source base p K hp hp2 hK
    d hd hs hne I O' L hmeas htime hLspace hLtime f hf hf0 hsupport
  dsimp only
  intro j
  have heq : (∑ i ∈ Finset.Icc (j-2) j, ∫ z in O' i, f z ∂(volume.prod volume)) =
      ∑ i ∈ (Finset.Icc (j-2) j).filter (fun i => i ∈ I),
        ∫ z in O i, f z ∂(volume.prod volume) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ I <;> simp [O', hi]
  exact (hh j).trans_eq heq



/-- Summing the individual source-capacity bounds, with absent indices omitted. -/
private theorem regularized_present_capacity_sum {n : ℕ}
    (base : ℤ) (p K : ℝ) (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (I : Finset ℕ) (O : ℕ → Set (PParabolic.Space n × ℝ))
    (f : PParabolic.Space n × ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ i ∈ I, (∫ z in O i, f z ∂(volume.prod volume)) ≤
      2 * C * (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d i *
        (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i)^n)) :
    ∀ j, (∑ i ∈ (Finset.Icc (j-2) j).filter (fun i => i ∈ I),
      ∫ z in O i, f z ∂(volume.prod volume)) ≤
      2 * C * ∑ i ∈ Finset.Icc (j-2) j,
        PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d i * (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i)^n := by
  classical
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  have hb := (PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive α K hα hα1 hK d hd hs hne).1
  have hq (i : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d i := by
    rw [(PParabolic.Capacity.Internal.Necessity.regularized_wider_scale base p K hp hp2 hK d hd hs hne i).2]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hb i).le
  have hw (i : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i := by
    unfold PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius
    exact mul_nonneg (by norm_num) (PParabolic.Capacity.Necessity.intrinsicRadius_pos p _ _ (hb i)).le
  intro j
  calc
    _ ≤ ∑ i ∈ (Finset.Icc (j-2) j).filter (fun i => i ∈ I),
        2 * C * (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d i *
          (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i)^n) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hbound i (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ Finset.Icc (j-2) j,
        2 * C * (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d i *
          (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i)^n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      exact mul_nonneg (mul_nonneg (by norm_num) hC)
        (mul_nonneg (hq i) (pow_nonneg (hw i) _))
    _ = _ := (Finset.mul_sum _ _ _).symm


/-- The continuous representative's literal finite-maximum forcing has an
integrable, nonnegative zero extension with precisely the source support. -/
private theorem finite_max_penalty_integrable_supported {n : ℕ}
    (R b : ℝ) (I : Finset ℕ) (hI : I.Nonempty)
    (ψi : ℕ → PParabolic.Space n × ℝ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hψi : ∀ i ∈ I, tsupport (ψi i) ⊆ O i ∪ L i)
    (hψ : Continuous (I.sup' hI ψi)) (hcψ : HasCompactSupport (I.sup' hI ψi))
    (hψ0 : ∀ z, 0 ≤ (I.sup' hI ψi) z)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hu0 : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u z)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ f : PParabolic.Space n × ℝ → ℝ,
      Integrable f (volume.prod volume) ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        f z = ν * max ((I.sup' hI ψi) z - u z) 0) ∧
      (∀ z ∉ PParabolic.Analysis.Comparison.continuationCylinder R b, f z = 0) ∧
      (∀ z, f z ≠ 0 → ∃ i ∈ I, z ∈ O i ∪ L i) ∧
      (∀ z, f z ≠ 0 → ∃ i ∈ I, z ∈ tsupport (ψi i)) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet.prod measurableSet_Ioi
  let F : Q → ℝ := fun z => ν * max ((I.sup' hI ψi) z.val - u z.val) 0
  have hFm : Measurable F := by
    apply Continuous.measurable
    exact continuous_const.mul (((hψ.comp continuous_subtype_val).sub hu.domRestrict).max continuous_const)
  let f : PParabolic.Space n × ℝ → ℝ := Function.extend Subtype.val F (fun _ => 0)
  have hfm : Measurable f := (MeasurableEmbedding.subtype_coe hQ).measurable_extend hFm measurable_const
  have hfQ (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : f z = ν * max ((I.sup' hI ψi) z - u z) 0 := by
    exact (MeasurableEmbedding.subtype_coe hQ).injective.extend_apply F (fun _ => 0) ⟨z,hz⟩
  have hfout (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) : f z = 0 := by
    apply Function.extend_apply'
    intro ⟨y, hy⟩
    exact hz (hy ▸ y.property)
  have hf0 (z : PParabolic.Space n × ℝ) : 0 ≤ f z := by
    by_cases hz : z ∈ Q
    · rw [hfQ z hz]
      exact mul_nonneg hν (le_max_right _ _)
    · rw [hfout z hz]
  have hdom (z : PParabolic.Space n × ℝ) : ‖f z‖ ≤ ν * (I.sup' hI ψi) z := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]
    by_cases hz : z ∈ Q
    · rw [hfQ z hz]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (hu0 z hz)) (hψ0 z)) hν
    · rw [hfout z hz]
      exact mul_nonneg hν (hψ0 z)
  have hint : Integrable f (volume.prod volume) := by
    apply ((hψ.integrable_of_hasCompactSupport hcψ).const_mul ν).mono' hfm.aestronglyMeasurable
    exact Eventually.of_forall hdom
  have hsupport (z : PParabolic.Space n × ℝ) (hz : f z ≠ 0) :
      ∃ i ∈ I, z ∈ tsupport (ψi i) := by
    obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup' hI (fun i => ψi i z)
    have heval : (I.sup' hI ψi) z = ψi i z := (Finset.sup'_apply hI ψi z).trans himax
    have hne : ψi i z ≠ 0 := by
      intro he
      have hdom' := hdom z
      rw [heval,he,mul_zero] at hdom'
      have : f z = 0 := by
        have hnorm : ‖f z‖ = 0 := le_antisymm hdom' (norm_nonneg _)
        exact norm_eq_zero.mp hnorm
      exact hz this
    exact ⟨i,hi,(subset_tsupport (ψi i)) (by simpa only [Function.mem_support] using hne)⟩
  refine ⟨f,hint,hf0,hfQ,hfout,?_,hsupport⟩
  intro z hz
  obtain ⟨i,hi,his⟩ := hsupport z hz
  exact ⟨i,hi,hψi i hi his⟩

/-- The local-budget proof paragraph for a nonempty finite source family. -/
private theorem singular_local_budget_nonempty_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (base : ℤ) (K : ℝ), 0 < K →
    ∀ (d : ℕ → ℝ), (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    ∀ (R b c a : ℝ), 0 < R → b < c → 0 < a →
    ∀ (I : Finset ℕ) (hI : I.Nonempty) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (O L : ℕ → Set (PParabolic.Space n × ℝ)),
    (∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i) ∧
      tsupport (ψi i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a) →
    (∀ i ∈ I, O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) →
    (∀ i, MeasurableSet (O i)) →
    (∀ i z, z ∈ O i → z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)
      (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)) →
    (∀ i z, z ∈ L i → 3 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i / 4 < PParabolic.spatialLength z.1) →
    (∀ i z, z ∈ L i → z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)
      (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)) →
    (∀ (j : ℕ), PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d j) (base+j)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b) →
    ∀ D : ℕ → PParabolic.CapacityDatum n,
    (∀ i ∈ I, (D i).compactSet = O i) → (∀ i ∈ I, (D i).height = a) →
    (∀ i ∈ I, closure (PParabolic.euclideanBall (n := n) (D i).radius) ⊆ PParabolic.euclideanBall R) →
    (∀ i ∈ I, b < (D i).bottom) → (∀ i ∈ I, (D i).top < c+1) →
    (∀ i ∈ I, (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding (D i)).toReal ≤
      2*Cstar*(PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i *
        PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n)) →
    let ψ := I.sup' hI ψi
    let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d j) (base+j)
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
          hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) w → w = paths j T hT) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (paths j T hT).interior t) ∧
      (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        f j z = ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ∧
      (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
        f j z = ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ∧
      (∀ j z, f j z ≠ 0 → ∃ i ∈ I, z ∈ tsupport (ψi i)) ∧
      (∀ i j, Disjoint (L i) (PParabolic.euclideanBall (r j) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)))) ∧
      (∀ i j t, t ∈ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)) →
        t ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) →
        base+j-1 ≤ base+(i+1) ∧ base+(i+1) ≤ base+j+1) ∧
      (∀ (i j : ℕ) (t : ℝ), t ∈ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)) →
        t ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) →
        r j ≤ r i) ∧
      (∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        ∑ i ∈ (Finset.Icc (k-2) k).filter (fun i => i ∈ I),
          ∫ z in O i, f j z ∂(volume.prod volume)) ∧
      (∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        2*Cstar*∑ i ∈ (Finset.Icc (k-2) k).filter (fun i => i ∈ I),
          PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n) ∧
      (∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        2*Cstar*∑ i ∈ Finset.Icc (k-2) k,
          PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n) ∧
      (∀ i, PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n =
        (2:ℝ)^n * PParabolic.Capacity.Necessity.regularizationGamma p.val *
          PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i * r i ^ n) ∧
      (∀ i k, i ≤ k → k ≤ i+2 →
        PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n ≤
          (PParabolic.Capacity.Necessity.regularizationGamma p.val * (2:ℝ)^n *
            ((PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹+1)^2 *
            (((2:ℝ)^(-3/(2*p.val)))⁻¹+1)^(2*n)) *
            PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n) ∧
      ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
  classical
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let β := (2:ℝ)^(-3/(2*p.val))
  let γ := PParabolic.Capacity.Necessity.regularizationGamma p.val
  let C : ℝ := γ * (2:ℝ)^n * (α⁻¹+1)^2 * ((β⁻¹+1)^2)^n
  have hC : 0 < C := by dsimp [C, α, β, γ, PParabolic.Capacity.Necessity.regularizationAlpha, PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  refine ⟨6*Cstar*C, by positivity, ?_⟩
  intro base K hK d hd hs hne R b c a hR hbc ha I hI ψi O L hψdata href hOmeas hOtime hLspace hLtime hQ D hDset hDheight hDspace hDbottom hDtop hcap
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let ψ := I.sup' hI ψi
  let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val
    (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d j) (base+j)
  have hp : 0 < p.val := by linarith [p.one_lt]
  obtain ⟨hψ, hcψ, _hsψ, hψbounds, _rest⟩ :=
    PParabolic.Capacity.Internal.Necessity.necessity_finite_max_potentials_use_source hn p hpStanding R hR b c a hbc ha.le
      I hI ψi O L hψdata href
  obtain ⟨paths,u,hsol,hucont,hubounds,hrep,hrestrict⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_local_budget_source_restriction_use_source hn p hpc hp2 R b c a hR hbc ha
      I hI ψi O L hψdata href D hDset hDheight hDspace hDbottom hDtop
  have huniq (j : ℕ) (T : ℝ) (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
      (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) w) : w = paths j T hT := by
    obtain ⟨_, _, v, _hv, hvuniq⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc
      R hR b c hbc a ha.le ψ hψ hcψ _hsψ hψbounds (j+1) (by omega) T hT
    exact (hvuniq w hw).trans (hvuniq (paths j T hT) (hsol j T hT)).symm
  have hforce (j : ℕ) := finite_max_penalty_integrable_supported R b I hI ψi O L
    (fun i hi => (hψdata i hi).2.2.1) hψ hcψ (fun z => (hψbounds z).1)
    (u j) (hucont j) (fun z hz => (hubounds j z hz).1) ((j+1:ℕ):ℝ) (by positivity)
  choose f hfint hf0 hfQ hfout hfsupport hfsupportψ using hforce
  have hOQ (i : ℕ) (hi : i ∈ I) : O i ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    have h := href i hi (Or.inl hz)
    exact ⟨h.1,h.2.1⟩
  have hbound (j i : ℕ) (hi : i ∈ I) :
      (∫ z in O i, f j z ∂(volume.prod volume)) ≤
        2*Cstar*(PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i *
          PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n) := by
    have heq : (∫ z in O i, f j z ∂(volume.prod volume)) =
        ∫ z in O i, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (hOmeas i)] with z hz
      exact hfQ j z (hOQ i hi hz)
    rw [heq]
    exact (hrestrict i hi j).trans (hcap i hi)
  have hcover (j : ℕ) := regularized_present_density_inner_cover base p.val K hp hp2 hK d hd hs hne
    I O L hOmeas hOtime hLspace hLtime (f j) (hfint j) (hf0 j) (hfsupport j)
  have hsum (j : ℕ) := regularized_present_capacity_sum base p.val K hp hp2 hK d hd hs hne
    I O (f j) Cstar hCstar.le (hbound j)
  have hneighbor := PParabolic.Boundary.Internal.Necessity.regularized_neighboring_capacity_sum_source n base p.val K hp hp2 hK d hd hs hne
  have hsep := PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_iteration_cylinders_source
    base p.val K hp hp2 hK d hd hs hne L hLspace hLtime
  have hmono := (PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_later_balls_source
    base p.val K hp hp2 hK d hd hs hne L hLspace).1
  refine ⟨paths,u,f,hsol,huniq,hucont,hubounds,hrep,hfQ,?_,hfsupportψ,hsep,?_,?_,hcover,?_,?_,?_,?_,?_⟩
  · intro j k z hz
    exact hfQ j z (hQ k hz)
  · intro i j t ht hi
    exact PParabolic.Boundary.Internal.Necessity.dyadic_iteration_meets_only_neighboring_bands (base+(i+1)) (base+j) t ht hi
  · intro i j t ht hi
    have hn := PParabolic.Boundary.Internal.Necessity.dyadic_iteration_meets_only_neighboring_bands (base+(i+1)) (base+j) t ht hi
    exact hmono (by omega : i ≤ j)
  · intro j k
    refine (hcover j k).trans ?_
    calc
      _ ≤ ∑ i ∈ (Finset.Icc (k-2) k).filter (fun i => i ∈ I),
          2*Cstar*(PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hbound j i (Finset.mem_filter.mp hi).2
      _ = _ := (Finset.mul_sum _ _ _).symm
  · intro j k
    exact (hcover j k).trans (hsum j k)
  · intro i
    have h := hneighbor.2.1 i
    change PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n =
      γ * (2:ℝ)^n * PParabolic.Capacity.Necessity.regularizedSequence α K d i * r i ^ n at h
    convert h using 1
    ring
  · intro i k hik hki
    have h := (PParabolic.Boundary.Internal.Necessity.regularized_neighboring_capacity_summand_source n base p.val K hp hp2 hK d hd hs hne).2 i k hik hki
    convert h using 1
    simp only [← pow_mul]
  · intro j k
    have hbudget := (hcover j k).trans (hsum j k)
    have hcompare := hneighbor.2.2 k
    have hmul := mul_le_mul_of_nonneg_left hcompare (show 0 ≤ 2*Cstar by positivity)
    calc
      _ ≤ 2*Cstar*(3*C*PParabolic.Capacity.Necessity.regularizedSequence α K d k*r k^n) := hbudget.trans hmul
      _ = _ := by ring
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (base : ℤ) (K : ℝ), 0 < K →
    ∀ (d : ℕ → ℝ), (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    ∀ (R b c a : ℝ), 0 < R → b < c → 0 < a →
    ∀ (I : Finset ℕ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (O L : ℕ → Set (PParabolic.Space n × ℝ)),
    (∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i) ∧
      tsupport (ψi i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a) →
    (∀ i ∈ I, O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) →
    (∀ i, MeasurableSet (O i)) →
    (∀ i z, z ∈ O i → z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)
      (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)) →
    (∀ i z, z ∈ L i → 3 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i / 4 < PParabolic.spatialLength z.1) →
    (∀ i z, z ∈ L i → z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)
      (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)) →
    (∀ (j : ℕ), PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d j) (base+j)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b) →
    ∀ D : ℕ → PParabolic.CapacityDatum n,
    (∀ i ∈ I, (D i).compactSet = O i) → (∀ i ∈ I, (D i).height = a) →
    (∀ i ∈ I, closure (PParabolic.euclideanBall (n := n) (D i).radius) ⊆ PParabolic.euclideanBall R) →
    (∀ i ∈ I, b < (D i).bottom) → (∀ i ∈ I, (D i).top < c+1) →
    (∀ i ∈ I, (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding (D i)).toReal ≤
      2*Cstar*(PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i *
        PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n)) →
    let ψ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d j) (base+j)
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
          hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) w → w = paths j T hT) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (paths j T hT).interior t) ∧
      (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        f j z = ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ∧
      (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
        f j z = ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ∧
      (∀ j z, f j z ≠ 0 → ∃ i ∈ I, z ∈ tsupport (ψi i)) ∧
      (I = ∅ → (∀ j T (hT : b < T), paths j T hT = 0) ∧
        (∀ j, u j = 0 ∧ f j = 0)) ∧
      (∀ i j, Disjoint (L i) (PParabolic.euclideanBall (r j) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)))) ∧
      (∀ i j t, t ∈ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)) →
        t ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) →
        base+j-1 ≤ base+(i+1) ∧ base+(i+1) ≤ base+j+1) ∧
      (∀ (i j : ℕ) (t : ℝ), t ∈ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)) →
        t ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) →
        r j ≤ r i) ∧
      (∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        ∑ i ∈ (Finset.Icc (k-2) k).filter (fun i => i ∈ I),
          ∫ z in O i, f j z ∂(volume.prod volume)) ∧
      (∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        2*Cstar*∑ i ∈ (Finset.Icc (k-2) k).filter (fun i => i ∈ I),
          PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n) ∧
      (∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        2*Cstar*∑ i ∈ Finset.Icc (k-2) k,
          PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n) ∧
      (∀ i, PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n =
        (2:ℝ)^n * PParabolic.Capacity.Necessity.regularizationGamma p.val *
          PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i * r i ^ n) ∧
      (∀ i k, i ≤ k → k ≤ i+2 →
        PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n ≤
          (PParabolic.Capacity.Necessity.regularizationGamma p.val * (2:ℝ)^n *
            ((PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹+1)^2 *
            (((2:ℝ)^(-3/(2*p.val)))⁻¹+1)^(2*n)) *
            PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n) ∧
      ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
  classical
  obtain ⟨C0, hC0, hmain⟩ := Wiener.Necessity.singular_local_budget_nonempty_paragraph hn p hpc hp2 Cstar hCstar
  refine ⟨C0, hC0, ?_⟩
  intro base K hK d hd hs hne R b c a hR hbc ha I ψi O L hψdata href hOmeas hOtime hLspace hLtime hQ D hDset hDheight hDspace hDbottom hDtop hcap
  by_cases hI : I.Nonempty
  · obtain ⟨paths,u,f,hsol,huniq,hucont,hubounds,hrep,hfQ,hfsource,hsupport,hrest⟩ :=
      hmain base K hK d hd hs hne R b c a hR hbc ha I hI ψi O L
        hψdata href hOmeas hOtime hLspace hLtime hQ D hDset hDheight hDspace hDbottom hDtop hcap
    simp only [dif_pos hI]
    refine ⟨paths,u,f,hsol,huniq,hucont,hubounds,hrep,hfQ,hfsource,hsupport,?_,hrest⟩
    intro he
    subst I
    simp at hI
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    have hp : 0 < p.val := by linarith [p.one_lt]
    have hsep := PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_iteration_cylinders_source
      base p.val K hp hp2 hK d hd hs hne L hLspace hLtime
    have hneighbor := PParabolic.Boundary.Internal.Necessity.regularized_neighboring_capacity_sum_source n base p.val K hp hp2 hK d hd hs hne
    have hmono := (PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_later_balls_source
      base p.val K hp hp2 hK d hd hs hne L hLspace).1
    let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
    have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
    have hα1 : α < 1 := by
      dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
        (div_neg_of_neg_of_pos (by norm_num) (by linarith))
    have hb := (PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive α K hα hα1 hK d hd hs hne).1
    have hsum := Wiener.Necessity.regularized_present_capacity_sum base p.val K hp hp2 hK d hd hs hne
      I O (fun _ => 0) Cstar hCstar.le (by intro i hi; simp [hempty] at hi)
    simp only [dif_neg hI]
    refine ⟨(fun _ _ _ => 0), (fun _ _ => 0), (fun _ _ => 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j T hT
      obtain ⟨v, hv, hsol⟩ := PParabolic.Obstacle.Internal.Evolution.zero_obstacle_penalty_solution n hn p (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T hT
        (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inl ⟨hpc,hp2⟩)) ((j+1:ℕ):ℝ)
      have hvzero : v = 0 := by
        apply ContinuousMap.ext
        exact hv
      subst v
      change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) _ hT 0
        (fun _ _ s => ((j+1:ℕ):ℝ) * max (0 - max s 0) 0) (0 : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
      exact hsol
    · intro j T hT w hw
      obtain ⟨_, _, v, _hv, hvuniq⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc
        R hR b c hbc 0 le_rfl (0 : PParabolic.Space n × ℝ → ℝ) continuous_const
        HasCompactSupport.zero (by simp) (by simp) (j+1) (by omega) T hT
      obtain ⟨_hp, hzero⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.zero_penalty_solution n hn p hpc R hR b c hbc
        (0 : PParabolic.Space n × ℝ → ℝ) continuous_const HasCompactSupport.zero (by simp)
        (by simp) (j+1) (by omega) T hT
      exact (hvuniq w hw).trans (hvuniq 0 hzero).symm
    · intro j
      exact continuousOn_const
    · intro j z hz
      exact ⟨le_rfl, ha.le⟩
    · intro j T hT
      apply Filter.Eventually.of_forall
      intro t
      filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R))] with x hx
      change (0 : ℝ) = (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x
      exact hx.symm
    · intro j z hz
      simp
    · intro j k z hz
      simp
    · intro j z hz
      simp at hz
    · intro _
      exact ⟨fun _ _ _ => rfl, fun _ => ⟨rfl,rfl⟩⟩
    · intro i j t ht hi
      exact PParabolic.Boundary.Internal.Necessity.dyadic_iteration_meets_only_neighboring_bands (base+(i+1)) (base+j) t ht hi
    · intro i j t ht hi
      have hn := PParabolic.Boundary.Internal.Necessity.dyadic_iteration_meets_only_neighboring_bands (base+(i+1)) (base+j) t ht hi
      exact hmono (by omega : i ≤ j)
    · intro j k
      simp [hempty]
    · intro j k
      simp [hempty]
    · intro j k
      simpa [hempty] using hsum k
    · intro i
      have h := hneighbor.2.1 i
      convert h using 1
      ring
    · intro i k hik hki
      have h := (PParabolic.Boundary.Internal.Necessity.regularized_neighboring_capacity_summand_source n base p.val K hp hp2 hK d hd hs hne).2 i k hik hki
      convert h using 1
      simp only [← pow_mul]
    · intro j k
      have hr : 0 < PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence α K d k) (base+k) :=
        PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val _ _ (hb k)
      have hpos : 0 ≤ C0 * PParabolic.Capacity.Necessity.regularizedSequence α K d k *
          PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence α K d k) (base+k)^n := by
        exact mul_nonneg (mul_nonneg hC0.le (hb k).le) (pow_nonneg hr.le _)
      simpa using hpos
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_local_budget_parent {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (base : ℤ) (K : ℝ), 0 < K →
    ∀ (d : ℕ → ℝ), (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    ∀ (R b c a : ℝ), 0 < R → b < c → 0 < a →
    ∀ (I : Finset ℕ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (O L : ℕ → Set (PParabolic.Space n × ℝ)),
    (∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i) ∧
      tsupport (ψi i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a) →
    (∀ i ∈ I, O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) →
    (∀ i, MeasurableSet (O i)) →
    (∀ i z, z ∈ O i → z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)
      (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)) →
    (∀ i z, z ∈ L i → 3 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i / 4 < PParabolic.spatialLength z.1) →
    (∀ i z, z ∈ L i → z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)
      (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)) →
    (∀ (j : ℕ), PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d j) (base+j)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+j)) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b) →
    ∀ D : ℕ → PParabolic.CapacityDatum n,
    (∀ i ∈ I, (D i).compactSet = O i) → (∀ i ∈ I, (D i).height = a) →
    (∀ i ∈ I, closure (PParabolic.euclideanBall (n := n) (D i).radius) ⊆ PParabolic.euclideanBall R) →
    (∀ i ∈ I, b < (D i).bottom) → (∀ i ∈ I, (D i).top < c+1) →
    (∀ i ∈ I, (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding (D i)).toReal ≤
      2*Cstar*(PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i *
        PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n)) →
    let ψ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d j) (base+j)
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
          hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) w → w = paths j T hT) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (paths j T hT).interior t) ∧
      (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
        f j z = ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ∧
      (I = ∅ → (∀ j T (hT : b < T), paths j T hT = 0) ∧
        (∀ j, u j = 0 ∧ f j = 0)) ∧
      ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
        (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
        C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
  classical
  obtain ⟨C0,hC0,hfull⟩ := PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar
  refine ⟨C0,hC0,?_⟩
  intro base K hK d hd hs hne R b c a hR hbc ha I ψi O L hψdata href hOmeas hOtime hLspace hLtime hQ D hDset hDheight hDspace hDbottom hDtop hcap
  obtain ⟨paths,u,f,hsol,huniq,hucont,_hubounds,hrep,_hfQ,hsource,_hsupport,hempty,
    _hsep,_htime,_hradius,_hcover,_hcapfilter,_hcapfull,_hid,_hpoint,hbudget⟩ :=
      hfull base K hK d hd hs hne R b c a hR hbc ha I ψi O L hψdata href
        hOmeas hOtime hLspace hLtime hQ D hDset hDheight hDspace hDbottom hDtop hcap
  exact ⟨paths,u,f,hsol,huniq,hucont,hrep,hsource,hempty,hbudget⟩

end Wiener.Necessity
end
