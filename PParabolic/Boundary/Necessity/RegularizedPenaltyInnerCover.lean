/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RegularizedNeighboringBounds
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener MeasureTheory

/-- A nonnegative integrable density supported in source inner and outer sets
is bounded on an iteration cylinder by the three neighboring inner masses. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.regularized_iteration_density_inner_cover_source {n : ℕ}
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
      ∑ i ∈ Finset.Icc (j-2) j, ∫ z in O i, f z ∂(volume.prod volume) := by
  classical
  let r : ℕ → ℝ := fun j =>
    PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) (base + j)
  have hsep := PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_iteration_cylinders_source
    base p K hp hp2 hK d hd hs hne L hLspace hLtime
  dsimp only
  intro j
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (r j) ×ˢ
    Ioo (-4 * PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (base+j))
  let J : Finset ℕ := Finset.Icc (j-2) j
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall _).measurableSet.prod measurableSet_Ioo
  have hint : ∀ i ∈ J, Integrable ((O i).indicator f) (volume.prod volume) :=
    fun i _ => hf.indicator (hOmeas i)
  have hsumint : Integrable (fun z => ∑ i ∈ J, (O i).indicator f z)
      (volume.prod volume) := integrable_finsetSum J hint
  have hpoint (z : PParabolic.Space n × ℝ) : Q.indicator f z ≤ ∑ i ∈ J, (O i).indicator f z := by
    have hnonneg : ∀ i ∈ J, 0 ≤ (O i).indicator f z := by
      intro i _
      by_cases h : z ∈ O i
      · simpa [h] using hf0 z
      · simp [h]
    by_cases hzQ : z ∈ Q
    · rw [indicator_of_mem hzQ]
      by_cases hfz : f z = 0
      · rw [hfz]
        exact Finset.sum_nonneg hnonneg
      · obtain ⟨i, _hiI, hi⟩ := hfsupport z hfz
        have hzO : z ∈ O i := by
          rcases hi with hiO | hiL
          · exact hiO
          · exact False.elim (Set.disjoint_left.mp (hsep i j) hiL hzQ)
        have hn := PParabolic.Boundary.Internal.Necessity.dyadic_iteration_meets_only_neighboring_bands
          (base+(i+1)) (base+j) z.2 hzQ.2 (hOtime i z hzO)
        have hiJ : i ∈ J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simpa [hzO] using Finset.single_le_sum hnonneg hiJ
    · rw [indicator_of_notMem hzQ]
      exact Finset.sum_nonneg hnonneg
  have hintQ := hf.indicator hQ
  calc
    (∫ z in Q, f z ∂(volume.prod volume)) =
        ∫ z, Q.indicator f z ∂(volume.prod volume) := (integral_indicator hQ).symm
    _ ≤ ∫ z, ∑ i ∈ J, (O i).indicator f z ∂(volume.prod volume) :=
      integral_mono_ae hintQ hsumint (Filter.Eventually.of_forall hpoint)
    _ = ∑ i ∈ J, ∫ z, (O i).indicator f z ∂(volume.prod volume) := integral_finsetSum J hint
    _ = ∑ i ∈ J, ∫ z in O i, f z ∂(volume.prod volume) := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_indicator (hOmeas i)

/-- The source finite-maximum penalty density has the required inner-set
cover; the individual smooth obstacles determine the support, not a free f. -/
private theorem regularized_iteration_penalty_inner_cover_source {n : ℕ}
    (base : ℤ) (p K : ℝ) (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (I : Finset ℕ) (hI : I.Nonempty)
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
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i ∈ I, tsupport (ψ i) ⊆ O i ∪ L i)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : ∀ z, 0 ≤ u z) (ν : ℝ) (hν : 0 ≤ ν)
    (hf : Integrable (fun z => ν * max ((I.sup' hI ψ) z - u z) 0)
      (volume.prod volume)) :
    let r : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) (base + j)
    let f : PParabolic.Space n × ℝ → ℝ := fun z => ν * max ((I.sup' hI ψ) z - u z) 0
    ∀ j, (∫ z in PParabolic.euclideanBall (r j) ×ˢ
        Ioo (-4 * PParabolic.Capacity.Necessity.dyadicTime (base + j)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (base + j)), f z
          ∂(volume.prod volume)) ≤
      ∑ i ∈ Finset.Icc (j-2) j, ∫ z in O i, f z ∂(volume.prod volume) := by
  classical
  let f : PParabolic.Space n × ℝ → ℝ := fun z => ν * max ((I.sup' hI ψ) z - u z) 0
  have hf0 (z : PParabolic.Space n × ℝ) : 0 ≤ f z := mul_nonneg hν (le_max_right _ _)
  have hsupport (z : PParabolic.Space n × ℝ) (hz : f z ≠ 0) : ∃ i ∈ I, z ∈ O i ∪ L i := by
    obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup' hI (fun i => ψ i z)
    have heval : (I.sup' hI ψ) z = ψ i z := (Finset.sup'_apply hI ψ z).trans himax
    have hψne : ψ i z ≠ 0 := by
      intro hzero
      have hnonpos : ψ i z - u z ≤ 0 := by rw [hzero]; linarith [hu z]
      have hzero' : f z = 0 := by
        simp only [f, heval, max_eq_right hnonpos, mul_zero]
      exact hz hzero'
    exact ⟨i, hi, hψ i hi ((subset_tsupport (ψ i)) (by simpa only [Function.mem_support] using hψne))⟩
  exact PParabolic.Boundary.Internal.Necessity.regularized_iteration_density_inner_cover_source base p K hp hp2 hK d hd hs hne
    I O L hOmeas hOtime hLspace hLtime f hf hf0 hsupport

private theorem intrinsic_omega_bounds_for_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  classical
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  constructor
  · change 0 ≤ sSup (A ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  · change sSup (A ∪ {0}) ≤ a
    apply csSup_le (s := A ∪ {0}) (by exact ⟨0, Or.inr (Set.mem_singleton 0)⟩)
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le


/-- Instantiate the source finite-maximum integral cover with the actual
Step One obstacle family and its source geometry. -/
private theorem singular_source_tail_penalty_inner_cover_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j))
    (R0 δ : ℝ) (hR0 : 0 < R0) (hδ : 0 < δ) :
    let dSource : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j + (1/2:ℝ)^j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ (N : ℕ) (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ (∑' j : ℕ, dSource (j+N)) < δ ∧
      (∀ i, IsCompact (O i) ∧ IsCompact (L i) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E (N+i) ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
        tsupport (ψ i) ⊆ O i ∪ L i) ∧
      (let d : ℕ → ℝ := fun i => dSource (i+N)
       let base : ℤ := (N : ℤ)-1
       let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val
         (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d j) (base+j)
       (∀ i z, z ∈ O i → z.2 ∈ Icc
         (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)) ∧
       (∀ i z, z ∈ L i →
         3 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i / 4 < PParabolic.spatialLength z.1) ∧
       (∀ i z, z ∈ L i → z.2 ∈ Icc
         (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2)) ∧
       ∀ (I : Finset ℕ) (hI : I.Nonempty) (u : PParabolic.Space n × ℝ → ℝ),
         (∀ z, 0 ≤ u z) → ∀ (ν : ℝ), 0 ≤ ν →
         Integrable (fun z => ν * max ((I.sup' hI ψ) z - u z) 0) (volume.prod volume) →
         ∀ j, (∫ z in PParabolic.euclideanBall (r j) ×ˢ
           Ioo (-4 * PParabolic.Capacity.Necessity.dyadicTime (base+j)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (base+j)),
           ν * max ((I.sup' hI ψ) z-u z) 0 ∂(volume.prod volume)) ≤
         ∑ i ∈ Finset.Icc (j-2) j, ∫ z in O i,
           ν * max ((I.sup' hI ψ) z-u z) 0 ∂(volume.prod volume)) := by
  classical
  let dSource : ℕ → ℝ := fun j =>
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j + (1/2:ℝ)^j
  let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let K : ℝ := 2 / (α * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hK : 0 < K := by dsimp [K, PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hgeom : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hdSum : Summable dSource := hω.add hgeom
  have hdpos (j : ℕ) : 0 < dSource j := by
    exact add_pos_of_nonneg_of_pos
      (intrinsic_omega_bounds_for_tail hn p (Or.inl ⟨hpc,hp2⟩) T a ha j).1
      (pow_pos (by norm_num : (0:ℝ) < 1/2) j)
  obtain ⟨N, hN, hsmall, _hseq, Oraw, Lraw, _R, ψraw, _hR, hgeo, hobs⟩ :=
    PParabolic.Capacity.Internal.Necessity.singular_source_tail_fixed_inner_capacity hn p hpc hp2 T a ha hω δ hδ R0 hR0
  let O : ℕ → Set (PParabolic.Space n × ℝ) := fun i => Oraw (N+i)
  let L : ℕ → Set (PParabolic.Space n × ℝ) := fun i => Lraw (N+i)
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => ψraw (N+i)
  let d : ℕ → ℝ := fun i => dSource (i+N)
  let base : ℤ := (N : ℤ)-1
  have hdp : ∀ i, 0 < d i := fun i => hdpos (i+N)
  have hds : Summable d := (summable_nat_add_iff N).2 hdSum
  have hsource (i : ℕ) := hgeo (N+i) (Nat.le_add_right N i)
  have hOcomp (i : ℕ) : IsCompact (O i) := by
    obtain ⟨_, _, _, _, hOc, _, _⟩ := hsource i
    exact hOc
  have hLcomp (i : ℕ) : IsCompact (L i) := by
    obtain ⟨_, _, _, _, _, _, hLc, _⟩ := hsource i
    exact hLc
  have hOtime (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O i) :
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hOt, _⟩ := hsource i
    have ht := (hOt hz).2
    have hindex : base + ((i : ℤ)+1) = ((N+i : ℕ) : ℤ) := by dsimp [base]; ring
    rw [hindex]
    exact ⟨ht.1.le, ht.2.le⟩
  have hLspace (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ L i) :
      3 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i / 4 < PParabolic.spatialLength z.1 := by
    obtain ⟨_, _, hqi, hwide, _, _, _, _, _, _, _, _, hLt, _⟩ := hsource i
    have ht := (hLt hz).1
    simp only [Nat.add_sub_cancel_left] at hwide
    rw [hwide]
    simpa only [Nat.add_sub_cancel_left] using ht
  have hLtime (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ L i) :
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hLt, _⟩ := hsource i
    have ht := (hLt hz).2
    have hindex : base + ((i : ℤ)+1) = ((N+i : ℕ) : ℤ) := by dsimp [base]; ring
    rw [hindex]
    exact ht
  have hψ (i : ℕ) := hobs (N+i) (Nat.le_add_right N i)
  refine ⟨N,O,L,ψ,hN,hsmall, ?_, ?_⟩
  · intro i
    exact ⟨hOcomp i,hLcomp i,(hψ i).1,(hψ i).2.1,(hψ i).2.2.1,
      (hψ i).2.2.2.1,(hψ i).2.2.2.2.1⟩
  · dsimp only
    refine ⟨hOtime, hLspace, hLtime, ?_⟩
    intro I hI u hu ν hν hf
    apply regularized_iteration_penalty_inner_cover_source base p.val K (by linarith [p.one_lt]) hp2 hK
      d (fun i => (hdp i).le) hds ⟨0,hdp 0⟩ I hI O L
      (fun i => (hOcomp i).measurableSet) hOtime hLspace hLtime ψ
      (fun i _ => (hψ i).2.2.2.2.1) u hu ν hν hf

end Wiener.Necessity
end
