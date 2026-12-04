/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.Necessity.ForcedFlux
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Boundary.Necessity.ForcedWaitingVanishing
public import PParabolic.Equation.API.WeakForcedSolution
import PParabolic.Regularity.Degenerate.ForcedBallRepresentative
import PParabolic.Regularity.Continuity.RepresentativeOverlap
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction

/-! Proof module for `PParabolic.exists_continuous_forced_slab_representative`. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace PParabolic.Internal.TierB

/-- Proof module for `exists_continuous_forced_slab_representative`; (manuscript,
`lem:forced-flux`). -/
theorem exists_continuous_forced_slab_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (b T M : ℝ) (hbt : b < T) (hM : 0 ≤ M)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ b T U G)
    (heq : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ b T U f G)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T))
    (hbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.spaceTimeCylinder univ b T) ∧
      V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T] U ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder univ b T, |V z| ≤ M) := by
  classical
  let a : ℕ → ℝ := fun k => b + (T - b) / ((k : ℝ) + 3)
  let c : ℕ → ℝ := fun k => T - (T - b) / ((k : ℝ) + 3)
  let C : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
    PParabolic.spaceTimeCylinder (PParabolic.euclideanBall ((k : ℝ) + 1)) (a k) (c k)
  let slab : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder univ b T
  have hden (k : ℕ) : 0 < (k : ℝ) + 3 := by positivity
  have ha (k : ℕ) : b < a k := by
    dsimp [a]
    have hpos : 0 < (T - b) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hbt) (hden k)
    linarith
  have hc (k : ℕ) : c k < T := by
    dsimp [c]
    have hpos : 0 < (T - b) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hbt) (hden k)
    linarith
  have hac (k : ℕ) : a k < c k := by
    have hlarge : 2 < (k : ℝ) + 3 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hnum : 2 * (T - b) < (T - b) * ((k : ℝ) + 3) :=
      by nlinarith [mul_pos (sub_pos.mpr hbt) (sub_pos.mpr hlarge)]
    have hsmall : (2 * (T - b)) / ((k : ℝ) + 3) < T - b :=
      (div_lt_iff₀ (hden k)).2 (by nlinarith [hnum])
    have hsmall' : 2 * ((T - b) / ((k : ℝ) + 3)) < T - b := by
      have heq : (2 * (T - b)) / ((k : ℝ) + 3) =
          2 * ((T - b) / ((k : ℝ) + 3)) := by ring
      rw [← heq]
      exact hsmall
    dsimp [a, c]
    linarith
  have hCopen (k : ℕ) : IsOpen (C k) := by
    have hball : IsOpen (PParabolic.euclideanBall ((k : ℝ) + 1)) :=
      PParabolic.Analysis.isOpen_euclideanBall (n := n) _
    simpa only [C, PParabolic.spaceTimeCylinder] using hball.prod isOpen_Ioo
  have hCslab (k : ℕ) : C k ⊆ slab := by
    intro z hz
    rcases z with ⟨x, t⟩
    simp only [C, slab, PParabolic.spaceTimeCylinder, Set.mem_prod, Set.mem_Ioo] at hz ⊢
    exact ⟨Set.mem_univ x, (ha k).trans hz.2.1, hz.2.2.trans (hc k)⟩
  have hcover : (⋃ k : ℕ, C k) = slab := by
    ext z
    rcases z with ⟨x, t⟩
    simp only [Set.mem_iUnion, C, slab, PParabolic.spaceTimeCylinder, Set.mem_prod,
      PParabolic.euclideanBall, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_univ, true_and]
    constructor
    · rintro ⟨k, hx, hleft, hright⟩
      exact ⟨(ha k).trans hleft, hright.trans (hc k)⟩
    · rintro ⟨hbt', htT⟩
      let q : ℝ := max (PParabolic.spatialLength x)
        (max ((T - b) / (t - b)) ((T - b) / (T - t)))
      obtain ⟨k, hk⟩ := exists_nat_gt q
      have hxq : PParabolic.spatialLength x ≤ q := le_max_left _ _
      have hq1 : (T - b) / (t - b) ≤ q :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hq2 : (T - b) / (T - t) ≤ q :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hx : PParabolic.spatialLength x < (k : ℝ) + 1 := by
        dsimp [q] at hxq hk
        linarith
      have hfrac1 : (T - b) / (t - b) < (k : ℝ) + 3 := by
        dsimp [q] at hq1 hk
        linarith
      have hfrac2 : (T - b) / (T - t) < (k : ℝ) + 3 := by
        dsimp [q] at hq2 hk
        linarith
      have hden1 : 0 < t - b := sub_pos.mpr hbt'
      have hden2 : 0 < T - t := sub_pos.mpr htT
      have htime1 : (T - b) / ((k : ℝ) + 3) < t - b := by
        apply (div_lt_iff₀ (hden k)).2
        have hm := (div_lt_iff₀ hden1).mp hfrac1
        nlinarith [hm]
      have htime2 : (T - b) / ((k : ℝ) + 3) < T - t := by
        apply (div_lt_iff₀ (hden k)).2
        have hm := (div_lt_iff₀ hden2).mp hfrac2
        nlinarith [hm]
      refine ⟨k, ?_, ?_, ?_⟩
      · exact hx
      · dsimp [a]
        linarith
      · dsimp [c]
        linarith
  have hcover' : (⋃ k : ℕ, C k) = PParabolic.spaceTimeCylinder univ b T := by
    simpa only [slab] using hcover
  have hrep (k : ℕ) :
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (C k) ∧
        v =ᵐ[volume.restrict (C k)] U ∧
        ∀ z ∈ C k, |v z| ≤ M := by
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall ((k : ℝ) + 1)
    have hD : D ⊆ (Set.univ : Set (PParabolic.Space n)) := subset_univ _
    have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D (a k) (c k) U G :=
      hlocal.restrict hD (le_of_lt (ha k)) (le_of_lt (hc k))
    have hraw : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation
        p D (a k) (c k) U f G :=
      heq.restrict hD (le_of_lt (ha k)) (le_of_lt (hc k))
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (a k) (c k) ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T := by
      apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hD
      intro _ ht
      exact ⟨(le_of_lt (ha k)).trans_lt ht.1, ht.2.trans_le (le_of_lt (hc k))⟩
    have hf' : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (a k) (c k)) :=
      hf.mono_measure hmeasure
    have hbound' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (a k) (c k),
        |U z| ≤ M := ae_mono hmeasure hbound
    obtain ⟨v, hvcont, hvU, hvbound⟩ :=
      _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_continuousOn_representative_of_raw_forced_equation hn p hp (by positivity : 0 < (k : ℝ) + 1) (hac k) hM
        U f G henergy hraw hf' hbound'
    exact ⟨v, by simpa only [C, D, PParabolic.spaceTimeCylinder, a, c] using hvcont,
      hvU, by simpa only [C, D, PParabolic.spaceTimeCylinder, a, c] using hvbound⟩
  let rep : ℕ → PParabolic.Space n × ℝ → ℝ := fun k => Classical.choose (hrep k)
  have hrep_spec (k : ℕ) :
      ContinuousOn (rep k) (C k) ∧
      rep k =ᵐ[volume.restrict (C k)] U ∧
      ∀ z ∈ C k, |rep k z| ≤ M := Classical.choose_spec (hrep k)
  have hoverlap (i j : ℕ) : EqOn (rep i) (rep j) (C i ∩ C j) :=
    (_root_.PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives (n := n)).1 (C i) (C j) U (rep i) (rep j)
      (hCopen i) (hCopen j) (hrep_spec i).1 (hrep_spec j).1
      (hrep_spec i).2.1 (hrep_spec j).2.1
  have hcover_point (z : PParabolic.Space n × ℝ) (hz : z ∈ slab) : ∃ k, z ∈ C k := by
    have hz' := hz
    change z ∈ PParabolic.spaceTimeCylinder univ b T at hz'
    rw [← hcover'] at hz'
    exact Set.mem_iUnion.mp hz'
  let idx : (PParabolic.Space n × ℝ) → ℕ := fun z =>
    if hz : z ∈ slab then Nat.find (hcover_point z hz) else 0
  have hidx (z : PParabolic.Space n × ℝ) (hz : z ∈ slab) : z ∈ C (idx z) := by
    dsimp [idx]
    rw [dif_pos hz]
    exact Nat.find_spec (hcover_point z hz)
  let V : PParabolic.Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ slab then rep (idx z) z else 0
  have hVrep (k : ℕ) : EqOn V (rep k) (C k) := by
    intro z hz
    have hzslab : z ∈ slab := hCslab k hz
    have hchosen : z ∈ C (idx z) := hidx z hzslab
    have he := hoverlap k (idx z) ⟨hz, hchosen⟩
    simpa only [V, dif_pos hzslab] using he.symm
  have hVcontC (k : ℕ) : ContinuousOn V (C k) :=
    (hrep_spec k).1.congr (hVrep k)
  have hVlocalAE (k : ℕ) : V =ᵐ[volume.restrict (C k)] U := by
    filter_upwards [(hrep_spec k).2.1,
      ae_restrict_mem (hCopen k).measurableSet] with z hrepU hz
    exact (hVrep k hz).trans hrepU
  have hVcont : ContinuousOn V slab := by
    rw [← hcover]
    exact ContinuousOn.iUnion_of_isOpen hVcontC hCopen
  have hVUnion : V =ᵐ[volume.restrict (⋃ k, C k)] U := by
    change ∀ᵐ z ∂volume.restrict (⋃ k, C k), V z = U z
    rw [ae_restrict_iUnion_iff]
    exact hVlocalAE
  have hVU : V =ᵐ[volume.restrict slab] U := by
    simpa only [slab, ← hcover'] using hVUnion
  have hVbound : ∀ z ∈ slab, |V z| ≤ M := by
    intro z hz
    rw [← hcover] at hz
    rcases Set.mem_iUnion.mp hz with ⟨k, hk⟩
    rw [hVrep k hk]
    exact (hrep_spec k).2.2 z hk
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b T =
      volume.restrict slab := by
    change (volume.restrict (Set.univ : Set (PParabolic.Space n))).prod
        (volume.restrict (Ioo b T)) = volume.restrict (Set.univ ×ˢ Ioo b T)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine ⟨V, ?_, ?_, hVbound⟩
  · simpa only [slab] using hVcont
  · simpa only [hmeasure] using hVU

end PParabolic.Internal.TierB
