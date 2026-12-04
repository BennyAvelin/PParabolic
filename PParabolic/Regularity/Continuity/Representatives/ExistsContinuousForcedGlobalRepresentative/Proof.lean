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
import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousForcedSlabRepresentative.Proof
import PParabolic.Regularity.Continuity.RepresentativeOverlap

/-! Proof module for `PParabolic.exists_continuous_forced_global_representative`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace PParabolic.Internal.TierB

/-- Proof module for `exists_continuous_forced_global_representative`; (manuscript,
`lem:forced-flux`). -/
theorem exists_continuous_forced_global_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ a b : ℝ, a < b →
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b U G)
    (heq : ∀ a b : ℝ, a < b →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ a b U f G)
    (hf : ∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a b))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ᵐ z ∂volume, |U z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      Continuous V ∧ V =ᵐ[volume] U ∧ (∀ z, |V z| ≤ M) := by
  classical
  let radius : ℕ → ℝ := fun k => (k : ℝ) + 1
  let slab : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
    PParabolic.spaceTimeCylinder univ (-radius k) (radius k)
  have htime (k : ℕ) : -radius k < radius k := by
    have hr : 0 < radius k := by
      dsimp [radius]
      positivity
    linarith
  have hslabOpen (k : ℕ) : IsOpen (slab k) := by
    simp only [slab, PParabolic.spaceTimeCylinder]
    exact isOpen_univ.prod isOpen_Ioo
  have hcover : (⋃ k : ℕ, slab k) = (Set.univ : Set (PParabolic.Space n × ℝ)) := by
    ext z
    rcases z with ⟨x, t⟩
    simp only [Set.mem_iUnion, slab, PParabolic.spaceTimeCylinder,
      Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioo]
    constructor
    · rintro ⟨k, hleft, hright⟩
      trivial
    · intro _
      obtain ⟨k, hk⟩ := exists_nat_gt (|t|)
      refine ⟨k, ?_, ?_⟩
      · have hneg : -|t| ≤ t := neg_abs_le t
        dsimp [radius]
        linarith
      · have habs : t ≤ |t| := le_abs_self t
        dsimp [radius]
        linarith
  have hrep (k : ℕ) :
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (slab k) ∧
        v =ᵐ[volume.restrict (slab k)] U ∧
        ∀ z ∈ slab k, |v z| ≤ M := by
    let a : ℝ := -radius k
    let b : ℝ := radius k
    have hab : a < b := by simpa [a, b] using htime k
    have hmeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n)
          (Set.univ : Set (PParabolic.Space n)) a b ≤
          (volume : Measure (PParabolic.Space n × ℝ)) := by
      change (volume.restrict (Set.univ : Set (PParabolic.Space n))).prod
          (volume.restrict (Set.Ioo a b)) ≤
            (volume : Measure (PParabolic.Space n × ℝ))
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Measure.restrict_le_self
    have hbound' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ a b,
        |U z| ≤ M := ae_mono hmeasure hbound
    obtain ⟨v, hvcont, hvU, hvbound⟩ :=
      exists_continuous_forced_slab_representative hn p hp a b M hab hM U f G
        (hlocal a b hab) (heq a b hab) (hf a b) hbound'
    have hmeasure_eq :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n)
          (Set.univ : Set (PParabolic.Space n)) a b =
          volume.restrict (slab k) := by
      change (volume.restrict (Set.univ : Set (PParabolic.Space n))).prod
          (volume.restrict (Set.Ioo a b)) =
            volume.restrict (Set.univ ×ˢ Set.Ioo a b)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ⟨v, by simpa [slab, a, b] using hvcont,
      by simpa only [hmeasure_eq] using hvU,
      by simpa [slab, a, b] using hvbound⟩
  let rep : ℕ → PParabolic.Space n × ℝ → ℝ := fun k => Classical.choose (hrep k)
  have hrep_spec (k : ℕ) :
      ContinuousOn (rep k) (slab k) ∧
      rep k =ᵐ[volume.restrict (slab k)] U ∧
      ∀ z ∈ slab k, |rep k z| ≤ M := Classical.choose_spec (hrep k)
  have hoverlap (i j : ℕ) : EqOn (rep i) (rep j) (slab i ∩ slab j) :=
    (_root_.PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives (n := n)).1 (slab i) (slab j) U (rep i) (rep j)
      (hslabOpen i) (hslabOpen j) (hrep_spec i).1 (hrep_spec j).1
      (hrep_spec i).2.1 (hrep_spec j).2.1
  have hcover_point (z : PParabolic.Space n × ℝ) : ∃ k, z ∈ slab k := by
    have hz : z ∈ ⋃ k : ℕ, slab k := by rw [hcover]; exact Set.mem_univ z
    exact Set.mem_iUnion.mp hz
  let idx : (PParabolic.Space n × ℝ) → ℕ := fun z => Nat.find (hcover_point z)
  have hidx (z : PParabolic.Space n × ℝ) : z ∈ slab (idx z) := by
    exact Nat.find_spec (hcover_point z)
  let V : PParabolic.Space n × ℝ → ℝ := fun z => rep (idx z) z
  have hVrep (k : ℕ) : EqOn V (rep k) (slab k) := by
    intro z hz
    have hchosen : z ∈ slab (idx z) := hidx z
    have he := hoverlap k (idx z) ⟨hz, hchosen⟩
    exact he.symm
  have hVcontC (k : ℕ) : ContinuousOn V (slab k) :=
    (hrep_spec k).1.congr (hVrep k)
  have hVlocalAE (k : ℕ) : V =ᵐ[volume.restrict (slab k)] U := by
    filter_upwards [(hrep_spec k).2.1,
      ae_restrict_mem (hslabOpen k).measurableSet] with z hrepU hz
    exact (hVrep k hz).trans hrepU
  have hVcont : ContinuousOn V (⋃ k : ℕ, slab k) :=
    ContinuousOn.iUnion_of_isOpen hVcontC hslabOpen
  have hVcontUniv : ContinuousOn V (Set.univ : Set (PParabolic.Space n × ℝ)) := by
    simpa only [hcover] using hVcont
  have hVUnion : V =ᵐ[volume.restrict (⋃ k : ℕ, slab k)] U := by
    change ∀ᵐ z ∂volume.restrict (⋃ k : ℕ, slab k), V z = U z
    rw [ae_restrict_iUnion_iff]
    exact hVlocalAE
  have hVU : V =ᵐ[volume] U := by
    simpa only [hcover, Measure.restrict_univ] using hVUnion
  have hVbound : ∀ z, |V z| ≤ M := by
    intro z
    have hz : z ∈ ⋃ k : ℕ, slab k := by rw [hcover]; exact Set.mem_univ z
    rcases Set.mem_iUnion.mp hz with ⟨k, hk⟩
    rw [hVrep k hk]
    exact (hrep_spec k).2.2 z hk
  exact ⟨V, continuousOn_univ.mp hVcontUniv, hVU, hVbound⟩

end PParabolic.Internal.TierB
