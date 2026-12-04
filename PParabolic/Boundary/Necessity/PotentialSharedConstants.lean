/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions
import PParabolic.Boundary.Sufficiency.HeightReduction
public import PParabolic.Boundary.Necessity.IntrinsicNecessitySummaryWitness
public import PParabolic.Boundary.Necessity.UpperMainCumulativeWitness
import PParabolic.Boundary.Necessity.SingularTailBudgetIterationPotential
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener Wiener.Sufficiency Wiener.Comparison Wiener.PotentialTheory
open scoped BigOperators
namespace Wiener.Necessity
open MeasureTheory Wiener.Capacity Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.Evolution.Penalty Wiener.Replacement Wiener.LocalEnergy.Weak.Trace Wiener.LocalEnergy.Singular.Comparison
open Filter
open scoped Topology ENNReal

private theorem divergence_iff_not_summable (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
  classical
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
  constructor
  · intro hdiv hsum
    apply hdiv
    refine ⟨∑' j, f j, ?_⟩
    rintro _ ⟨N,rfl⟩
    exact hsum.sum_le_tsum _ (fun i _ => hf i)
  · intro hsum hbounded
    obtain ⟨C,hC⟩ := hbounded
    apply hsum
    apply summable_of_sum_range_le hf (c := f 0 + C)
    intro N
    have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => hf j)
    have hn : 0 ∉ Finset.Icc 1 N := by simp
    rw [Finset.sum_insert hn] at hle
    exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N,rfl⟩))

private theorem omega_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := by
  classical
  change 0 ≤ sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0})
  have hB : BddAbove (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  exact le_csSup hB (Or.inr (Set.mem_singleton 0))

private theorem compose_criterion {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (hLs : p.val < 2 → L = 8) (_hc : 0 < c₀) (_hc1 : c₀ ≤ 1) (hη : 0 < η) (hη4 : η < 1/4) (_hrec : ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
        (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
        (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩))
    (hsuff : (∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      ((∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)) → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩) ∧ ((∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩)))
    (hnec : ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      ∀ (a : ℝ) (ha : 0 < a), Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) → ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩) :
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha))) ∧ (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity)))) := by
  intro Θ hΘ hbΘ hzero
  dsimp only
  let T : PParabolic.IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hC, hLs⟩
  have hs := hsuff Θ hΘ hbΘ hzero
  have hne := hnec Θ hΘ hbΘ hzero
  have hred := PParabolic.Boundary.Internal.Sufficiency.intrinsic_height_reduction hn p hp T
  have hheightOne :
      (∀ (a : ℝ) (ha : 0 < a),
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)) ↔
      ∀ (k : ℕ) (hk : 1 ≤ k),
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1 / (k : ℝ)) (by positivity)) := by
    simpa only [PParabolic.intrinsicWienerTerm] using hred.2
  have hheight :
      (∀ (a : ℝ) (ha : 0 < a),
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)) ↔
      ∀ (k : ℕ) (hk : 0 < k),
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1 / (k : ℝ)) (by positivity)) := by
    constructor
    · intro h k hk
      have hk1 : 1 ≤ k := by omega
      exact hheightOne.mp h k hk1
    · intro h
      apply hheightOne.mpr
      intro k hk
      exact h k (by omega)
  have hregular_all :
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ ↔
        ∀ (a : ℝ) (ha : 0 < a),
          PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)) := by
    constructor
    · intro hr a ha
      apply (divergence_iff_not_summable _ (omega_nonneg hn p hp T a ha)).2
      intro hsum
      exact hne a ha hsum hr
    · exact hs.1
  exact ⟨hregular_all, hregular_all.trans hheight⟩

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_intrinsic_iff_singular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2) :
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    let hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hh.1,hh.2.2.2.2.2.1⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha)) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T (1/(k:ℝ)) (by positivity))) := by
  classical
  dsimp only
  let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
  let L := Classical.choose hrec
  let Cstar := Classical.choose (Classical.choose_spec hrec)
  let c₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hrec))
  let η := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec)))
  let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
  have hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
  apply Wiener.Necessity.compose_criterion hn p (Or.inl ⟨hpc,hp2⟩) L Cstar c₀ η hL hh.1 hh.2.2.2.2.2.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2
  · exact PParabolic.Boundary.Internal.Legacy.Sufficiency.divergence_regularity_of_reception hn p (Or.inl ⟨hpc,hp2⟩) L Cstar c₀ η hL hh.1 hh.2.2.2.2.2.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2
  · intro Θ hΘ hbΘ hzero
    dsimp only
    intro a ha hs
    exact (PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_capacity_necessity_source hn).2 p hpc hp2 _ rfl rfl a ha hs

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_intrinsic_iff_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p.val := ⟨Θ,w.L,w.Cstar,hΘ,hbΘ,hzero,w.hL,w.body.1.1,w.body.1.2.2.2.2.2.1⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha)) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T (1/(k:ℝ)) (by positivity))) := by
  classical
  have hh := w.body.1
  apply Wiener.Necessity.compose_criterion hn p.val (Or.inr p.property) w.L w.Cstar w.c₀ w.η w.hL hh.1 hh.2.2.2.2.2.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2
  · exact PParabolic.Boundary.Internal.Legacy.Sufficiency.divergence_regularity_of_reception hn p.val (Or.inr p.property) w.L w.Cstar w.c₀ w.η w.hL hh.1 hh.2.2.2.2.2.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2
  · intro Θ hΘ hbΘ hzero
    dsimp only
    intro a ha hs
    obtain ⟨C,hC,hmain⟩ := PParabolic.Boundary.Internal.Necessity.necessity_regular_perron_of_witness hn p w
    obtain ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout,
      Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,
      hsuper,hcoe,hsmallE,hcanonical,hcontact,hseq,hlocalcontact,hboundary,hlt,hseqE,hirreg⟩ :=
      hmain _ rfl rfl a 1 ha (by norm_num) hs
    exact hirreg

/-- The cumulative estimate and intrinsic criterion use this same witness. -/
private theorem potential_shared_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    (    let L := w.L
    let Cstar := w.Cstar
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = max (C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) 1) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    let I := Finset.Icc N m
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ hK : IsCompact (⋃ j ∈ I, E j),
      Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1))) ∧
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1)),
      F.potential 0 (0,0) ≤ min (a/w.A)
        (C * ∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j)) ∧
    (    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p.val := ⟨Θ,w.L,w.Cstar,hΘ,hbΘ,hzero,w.hL,w.body.1.1,w.body.1.2.2.2.2.2.1⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha)) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T (1/(k:ℝ)) (by positivity)))) := by
  exact ⟨PParabolic.Boundary.Internal.Necessity.upper_main_cumulative_source_of_witness hn p w,
    PParabolic.Boundary.Internal.Necessity.potential_intrinsic_iff_of_witness hn p w⟩

/-- One waiting witness provides both the cumulative bound and the criterion. -/
private theorem potential_shared_witness_exists {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p,
    (    let L := w.L
    let Cstar := w.Cstar
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = max (C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) 1) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    let I := Finset.Icc N m
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ hK : IsCompact (⋃ j ∈ I, E j),
      Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1))) ∧
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1)),
      F.potential 0 (0,0) ≤ min (a/w.A)
        (C * ∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j)) ∧
    (    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p.val := ⟨Θ,w.L,w.Cstar,hΘ,hbΘ,hzero,w.hL,w.body.1.1,w.body.1.2.2.2.2.2.1⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha)) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T (1/(k:ℝ)) (by positivity)))) := by
  obtain ⟨w⟩ := PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement.witness_exists hn p
    (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p)
  exact ⟨w, potential_shared_witness hn p w⟩

/-- The intrinsic Wiener criteria characterize Perron regularity in the singular
and degenerate exponent ranges. -/
private theorem potential_intrinsic_iff_both_ranges {n : ℕ} (hn : 2 ≤ n) :
  (∀ (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2),
(    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    let hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hh.1,hh.2.2.2.2.2.1⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha)) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T (1/(k:ℝ)) (by positivity))))) ∧
  (∀ p : {p : PParabolic.Exponent // 2 < p.val}, ∃ w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p,
    (    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p.val := ⟨Θ,w.L,w.Cstar,hΘ,hbΘ,hzero,w.hL,w.body.1.1,w.body.1.2.2.2.2.2.1⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha)) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T (1/(k:ℝ)) (by positivity))))) := by
  constructor
  · intro p hpc hp2
    exact PParabolic.Boundary.Internal.Necessity.potential_intrinsic_iff_singular hn p hpc hp2
  · intro p
    obtain ⟨w⟩ := PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement.witness_exists hn p
      (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p)
    exact ⟨w, PParabolic.Boundary.Internal.Necessity.potential_intrinsic_iff_of_witness hn p w⟩

/-- The singular tail and degenerate cumulative estimates use the same constants as their criteria. -/
private theorem potential_shared_constants_both_ranges {n : ℕ} (hn : 2 ≤ n) :
  (∀ (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2),
(    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (hbc : b < c),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let β : ℤ → ℝ := fun j => bseq (j-base).toNat
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
      let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
      let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      Monotone levels ∧ (∀ j, 0 ≤ levels j) ∧
      (∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2) ∧
      ∀ m : ℕ, let I := Finset.Icc 0 m
        let hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
        let ψmax := I.sup' hI ψ
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (u g : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc
            0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψmax) (P q)) ∧
          (∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ q y, y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q y ∧ u q y ≤ a) ∧
          (∀ q, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
            (fun x => u q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P q).interior t) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c →
            TendstoUniformlyOn (fun q y => u q y)
              (fun y => (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a y).toReal)
              atTop K) ∧
          (∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y = ((q+1:ℕ):ℝ)*max (ψmax y-u q y) 0) ∧
          (∀ q (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c),
            P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0) ∧
          (∀ q k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n) ∧
          (∀ (q k : ℕ), let j : ℤ := base+k
            (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n) ∧
          ∀ (k : ℕ), let j : ℤ := base+k
            let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a
                (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
            M ≤ C0*bseq k*(r j)^n ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal ≤ Cnorm*bseq k ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal < ε*a/2) ∧ (    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    let hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hh.1,hh.2.2.2.2.2.1⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha)) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T (1/(k:ℝ)) (by positivity))))) ∧
  (∀ p : {p : PParabolic.Exponent // 2 < p.val}, (    ∃ w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p,
    (    let L := w.L
    let Cstar := w.Cstar
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = max (C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) 1) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    let I := Finset.Icc N m
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ hK : IsCompact (⋃ j ∈ I, E j),
      Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1))) ∧
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1)),
      F.potential 0 (0,0) ≤ min (a/w.A)
        (C * ∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j)) ∧
    (    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p.val := ⟨Θ,w.L,w.Cstar,hΘ,hbΘ,hzero,w.hL,w.body.1.1,w.body.1.2.2.2.2.2.1⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha)) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T (1/(k:ℝ)) (by positivity)))))) := by
  constructor
  · intro p hpc hp2
    exact ⟨PParabolic.Boundary.Internal.Necessity.singular_tail_source_budget_iteration_potential hn p hpc hp2,
      PParabolic.Boundary.Internal.Necessity.potential_intrinsic_iff_singular hn p hpc hp2⟩
  · intro p
    exact potential_shared_witness_exists hn p

end Wiener.Necessity
end
