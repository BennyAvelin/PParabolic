/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IntrinsicNecessitySummary
import PParabolic.Boundary.Sufficiency.HeightReduction
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Boundary.Sufficiency.DivergenceRegularityParametric
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener Wiener.Sufficiency Wiener.Comparison Wiener.PotentialTheory
open scoped BigOperators
namespace Wiener.Necessity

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

/-- Conditional intrinsic criterion with one shared reception witness. -/
private theorem intrinsic_wiener_criterion_of_sufficiency
    (hsuff : ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (hLs : p.val < 2 → L = 8) (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hη : 0 < η) (hη4 : η < 1/4) (hrec : ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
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
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)),
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      ((∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)) → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩) ∧ ((∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩))
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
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
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)) ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha))) ∧ (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity)))) := by
  classical
  rcases hp with ⟨hpc,hp2⟩ | hp2
  · let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    let c₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hrec))
    let η := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec)))
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    have hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    refine ⟨L,Cstar,c₀,η,hL,hh.1,hh.2.2.2.2.2.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.2,?_⟩
    apply compose_criterion hn p (Or.inl ⟨hpc,hp2⟩) L Cstar c₀ η hL hh.1 hh.2.2.2.2.2.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2
    · exact hsuff hn p (Or.inl ⟨hpc,hp2⟩) L Cstar c₀ η hL hh.1 hh.2.2.2.2.2.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2
    · intro Θ hΘ hbΘ hzero
      dsimp only
      intro a ha hs
      exact (PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_capacity_necessity_source hn).2 p hpc hp2 _ rfl rfl a ha hs
  · let pp : {p : PParabolic.Exponent // 2 < p.val} := ⟨p,hp2⟩
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn pp
    let L := Classical.choose hW
    let Cstar := Classical.choose (Classical.choose_spec hW)
    let c₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hW))
    let η := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hW)))
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hW))))
    have hh := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hW))))).1
    refine ⟨L,Cstar,c₀,η,hL,hh.1,hh.2.2.2.2.2.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.2,?_⟩
    apply compose_criterion hn p (Or.inr hp2) L Cstar c₀ η hL hh.1 hh.2.2.2.2.2.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2
    · exact hsuff hn p (Or.inr hp2) L Cstar c₀ η hL hh.1 hh.2.2.2.2.2.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2
    · intro Θ hΘ hbΘ hzero
      dsimp only
      intro a ha hs
      exact (PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_capacity_necessity_source hn).1 pp _ rfl rfl a ha hs

theorem _root_.PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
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
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)) ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha))) ∧ (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔ (∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity)))) := by
  exact Wiener.Necessity.intrinsic_wiener_criterion_of_sufficiency PParabolic.Boundary.Internal.Legacy.Sufficiency.divergence_regularity_of_reception hn p hp

end Wiener.Necessity
end
