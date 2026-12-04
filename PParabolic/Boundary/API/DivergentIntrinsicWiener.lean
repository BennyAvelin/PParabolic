/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Perron.API.IsRegularBoundaryPoint
public import PParabolic.Boundary.Sufficiency.DivergenceRegularityParametric

/-! Intrinsic Wiener divergence implies boundary regularity under capacitary reception. -/

@[expose] public section

open Set
open scoped BigOperators Topology

noncomputable section

namespace PParabolic

/-- Divergence at every height, or at reciprocal positive integers, implies regularity. -/
theorem isRegularBoundaryPoint_of_intrinsicWiener_diverges :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
        (hp : IsWienerExponent n p)
        (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
        (hLs : p.val < 2 → L = 8) (hc : 0 < c₀) (hc1 : c₀ ≤ 1)
        (hη : 0 < η) (hη4 : η < 1/4)
        (hrec : ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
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
          ((∀ (a : ℝ) (ha : 0 < a),
            ¬ Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha)) → IsRegularBoundaryPoint p Θ ⟨0,hzero⟩) ∧
          ((∀ k : ℕ, ∀ hk : 0 < k,
            ¬ Summable
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T (1/(k:ℝ)) (by positivity))) → IsRegularBoundaryPoint p Θ ⟨0,hzero⟩) := by
  intro n hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec
  have divergence_iff_not_summable (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
      Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
    classical
    unfold Analysis.Internal.Selection.DivergesNonnegativeSeries
    constructor
    · intro hdiv hsum
      apply hdiv
      refine ⟨∑' j, f j, ?_⟩
      rintro _ ⟨N, rfl⟩
      exact hsum.sum_le_tsum _ (fun i _ => hf i)
    · intro hsum hbounded
      obtain ⟨C, hC⟩ := hbounded
      apply hsum
      apply summable_of_sum_range_le hf (c := f 0 + C)
      intro N
      have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
      have hn : 0 ∉ Finset.Icc 1 N := by simp
      rw [Finset.sum_insert hn] at hle
      exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N, rfl⟩))
  have omega_divergence_iff (T : IntrinsicData n p) (a : ℝ) (ha : 0 < a) :
      Analysis.Internal.Selection.DivergesNonnegativeSeries
        (Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) ↔
      ¬ Summable (Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) := by
    apply divergence_iff_not_summable
    intro j
    change 0 ≤ sSup (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
      hn p hp T a ha j ∪ {0})
    have hB : BddAbove (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
        hn p hp T a ha j ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  have regular_iff (U : Set (Space n × ℝ)) (ζ : frontier U) :
      Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ζ ↔
        IsRegularBoundaryPoint p U ζ := Iff.rfl
  simpa only [omega_divergence_iff, regular_iff] using
    (Boundary.Internal.Legacy.Sufficiency.divergence_regularity_of_reception
      hn p hp L Cstar c₀ η hL hC hLs hc hc1 hη hη4 hrec)

end PParabolic
