/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.FiniteUnionLocalization
public import PParabolic.Boundary.Sufficiency.IntrinsicTest
public import PParabolic.Boundary.Sufficiency.SelectedCylinderContainment
public import PParabolic.Boundary.Selection.FiniteSelection
public import PParabolic.Boundary.Reception.CapacitaryReception
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Wiener
open scoped BigOperators

/-- The finite large-sum selection and the successive source-cylinder containments. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.finite_saturation_selection_of_reception {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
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
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)) :
    ∃ m : ℕ, 0 < m ∧ (2 < p.val → 3 ≤ m) ∧
      (p.val < 2 → 5 * (2 : ℝ)⁻¹ ^ m < η) ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
        (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      ∀ (a H D τ : ℝ) (ha : 0 < a) (_hH : a < H) (_hD : 0 < D) (_hτ : 0 < τ),
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) →
      ∀ J₀ : ℕ, ∃ (q : ℕ → ℝ) (B : Set ℕ) (I : Finset ℕ)
        (N : ℕ) (indices : Fin N → ℕ),
        let α : ℝ := if 2 < p.val then 1 else c₀
        let r : ℕ → ℝ := fun j => (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)
        (∀ j ∈ B, J₀ ≤ j ∧ 0 < PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
          q j ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∧
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j / 2 < q j ∧ q j ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a) ∧
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (B.indicator (fun j => α * q j)) ∧
        (∀ j ∈ B, ∀ hq : 0 < q j,
          closure (PParabolic.intrinsicTestCylinder T j (q j) hq) ⊆ PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ ∧
          IsCompact (PParabolic.intrinsicTestSet T j (q j) hq) ∧
          PParabolic.intrinsicTestSet T j (q j) hq ⊆
            (PParabolic.euclideanBall (n := n) D ×ˢ Ioo (-τ) τ) ∩ {z : PParabolic.Space n × ℝ | z.2 < 0}) ∧
        (∀ j ∈ I, j ∈ B) ∧
        2 * (m : ℝ) * (H-a) < ∑ j ∈ I, α * q j ∧
        StrictMono indices ∧ (∀ k, indices k ∈ I) ∧
        H-a < ∑ k : Fin N, α * q (indices k) ∧
        (∀ u v : Fin N, v.val = u.val + 1 →
          m ≤ indices v - indices u ∧
          (2 < p.val → r (indices v) ≤ r (indices u) / 16) ∧
          (p.val < 2 → r (indices v) ≤ r (indices u) / 128) ∧
          ∀ (_hu : 0 < q (indices u)) (hv : 0 < q (indices v)),
          (2 < p.val → closure (PParabolic.intrinsicTestCylinder T (indices v) (q (indices v)) hv) ⊆
            PParabolic.euclideanBall (n := n) (T.scale * r (indices u)) ×ˢ
              Ioo (-PParabolic.intrinsicTime (indices u)) (PParabolic.intrinsicTime (indices u)/2)) ∧
          (p.val < 2 → closure (PParabolic.intrinsicTestCylinder T (indices v) (q (indices v)) hv) ⊆
            PParabolic.euclideanBall (n := n) (r (indices u)) ×ˢ
              Ioo (-η * PParabolic.intrinsicTime (indices u)) (η * PParabolic.intrinsicTime (indices u)) ∧
            PParabolic.euclideanBall (n := n) (r (indices u)) ×ˢ
              Ioo (-η * PParabolic.intrinsicTime (indices u)) (η * PParabolic.intrinsicTime (indices u)) ⊆
            PParabolic.euclideanBall (n := n) (r (indices u)) ×ˢ
              Icc (-η * PParabolic.intrinsicTime (indices u)) (η * PParabolic.intrinsicTime (indices u)))) := by
  classical
  have htend : Filter.Tendsto (fun m : ℕ => 5 * (2 : ℝ)⁻¹ ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)) :
        Filter.Tendsto (fun m : ℕ => (5 : ℝ) * (2 : ℝ)⁻¹ ^ m) Filter.atTop (nhds (5 * 0)))
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hη))
  let Λ : ℝ := if 2 < p.val then 16 else 128
  have hΛ : 1 < Λ := by dsimp [Λ]; split_ifs <;> norm_num
  have hpne : p.val ≠ 2 := by rcases hp with h | h <;> linarith
  obtain ⟨m,hm,hmM,hselect⟩ := PParabolic.exists_sparse_intrinsic_selection
    p.val p.one_lt hpne Λ hΛ (max M 3 : ℕ)
  have hmM' : M ≤ m := by exact_mod_cast (show (M : ℤ) ≤ m by omega)
  have hm3 : 3 ≤ m := by exact_mod_cast (show (3 : ℤ) ≤ m by omega)
  have heta : 5 * (2 : ℝ)⁻¹ ^ m < η := hM m hmM'
  refine ⟨m,hm,fun _ => hm3,fun _ => heta,?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro a H D τ ha hH hD hτ hdiv J₀
  let T : PParabolic.IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with h | h
    · exact h.1
    · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hden : 0 < (n : ℝ) + 1 := by linarith
      have hh : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        apply (div_lt_iff₀ hden).2
        linarith
      linarith
  have hbranch : p.val < 2 ∨ 2 < p.val := hp.elim (fun h => Or.inl h.2) Or.inr
  let A : ℕ → Set ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hA : ∀ j, A j ⊆ Ioc 0 a := by
    intro j x hx
    exact ⟨hx.2.1, hx.2.2.1⟩
  obtain ⟨q,hqchoice,_hdecay,hlocal⟩ := PParabolic.Boundary.Internal.Sufficiency.finite_union_localization hn p T a H D τ c₀
    ha hH hD hτ hc hc1 hpc hbranch A hA hdiv
  obtain ⟨B,hB,hBdiv,_hBloc⟩ := hlocal J₀
  let α : ℝ := if 2 < p.val then 1 else c₀
  let r : ℕ → ℝ := fun j => (q j ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)
  have hα : 0 < α := by dsimp [α]; split_ifs <;> linarith
  have hq (j : ℕ) (hj : j ∈ B) :
      J₀ ≤ j ∧ 0 < PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
      q j ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j / 2 < q j ∧ q j ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
    have hj' := hB hj
    have hω : 0 < PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := hj'.1
    exact ⟨hj'.2,hω,hqchoice j hω⟩
  have hqpos (j : ℕ) (hj : j ∈ B) : 0 < q j := by
    have h := hq j hj
    linarith [h.2.1,h.2.2.2.1]
  have hBdiv' : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
      (B.indicator (fun j => α * q j)) := by
    simpa only [α, ite_mul, one_mul] using hBdiv
  have hBdiv_export := hBdiv'
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at hBdiv'
  have hunbounded : ∃ N : ℕ, 2 * (m : ℝ) * (H-a) <
      ∑ j ∈ Finset.Icc 1 N, B.indicator (fun j => α * q j) j := by
    by_contra h
    apply hBdiv'
    refine ⟨2 * (m : ℝ) * (H-a), ?_⟩
    rintro _ ⟨N,rfl⟩
    exact le_of_not_gt (fun hh => h ⟨N, hh⟩)
  obtain ⟨N₀,hN₀⟩ := hunbounded
  let I : Finset ℕ := (Finset.Icc 1 N₀).filter (fun j => j ∈ B)
  have hIB : ∀ j ∈ I, j ∈ B := by intro j hj; exact (Finset.mem_filter.mp hj).2
  have hlarge : 2 * (m : ℝ) * (H-a) < ∑ j ∈ I, α * q j := by
    simpa only [I, ← Finset.sum_filter, Set.indicator_apply] using hN₀
  have hqI : ∀ j ∈ I, 0 < q j ∧ q j ≤ a := by
    intro j hj
    have h := hq j (hIB j hj)
    exact ⟨hqpos j (hIB j hj), le_trans h.2.2.2.2.1 h.2.2.2.2.2⟩
  have hrI : ∀ j ∈ I, 0 < r j := by
    intro j hj
    exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) (hqI j hj).1).2.1
  have hint : ∀ j ∈ I, q j ^ (2-p.val) * r j ^ p.val = (2 : ℝ) ^ (-(j : ℝ)) := by
    intro j hj
    have h := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) (hqI j hj).1).2.2
    simpa [r, PParabolic.intrinsicRadius, PParabolic.intrinsicTime, Real.rpow_neg, Real.rpow_natCast, inv_pow] using h
  obtain ⟨N,indices,hmono,hmem,hgap,hgain⟩ := hselect a I q r hqI hrI hint
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsum : H-a < ∑ k : Fin N, α * q (indices k) := by
    rw [← Finset.mul_sum] at hlarge ⊢
    have hh : 2 * (m : ℝ) * (H-a) < 2 * (m : ℝ) * (α * ∑ k : Fin N, q (indices k)) := by
      calc
        _ < α * ∑ j ∈ I, q j := hlarge
        _ ≤ 2 * (m : ℝ) * (α * ∑ k : Fin N, q (indices k)) := by
          have hg := mul_le_mul_of_nonneg_left hgain hα.le
          have hmul : 2 * (m : ℝ) * (α * ((1 / (2 * (m : ℝ))) * ∑ j ∈ I, q j)) = α * ∑ j ∈ I, q j := by field_simp
          have hh' := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * (m : ℝ))
          rw [hmul] at hh'
          nlinarith
    nlinarith
  refine ⟨q,B,I,N,indices,hq,?_,?_,hIB,hlarge,hmono,hmem,hsum,?_⟩
  · exact hBdiv_export
  · intro j hj hjq
    simpa [PParabolic.intrinsicTestCylinder, PParabolic.spaceTimeCylinder, PParabolic.intrinsicTestSet, PParabolic.intrinsicRadius, r] using _hBloc j hj
  · intro u v huv
    obtain ⟨hmg,hrg⟩ := hgap u v huv
    have hrdeg : 2 < p.val → r (indices v) ≤ r (indices u) / 16 := by
      intro hp2
      have : Λ = 16 := if_pos hp2
      simpa [this, div_eq_mul_inv, mul_comm] using hrg
    have hrsing : p.val < 2 → r (indices v) ≤ r (indices u) / 128 := by
      intro hp2
      have : Λ = 128 := if_neg (not_lt.mpr hp2.le)
      simpa [this, div_eq_mul_inv, mul_comm] using hrg
    refine ⟨hmg,hrdeg,hrsing,?_⟩
    intro hu hv
    have hjk : indices u < indices v := hmono (by apply Fin.lt_def.mpr; omega)
    have hcont := PParabolic.Boundary.Internal.Sufficiency.successive_selected_cylinder_containment_source hn p hpc T
      (indices u) (indices v) m (q (indices u)) (q (indices v)) η hu hv hjk hmg
    constructor
    · intro hp2
      apply hcont.1 hp2 hm3
      have : Λ = 16 := if_pos hp2
      simpa [this, r, PParabolic.intrinsicRadius, div_eq_mul_inv, mul_comm] using hrg
    · intro hp2
      apply hcont.2 hp2
      · have : Λ = 128 := if_neg (not_lt.mpr hp2.le)
        simpa [this, r, PParabolic.intrinsicRadius, div_eq_mul_inv, mul_comm] using hrg
      · exact heta


end Wiener.Sufficiency
