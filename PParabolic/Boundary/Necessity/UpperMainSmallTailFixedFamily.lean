/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Boundary.Necessity.RestoreCoresPrefix
public import PParabolic.Boundary.Necessity.UpperMainFixedSourceSetup
public import PParabolic.Boundary.Sufficiency.FiniteUnionLocalization
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped Topology BigOperators ENNReal

/-- A nonnegative family with uniformly bounded excess over a summable family has a small tail. -/
private theorem fixed_excess_small_tail (ω b : ℕ → ℝ) (η C h a : ℝ)
    (hω : Summable ω) (hω0 : ∀ j, 0 ≤ ω j) (hb0 : ∀ j, 0 ≤ b j)
    (hexcess : ∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤ (∑ j ∈ I, ω j) + η)
    (hC : 0 ≤ C) (hh : 0 < h) (ha : 0 < a)
    (hstrict : ∀ j, ω j < a → ω j < b j ∧ b j < a) :
    Summable b ∧ ∃ N : ℕ, 1 ≤ N ∧ C * (∑' j : ℕ, b (j+N)) < h / 4 ∧
      (∀ j, N ≤ j → ω j < b j ∧ b j < a) ∧
      (∀ m : ℕ, C * (∑ j ∈ Finset.Icc N (N+m), b j) < h / 4) := by
  classical
  have hb : Summable b := by
    apply summable_of_sum_le (fun j => hb0 j) (c := (∑' j, ω j) + η)
    intro I
    have hsum := hω.sum_le_tsum I (fun j _ => hω0 j)
    linarith only [hexcess I, hsum]
  let S : ℝ := ∑' j : ℕ, b j
  have hpartial : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, b j) atTop (𝓝 S) :=
    hb.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun k : ℕ => S - ∑ j ∈ Finset.range k, b j) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => S) atTop (𝓝 S) := tendsto_const_nhds
    simpa using hconst.sub hpartial
  let δ : ℝ := h / (4*(C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hev : ∀ᶠ k : ℕ in atTop, |S - ∑ j ∈ Finset.range k, b j| < δ := by
    filter_upwards [hdiff.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hk
  obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.1 hev
  have hωev : ∀ᶠ j : ℕ in atTop, ω j < a :=
    hω.tendsto_atTop_zero.eventually (Iio_mem_nhds ha)
  obtain ⟨N1,hN1⟩ := Filter.eventually_atTop.1 hωev
  let N := max N0 (max N1 1)
  have hN : 1 ≤ N := (le_max_right N1 1).trans (le_max_right N0 (max N1 1))
  have hNstrict : N1 ≤ N := (le_max_left N1 1).trans (le_max_right N0 (max N1 1))
  have htail : (∑' j : ℕ, b (j+N)) < δ := by
    have hclose := hN0 N (le_max_left N0 (max N1 1))
    have heq := hb.sum_add_tsum_nat_add N
    have ht : (∑' j : ℕ, b (j+N)) = S - ∑ j ∈ Finset.range N, b j := by
      dsimp [S]
      linarith
    rw [ht]
    exact (abs_lt.mp hclose).2
  have hbudget : C * (∑' j : ℕ, b (j+N)) < h / 4 := by
    have hC1 : 0 < C+1 := by linarith
    have hδid : δ * (4*(C+1)) = h := by dsimp [δ]; field_simp
    have hδpos : 0 < δ := hδ
    have hmul := mul_le_mul_of_nonneg_left htail.le hC
    nlinarith
  have htailSummable : Summable (fun j : ℕ => b (j+N)) := (summable_nat_add_iff N).2 hb
  refine ⟨hb,N,hN,hbudget,?_,?_⟩
  · intro j hj
    exact hstrict j (hN1 j (hNstrict.trans hj))
  · intro m
    have hfinite := htailSummable.sum_le_tsum (Finset.range (m+1)) (fun j _ => hb0 (j+N))
    have heq : (∑ j ∈ Finset.Icc N (N+m), b j) = ∑ k ∈ Finset.range (m+1), b (k+N) := by
      apply Finset.sum_bij (fun i _ => i-N)
      · intro i hi
        have h := Finset.mem_Icc.mp hi
        apply Finset.mem_range.mpr
        omega
      · intro i hi k hk he
        have hi' := Finset.mem_Icc.mp hi
        have hk' := Finset.mem_Icc.mp hk
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        refine ⟨k+N,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro i hi
        have hi' := Finset.mem_Icc.mp hi
        congr 1
        omega
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hfinite hC).trans_lt hbudget

/-- Assuming `hω`, `hexcess`, and `hstrict`, the increments `b` are summable and
their tails satisfy the stated smallness and threshold bounds. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_small_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
    (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (η C h : ℝ)
    (hexcess : ∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
      (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j) + η)
    (hstrict : ∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < a →
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j ∧ b j < a)
    (hC : 0 ≤ C) (hh : 0 < h) :
    Summable b ∧ ∃ N : ℕ, 1 ≤ N ∧ C * (∑' j : ℕ, b (j+N)) < h / 4 ∧
      (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j ∧ b j < a) ∧
      (∀ m : ℕ, C * (∑ j ∈ Finset.Icc N (N+m), b j) < h / 4) := by
  have hω0 (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j := by
    let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp2) T a ha j
    have hB : BddAbove (S ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · rcases hx with ⟨_hj,_hq,hqa,_hbad⟩
        exact hqa
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    change 0 ≤ sSup (S ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  exact Wiener.Necessity.fixed_excess_small_tail _ b η C h a hω hω0 (fun j => (hb j).le)
    hexcess hC hh ha hstrict

/-- Uniform support of fixed obstacle families on a source tail. -/
private theorem source_family_uniform_support {n : ℕ} (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (a R₀ : ℝ) (ha : 0 < a) (hR₀ : 0 < R₀) (N : ℕ)
    (q : ℕ → ℝ) (hq : ∀ j, 0 < q j) (hqa : ∀ j, N ≤ j → q j ≤ a)
    (O G : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hsite : ∀ j, N ≤ j →
      O j ⊆ PParabolic.euclideanBall (2*PParabolic.intrinsicRadius p j (q j) (hq j)) ×ˢ
        Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
      G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
      tsupport (ψ j) ⊆ G j ∧ tsupport (θ j) ⊆ O j) :
    ∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
      tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
      tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 := by
  let rmax : ℝ := a ^ ((p.val-2)/p.val)
  let R : ℝ := 3*R₀ + 2*rmax + 1
  have hrmax : 0 ≤ rmax := Real.rpow_nonneg ha.le _
  have hR : 0 < R := by dsimp [R]; linarith
  refine ⟨R,hR,?_⟩
  intro j hj
  have hs : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) (hq j)).1
  have hsle : PParabolic.intrinsicTime j ≤ 1 := by
    unfold PParabolic.intrinsicTime
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hfactor : (2 : ℝ) ^ (-((j : ℝ)/p.val)) ≤ 1 := by
    have hn : -((j : ℝ)/p.val) ≤ 0 := neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg j) p.pos.le)
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hn
  have hr : PParabolic.intrinsicRadius p j (q j) (hq j) ≤ rmax := by
    have hd := PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_bound p j (q j) a (hq j).le (hqa j hj) hp2
    change (q j ^ (p.val-2) * PParabolic.intrinsicTime j) ^ (1/p.val) ≤ rmax
    exact hd.trans (mul_le_of_le_one_right hrmax hfactor)
  have hgeo := hsite j hj
  constructor
  · intro z hz
    have hzG := hgeo.2.2.1 hz
    have hx := (hgeo.2.1 hzG).1
    have ht := (hgeo.2.1 hzG).2
    refine ⟨?_, ?_, ?_⟩
    · change PParabolic.spatialLength z.1 < R
      change PParabolic.spatialLength z.1 < 3*R₀ at hx
      dsimp [R]
      linarith
    · linarith [ht.1]
    · linarith [ht.2]
  · intro z hz
    have hzO := hgeo.2.2.2 hz
    have hx := (hgeo.1 hzO).1
    have ht := (hgeo.1 hzO).2
    refine ⟨?_, ?_, ?_⟩
    · change PParabolic.spatialLength z.1 < R
      change PParabolic.spatialLength z.1 < 2*PParabolic.intrinsicRadius p j (q j) (hq j) at hx
      dsimp [R]
      linarith
    · linarith [ht.1]
    · linarith [ht.2]

/-- The literal intrinsic radius bound used for the common source ball. -/
private theorem source_intrinsic_radius_bound (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (a : ℝ) (_ha : 0 < a) (j : ℕ) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a) :
    PParabolic.intrinsicRadius p j q hq ≤
      a ^ ((p.val-2)/p.val) * (PParabolic.intrinsicTime j) ^ (1/p.val) := by
  have htime : PParabolic.intrinsicTime j = (2 : ℝ) ^ (-(j : ℝ)) := by
    dsimp only [PParabolic.intrinsicTime]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simpa only [one_div] using (one_div_pow (2 : ℝ) j)
  have hfactor : (PParabolic.intrinsicTime j) ^ (1/p.val) = (2 : ℝ) ^ (-((j : ℝ)/p.val)) := by
    rw [htime, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have h := PParabolic.Boundary.Internal.Sufficiency.degenerate_intrinsic_radius_bound p j q a hq.le hqa hp2
  change (q ^ (p.val-2) * PParabolic.intrinsicTime j) ^ (1/p.val) ≤ _
  simpa only [hfactor] using h

theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_small_tail_fixed_family {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) ∧
      U (0,0) < h/4
    Summable q ∧
    Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) ∧
    C * (∑' j : ℕ, q (j+N)) < h/4 ∧
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j ∧ q j < a) ∧
    (∀ j, N ≤ j → r j ≤ a ^ ((p.val.val-2)/p.val.val) *
      (PParabolic.intrinsicTime j) ^ (1/p.val.val)) ∧
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → Site G O ψ θ hG hO j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      ∀ m : ℕ, N ≤ m → Outcome G O ψ θ m := by
  classical
  intro hW L Cstar B
  obtain ⟨A,hA,C,hC,hrestore⟩ := PParabolic.Boundary.Internal.Necessity.restore_cores_prefix_display hn p
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨q,hqbounds,hexcess⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_allow_saturation
    hn p.val p.property T a ha 1 (by norm_num)
  have hq : ∀ j, 0 < q j := fun j => (hqbounds j).1
  have hh : 0 < a/A := div_pos ha (by linarith)
  obtain ⟨hqs,N,hN,hbudget,hstrict,hfinite⟩ :=
    PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_small_tail hn p.val p.property T a ha hω q hq
      1 C (a/A) hexcess (fun j hj => (hqbounds j).2.2.2 hj) hC.le hh
  have hdiff : Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) := hqs.sub hω
  obtain ⟨hfamily,_hother⟩ := hrestore T hTL hTC a R₀ ha hR₀ N hN q hq
  obtain ⟨G,O,ψ,θ,hG,hO,hsite,hout⟩ := hfamily
  refine ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,?_,G,O,ψ,θ,hG,hO,?_,?_,?_⟩
  · intro j hj
    exact Wiener.Necessity.source_intrinsic_radius_bound p.val p.property a ha j (q j) (hq j) (hstrict j hj).2.le
  · intro j hj
    have hs := hstrict j hj
    exact hsite j hj hs.2 hs.1
  · have hqle : ∀ j, N ≤ j → q j ≤ a := fun j hj => (hstrict j hj).2.le
    have hgeo : ∀ j, N ≤ j →
        O j ⊆ PParabolic.euclideanBall (2*PParabolic.intrinsicRadius p.val j (q j) (hq j)) ×ˢ
          Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
        tsupport (ψ j) ⊆ G j ∧ tsupport (θ j) ⊆ O j := by
      intro j hj
      have hs := hstrict j hj
      have h := hsite j hj hs.2 hs.1
      exact ⟨h.1.2.2.2.1, h.1.2.2.1, h.2.1.2.2.1, h.2.2.1.2.2.1⟩
    exact Wiener.Necessity.source_family_uniform_support p.val p.property a R₀ ha hR₀ N q hq hqle O G ψ θ hgeo
  · intro m hm
    have hadm : ∀ j ∈ Finset.Icc N m,
        q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j := by
      intro j hj
      have hs := hstrict j (Finset.mem_Icc.mp hj).1
      exact ⟨hs.2,hs.1⟩
    obtain ⟨_hsiteI,houtcome⟩ := hout m hm hadm
    obtain ⟨R,b,t₁,t₂,hR,hbt,htt,htneg,hf,hg,V,U,hV,hzero,hpin,hupper,heq,hpower,hmax⟩ := houtcome
    have hbound : C * (∑ j ∈ Finset.Icc N m, q j) < (a/A)/4 := by
      have hm' : N + (m-N) = m := Nat.add_sub_of_le hm
      simpa only [hm'] using hfinite (m-N)
    refine ⟨R,b,t₁,t₂,hR,hbt,htt,htneg,hf,hg,V,U,hV,hzero,hpin,hupper,heq,hpower,hmax,?_⟩
    exact (hupper.trans_eq heq).trans_lt hbound

end Wiener.Necessity
end
