module

public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.API.IntrinsicCriterion
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
import PParabolic.Boundary.Coefficient.Selection.Adapters
import PParabolic.Analysis.Series.Geometric
import PParabolic.Boundary.Sufficiency.HeightReduction
import Mathlib.Tactic

/-!
# A common witness for the intrinsic Wiener test

The condenser from `def:wiener` and the two windows of `lem:reception` use the
same constants throughout the `thm:coefficient-wiener` (forthcoming revision of arXiv:2610.26466) assembly. The mass test
uses the capacity graph until its totality is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped ENNReal BigOperators

namespace PParabolic.Coefficient.Internal
variable {n : ℕ}

/-- Constants shared by `lem:reception` and `thm:coefficient-wiener` (forthcoming revision of
arXiv:2610.26466). -/
structure IntrinsicConstants where
  /-- The reference enlargement in `lem:reception`. -/
  L : ℝ
  /-- The strict capacity threshold in `lem:reception`. -/
  Cstar : ℝ
  /-- The singular lower-bound factor in `lem:reception`. -/
  c₀ : ℝ
  /-- The singular receiving window factor in `lem:reception`. -/
  η : ℝ
  /-- The scale lower bound in `lem:reception`. -/
  four_lt_L : 4 < L
  /-- The threshold is positive in `lem:reception`. -/
  Cstar_pos : 0 < Cstar
  /-- The lower-bound factor is positive in `lem:reception`. -/
  c₀_pos : 0 < c₀
  /-- The lower-bound factor is at most one in `lem:reception`. -/
  c₀_le_one : c₀ ≤ 1
  /-- The window factor is positive in `lem:reception`. -/
  η_pos : 0 < η
  /-- The window factor is less than a quarter in `lem:reception`. -/
  η_lt_quarter : η < 1 / 4

/-- The closed past strip of `lem:reception`. -/
def pastStrip (n : ℕ) (r s : ℝ) : Set (Space n × ℝ) :=
  closure (euclideanBall r) ×ˢ Icc (-4 * s) (-2 * s)

/-- Compactness of the closed past strip in `lem:reception`. -/
theorem pastStrip_isCompact (n : ℕ) (r s : ℝ) : IsCompact (pastStrip n r s) :=
  (Analysis.isBounded_euclideanBall r).isCompact_closure.prod isCompact_Icc

/-- The closed past strip lies in the enlarged reference cylinder of `lem:reception`. -/
theorem pastStrip_subset_cylinder (n : ℕ) (w : IntrinsicConstants) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    pastStrip n r s ⊆ spaceTimeCylinder (euclideanBall (8 * w.L * r)) (-5 * s) s := by
  have hspace : closure (euclideanBall (n := n) r) ⊆ {x | spatialLength x ≤ r} :=
    closure_minimal (fun _ hx => (show spatialLength _ < r from hx).le)
      (isClosed_le Analysis.continuous_spatialLength continuous_const)
  have hL : 1 < 8 * w.L := by linarith [w.four_lt_L]
  have hrad : r < 8 * w.L * r := by simpa only [one_mul] using mul_lt_mul_of_pos_right hL hr
  intro z hz
  change spatialLength z.1 < 8 * w.L * r ∧ -5 * s < z.2 ∧ z.2 < s
  exact ⟨(hspace hz.1).trans_lt hrad, by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- The centered condenser in `lem:reception` at a prescribed clock value. -/
def intrinsicBallDatum (w : IntrinsicConstants) (a r s : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hs : 0 < s) (K : Set (Space n × ℝ)) (hK : IsCompact K) (hstrip : K ⊆ pastStrip n r s) :
    PParabolic.CapacityDatum n where
  radius := 8 * w.L * r
  bottom := -5 * s
  top := s
  height := a
  compactSet := K
  radius_pos := by have := w.four_lt_L; positivity
  bottom_lt_top := by linarith
  height_pos := ha
  isCompact := hK
  subset := hstrip.trans (pastStrip_subset_cylinder n w hr hs)

/-- The condenser of `def:wiener` on the dyadic clock. -/
def intrinsicTrialDatum (p : Exponent) (w : IntrinsicConstants)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ)
    (hq : 0 < q) : PParabolic.CapacityDatum n :=
  let r := intrinsicRadius p j q hq
  let s := intrinsicTime j
  let h := Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  intrinsicBallDatum w a r s ha h.2.1 h.1 (Θᶜ ∩ pastStrip n r s)
    ((pastStrip_isCompact n r s).of_isClosed_subset (hΘ.isClosed_compl.inter
      (isClosed_closure.prod isClosed_Icc)) inter_subset_right) inter_subset_right

/-- In `def:wiener`, agreement on the closed past strip determines the entire local datum. -/
theorem intrinsicTrialDatum_congr (p : Exponent) (w : IntrinsicConstants)
    {Θ Ω : Set (Space n × ℝ)} (hΘ : IsOpen Θ) (hΩ : IsOpen Ω)
    (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ) (hq : 0 < q)
    (h : ∀ z ∈ pastStrip n (intrinsicRadius p j q hq) (intrinsicTime j), z ∈ Θ ↔ z ∈ Ω) :
    intrinsicTrialDatum p w Θ hΘ a ha j q hq = intrinsicTrialDatum p w Ω hΩ a ha j q hq := by
  have heq : Θᶜ ∩ pastStrip n (intrinsicRadius p j q hq) (intrinsicTime j) =
      Ωᶜ ∩ pastStrip n (intrinsicRadius p j q hq) (intrinsicTime j) := by
    ext z
    exact ⟨fun ⟨hc, hz⟩ => ⟨fun hΩz => hc ((h z hz).2 hΩz), hz⟩,
      fun ⟨hc, hz⟩ => ⟨fun hΘz => hc ((h z hz).1 hΘz), hz⟩⟩
  simpa only [intrinsicTrialDatum, intrinsicBallDatum, PParabolic.CapacityDatum.mk.injEq,
    true_and] using heq

/-- The fitting threshold of `eq:potential-singular-cutoff` at the chosen reference scale. -/
def intrinsicFittingCutoff (p : Exponent) (w : IntrinsicConstants) (j : ℕ) : ℝ :=
  ((8 * w.L) ^ p.val * intrinsicTime j / potentialScale p j ^ p.val) ^ (1 / (2 - p.val))

/-- The exact geometric expression in `eq:potential-singular-cutoff` with radius factor `8 * L`. -/
theorem intrinsicFittingCutoff_eq (p : Exponent) (hp : p.val < 2)
    (w : IntrinsicConstants) (j : ℕ) :
    intrinsicFittingCutoff p w j =
      (8 * w.L) ^ (p.val / (2 - p.val)) * (2 : ℝ) ^ (-(j : ℝ) / (2 * (2 - p.val))) := by
  have hL : 0 < 8 * w.L := by linarith [w.four_lt_L]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hs : 0 < intrinsicTime j := by unfold intrinsicTime; positivity
  have hR : 0 < potentialScale p j := Real.rpow_pos_of_pos hs _
  have hlogR : Real.log (potentialScale p j) = (1 / (2 * p.val)) * Real.log (intrinsicTime j) := by
    unfold potentialScale
    rw [Real.log_rpow hs]
  have hlogs : Real.log (intrinsicTime j) = -(j : ℝ) * Real.log 2 := by
    unfold intrinsicTime
    rw [Real.log_pow, Real.log_inv]
    ring
  unfold intrinsicFittingCutoff
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hs.ne', Real.log_rpow hL, Real.log_rpow hR,
    Real.log_mul (Real.rpow_pos_of_pos hL _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow hL, Real.log_rpow h2, hlogR, hlogs]
  field_simp [p.pos.ne', (sub_pos.mpr hp).ne']
  ring

/-- The thresholds at the structural reference scale in `eq:potential-singular-cutoff` are summable. -/
theorem summable_intrinsicFittingCutoff (p : Exponent) (hp : p.val < 2) (w : IntrinsicConstants) :
    Summable (intrinsicFittingCutoff p w) := by
  have hd : 0 < 2 * (2 - p.val) := by linarith
  have hgeo : Summable (fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ) / (2 * (2 - p.val)))) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.mul_one] using (Analysis.Internal.Selection.dyadic_source_series _ hd 1 one_pos).1
  change Summable (fun j => intrinsicFittingCutoff p w j)
  simpa only [intrinsicFittingCutoff_eq p hp w] using hgeo.mul_left ((8 * w.L) ^ (p.val / (2 - p.val)))

/-- The spatial fitting inequality supplied by `eq:potential-singular-cutoff` on the same witness. -/
theorem intrinsicRadius_fits_of_cutoff_le (p : Exponent) (hp : p.val < 2)
    (w : IntrinsicConstants) (j : ℕ) (q : ℝ) (hq : 0 < q)
    (hδ : intrinsicFittingCutoff p w j ≤ q) :
    8 * w.L * intrinsicRadius p j q hq ≤ potentialScale p j := by
  have hd : 0 < 2 - p.val := sub_pos.mpr hp
  have hL : 0 < 8 * w.L := by linarith [w.four_lt_L]
  obtain ⟨hs, hr, hclock⟩ := Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have hR : 0 < potentialScale p j := Real.rpow_pos_of_pos hs _
  have hδpos : 0 < intrinsicFittingCutoff p w j := by unfold intrinsicFittingCutoff; positivity
  have hpow := Real.rpow_le_rpow hδpos.le hδ hd.le
  unfold intrinsicFittingCutoff at hpow
  rw [← Real.rpow_mul (by positivity), show (1 / (2 - p.val)) * (2 - p.val) = 1 by
    field_simp [hd.ne'], Real.rpow_one] at hpow
  have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).1 hpow
  rw [← hclock] at hmul
  apply (Real.rpow_le_rpow_iff (by positivity) hR.le p.pos).1
  rw [Real.mul_rpow hL.le hr.le]
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hq _)).1 (by simpa only [mul_left_comm] using hmul)

/-- The fitted reference ball and compact set in `eq:potential-singular-comparison`. -/
theorem intrinsicTrialDatum_fits_of_cutoff_le (p : Exponent) (hp : p.val < 2)
    (w : IntrinsicConstants) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ) (hq : 0 < q)
    (hδ : intrinsicFittingCutoff p w j ≤ q) :
    let d := intrinsicTrialDatum p w Θ hΘ a ha j q hq
    euclideanBall (n := n) d.radius ⊆ euclideanBall (potentialScale p j) ∧
      d.compactSet ⊆ potentialTestSet p Θ j := by
  have hrad := intrinsicRadius_fits_of_cutoff_le p hp w j q hq hδ
  have hr : intrinsicRadius p j q hq ≤ potentialScale p j := by
    have hL : 1 ≤ 8 * w.L := by linarith [w.four_lt_L]
    have hrpos := (Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hL hrpos.le).trans hrad
  have hs : 0 < intrinsicTime j := by unfold intrinsicTime; positivity
  unfold potentialTestSet
  rw [closure_prod_eq, closure_Ioo (by linarith : -2 * intrinsicTime j - 2 * intrinsicTime j <
    -2 * intrinsicTime j).ne, show -2 * intrinsicTime j - 2 * intrinsicTime j = -4 * intrinsicTime j by ring]
  exact ⟨fun _ hx => lt_of_lt_of_le hx hrad, fun _ ⟨he, hx, ht⟩ =>
    ⟨he, closure_mono (fun _ hx' => lt_of_lt_of_le hx' hr) hx, ht⟩⟩

/-- Strict nesting of `def:wiener` condensers inside the actual receivers in `prop:saturation`. -/
theorem select_nested_intrinsic_trials_at_witness (p : Exponent) (hp : p.val ≠ 2)
    (w : IntrinsicConstants) (lowerBound : ℕ) :
    ∃ m : ℕ, 0 < m ∧ lowerBound ≤ m ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a)
        (I : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ j ∈ I, 0 < q j ∧ q j ≤ a),
      ∃ (N : ℕ) (indices : Fin N → ℕ) (hmem : ∀ k, indices k ∈ I),
        StrictMono indices ∧
        (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ (∑ k : Fin N, q (indices k)) ∧
        ∀ u v : Fin N, v.val = u.val + 1 →
          let s := intrinsicTime (indices u)
          let r := intrinsicRadius p (indices u) (q (indices u)) (hq _ (hmem u)).1
          let d := intrinsicTrialDatum p w Θ hΘ a ha (indices v) (q (indices v)) (hq _ (hmem v)).1
          m ≤ indices v - indices u ∧
          (2 < p.val → closure (Capacity.cylinder d) ⊆
            euclideanBall (w.L * r) ×ˢ Ioo (-s) (s / 2)) ∧
          (p.val < 2 → closure (Capacity.cylinder d) ⊆
            euclideanBall r ×ˢ Ioo (-w.η * s) (w.η * s)) := by
  let b := if 2 < p.val then w.L else 1
  let cm := if 2 < p.val then 1 else w.η
  let cp := if 2 < p.val then 1 / 2 else w.η
  have hL : 0 < w.L := by linarith [w.four_lt_L]
  have hb : 0 < b := by dsimp only [b]; split_ifs <;> positivity
  have hmpos : 0 < cm := by dsimp only [cm]; split_ifs <;> first | exact w.η_pos | norm_num
  have hppos : 0 < cp := by dsimp only [cp]; split_ifs <;> first | exact w.η_pos | norm_num
  obtain ⟨m, hm, hbound, hsel⟩ :=
    select_nested_intrinsic_trials (n := n) p hp w.L b cm cp hL hb hmpos hppos lowerBound
  refine ⟨m, hm, hbound, ?_⟩
  intro Θ hΘ a ha I q hq
  obtain ⟨N, indices, hmono, hmem, hgain, hnest⟩ := hsel a I q hq
  refine ⟨N, indices, hmem, hmono, hgain, ?_⟩
  intro u v huv
  obtain ⟨hgap, hsub⟩ := hnest u v huv
  refine ⟨hgap, ?_, ?_⟩
  · intro hp2
    have hhalf : 1 / 2 * intrinsicTime (indices u) = intrinsicTime (indices u) / 2 := by ring
    simp only [b, cm, cp, if_pos hp2, neg_one_mul, hhalf] at hsub
    exact hsub
  · intro hp2
    have hnot := not_lt.mpr hp2.le
    simp only [b, cm, cp, if_neg hnot, one_mul] at hsub
    exact hsub

/-- The common constants of the prototype `cor:intrinsic-wiener-intro` certificate. -/
def IntrinsicConstants.ofCertificate {hn : 2 ≤ n} {p : Exponent} {hp : IsWienerExponent n p}
    (c : IntrinsicWienerCertificate hn p hp) : IntrinsicConstants :=
  ⟨c.L, c.Cstar, c.c₀, c.η, c.hL, c.hC, c.c₀_pos, c.c₀_le_one, c.η_pos, c.η_lt_quarter⟩

/-- At the prototype witness, the `def:wiener` condenser is the literal prototype datum. -/
theorem intrinsicTrialDatum_ofCertificate {hn : 2 ≤ n} {p : Exponent}
    {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hb : Bornology.IsBounded Θ) (h₀ : 0 ∈ frontier Θ)
    (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ) (hq : 0 < q) :
    let T : IntrinsicData n p := ⟨Θ, c.L, c.Cstar, hΘ, hb, h₀, c.hL, c.hC, c.singular_L⟩
    intrinsicTrialDatum p (.ofCertificate c) Θ hΘ a ha j q hq =
      Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq := rfl

/-- The real capacity graph of the ball condenser in `def:parabolic-capacity` for the p-flux. -/
theorem isRealCapacity_pLaplace_ofBall (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n) (c : ℝ) :
    IsRealCapacity p (pLaplace p) (CapacityDatum.ofBall d) c ↔
      c = (PParabolic.parabolicCapacity hn p hp d).toReal := by
  have h := (parabolicCapacity_pLaplace_ofBall hn p hp d _).mpr rfl
  exact ⟨fun hc => hc.mass_eq h.toReal, fun hc => hc ▸ h.toReal⟩

/-- The strict capacity trial relation in `def:wiener` on the capacity graph. -/
def intrinsicTrialSet (p : Exponent) (A : StructureOperator n) (w : IntrinsicConstants)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) : Set ℝ :=
  {q | 1 ≤ j ∧ ∃ hq : 0 < q, q ≤ a ∧ ∃ c,
    IsRealCapacity p A (CapacityDatum.ofBall (intrinsicTrialDatum p w Θ hΘ a ha j q hq)) c ∧
    w.Cstar * q * intrinsicRadius p j q hq ^ n < c}

/-- The internal supremum of witnessed trials in `def:wiener`. -/
def intrinsicTrialSup (p : Exponent) (A : StructureOperator n) (w : IntrinsicConstants)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) : ℝ :=
  sSup (intrinsicTrialSet p A w Θ hΘ a ha j ∪ {0})

/-- The supremum of witnessed trials in `def:wiener` lies between zero and the height. -/
theorem intrinsicTrialSup_bounds (p : Exponent) (A : StructureOperator n) (w : IntrinsicConstants)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ intrinsicTrialSup p A w Θ hΘ a ha j ∧ intrinsicTrialSup p A w Θ hΘ a ha j ≤ a := by
  have hB : ∀ q ∈ intrinsicTrialSet p A w Θ hΘ a ha j ∪ {0}, q ≤ a := by
    rintro q (hq | hq)
    · exact hq.2.choose_spec.1
    · simpa only [Set.mem_singleton_iff.mp hq] using ha.le
  have hzero : (0 : ℝ) ∈ intrinsicTrialSet p A w Θ hΘ a ha j ∪ {0} := Or.inr rfl
  exact ⟨le_csSup ⟨a, hB⟩ hzero, csSup_le ⟨0, hzero⟩ hB⟩

/-- The index-zero value of the positive-index series of `def:wiener` is zero. -/
theorem intrinsicTrialSup_zero (p : Exponent) (A : StructureOperator n) (w : IntrinsicConstants)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) :
    intrinsicTrialSup p A w Θ hΘ a ha 0 = 0 := by
  simp [intrinsicTrialSup, intrinsicTrialSet]

/-- Enumerating the positive indices in `def:wiener` preserves summability of the trial sequence. -/
theorem summable_intrinsicTrialSup_succ_iff (p : Exponent) (A : StructureOperator n)
    (w : IntrinsicConstants) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) :
    Summable (fun k : ℕ => intrinsicTrialSup p A w Θ hΘ a ha (k + 1)) ↔
      Summable (intrinsicTrialSup p A w Θ hΘ a ha) :=
  summable_nat_add_iff 1

/-- The finite-prefix index shift for the positive-index sum in `def:wiener`. -/
theorem sum_intrinsicTrialSup_range_succ (p : Exponent) (A : StructureOperator n)
    (w : IntrinsicConstants) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (a : ℝ) (ha : 0 < a) (N : ℕ) :
    (∑ k ∈ Finset.range N, intrinsicTrialSup p A w Θ hΘ a ha (k + 1)) =
      ∑ j ∈ Finset.Icc 1 N, intrinsicTrialSup p A w Θ hΘ a ha j := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.one_add]

/-- Height order for the `def:wiener` trial supremum follows from height order of the same mass graph. -/
theorem intrinsicTrialSup_mono_of_realCapacity_mono (p : Exponent) (A : StructureOperator n)
    (w : IntrinsicConstants) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (j : ℕ)
    (hmass : ∀ q (hq : 0 < q) c,
      IsRealCapacity p A (CapacityDatum.ofBall (intrinsicTrialDatum p w Θ hΘ a ha j q hq)) c →
      ∃ c', IsRealCapacity p A (CapacityDatum.ofBall (intrinsicTrialDatum p w Θ hΘ b hb j q hq)) c' ∧
        c ≤ c') :
    intrinsicTrialSup p A w Θ hΘ a ha j ≤ intrinsicTrialSup p A w Θ hΘ b hb j := by
  unfold intrinsicTrialSup
  have hB : BddAbove (intrinsicTrialSet p A w Θ hΘ b hb j ∪ {0}) := by
    refine ⟨b, ?_⟩
    rintro q (hq | hq)
    · exact hq.2.choose_spec.1
    · simpa only [Set.mem_singleton_iff.mp hq] using hb.le
  refine csSup_le (s := intrinsicTrialSet p A w Θ hΘ a ha j ∪ {0}) ⟨0, Or.inr rfl⟩ ?_
  rintro q (hq | hq)
  · obtain ⟨hj, hqpos, hqa, c, hc, hstrict⟩ := hq
    obtain ⟨c', hc', hle⟩ := hmass q hqpos c hc
    exact le_csSup hB (Or.inl ⟨hj, hqpos, hqa.trans hab, c', hc', hstrict.trans_le hle⟩)
  · exact le_csSup hB (Or.inr hq)

/-- The prototype geometry of `def:wiener` including the singular scale condition. -/
def IntrinsicConstants.prototypeData (p : Exponent) (w : IntrinsicConstants)
    (hLs : p.val < 2 → w.L = 8) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (hb : Bornology.IsBounded Θ) (h₀ : 0 ∈ frontier Θ) : IntrinsicData n p :=
  ⟨Θ, w.L, w.Cstar, hΘ, hb, h₀, w.four_lt_L, w.Cstar_pos, hLs⟩

/-- The witnessed trials in `def:wiener` agree with the prototype for the p-flux. -/
theorem intrinsicTrialSet_pLaplace_at_data (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (w : IntrinsicConstants) (hLs : p.val < 2 → w.L = 8)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hb : Bornology.IsBounded Θ) (h₀ : 0 ∈ frontier Θ)
    (a : ℝ) (ha : 0 < a) (j : ℕ) :
    intrinsicTrialSet p (pLaplace p) w Θ hΘ a ha j =
      Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp (w.prototypeData p hLs Θ hΘ hb h₀) a ha j := by
  ext q
  change (1 ≤ j ∧ ∃ hq : 0 < q, q ≤ a ∧ ∃ c,
    IsRealCapacity p (pLaplace p) (CapacityDatum.ofBall (intrinsicTrialDatum p w Θ hΘ a ha j q hq)) c ∧
      w.Cstar * q * intrinsicRadius p j q hq ^ n < c) ↔ _
  simp only [isRealCapacity_pLaplace_ofBall hn p hp, exists_eq_left]
  rfl

/-- The `def:wiener` sequence agrees with the prototype for the p-flux. -/
theorem intrinsicTrialSup_pLaplace_at_data (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (w : IntrinsicConstants) (hLs : p.val < 2 → w.L = 8)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hb : Bornology.IsBounded Θ) (h₀ : 0 ∈ frontier Θ)
    (a : ℝ) (ha : 0 < a) :
    intrinsicTrialSup p (pLaplace p) w Θ hΘ a ha =
      PParabolic.intrinsicWienerTerm hn p hp (w.prototypeData p hLs Θ hΘ hb h₀) a ha := by
  funext j
  unfold intrinsicTrialSup
  rw [intrinsicTrialSet_pLaplace_at_data hn p hp w hLs Θ hΘ hb h₀]
  rfl

/-- The `def:wiener` sequence at the supplied prototype certificate agrees pointwise. -/
theorem intrinsicTrialSup_pLaplace {hn : 2 ≤ n} {p : Exponent}
    {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hb : Bornology.IsBounded Θ) (h₀ : 0 ∈ frontier Θ)
    (a : ℝ) (ha : 0 < a) :
    let T : IntrinsicData n p := ⟨Θ, c.L, c.Cstar, hΘ, hb, h₀, c.hL, c.hC, c.singular_L⟩
    intrinsicTrialSup p (pLaplace p) (.ofCertificate c) Θ hΘ a ha =
      PParabolic.intrinsicWienerTerm hn p hp T a ha :=
  intrinsicTrialSup_pLaplace_at_data hn p hp (.ofCertificate c) c.singular_L Θ hΘ hb h₀ a ha

/-- The two closed receiving windows of `lem:reception`. -/
def ReceivesOn (p : Exponent) (A : StructureOperator n) (w : IntrinsicConstants)
    (q r s : ℝ) (d : CapacityDatum n) : Prop :=
  (2 < p.val → ∀ x ∈ euclideanBall (w.L * r), ∀ t ∈ Icc (-s) (s / 2),
    ∃ hz : (x,t) ∈ cylinder d.toReferenceCylinder,
      (q : EReal) ≤ cylinderReduction p A d ⟨(x,t), hz⟩) ∧
  (p.val < 2 → ∀ x ∈ euclideanBall r, ∀ t ∈ Icc (-w.η * s) (w.η * s),
    ∃ hz : (x,t) ∈ cylinder d.toReferenceCylinder,
      (w.c₀ * q : EReal) ≤ cylinderReduction p A d ⟨(x,t), hz⟩)

/-- The strict mass implication of `lem:reception` at a prescribed clock value. -/
def ReceptionAtTime (p : Exponent) (A : StructureOperator n) (w : IntrinsicConstants)
    (q r s : ℝ) (hr : 0 < r) : Prop :=
  ∀ (hs : 0 < s) (K : Set (Space n × ℝ)) (hK : IsCompact K) (hstrip : K ⊆ pastStrip n r s)
    (a : ℝ) (ha : 0 < a),
    let d := CapacityDatum.ofBall (intrinsicBallDatum w a r s ha hr hs K hK hstrip)
    (∃ c, IsRealCapacity p A d c ∧ w.Cstar * (q * r ^ n) < c) →
    ReceivesOn p A w q r s d

/-- The fixed-constant contract of `lem:reception` at the intrinsic time. -/
def ReceptionAt (p : Exponent) (A : StructureOperator n) (w : IntrinsicConstants) : Prop :=
  ∀ (q r : ℝ) (_hq : 0 < q) (hr : 0 < r),
    ReceptionAtTime p A w q r (q ^ (2 - p.val) * r ^ p.val) hr

/-- The reduction in the prototype `lem:reception` is evaluated on the coefficient cylinder carrier. -/
private theorem cylinderReduction_onBall_pLaplace (p : Exponent) (d : PParabolic.CapacityDatum n)
    (z : cylinder (CapacityDatum.ofBall d).toReferenceCylinder) :
    cylinderReduction p (pLaplace p) (CapacityDatum.ofBall d) z =
      PParabolic.capacitaryPotential p d z :=
  cylinderReduction_pLaplace_ofBall p d z

/-- The contract of `lem:reception` specializes to the exact prototype reception statement. -/
theorem receptionAt_pLaplace_iff (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (w : IntrinsicConstants) :
    ReceptionAt p (pLaplace (n := n) p) w ↔
      PParabolic.CapacitaryReception hn p hp w.L w.Cstar w.c₀ w.η w.four_lt_L := by
  have hstrip (r s : ℝ) (hs : 0 < s) :
      closure (euclideanBall (n := n) r ×ˢ Ioo (-4 * s) (-2 * s)) = pastStrip n r s := by
    rw [closure_prod_eq, closure_Ioo (by linarith : -4 * s < -2 * s).ne, pastStrip]
  unfold ReceptionAt ReceptionAtTime PParabolic.CapacitaryReception
  constructor
  · intro h q r hq hr s K hK hSK a ha
    have hs : 0 < s := by dsimp only [s]; positivity
    rw [hstrip r s hs] at hSK
    let d := intrinsicBallDatum w a r s ha hr hs K hK hSK
    refine ⟨d.subset, ?_⟩
    have H := h q r hq hr hs K hK hSK a ha
    change (∃ c, IsRealCapacity p (pLaplace p) (CapacityDatum.ofBall d) c ∧ _) → _ at H
    simp only [isRealCapacity_pLaplace_ofBall hn p hp, exists_eq_left,
      ReceivesOn, cylinderReduction_onBall_pLaplace] at H
    exact H
  · intro h q r hq hr hs K hK hSK a ha
    rw [← hstrip r _ hs] at hSK
    obtain ⟨hsub, H⟩ := h q r hq hr K hK hSK a ha
    dsimp only at H
    simp only [isRealCapacity_pLaplace_ofBall hn p hp, exists_eq_left,
      ReceivesOn, cylinderReduction_onBall_pLaplace]
    exact H

/-- Apply `lem:reception` to a successful trial on its own condenser from `def:wiener`. -/
theorem received_intrinsic_trial (p : Exponent) (A : StructureOperator n)
    (w : IntrinsicConstants) (hrec : ReceptionAt p A w)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) (q : ℝ)
    (hq : 0 < q) (htrial : q ∈ intrinsicTrialSet p A w Θ hΘ a ha j) :
    ReceivesOn p A w q (intrinsicRadius p j q hq) (intrinsicTime j)
      (CapacityDatum.ofBall (intrinsicTrialDatum p w Θ hΘ a ha j q hq)) := by
  let r := intrinsicRadius p j q hq
  let s := intrinsicTime j
  let d := intrinsicTrialDatum p w Θ hΘ a ha j q hq
  obtain ⟨hs, hr, hclock⟩ : 0 < s ∧ 0 < r ∧ q ^ (2 - p.val) * r ^ p.val = s :=
    Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have H := hrec q r hq hr
  rw [hclock] at H
  have H' := H hs d.compactSet d.isCompact
    (show d.compactSet ⊆ pastStrip n r s from inter_subset_right) a ha
  obtain ⟨_, hq', _, c, hc, hthresh⟩ := htrial
  exact H' ⟨c, hc, by simpa only [mul_assoc] using hthresh⟩

/-- Assemble the all-height and reciprocal-height tests of `thm:coefficient-wiener` (forthcoming
revision of arXiv:2610.26466) at one witness. -/
theorem intrinsic_criteria_at_constants (p : Exponent) (A : StructureOperator n)
    (w : IntrinsicConstants) (Ω : PerronDomain n) (h₀ : 0 ∈ frontier Ω.carrier)
    (hSuff : (∀ a ha, ¬ Summable (intrinsicTrialSup p A w Ω.carrier Ω.isOpen a ha)) →
      Coefficient.IsRegularBoundaryPoint p A Ω ⟨0, h₀⟩)
    (hNec : ∀ a ha, Summable (intrinsicTrialSup p A w Ω.carrier Ω.isOpen a ha) →
      ¬ Coefficient.IsRegularBoundaryPoint p A Ω ⟨0, h₀⟩)
    (hMono : ∀ a b ha hb, a ≤ b → ∀ j,
      intrinsicTrialSup p A w Ω.carrier Ω.isOpen a ha j ≤
        intrinsicTrialSup p A w Ω.carrier Ω.isOpen b hb j) :
    (Coefficient.IsRegularBoundaryPoint p A Ω ⟨0, h₀⟩ ↔
      ∀ a ha, ¬ Summable (intrinsicTrialSup p A w Ω.carrier Ω.isOpen a ha)) ∧
    (Coefficient.IsRegularBoundaryPoint p A Ω ⟨0, h₀⟩ ↔
      ∀ k : ℕ, ∀ _ : 0 < k, ¬ Summable
        (intrinsicTrialSup p A w Ω.carrier Ω.isOpen (1 / (k : ℝ)) (by positivity))) := by
  have hall : Coefficient.IsRegularBoundaryPoint p A Ω ⟨0, h₀⟩ ↔
      ∀ a ha, ¬ Summable (intrinsicTrialSup p A w Ω.carrier Ω.isOpen a ha) :=
    ⟨fun hr a ha hs => hNec a ha hs hr, hSuff⟩
  refine ⟨hall, hall.trans ⟨fun h k hk => h _ (by positivity), ?_⟩⟩
  intro h a ha hs
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha
  have hsmall : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
  apply h (k + 1) (Nat.succ_pos k)
  exact Summable.of_nonneg_of_le
    (fun j => (intrinsicTrialSup_bounds p A w Ω.carrier Ω.isOpen _ hsmall j).1)
    (hMono _ a hsmall ha (by exact_mod_cast hk.le)) hs

/-- Bundle the prototype domain in `cor:intrinsic-wiener-intro` using its frontier premise. -/
private def perronDomainAtZero (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (hb : Bornology.IsBounded Θ) (h₀ : 0 ∈ frontier Θ) : PerronDomain n where
  carrier := Θ
  isOpen := hΘ
  isBounded := hb
  nonempty := by
    by_contra! h
    simp [h] at h₀

/-- Assemble the prototype `cor:intrinsic-wiener-intro` certificate from inputs at the supplied constants. -/
private def prototype_certificate_of_providers (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (w : IntrinsicConstants) (hLs : p.val < 2 → w.L = 8)
    (rec : ReceptionAt p (pLaplace (n := n) p) w)
    (h : ∀ (Ω : PerronDomain n) (h₀ : 0 ∈ frontier Ω.carrier),
      ((∀ a ha, ¬ Summable (intrinsicTrialSup p (pLaplace p) w Ω.carrier Ω.isOpen a ha)) →
        Coefficient.IsRegularBoundaryPoint p (pLaplace p) Ω ⟨0, h₀⟩) ∧
      (∀ a ha, Summable (intrinsicTrialSup p (pLaplace p) w Ω.carrier Ω.isOpen a ha) →
        ¬ Coefficient.IsRegularBoundaryPoint p (pLaplace p) Ω ⟨0, h₀⟩) ∧
      (∀ a b ha hb, a ≤ b → ∀ j,
        intrinsicTrialSup p (pLaplace p) w Ω.carrier Ω.isOpen a ha j ≤
          intrinsicTrialSup p (pLaplace p) w Ω.carrier Ω.isOpen b hb j)) :
    IntrinsicWienerCertificate hn p hp := by
  have assembled (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hb : Bornology.IsBounded Θ)
      (h₀ : 0 ∈ frontier Θ) := by
    let Ω := perronDomainAtZero Θ hΘ hb h₀
    obtain ⟨hs, hn', hm⟩ := h Ω h₀
    exact intrinsic_criteria_at_constants p (pLaplace p) w Ω h₀ hs hn' hm
  refine ⟨w.L, w.Cstar, w.c₀, w.η, w.four_lt_L, w.Cstar_pos, hLs, w.c₀_pos,
    w.c₀_le_one, w.η_pos, w.η_lt_quarter, (receptionAt_pLaplace_iff hn p hp w).1 rec, ?_, ?_⟩
  · intro Θ hΘ hb h₀
    simpa only [Coefficient.isRegularBoundaryPoint_pLaplace, perronDomainAtZero,
      intrinsicTrialSup_pLaplace_at_data hn p hp w hLs Θ hΘ hb h₀, IntrinsicConstants.prototypeData]
      using (assembled Θ hΘ hb h₀).1
  · intro Θ hΘ hb h₀
    simpa only [Coefficient.isRegularBoundaryPoint_pLaplace, perronDomainAtZero,
      intrinsicTrialSup_pLaplace_at_data hn p hp w hLs Θ hΘ hb h₀, IntrinsicConstants.prototypeData]
      using (assembled Θ hΘ hb h₀).2

/-- Nonnegative divergence in the form used by `prop:sufficiency`. -/
private theorem not_summable_diverges (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (h : ¬ Summable f) : Analysis.Internal.Selection.DivergesNonnegativeSeries f := by
  classical
  intro hbounded
  obtain ⟨C, hC⟩ := hbounded
  apply h
  apply summable_of_sum_range_le hf (c := f 0 + C)
  intro N
  have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
  rw [Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 N)] at hle
  exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N, rfl⟩))

/-- Use the separate prototype estimates for `cor:intrinsic-wiener-intro` at one witness. -/
private def assemble_prototype_at (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (w : IntrinsicConstants) (hLs : p.val < 2 → w.L = 8)
    (hr : PParabolic.CapacitaryReception hn p hp w.L w.Cstar w.c₀ w.η w.four_lt_L)
    (hne : ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hb : Bornology.IsBounded Θ)
      (h₀ : (0 : Space n × ℝ) ∈ frontier Θ) (a : ℝ) (ha : 0 < a),
      Summable (PParabolic.intrinsicWienerTerm hn p hp (w.prototypeData p hLs Θ hΘ hb h₀) a ha) →
      ¬ PParabolic.IsRegularBoundaryPoint p Θ ⟨0,h₀⟩) :
    IntrinsicWienerCertificate hn p hp := by
  refine prototype_certificate_of_providers hn p hp w hLs
    ((receptionAt_pLaplace_iff hn p hp w).2 hr) ?_
  intro Ω h₀
  let T := w.prototypeData p hLs Ω.carrier Ω.isOpen Ω.isBounded h₀
  let hterm := intrinsicTrialSup_pLaplace_at_data hn p hp w hLs
    Ω.carrier Ω.isOpen Ω.isBounded h₀
  have hnonneg (a : ℝ) (ha : 0 < a) (j : ℕ) :
      0 ≤ PParabolic.intrinsicWienerTerm hn p hp T a ha j := by
    rw [← hterm a ha]
    exact (intrinsicTrialSup_bounds p (pLaplace p) w Ω.carrier Ω.isOpen a ha j).1
  refine ⟨?_, ?_, ?_⟩
  · intro hdiv
    apply (Coefficient.isRegularBoundaryPoint_pLaplace p Ω ⟨0, h₀⟩).2
    have H := Boundary.Internal.Legacy.Sufficiency.divergence_regularity_of_reception
      hn p hp w.L w.Cstar w.c₀ w.η w.four_lt_L w.Cstar_pos hLs w.c₀_pos w.c₀_le_one
      w.η_pos w.η_lt_quarter hr Ω.carrier Ω.isOpen Ω.isBounded h₀
    apply H.1
    intro a ha
    apply not_summable_diverges _ (hnonneg a ha)
    rw [← hterm a ha]
    exact hdiv a ha
  · intro a ha hs hreg
    exact hne Ω.carrier Ω.isOpen Ω.isBounded h₀ a ha (hterm a ha ▸ hs)
      ((Coefficient.isRegularBoundaryPoint_pLaplace p Ω ⟨0, h₀⟩).1 hreg)
  · intro a b ha hb hab j
    rw [hterm a ha, hterm b hb]
    by_cases hj : 1 ≤ j
    · exact (Boundary.Internal.Sufficiency.intrinsic_height_reduction hn p hp T).1 a b ha hab j hj
    · have hzero : j = 0 := by omega
      subst j
      rw [← hterm a ha, ← hterm b hb, intrinsicTrialSup_zero, intrinsicTrialSup_zero]

/-- Assemble the prototype `cor:intrinsic-wiener-intro` certificate using the
reception witness for the given exponent branch. The singular scale is `L = 8`,
and the separate height-order theorem applies at the same constants for both
height tests. -/
theorem prototype_certificate_from_separate_providers (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) : Nonempty (IntrinsicWienerCertificate hn p hp) := by
  rcases hp with ⟨hpc, hp2⟩ | hp2
  · let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    let c₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hrec))
    let η := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec)))
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    obtain ⟨hC,hc,hc1,hη,hηq,hLs,hr⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrec))))
    let w : IntrinsicConstants := ⟨L,Cstar,c₀,η,hL,hC,hc,hc1,hη,hηq⟩
    refine ⟨assemble_prototype_at hn p (Or.inl ⟨hpc,hp2⟩) w hLs hr ?_⟩
    intro Θ hΘ hb h₀ a ha hs
    exact (Boundary.Internal.Legacy.Necessity.intrinsic_capacity_necessity_source hn).2 p hpc hp2
      _ rfl rfl a ha hs
  · let pp : {p : Exponent // 2 < p.val} := ⟨p,hp2⟩
    let hW := Boundary.Necessity.remainder_waiting_to_staged_statement hn pp
    let L := Classical.choose hW
    let Cstar := Classical.choose (Classical.choose_spec hW)
    let c₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hW))
    let η := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hW)))
    let hL := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hW))))
    obtain ⟨hC,hc,hc1,hη,hηq,hLs,hr⟩ :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hW))))).1
    let w : IntrinsicConstants := ⟨L,Cstar,c₀,η,hL,hC,hc,hc1,hη,hηq⟩
    refine ⟨assemble_prototype_at hn p (Or.inr hp2) w hLs hr ?_⟩
    intro Θ hΘ hb h₀ a ha hs
    exact (Boundary.Internal.Legacy.Necessity.intrinsic_capacity_necessity_source hn).1 pp
      _ rfl rfl a ha hs

end PParabolic.Coefficient.Internal
