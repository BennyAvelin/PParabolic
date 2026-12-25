/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Batteries.Tactic.OpenPrivate
public import PParabolic.Coefficient.Wiener.Interior
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import all PParabolic.Regularity.Coefficient.Harnack.Plateau

/-! Compact interior modulus from oscillation decay for bounded homogeneous solutions. -/

set_option autoImplicit false

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

/-- Turn geometric oscillation decay into a power bound at any positive distance. -/
private theorem oscillation_le_rpow {d r σ θ α : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hα : 0 < α) (hpower : σ ^ α = θ) (w : ℝ)
    (hunit : w ≤ 1) (hsmall : ∀ j : ℕ, d < r * σ ^ j → w ≤ θ ^ j) :
    w ≤ ((r * σ) ^ α)⁻¹ * d ^ α := by
  have hbase : 0 < (r * σ) ^ α := Real.rpow_pos_of_pos (mul_pos hr hσ) _
  rw [← div_eq_inv_mul, le_div_iff₀ hbase]
  by_cases hlarge : r ≤ d
  · calc
      w * (r * σ) ^ α ≤ 1 * (r * σ) ^ α := mul_le_mul_of_nonneg_right hunit hbase.le
      _ = (r * σ) ^ α := one_mul _
      _ ≤ d ^ α := Real.rpow_le_rpow (mul_nonneg hr.le hσ.le)
        ((mul_le_of_le_one_right hr.le hσ₁.le).trans hlarge) hα.le
  · have hlim : Tendsto (fun j : ℕ => r * σ ^ j) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.le hσ₁).const_mul r
    have hex : ∃ j : ℕ, r * σ ^ j ≤ d :=
      ((hlim.eventually (gt_mem_nhds hd)).mono fun _ hj => hj.le).exists
    have hfind := Nat.find_spec hex
    cases hj : Nat.find hex with
    | zero =>
        rw [hj, pow_zero, mul_one] at hfind
        exact (hlarge hfind).elim
    | succ j =>
        have hjlt : j < Nat.find hex := by rw [hj]; exact Nat.lt_succ_self j
        have hprev : d < r * σ ^ j := lt_of_not_ge (Nat.find_min hex hjlt)
        rw [hj] at hfind
        have hpowj : (σ ^ j) ^ α = θ ^ j := by
          calc
            (σ ^ j) ^ α = (σ ^ (j : ℝ)) ^ α := by rw [Real.rpow_natCast]
            _ = (σ ^ α) ^ (j : ℝ) := by
              rw [← Real.rpow_mul hσ.le, ← Real.rpow_mul hσ.le, mul_comm (j : ℝ) α]
            _ = θ ^ j := by rw [hpower, Real.rpow_natCast]
        have hpow : θ ^ j * (r * σ) ^ α = (r * σ ^ (j + 1)) ^ α := by
          rw [pow_succ, ← mul_assoc, mul_right_comm r, Real.mul_rpow (mul_nonneg hr.le hσ.le)
            (pow_nonneg hσ.le j), hpowj, mul_comm]
        calc
          w * (r * σ) ^ α ≤ θ ^ j * (r * σ) ^ α :=
            mul_le_mul_of_nonneg_right (hsmall j hprev) hbase.le
          _ = (r * σ ^ (j + 1)) ^ α := hpow
          _ ≤ d ^ α := Real.rpow_le_rpow (mul_nonneg hr.le (pow_nonneg hσ.le _)) hfind hα.le

/-- Restrict an a.e. interval bound to an open subset and pass to the continuous representative. -/
private theorem pointwise_interval {n : ℕ} {S U : Set (Space n × ℝ)} (hS : IsOpen S)
    (hSU : S ⊆ U) {u v : Space n × ℝ → ℝ} (hv : ContinuousOn v U)
    (hvu : v =ᵐ[volume.restrict U] u) {a b : ℝ}
    (hbound : ∀ᵐ z ∂volume.restrict S, a ≤ u z ∧ u z ≤ b) :
    ∀ z ∈ S, a ≤ v z ∧ v z ≤ b :=
  Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.2.1
    S u v a b hS (hv.mono hSU) (ae_restrict_of_ae_restrict_of_subset hSU hvu) hbound

/-- The compact-buffer and representative argument for geometrically shrinking interval bounds. -/
private theorem compact_modulus_of_ae_ball_bounds {n : ℕ}
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (K : Set (Space n × ℝ))
    (hK : IsCompact K) (hKU : K ⊆ U) (M ω σ θ : ℝ)
    (hω : 0 < ω) (hMω : 2 * M ≤ ω) (hσ : 0 < σ) (hσθ : σ ≤ θ)
    (hθ : θ < 1) (r : ℝ → ℝ) (hr : ∀ δ > 0, 0 < r δ ∧ r δ ≤ δ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ (u : Space n × ℝ → ℝ),
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        (∀ (x : Space n × ℝ) (δ : ℝ), 0 < δ → Metric.ball x δ ⊆ U →
          ∀ j : ℕ, ∃ a : ℝ, ∀ᵐ z ∂volume.restrict (Metric.ball x (r δ * σ ^ j)),
            a ≤ u z ∧ u z ≤ a + ω * θ ^ j) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
          ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  classical
  have hθ₀ := hσ.trans_le hσθ
  have hσ₁ := hσθ.trans_lt hθ
  let α := Real.log θ / Real.log σ
  have hlogσ := Real.log_neg hσ hσ₁
  have hα : 0 < α := div_pos_of_neg_of_neg (Real.log_neg hθ₀ hθ) hlogσ
  have hα₁ : α ≤ 1 := by
    apply (div_le_iff_of_neg hlogσ).mpr
    simpa only [one_mul] using Real.log_le_log hσ hσθ
  have hpower : σ ^ α = θ := by
    rw [Real.rpow_def_of_pos hσ]
    have hlog : Real.log σ * α = Real.log θ := by
      dsimp only [α]
      field_simp [hlogσ.ne]
    rw [hlog, Real.exp_log hθ₀]
  obtain ⟨δK, hδK, hKδ⟩ := hK.exists_thickening_subset_open hU hKU
  have hRK := (hr δK hδK).1
  let C := ω * ((r δK * σ) ^ α)⁻¹
  refine ⟨α, C, hα, hα₁, mul_pos hω
    (inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hRK hσ) _)), ?_⟩
  intro u hub hinterval
  have hlocal (x : U) : ∃ δ > 0, Metric.ball (x : Space n × ℝ) δ ⊆ U :=
    Metric.isOpen_iff.mp hU x x.property
  choose δ hδ hδsub using hlocal
  let B (x : U) (j : ℕ) := Metric.ball (x : Space n × ℝ) (r (δ x) * σ ^ j)
  obtain ⟨v, hv, hvae⟩ := Regularity.exists_continuous_representative_of_ae_interval_bounds
    U hU B (fun _ _ => Metric.isOpen_ball)
    (fun x j => Metric.mem_ball_self (mul_pos (hr (δ x) (hδ x)).1 (pow_pos hσ j)))
    (fun _ j => ω * θ ^ j)
    (fun _ => by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ).const_mul ω)
    u (fun x j => by
      obtain ⟨a, ha⟩ := hinterval x (δ x) (hδ x) (hδsub x) j
      exact ⟨a, a + ω * θ ^ j, add_sub_cancel_left _ _, ha⟩)
  have hbound := pointwise_interval hU Subset.rfl hv hvae (hub.mono fun _ hz => abs_le.mp hz)
  refine ⟨v, hv, hvae, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hα.ne']
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have hw : |v x - v y| / ω ≤ ((r δK * σ) ^ α)⁻¹ * dist x y ^ α := by
    apply oscillation_le_rpow hdist hRK hσ hσ₁ hα hpower
    · rw [div_le_iff₀ hω, one_mul, abs_le]
      have hxb := hbound x (hKU hx)
      have hyb := hbound y (hKU hy)
      constructor <;> linarith only [hxb.1, hxb.2, hyb.1, hyb.2, hMω]
    · intro j hd
      let S := Metric.ball x (r δK * σ ^ j)
      have h0 : Metric.ball x δK ⊆ U := (Metric.ball_subset_thickening hx δK).trans hKδ
      have hS : S ⊆ U :=
        (Metric.ball_subset_ball
          ((mul_le_of_le_one_right hRK.le (pow_le_one₀ hσ.le hσ₁.le)).trans
            (hr δK hδK).2)).trans h0
      obtain ⟨a, ha⟩ := hinterval x δK hδK h0 j
      have hp := pointwise_interval Metric.isOpen_ball hS hv hvae ha
      have hxb := hp x (Metric.mem_ball_self (mul_pos hRK (pow_pos hσ j)))
      have hyb := hp y (Metric.mem_ball.mpr (by rwa [dist_comm]))
      rw [div_le_iff₀ hω, abs_le]
      rw [mul_comm (θ ^ j) ω]
      constructor <;> linarith only [hxb.1, hxb.2, hyb.1, hyb.2]
  exact (div_le_iff₀ hω).mp hw |>.trans_eq (by dsimp only [C]; ring)

/-- Shrink the metric cube and its time interval so that both fit in the
terminal region of the oscillation contraction. -/
private theorem exists_contraction_scale (p : Exponent) {β : ℝ} (θ : ℝ) (hβ : 0 < β) :
    ∃ σ > 0, σ ≤ 1/8 ∧ θ^(2-p.val)*σ^p.val < β := by
  let f (s : ℝ) := θ^(2-p.val)*s^p.val
  have hc : Continuous f := (Real.continuous_rpow_const p.pos.le).const_mul _
  have hev : ∀ᶠ s in 𝓝 0, f s < β := hc.continuousAt
    (gt_mem_nhds (by simpa only [f, Real.zero_rpow p.pos.ne', mul_zero] using hβ))
  obtain ⟨ε,hε,hfit⟩ := Metric.eventually_nhds_iff.mp hev
  let σ : ℝ := min (1/8) (ε/2)
  have hσ : 0 < σ := lt_min (by norm_num) (half_pos hε)
  have hσd : dist σ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  exact ⟨σ,hσ,min_le_left _ _,hfit hσd⟩

private theorem cube_eq_metric_ball {n : ℕ} (a : ℝ) (x : Space n) (ha : 0 < a) :
    Continuity.cube a x = Metric.ball x a := by
  ext y
  show (∀ i, |y i - x i| < a) ↔ dist y x < a
  rw [dist_eq_norm, pi_norm_lt_iff ha]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- A fixed-top contraction gives a uniform compact modulus. At each scale
choose a top so that the requested center lies in the middle of that scale's
time interval. -/
private theorem compact_modulus_of_contraction {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    {κ β θ : ℝ} (hκ : 0 < κ) (hβ : β ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1)
    (hcontract : Continuity.Internal.ContractionEstimate n p ν Λ κ β θ)
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) (M : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ), PParabolic.Coefficient.IsWeakSolution p A U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
          ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  classical
  obtain ⟨σ,hσ,hσ₁,hclock⟩ := exists_contraction_scale p θ hβ.1
  let q := θ^(2-p.val)*σ^p.val
  have hq : 0 < q := mul_pos (Real.rpow_pos_of_pos hθ.1 _) (Real.rpow_pos_of_pos hσ _)
  have hq₁ : q < 1 := hclock.trans hβ.2
  let τ := min σ (min q θ)
  have hτ : 0 < τ := lt_min hσ (lt_min hq hθ.1)
  have hτσ : τ ≤ σ := min_le_left _ _
  have hτq : τ ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hτθ : τ ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
  let ω : ℝ := max 1 (2 * M)
  have hω : 0 < ω := zero_lt_one.trans_le (le_max_left _ _)
  have hMω : 2 * M ≤ ω := le_max_right _ _
  let H₀ (R : ℝ) := κ * ω ^ (2 - p.val) * R ^ p.val
  have hH₀ (R : ℝ) (hR : 0 < R) : 0 < H₀ R :=
    mul_pos (mul_pos hκ (Real.rpow_pos_of_pos hω _)) (Real.rpow_pos_of_pos hR _)
  have hRadius (δ : ℝ) (hδ : 0 < δ) :
      ∃ R : ℝ, 0 < R ∧ 16 * R < δ ∧ H₀ R < δ := by
    have hc : Continuous (fun R : ℝ => max (16 * R) (H₀ R)) :=
      (continuous_const.mul continuous_id).max
        ((Real.continuous_rpow_const p.pos.le).const_mul _)
    have hlim : ∀ᶠ R : ℝ in 𝓝 0, max (16 * R) (H₀ R) < δ :=
      hc.continuousAt (gt_mem_nhds (by simpa [H₀, Real.zero_rpow p.pos.ne'] using hδ))
    obtain ⟨ε, hε, hεroom⟩ := Metric.eventually_nhds_iff.mp hlim
    have hlt : dist (ε / 2) 0 < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)] using half_lt_self hε
    have hfit := max_lt_iff.mp (hεroom hlt)
    exact ⟨ε / 2, half_pos hε, hfit.1, hfit.2⟩
  choose R hR hspace htime using hRadius
  let r (δ : ℝ) := if hδ : 0 < δ then min (16 * R δ hδ) (H₀ (R δ hδ) / 2) else 0
  have hr (δ : ℝ) (hδ : 0 < δ) : 0 < r δ ∧ r δ ≤ δ := by
    simp only [r, dif_pos hδ]
    exact ⟨lt_min (mul_pos (by norm_num) (hR δ hδ)) (half_pos (hH₀ _ (hR δ hδ))),
      (min_le_left _ _).trans (hspace δ hδ).le⟩
  obtain ⟨α,C,hα,hα₁,hC,hcompact⟩ :=
    compact_modulus_of_ae_ball_bounds U hU K hK hKU M ω τ θ hω hMω hτ hτθ hθ.2 r hr
  refine ⟨α,C,hα,hα₁,hC,?_⟩
  intro A hA u hu hbound
  obtain ⟨G,hG⟩ := hu
  apply hcompact u hbound
  intro x δ hδ hx j
  let R₀ := R δ hδ
  let Rj (i : ℕ) := σ^i * R₀
  let ωj (i : ℕ) := θ^i * ω
  let H (i : ℕ) := H₀ R₀ * q^i
  let e := x.2 + H j / 2
  let S (i : ℕ) := Continuity.cube (16 * Rj i) x.1 ×ˢ Ioo (e-H i) e
  have hRp (i : ℕ) : 0 < Rj i := mul_pos (pow_pos hσ _) (hR δ hδ)
  have hωp (i : ℕ) : 0 < ωj i := mul_pos (pow_pos hθ.1 _) hω
  have hHp (i : ℕ) : 0 < H i := mul_pos (hH₀ R₀ (hR δ hδ)) (pow_pos hq _)
  have hHle (i : ℕ) : H i ≤ H₀ R₀ :=
    mul_le_of_le_one_right (hH₀ R₀ (hR δ hδ)).le (pow_le_one₀ hq.le hq₁.le)
  have htime_eq (i : ℕ) : κ * (ωj i)^(2-p.val) * (Rj i)^p.val = H i := by
    dsimp only [ωj, Rj, H, H₀, q]
    rw [Real.mul_rpow (pow_nonneg hθ.1.le _) hω.le,
      Real.mul_rpow (pow_nonneg hσ.le _) (hR δ hδ).le, mul_pow,
      ← Real.rpow_natCast_mul hθ.1.le, ← Real.rpow_natCast_mul hσ.le,
      mul_comm (i:ℝ) (2-p.val), mul_comm (i:ℝ) p.val,
      Real.rpow_mul_natCast hθ.1.le, Real.rpow_mul_natCast hσ.le]
    ring
  have hfit (i : ℕ) : closure (Continuity.cube (16*Rj i) x.1) ×ˢ Icc (e-H i) e ⊆ U := by
    intro z hz
    apply hx
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    constructor
    · have heq := cube_eq_metric_ball (16*Rj i) x.1 (mul_pos (by norm_num) (hRp i))
      have hsp : dist z.1 x.1 ≤ 16*Rj i := by
        exact (closure_minimal (fun y hy => (Metric.mem_ball.mp hy).le)
          (isClosed_le (continuous_id.dist continuous_const) continuous_const))
          (by simpa only [heq] using hz.1)
      have hRle : Rj i ≤ R₀ :=
        mul_le_of_le_one_left (hR δ hδ).le (pow_le_one₀ hσ.le (hσ₁.trans (by norm_num)))
      exact (hsp.trans (mul_le_mul_of_nonneg_left hRle (by norm_num))).trans_lt (hspace δ hδ)
    · apply abs_lt.mpr
      have hlo := hz.2.1
      have hhi := hz.2.2
      dsimp only [e] at hlo hhi
      constructor <;> linarith only [hlo,hhi,htime δ hδ,hHle i,hHle j,hHp j]
  have hnest (i : ℕ) : S (i+1) ⊆ Continuity.cube (2*Rj i) x.1 ×ˢ Ioo (e-β*H i) e := by
    apply Set.prod_mono
    · rw [cube_eq_metric_ball _ _ (mul_pos (by norm_num) (hRp _)),
        cube_eq_metric_ball _ _ (mul_pos (by norm_num) (hRp _))]
      apply Metric.ball_subset_ball
      have h : Rj (i+1) = σ * Rj i := by dsimp only [Rj]; rw [pow_succ]; ring
      rw [h, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hσ₁]) (hRp i).le
    · apply Ioo_subset_Ioo_left
      have h : H (i+1) = q * H i := by dsimp only [H]; rw [pow_succ]; ring
      rw [h]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hclock.le (hHp i).le) _
  have hinterval (i : ℕ) : ∃ k : ℝ, ∀ᵐ z ∂volume.restrict (S i), k ≤ u z ∧ u z ≤ k+ωj i := by
    induction i with
    | zero =>
      have hS0 : S 0 ⊆ U := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hfit 0)
      refine ⟨-M, (ae_restrict_of_ae_restrict_of_subset hS0 hbound).mono ?_⟩
      intro z hz
      have ha := abs_le.mp hz
      have heq : ωj 0 = ω := by simp only [ωj,pow_zero,one_mul]
      exact ⟨ha.1, ha.2.trans (by rw [heq]; linarith only [hMω])⟩
    | succ i hi =>
      obtain ⟨k,hk⟩ := hi
      obtain ⟨l,hl⟩ := hcontract A hA U u G hG x.1 e k (Rj i) (ωj i) (hRp i) (hωp i)
        (by simpa only [htime_eq i] using hfit i)
        (by simpa only [htime_eq i] using hk)
      rw [htime_eq i] at hl
      have hw : ωj (i+1) = θ * ωj i := by dsimp only [ωj]; rw [pow_succ]; ring
      exact ⟨l, by rw [hw]; exact ae_restrict_of_ae_restrict_of_subset (hnest i) hl⟩
  obtain ⟨k,hk⟩ := hinterval j
  refine ⟨k, ?_⟩
  have hball : Metric.ball x (r δ * τ^j) ⊆ S j := by
    intro z hz
    have hd := Metric.mem_ball.mp hz
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
    have hs : r δ ≤ 16*R₀ := by simp only [r, dif_pos hδ]; exact min_le_left _ _
    have ht : r δ ≤ H₀ R₀ / 2 := by simp only [r, dif_pos hδ]; exact min_le_right _ _
    refine ⟨?_,?_⟩
    · rw [cube_eq_metric_ball _ _ (mul_pos (by norm_num) (hRp j))]
      apply Metric.mem_ball.mpr
      refine hd.1.trans_le ?_
      calc
        r δ * τ^j ≤ (16*R₀)*σ^j :=
          mul_le_mul hs (pow_le_pow_left₀ hτ.le hτσ _) (pow_nonneg hτ.le _) (by positivity [hR δ hδ])
        _ = 16 * Rj j := by dsimp only [Rj]; ring
    · have hh : r δ * τ^j ≤ H j / 2 := by
        calc
          _ ≤ (H₀ R₀ / 2)*q^j :=
            mul_le_mul ht (pow_le_pow_left₀ hτ.le hτq _) (pow_nonneg hτ.le _)
              (half_pos (hH₀ _ (hR δ hδ))).le
          _ = H j / 2 := by dsimp only [H]; ring
      have hab := abs_lt.mp (hd.2.trans_le hh)
      change e-H j < z.2 ∧ z.2 < e
      dsimp only [e]
      constructor <;> linarith only [hab.1,hab.2]
  simpa only [ωj, mul_comm ω (θ^j)] using ae_restrict_of_ae_restrict_of_subset hball hk

section StructuralPositivity

open PParabolic.Coefficient.Continuity (cube)
open PParabolic.Coefficient.Continuity.Internal
open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineTime scaledGradient)
open Equation.LocalEnergy.Weak (cylinderMeasure)
open FunctionSpaces (spatialMeasure)
open Propagation (deficitGradient)
open Equation.Internal.LocalEnergy.Scaling
  (scaledValue affineTime_preimage_Ioo ae_affineSpaceTime_iff ae_affineTime_iff)
open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCube measureToPointBackwardCylinder measureToPointBackwardNestedCylinder
    measureToPointBackwardLowSet measureToPointBackwardRadius measureToPointBackwardLevel)
open Regularity.Internal.Resolutivity.Regularity (dr86Cube_eq_ball)

-- Use the structural estimates for forward positivity and the receiving time band.
open PParabolic.Coefficient.Harnack (exists_backward_lower_iteration_on_backward)

/-- In dimension at least two and for p < 2, the normalized singular lower bound on the terminal
window supplies the physical positivity estimate for structural weak supersolutions. -/
private theorem singular_positivity {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) : SingularPositivity n p ν Λ (1/2) := by
  obtain ⟨η, δ, ε, hη, hδ, hε, hunit⟩ :=
    PParabolic.Coefficient.Internal.exists_singular_unit_positivity n hn p hp hν hΛ
  exact ⟨η, δ, ε, hη, hδ, hε,
    PParabolic.Coefficient.Internal.UnitPositivityEstimate.to_positivityEstimate hunit⟩

/-- Low-set decay on the upper half of a fixed window when the clock is quadratic. -/
theorem exists_quadratic_window_low_set (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val = 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ (L₀ s S : ℝ), 0 < L₀ → 2*L₀^(2-p.val) ≤ S →
      let D := Metric.ball (0 : Space n) 8
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) s (s+S)
      let W := spaceTimeCylinder D (s+S/2) (s+S)
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        Q ⊆ U → PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo s (s+S)), β*(volume D).toReal ≤
          (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
        volume (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≤ ENNReal.ofReal
          (C*S*(m:ℝ)^(-((p.val-1)/p.val))) := by
  obtain ⟨C₀,hC₀,henergy⟩ := wiener_exists_forward_band_energy_on_log_window n hn p hν hΛ
  let D := Metric.ball (0 : Space n) 8
  let V := (volume D).toReal
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hDf
  let H := 16*(1+β⁻¹)*(n:ℝ)
  let E := 2*C₀/V
  let K := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let C₁ := (V/2)*K^((p.val-1)/p.val)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁,K]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro m hm L₀ s S hL₀ hLS D' Q W U A _ u G hQU hu hnon hfrac
  have hS : 0 < S := (mul_pos (by norm_num) (Real.rpow_pos_of_pos hL₀ _)).trans_le hLS
  have hDcl : closure D ⊆ Metric.ball (0 : Space n) 16 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hDW : W ⊆ Q := Set.prod_mono (subset_closure.trans hDcl)
    (Ioo_subset_Ioo_left (by linarith : s ≤ s+S/2))
  have hraw := (hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (hDW.trans hQU)).1.rawEnergy
  have hnonW := ae_mono (Measure.restrict_mono hDW le_rfl) hnon
  have hvol : (volume.restrict W).real univ = V*S/2 := by
    change (volume.restrict (spaceTimeCylinder D (s+S/2) (s+S))).real univ = _
    rw [← show cylinderMeasure D (s+S/2) (s+S) = volume.restrict (spaceTimeCylinder D (s+S/2) (s+S))
      from Measure.prod_restrict _ _]
    rw [Measure.real, Regularity.Internal.dr64_cylinderMeasure_univ_export,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ (s+S)-(s+S/2))]
    change V*((s+S)-(s+S/2)) = _
    ring
  have hEb (j : ℕ) (_hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖deficitGradient l u G z‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖deficitGradient l u G z‖^p.val) ≤ C₀*l^p.val*S := by
    let l := L₀/(2:ℝ)^j
    have hl : 0 < l := by dsimp only [l]; positivity
    have hlL : l ≤ L₀ := div_le_self hL₀.le (one_le_pow₀ (by norm_num))
    have ht : l^(2-p.val) ≤ S :=
      (Real.rpow_le_rpow hl.le hlL (sub_nonneg.mpr hp.le)).trans
        ((le_mul_of_one_le_left (Real.rpow_nonneg hL₀.le _) (by norm_num : (1:ℝ) ≤ 2)).trans hLS)
    have hpow : l^2 = l^p.val*l^(2-p.val) := by
      rw [← Real.rpow_add hl, show p.val+(2-p.val) = 2 by ring, Real.rpow_two]
    exact henergy s S l hS hl (hpow ▸ mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hl.le _))
      U A u G hQU hu hnon
  have hSlice (j : ℕ) (_hj : j < m) :
      let l := L₀/(2:ℝ)^j
      ∀ᵐ t ∂volume.restrict (Ioo (s+S/2) (s+S)),
        (l/2)*(spatialMeasure D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤
          H * ∫ x in {x | L₀/(2:ℝ)^(j+1) ≤ u (x,t) ∧ u (x,t) < l}, ‖G (x,t)‖ ∂spatialMeasure D := by
    let l := L₀/(2:ℝ)^j
    have hl : 0 < l := by dsimp only [l]; positivity
    have hlL : l ≤ L₀ := div_le_self hL₀.le (one_le_pow₀ (by norm_num))
    have hhalf : L₀/(2:ℝ)^(j+1) = l/2 := by rw [pow_succ, ← div_div]
    obtain ⟨b,_,hb,huni⟩ := wiener_exists_log_window_exhaustion s hS
    rw [← huni, ae_restrict_iUnion_iff]
    intro i
    have htSub : Icc (s+S/2) (b i) ⊆ Ioo s (s+S) := fun t ht =>
      ⟨(by linarith : s < s+S/2).trans_le ht.1, ht.2.trans_lt (hb i).2⟩
    have hloc : closure D ×ˢ Icc (s+S/2) (b i) ⊆ U := (Set.prod_mono hDcl htSub).trans hQU
    let : IsFiniteMeasure (volume.restrict (Ioo (S/8) (b i))) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hEn := hu.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      (s+S/2) (b i) (hb i).1 hloc
    have hfrac' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (by linarith : s ≤ s+S/2)
      (hb i).2.le) le_rfl) hfrac
    filter_upwards [wiener_strict_slice_band_bound_radius_eight hn hl hlL hβ hβ1 hEn hfrac',
      Analysis.Internal.ae_memLp_sections p hEn.gradient_memLp] with t ht htG
    change (l/2)*(volume.restrict D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤ _
    rw [hhalf]
    have hLow : (volume.restrict D).real {x | u (x,t) < l/2} ≤
        (volume.restrict D).real {x | u (x,t) ≤ l/2} :=
      measureReal_mono (fun x (hx : u (x,t) < l/2) => hx.le) (measure_ne_top _ _)
    refine (mul_le_mul_of_nonneg_left hLow (by positivity)).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (htG.norm.integrable p.q_one_lt.le).integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun x (hx : l/2 < u (x,t) ∧ u (x,t) < l) => ⟨hx.1.le,hx.2⟩)) hH.le
  have hmass (j : ℕ) (hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖if u z < l then -G z else 0‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖if u z < l then -G z else 0‖^p.val) ≤
          E*l^p.val*(volume.restrict W).real univ := by
    let l := L₀/(2:ℝ)^j
    obtain ⟨hi,hb⟩ := hEb j hj
    refine ⟨hi, hb.trans_eq ?_⟩
    rw [hvol]
    dsimp only [E]
    field_simp [hV.ne']
  have hlow := Regularity.Internal.Resolutivity.Regularity.dr87_complete
    (by omega : 1 ≤ n) p (0 : Space n) 8 (s+S/2) (s+S) L₀ H E
    (by norm_num) (by linarith) hL₀ hH hE m (by omega) u G hraw hnonW hSlice hmass
  change (volume.restrict W).real (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≤
    (K/(m:ℝ))^((p.val-1)/p.val) * (volume.restrict W).real univ at hlow
  have hWm : MeasurableSet W := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  rw [Measure.real, Measure.restrict_apply' hWm, inter_eq_left.mpr inter_subset_left, hvol] at hlow
  have hfin : volume (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≠ ⊤ :=
    ne_top_of_le_ne_top (Metric.isBounded_ball.prod
      (Metric.isBounded_Ioo (s+S/2) (s+S))).measure_lt_top.ne (measure_mono inter_subset_left)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal (hlow.trans_eq ?_)
  rw [Real.div_rpow (by dsimp only [K]; positivity) (Nat.cast_nonneg m),
    Real.rpow_neg (Nat.cast_nonneg m)]
  dsimp only [C₁]
  ring

/-- A positive time dilation preserves the quadratic growth constants up to its time factor,
independently of the normalization of the solution height. -/
theorem quadratic_affine_supersolution {n : ℕ} {p : Exponent} (hp : p.val = 2)
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G) {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ∃ B : StructureOperator n, IsPStructure p (s*ν) (s*Λ) B ∧
      PParabolic.Coefficient.IsWeakSupersolutionWith p B (affineSpaceTime 0 0 1 s ⁻¹' U)
        (scaledValue 0 0 1 s q u) (scaledGradient 0 0 1 s q G) := by
  let z₀ : Space n × ℝ := (0,0)
  let B := positiveTimedAffineOperator p A z₀ 1 q s one_pos hq hs
  have hm : positiveAffineTimeMultiplier p 1 q s one_pos hq hs = s := by
    change s / (q^(2-p.val)*(1:ℝ)^p.val) = s
    simp [hp]
  have hB : IsPStructure p (s*ν) (s*Λ) B := by
    simpa only [hm] using isPStructure_timedAffineOperator (p := p) (A := A)
      (ν := ν) (Λ := Λ) z₀ one_pos hq hs
  have hz : positiveAffineSource z₀ 1 q s (0 : Space n × ℝ → ℝ) one_pos hq hs = 0 := by
    funext z
    exact mul_zero _
  refine ⟨B,hB,?_⟩
  simpa only [hz] using (isWeakSupersolutionWith_affine_iff
    (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ one_pos hq hs).mpr hu

/-- Uniform structural constants under bounded changes of the clock. -/
private theorem structure_of_bounds {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {ν Λ ν' Λ' : ℝ} (h : IsPStructure p ν Λ A) (hν : 0 < ν') (hνle : ν' ≤ ν)
    (hΛle : Λ ≤ Λ') : IsPStructure p ν' Λ' A where
  ν_pos := hν
  Λ_pos := h.Λ_pos.trans_le hΛle
  measurable := h.measurable
  continuous := h.continuous
  coercive := h.coercive.mono fun _ hz ξ =>
    (mul_le_mul_of_nonneg_right hνle (by positivity)).trans (hz ξ)
  growth := h.growth.mono fun _ hz ξ =>
    (hz ξ).trans (mul_le_mul_of_nonneg_right hΛle (by positivity))
  strictMono := h.strictMono
  odd := h.odd

/-- Pull a space-time a.e. statement through a dilation of the time coordinate. -/
private theorem ae_quadratic_time_scale {n : ℕ} {s : ℝ} (hs : 0 < s)
    (D : Set (Space n)) (a b : ℝ) (P : Space n × ℝ → Prop) :
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a b), P (affineSpaceTime 0 0 1 s z)) ↔
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D (s*a) (s*b)), P z := by
  simp only [spaceTimeCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have h := ae_affineSpaceTime_iff (0 : Space n) 0 one_pos hs D (Ioo (s*a) (s*b)) P
  rw [PParabolic.Coefficient.Internal.affine_timeOnly_zero, preimage_id,
    ← zero_add (s*a), ← zero_add (s*b),
    affineTime_preimage_Ioo 0 hs] at h
  simpa only [zero_add] using h

/-- For the quadratic clock, the persistent donor gives a uniform floor on the latter
half of its forward window. Dilate each backward window to length sixty-four. -/
private theorem exists_quadratic_unit_positivity (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val = 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ η δ : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧
      UnitPositivityEstimate n p ν Λ (1/2) η δ (1/2) := by
  classical
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨δ,L,γ,hδ,hδ₁,hL,hγ,hγ₁,hDonor⟩ :=
    wiener_exists_donor_persistence_of_right_l1_trace_all_exponents n hn p hν hΛ
      (1/2) (by norm_num) (by norm_num)
  let ν' := δ/256*ν
  let Λ' := δ/128*Λ
  have hν' : 0 < ν' := by dsimp [ν']; positivity
  have hΛ' : 0 < Λ' := by dsimp [Λ']; positivity
  let D (r : ℝ) := cube (n := n) r 0
  have hball {r : ℝ} (hr : 0 < r) : D r = Metric.ball (0 : Space n) r :=
    dr86Cube_eq_ball hn₁ hr _
  have hVfin (r : ℝ) (hr : 0 < r) : volume (D r) ≠ ⊤ := by
    rw [hball hr]
    exact Metric.isBounded_ball.measure_lt_top.ne
  have hVol (r : ℝ) (hr : 0 < r) : 0 < volume.real (D r) := by
    rw [measureReal_def, hball hr]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hsub {r R : ℝ} (hr : r ≤ R) : D r ⊆ D R := fun x hx i => (hx i).trans_le hr
  have hball1 := hball (r := 1) one_pos
  have hball4 := hball (r := 4) (by norm_num)
  have hball8 := hball (r := 8) (by norm_num)
  have hball16 := hball (r := 16) (by norm_num)
  let γ' := γ * volume.real (D 4) / volume.real (D 8)
  have hγ' : 0 < γ' := div_pos (mul_pos hγ (hVol 4 (by norm_num))) (hVol 8 (by norm_num))
  have hγ'₁ : γ' ≤ 1 := (div_le_one (hVol 8 (by norm_num))).mpr
    ((mul_le_of_le_one_left (hVol 4 (by norm_num)).le (hγ₁.trans (by norm_num))).trans
      (measureReal_mono (hsub (by norm_num)) (hVfin 8 (by norm_num))))
  obtain ⟨C,hC,hLow⟩ := exists_quadratic_window_low_set n hn p hp hν' hΛ' γ' hγ' hγ'₁
  obtain ⟨β,hβ,_,hFloor⟩ := exists_backward_lower_iteration_on_backward n hn p hν' hΛ'
    (1/2) 1 (by norm_num) (by norm_num) one_pos
  let q := (p.val-1)/p.val
  have hq : 0 < q := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hlimit : Tendsto (fun j : ℕ => (j:ℝ)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ j : ℕ in atTop, (j:ℝ)^(-q) < β * volume.real (D 8)/(2*C) :=
    hlimit.eventually (gt_mem_nhds (div_pos (mul_pos hβ (hVol 8 (by norm_num))) (by positivity)))
  obtain ⟨J,hJ,hsmall⟩ := ((eventually_ge_atTop (1:ℕ)).and hbound).exists
  have hsmall' : C*128*(J:ℝ)^(-q) ≤ β * (volume.real (D 8) * 64) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hsmall
    linarith only [hh]
  let L₀ := min L 1
  let k := L₀/(2:ℝ)^J
  let η := k/2
  have hL₀ : 0 < L₀ := lt_min hL one_pos
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : k ≤ 1 := (div_le_self hL₀.le (one_le_pow₀ (by norm_num))).trans (min_le_right _ _)
  have hη : η ∈ Ioo 0 1 := ⟨by dsimp [η]; positivity, by dsimp [η]; linarith⟩
  refine ⟨η,δ,hη,⟨hδ,hδ₁⟩,?_⟩
  intro A hA U u G hu hroom hnon hint htrace hmeasure
  let : IsPStructure p ν Λ A := hA
  have hroom1 : closure (D 1) ×ˢ Icc 0 δ ⊆ U :=
    (Set.prod_mono (closure_mono (hsub (by norm_num))) Subset.rfl).trans hroom
  have hnon1 : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 1) 0 δ), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono (hsub (by norm_num)) Subset.rfl) le_rfl) hnon
  have hmeasure' : ENNReal.ofReal (1/2) * volume (D 1) ≤
      (volume.restrict (D 1)) {x | 1 ≤ u (x,0)} := by
    have hD₁ : MeasurableSet (D 1) := hball1 ▸ Metric.isOpen_ball.measurableSet
    rw [Measure.restrict_apply' hD₁, inter_comm]
    have hfin : volume (D 1 ∩ {x | 1 ≤ u (x,0)}) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left (hVfin 1 one_pos)
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal (hVfin 1 one_pos),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2:ℝ))]
    exact ENNReal.ofReal_le_ofReal hmeasure
  have hdonor : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      ENNReal.ofReal γ * volume (D 4) ≤ volume {x ∈ D 4 | L < u (x,t)} := by
    change RawRightTrace (D 1) 0 u at htrace
    change Integrable (fun x => u (x,0)) (volume.restrict (D 1)) at hint
    rw [hball1] at hroom1 hnon1 hint htrace hmeasure'
    simpa only [hball4, Real.one_rpow, mul_one, zero_add] using
      hDonor 1 0 one_pos U A u G (fun x => u (x,0))
        (by simpa only [Real.one_rpow, mul_one, zero_add] using hroom1) hu
        (by simpa only [Real.one_rpow, mul_one, zero_add] using hnon1) hint htrace hmeasure'
  have hDensity : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      γ' * (volume (D 8)).toReal ≤ (volume {x ∈ D 8 | L₀ < u (x,t)}).toReal := by
    filter_upwards [hdonor] with t ht
    have hset : {x ∈ D 4 | L < u (x,t)} ⊆ {x ∈ D 8 | L₀ < u (x,t)} :=
      fun x hx => ⟨hsub (by norm_num) hx.1, (min_le_left L 1).trans_lt hx.2⟩
    have hfin : volume {x ∈ D 8 | L₀ < u (x,t)} ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ hx => hx.1) (hVfin 8 (by norm_num))
    have hh := ENNReal.toReal_mono hfin (ht.trans (measure_mono hset))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le] at hh
    simpa only [γ', ← measureReal_def, div_mul_cancel₀ _ (hVol 8 (by norm_num)).ne'] using hh
  have hWindow (T : ℝ) (hT : T ∈ Icc (δ/2) δ) :
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 2) (T-36*(T/128)) T), η ≤ u z := by
    let s := T/128
    have hs : 0 < s := by dsimp [s]; linarith [hT.1]
    have hsT : s*128 = T := by dsimp [s]; ring
    let Φ := affineSpaceTime (0 : Space n) 0 1 s
    let V := Φ ⁻¹' U
    have hΦ (z : Space n × ℝ) : Φ z = (z.1,s*z.2) := by
      simp [Φ, affineSpaceTime, affineSpace, affineTime]
    let w := scaledValue (0 : Space n) 0 1 s 1 u
    let wG := scaledGradient (0 : Space n) 0 1 s 1 G
    have hw (z : Space n × ℝ) : w z = u (Φ z) := by
      simp [w, Φ, scaledValue, affineSpaceTime, affineSpace, affineTime]
    have hWeak {B : StructureOperator n} (hB : IsPStructure p (s*ν) (s*Λ) B) :
        IsPStructure p ν' Λ' B :=
      structure_of_bounds hB hν'
        (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith [hT.1]) hν.le)
        (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith [hT.2]) hΛ.le)
    obtain ⟨B,hB,hwWeak⟩ := quadratic_affine_supersolution hp (ν := ν) (Λ := Λ) hu one_pos hs
    let : IsPStructure p ν' Λ' B := hWeak hB
    have hRoomV : closure (D 16) ×ˢ Icc 0 (128:ℝ) ⊆ V := by
      rintro z ⟨hz,ht⟩
      change Φ z ∈ U
      rw [hΦ]
      apply hroom
      refine ⟨hz,mul_nonneg hs.le ht.1,?_⟩
      exact ((mul_le_mul_of_nonneg_left ht.2 hs.le).trans_eq hsT).trans hT.2
    have hnonT : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 16) 0 T), 0 ≤ u z :=
      ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hT.2)) hnon
    have hnonW : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 16) 0 128), 0 ≤ w z := by
      have hh := (ae_quadratic_time_scale hs (D 16) 0 128 (fun z => 0 ≤ u z)).mpr
        (by simpa only [mul_zero,hsT] using hnonT)
      filter_upwards [hh] with z hz
      rw [hw]
      exact hz
    have hdenW : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 128),
        γ' * (volume (D 8)).toReal ≤ (volume {x ∈ D 8 | L₀ < w (x,t)}).toReal := by
      have hdenT := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right hT.2) hDensity
      have hh := (ae_affineTime_iff 0 hs (Ioo 0 T) (fun t =>
        γ' * (volume (D 8)).toReal ≤ (volume {x ∈ D 8 | L₀ < u (x,t)}).toReal)).mpr hdenT
      have ht : affineTime 0 s ⁻¹' Ioo 0 T = Ioo 0 128 := by
        simpa only [mul_zero,zero_add,hsT] using affineTime_preimage_Ioo 0 hs 0 128
      rw [ht] at hh
      simpa only [hw,hΦ,affineTime,zero_add] using hh
    have hW : spaceTimeCylinder (D 16) 0 128 ⊆ V :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hRoomV
    have hBad := hLow J hJ L₀ 0 128 hL₀ (by norm_num [hp])
      V B w wG (by simpa only [zero_add, ← hball16] using hW) hwWeak
      (by simpa only [zero_add, ← hball16] using hnonW)
      (by simpa only [zero_add, ← hball8] using hdenW)
    have hBad128 : volume (spaceTimeCylinder (D 8) 64 128 ∩ {z | w z < k}) ≤
        ENNReal.ofReal (C * 128 * (J:ℝ)^(-q)) := by
      simpa only [← hball8,k,q,zero_add,show (128:ℝ)/2 = 64 by norm_num] using hBad
    have hV64 : volume (spaceTimeCylinder (D 8) 64 128) =
        ENNReal.ofReal (volume.real (D 8) * 64) := by
      rw [spaceTimeCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        show (128:ℝ)-64 = 64 by norm_num, measureReal_def,
        ENNReal.ofReal_mul (p := (volume (D 8)).toReal) (q := 64) ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hVfin 8 (by norm_num))]
    have hBad' : volume (spaceTimeCylinder (D 8) 64 128 ∩ {z | w z < k}) ≤
        ENNReal.ofReal β * volume (spaceTimeCylinder (D 8) 64 128) := by
      rw [hV64, ← ENNReal.ofReal_mul hβ.le]
      exact hBad128.trans (ENNReal.ofReal_le_ofReal hsmall')
    obtain ⟨Bₖ,hBₖ,hvWeak⟩ := quadratic_affine_supersolution hp (ν := ν) (Λ := Λ) hu hk hs
    let : IsPStructure p ν' Λ' Bₖ := hWeak hBₖ
    let v := scaledValue (0 : Space n) 0 1 s k u
    let vG := scaledGradient (0 : Space n) 0 1 s k G
    have hv (z : Space n × ℝ) : v z = k⁻¹ * w z := by rw [hw]; rfl
    have hQ : measureToPointBackwardCylinder (0 : Space n) 128 8 p =
        spaceTimeCylinder (D 8) 64 128 := by
      change D 8 ×ˢ Ioo (128-(8:ℝ)^p.val) 128 = _
      rw [hp,Real.rpow_two]
      norm_num [spaceTimeCylinder]
    have hN : measureToPointBackwardNestedCylinder (0 : Space n) 128 8 p 0 =
        spaceTimeCylinder (D 8) 64 128 := by
      rw [← hQ]
      norm_num [measureToPointBackwardNestedCylinder,measureToPointBackwardRadius,
        measureToPointBackwardCylinder]
    have hcl : closure (measureToPointBackwardCylinder (0 : Space n) 128 8 p) ⊆ V := by
      rw [hQ,spaceTimeCylinder,closure_prod_eq,closure_Ioo (by norm_num : (64:ℝ) ≠ 128)]
      exact (Set.prod_mono (closure_mono (hsub (by norm_num)))
        (Icc_subset_Icc_left (by norm_num))).trans hRoomV
    have hvnon : ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder (0 : Space n) 128 8 p),
        0 ≤ v z := by
      rw [hQ]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono (hsub (by norm_num)) (Ioo_subset_Ioo_left (by norm_num)))
        hnonW] with z hz
      rw [hv]
      exact mul_nonneg (inv_nonneg.mpr hk.le) hz
    have hvbad : measureToPointBackwardLowSet (0 : Space n) 128 8 p v 0 1 (1/2) 0 =
        spaceTimeCylinder (D 8) 64 128 ∩ {z | w z < k} := by
      have hlevel : measureToPointBackwardLevel 0 1 (1/2) 0 = 1 := by
        norm_num [measureToPointBackwardLevel]
      ext z
      simp only [measureToPointBackwardLowSet,hN,hlevel,mem_ofPred_eq,mem_inter_iff,hv]
      rw [← div_eq_inv_mul, div_lt_iff₀ hk, one_mul]
    have hres := hFloor Bₖ V hvWeak.1.isOpen 0 128 8 0 (by norm_num) hcl v vG hvWeak hvnon
      (by rw [hN,hvbad]; exact hBad')
    have hresSub : spaceTimeCylinder (D 2) (128-36) 128 ⊆
        measureToPointBackwardCylinder (0 : Space n) 128 (3*8/4) p := by
      change D 2 ×ˢ Ioo (128-36:ℝ) 128 ⊆ D (3*8/4) ×ˢ Ioo (128-(3*8/4:ℝ)^p.val) 128
      rw [hp,Real.rpow_two,show (3*8/4:ℝ)^2 = 36 by norm_num]
      exact Set.prod_mono (hsub (by norm_num)) Subset.rfl
    have hresW : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 2) (128-36) 128), η ≤ u (Φ z) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hresSub hres] with z hz
      simp only [zero_add, mul_one, hv, ← div_eq_inv_mul] at hz
      have h := (le_div_iff₀ hk).mp hz
      rw [← hw]
      simpa only [η, div_eq_mul_inv, mul_comm k, one_mul] using h
    have hh := (ae_quadratic_time_scale hs (D 2) (128-36) 128 (fun z => η ≤ u z)).mp hresW
    rw [mul_sub,hsT,mul_comm s 36] at hh
    exact hh
  let S := spaceTimeCylinder (D 2) (δ/2) δ
  let W (T : Icc (δ/2) δ) := spaceTimeCylinder (D 2) (T.1-36*(T.1/128)) T.1
  have hD2 : IsOpen (D 2) := hball (r := 2) (by norm_num) ▸ Metric.isOpen_ball
  have hCover : S ⊆ ⋃ T, W T := by
    intro z hz
    let T := min δ (z.2+δ/16)
    have hT : T ∈ Icc (δ/2) δ := ⟨le_min (by linarith [hz.2.1]) (by linarith [hz.2.1]),
      min_le_left _ _⟩
    refine mem_iUnion.mpr ⟨⟨T,hT⟩,hz.1,?_,lt_min hz.2.2 (by linarith)⟩
    change T-36*(T/128) < z.2
    have hv := hT.1
    have hTle : T ≤ z.2+δ/16 := min_le_right _ _
    linarith
  obtain ⟨I,hI,hIU⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    W (fun _ => hD2.prod isOpen_Ioo) hCover
  rw [show (1/2:ℝ)*δ = δ/2 by ring]
  change ∀ᵐ z ∂volume.restrict S, η ≤ u z
  refine ae_restrict_of_ae_restrict_of_subset hIU ?_
  exact (ae_restrict_biUnion_iff W hI _).mpr fun T _ => hWindow T.1 T.2

/-- The unit receiver gives the physical positivity estimate at the quadratic clock. -/
private theorem quadratic_positivity {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : p.val = 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) : QuadraticPositivity n p ν Λ (1/2) := by
  obtain ⟨η,δ,hη,hδ,hunit⟩ := exists_quadratic_unit_positivity n hn p hp hν hΛ
  exact ⟨η,δ,hη,hδ,
    PParabolic.Coefficient.Internal.UnitPositivityEstimate.to_positivityEstimate hunit⟩

end StructuralPositivity

/-- The structural contractions give the compact interior Hölder modulus in dimensions at least two. -/
private theorem bounded_homogeneous_interior_modulus_of_two_le {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (hν : 0 < ν) (hΛ : 0 < Λ) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) (M : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ), PParabolic.Coefficient.IsWeakSolution p A U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
          ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  by_cases hp : 2 < p.val
  · obtain ⟨κ,β,θ,hκ,hβ,hθ,hcontract,_⟩ :=
      PParabolic.Coefficient.Continuity.exists_degenerate_contraction n hn p hp hν hΛ
    exact compact_modulus_of_contraction p ν Λ hκ hβ hθ hcontract U hU K hK hKU M
  let providers : Continuity.Internal.PositivityProviders n p ν Λ (1/2) := {
    degenerate := fun h => (hp h).elim
    quadratic := fun h => quadratic_positivity hn p h hν hΛ
    singular := fun h => singular_positivity hn p h hν hΛ }
  obtain ⟨κ,β,θ,hκ,hβ,hθ,hcontract⟩ :=
    Continuity.Internal.exists_contraction_of_providers (by omega) providers
  exact compact_modulus_of_contraction p ν Λ hκ hβ hθ hcontract U hU K hK hKU M

/-! The dimension reduction uses the interval product with a solution that is constant in
the added spatial direction. -/

/-- Projection from the two-dimensional extension onto the physical space-time variables. -/
def intervalProjection (z : Space 2 × ℝ) : Space 1 × ℝ :=
  (fun _ => z.1 0, z.2)

def intervalSection (s : ℝ) (z : Space 1 × ℝ) : Space 2 × ℝ :=
  (Fin.cases (z.1 0) (fun _ => s), z.2)

theorem intervalProjection_section (s : ℝ) (z : Space 1 × ℝ) :
    intervalProjection (intervalSection s z) = z := by
  apply Prod.ext
  · funext i
    fin_cases i
    rfl
  · rfl

private theorem interval_section_isometry (s : ℝ) : Isometry (intervalSection s) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [Prod.dist_eq, Prod.dist_eq]
  congr 1
  rw [dist_eq_norm, dist_eq_norm]
  have h₀ : ‖z.1 - w.1‖ = ‖z.1 0 - w.1 0‖ := by
    have hh : z.1 - w.1 = fun _ : Fin 1 => z.1 0 - w.1 0 := by
      funext i
      fin_cases i
      rfl
    rw [hh, pi_norm_const]
  rw [h₀]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    intro i
    fin_cases i
    · exact le_rfl
    · change ‖s - s‖ ≤ _
      rw [sub_self, norm_zero]
      exact norm_nonneg _
  · exact norm_le_pi_norm ((intervalSection s z).1 - (intervalSection s w).1) (0 : Fin 2)

private theorem continuous_interval_sections :
    Continuous (fun q : ℝ × (Space 1 × ℝ) => intervalSection q.1 q.2) := by
  apply Continuous.prodMk _ (continuous_snd.snd)
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : ℝ × (Space 1 × ℝ) => q.2.1 0)
    exact (continuous_apply 0).comp continuous_snd.fst
  · change Continuous (Prod.fst : ℝ × (Space 1 × ℝ) → ℝ)
    exact continuous_fst

def intervalCoordinates (z : Space 2 × ℝ) : ℝ × (Space 1 × ℝ) :=
  (z.1 1, intervalProjection z)

private theorem interval_section_coordinates (z : Space 2 × ℝ) :
    intervalSection (intervalCoordinates z).1 (intervalCoordinates z).2 = z := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

theorem intervalCoordinates_measurePreserving :
    MeasurePreserving intervalCoordinates volume ((volume : Measure ℝ).prod volume) := by
  open Equation.Internal.LocalEnergy.Weak.Density in
  let c := spaceTimeCoordinate (n := 2)
  let b := spaceTimeCoordinate (n := 1)
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hc : MeasurePreserving c volume volume := by
    exact Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
  have hq : MeasurePreserving q volume ((volume : Measure ℝ).prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let bm : (Space 1 × ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    ⟨b.toEquiv, b.continuous.measurable, b.symm.continuous.measurable⟩
  have hb : MeasurePreserving bm volume volume := by
    exact Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod hb.symm).comp (hq.comp hc)
  have heq : Prod.map id bm.symm ∘ q ∘ c = intervalCoordinates := by
    funext z
    apply Prod.ext
    · rfl
    · change b.symm (Fin.removeNth 2 (c z)) = intervalProjection z
      rw [Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symm_apply]
      apply Prod.ext
      · funext i
        fin_cases i
        simp [c, intervalProjection, Fin.tail, Fin.removeNth, Fin.succAbove,
          Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_eq_cons]
      · simp [c, intervalProjection, Fin.removeNth, Fin.succAbove]
  rw [heq] at h
  exact h

def intervalLiftDomain (U : Set (Space 1 × ℝ)) : Set (Space 2 × ℝ) :=
  intervalCoordinates ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ U)

theorem isOpen_intervalLiftDomain {U : Set (Space 1 × ℝ)} (hU : IsOpen U) :
    IsOpen (intervalLiftDomain U) := by
  apply (isOpen_Ioo.prod hU).preimage
  have hproj : Continuous intervalProjection :=
    (continuous_pi fun _ => (continuous_apply 0).comp continuous_fst).prodMk continuous_snd
  exact ((continuous_apply 1).comp continuous_fst).prodMk hproj

theorem intervalCoordinates_restrict {U : Set (Space 1 × ℝ)} (hU : IsOpen U) :
    MeasurePreserving intervalCoordinates (volume.restrict (intervalLiftDomain U))
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict U)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact intervalCoordinates_measurePreserving.restrict_preimage
    (measurableSet_Ioo.prod hU.measurableSet)

theorem ae_intervalLift {U : Set (Space 1 × ℝ)} (hU : IsOpen U)
    {P : Space 1 × ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict U, P z) :
    ∀ᵐ z ∂volume.restrict (intervalLiftDomain U), P (intervalProjection z) :=
  (Measure.quasiMeasurePreserving_snd.comp
    (intervalCoordinates_restrict hU).quasiMeasurePreserving).ae h

theorem intervalSection_mem_liftDomain {U : Set (Space 1 × ℝ)}
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {z : Space 1 × ℝ} (hz : z ∈ U) :
    intervalSection s z ∈ intervalLiftDomain U :=
  ⟨hs, by simpa only [intervalCoordinates, intervalProjection_section] using hz⟩

def intervalCoordinateEquiv : (Space 2 × ℝ) ≃ᵐ (ℝ × (Space 1 × ℝ)) :=
  ⟨⟨intervalCoordinates, fun q => intervalSection q.1 q.2,
    private_decl% interval_section_coordinates, fun _ => Prod.ext rfl (intervalProjection_section _ _)⟩,
    intervalCoordinates_measurePreserving.measurable, private_decl% continuous_interval_sections.measurable⟩

private theorem exists_interval_section_ae_eq {U : Set (Space 1 × ℝ)} (hU : IsOpen U)
    {u : Space 1 × ℝ → ℝ} {w : Space 2 × ℝ → ℝ}
    (hw : w =ᵐ[volume.restrict (intervalLiftDomain U)] u ∘ intervalProjection) :
    ∃ s ∈ Icc (-1/2 : ℝ) (1/2), (fun z => w (intervalSection s z)) =ᵐ[volume.restrict U] u := by
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let ρ : Measure (Space 1 × ℝ) := volume.restrict U
  have he : MeasurePreserving intervalCoordinateEquiv (volume.restrict (intervalLiftDomain U)) (μ.prod ρ) :=
    intervalCoordinates_restrict hU
  have hprod : ∀ᵐ q ∂μ.prod ρ, w (intervalSection q.1 q.2) = u q.2 := by
    filter_upwards [he.symm.quasiMeasurePreserving.ae hw] with q hq
    change w (intervalSection q.1 q.2) = u (intervalProjection (intervalSection q.1 q.2)) at hq
    rwa [intervalProjection_section] at hq
  have hslice := Measure.ae_ae_of_ae_prod hprod
  have hsub : Icc (-1/2 : ℝ) (1/2) ⊆ Ioo (-1 : ℝ) 1 :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  have hslice' := ae_restrict_of_ae_restrict_of_subset hsub hslice
  have hnn : volume.restrict (Icc (-1/2 : ℝ) (1/2)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    norm_num
  have : NeZero (volume.restrict (Icc (-1/2 : ℝ) (1/2))) := ⟨hnn⟩
  exact ((hslice'.and (ae_restrict_mem measurableSet_Icc)).mono
    fun _ h => ⟨h.2, h.1⟩).exists

private noncomputable def intervalLiftCompact (K : Set (Space 1 × ℝ)) : Set (Space 2 × ℝ) :=
  (fun q : ℝ × (Space 1 × ℝ) => intervalSection q.1 q.2) '' (Icc (-1/2 : ℝ) (1/2) ×ˢ K)

private theorem isCompact_interval_lift_compact {K : Set (Space 1 × ℝ)} (hK : IsCompact K) :
    IsCompact (intervalLiftCompact K) :=
  (isCompact_Icc.prod hK).image continuous_interval_sections

private theorem interval_lift_compact_subset {U K : Set (Space 1 × ℝ)} (hKU : K ⊆ U) :
    intervalLiftCompact K ⊆ intervalLiftDomain U := by
  rintro _ ⟨⟨s,z⟩, ⟨hs,hz⟩, rfl⟩
  exact intervalSection_mem_liftDomain
    (Icc_subset_Ioo (by norm_num : (-1:ℝ) < -1/2) (by norm_num : (1/2:ℝ) < 1) hs) (hKU hz)

/-- Choose a single good slice in a fixed compact subinterval. Each spatial section is
isometric, so the two-dimensional constants also apply to this representative. -/
private theorem interval_section_modulus {U K : Set (Space 1 × ℝ)} (hU : IsOpen U)
    {u : Space 1 × ℝ → ℝ} {w : Space 2 × ℝ → ℝ} {α C : ℝ}
    (hw : ContinuousOn w (intervalLiftDomain U))
    (hwu : w =ᵐ[volume.restrict (intervalLiftDomain U)] u ∘ intervalProjection)
    (hmod : ∀ x ∈ intervalLiftCompact K, ∀ y ∈ intervalLiftCompact K,
      |w x - w y| ≤ C * dist x y ^ α) :
    ∃ v : Space 1 × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
      ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  obtain ⟨s, hs, hslice⟩ := exists_interval_section_ae_eq hU hwu
  have hs' : s ∈ Ioo (-1 : ℝ) 1 :=
    Icc_subset_Ioo (by norm_num : (-1:ℝ) < -1/2) (by norm_num : (1/2:ℝ) < 1) hs
  have hi := interval_section_isometry s
  refine ⟨w ∘ intervalSection s, hw.comp hi.continuous.continuousOn
    (fun z hz => intervalSection_mem_liftDomain hs' hz), hslice, ?_⟩
  intro x hx y hy
  have h := hmod (intervalSection s x) ⟨(s,x), ⟨hs,hx⟩, rfl⟩
    (intervalSection s y) ⟨(s,y), ⟨hs,hy⟩, rfl⟩
  simpa only [Function.comp_apply, hi.dist_eq] using h

private def scalarVec (a : ℝ) : HilbertVec 1 :=
  HilbertVec.ofVec (fun _ => a)

private def pairVec (a b : ℝ) : HilbertVec 2 :=
  HilbertVec.ofVec (Fin.cases a (fun _ => b))

private theorem scalar_vec_norm (a : ℝ) : ‖scalarVec a‖ = |a| := by
  have h := HilbertVec.norm_sq_eq_sum_sq (scalarVec a)
  change ‖scalarVec a‖ ^ 2 = ∑ _ : Fin 1, a ^ 2 at h
  rw [Fin.sum_univ_one] at h
  nlinarith only [h, sq_abs a, norm_nonneg (scalarVec a), abs_nonneg a]

private theorem pair_vec_norm_sq (a b : ℝ) : ‖pairVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [HilbertVec.norm_sq_eq_sum_sq, Fin.sum_univ_two]
  rfl

private theorem abs_coord_le_hilbert_norm (ξ : HilbertVec 2) (i : Fin 2) :
    |ξ i| ≤ ‖ξ‖ := by
  have h := HilbertVec.norm_sq_eq_sum_sq ξ
  rw [Fin.sum_univ_two] at h
  fin_cases i
  · change |ξ (0 : Fin 2)| ≤ ‖ξ‖
    nlinarith only [h, sq_nonneg (ξ 1), sq_abs (ξ 0), abs_nonneg (ξ 0), norm_nonneg ξ]
  · change |ξ (1 : Fin 2)| ≤ ‖ξ‖
    nlinarith only [h, sq_nonneg (ξ 0), sq_abs (ξ 1), abs_nonneg (ξ 1), norm_nonneg ξ]

private theorem hilbert_norm_le_two_max (ξ : HilbertVec 2) :
    ‖ξ‖ ≤ 2 * max |ξ 0| |ξ 1| := by
  let m := max |ξ 0| |ξ 1|
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have h₀ : (ξ 0)^2 ≤ m^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h₁ : (ξ 1)^2 ≤ m^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hs := HilbertVec.norm_sq_eq_sum_sq ξ
  rw [Fin.sum_univ_two] at hs
  have hsq : ‖ξ‖^2 ≤ (2*m)^2 := by nlinarith only [hs,h₀,h₁,sq_nonneg m]
  exact le_of_not_gt fun h => (not_lt_of_ge hsq) (pow_lt_pow_left₀ h (by positivity) (by decide))

private theorem pair_vec_norm_le (a b : ℝ) : ‖pairVec a b‖ ≤ |a| + |b| := by
  have h := pair_vec_norm_sq a b
  have hsq : ‖pairVec a b‖^2 ≤ (|a| + |b|)^2 := by
    nlinarith only [h, sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  exact le_of_not_gt fun ht => (not_lt_of_ge hsq)
    (pow_lt_pow_left₀ ht (by positivity) (by decide))

private theorem pair_vec_inner (a b : ℝ) (ξ : HilbertVec 2) :
    inner ℝ (pairVec a b) ξ = a * ξ 0 + b * ξ 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change inner ℝ a (ξ 0) + inner ℝ b (ξ 1) = _
  exact congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _)

private theorem scalar_vec_inner (ξ η : HilbertVec 1) :
    inner ℝ ξ η = ξ 0 * η 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, real_inner_comm]
  rfl

private theorem continuous_scalar_vec : Continuous scalarVec :=
  (HilbertVec.ofVecL 1).continuous.comp (continuous_pi fun _ => continuous_id)

private theorem continuous_pair_vec : Continuous (fun q : ℝ × ℝ => pairVec q.1 q.2) := by
  apply (HilbertVec.ofVecL 2).continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

@[no_expose] noncomputable def intervalLiftOperator (p : Exponent) (A : StructureOperator 1) :
    StructureOperator 2 :=
  fun z ξ => pairVec ((A (intervalProjection z) (scalarVec (ξ 0))) 0)
    ((Equation.pFlux p (scalarVec (ξ 1))) 0)

/-- Adjoin the one-coordinate p-flux. Its coercivity and growth constants depend only on
the initial structural data and the exponent. -/
theorem intervalLiftOperator_structure (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator 1) [hA : IsPStructure p ν Λ A] :
    IsPStructure p (min ν 1 / (2:ℝ)^p.val) (Λ + 1) (intervalLiftOperator p A) := by
  have hprojm : Measurable intervalProjection :=
    measurable_snd.comp intervalCoordinates_measurePreserving.measurable
  have hlift : QuasiMeasurePreserving intervalProjection
      (volume : Measure (Space 2 × ℝ)) volume :=
    Measure.quasiMeasurePreserving_snd.comp intervalCoordinates_measurePreserving.quasiMeasurePreserving
  have hcont {z : Space 2 × ℝ}
      (hz : Continuous (A (intervalProjection z))) : Continuous (intervalLiftOperator p A z) := by
    have hc (i : Fin 2) : Continuous (fun ξ : HilbertVec 2 => scalarVec (ξ i)) :=
      continuous_scalar_vec.comp (PiLp.continuous_apply 2 _ i)
    exact continuous_pair_vec.comp
      (((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp (hz.comp (hc 0))).prodMk
        ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
          ((Equation.Internal.continuous_pFlux p).comp (hc 1))))
  have hb₀ : ∀ ξ η : HilbertVec 1, ξ ≠ η →
      0 < inner ℝ (Equation.pFlux p ξ - Equation.pFlux p η) (ξ - η) :=
    fun ξ η => Elliptic.Internal.pFlux_strictMono p ξ η
  refine ⟨div_pos (lt_min hA.ν_pos one_pos) (by positivity), add_pos hA.Λ_pos one_pos,
    ?_, (hlift.ae hA.continuous).mono (fun _ => hcont), ?_, ?_, ?_, ?_⟩
  · intro ξ
    exact continuous_pair_vec.measurable.comp
      (((PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable.comp
        ((hA.measurable (scalarVec (ξ 0))).comp hprojm)).prodMk measurable_const)
  · filter_upwards [hlift.ae hA.coercive] with z hz
    intro ξ
    rw [intervalLiftOperator, pair_vec_inner]
    have h₀ := hz (scalarVec (ξ 0))
    rw [scalar_vec_inner, scalar_vec_norm] at h₀
    have h₁ := Existence.Internal.inner_pFlux_self p (scalarVec (ξ 1))
    rw [scalar_vec_inner, scalar_vec_norm] at h₁
    change ν * |ξ 0|^p.val ≤ (A (intervalProjection z) (scalarVec (ξ 0))) 0 * ξ 0 at h₀
    change (Equation.pFlux p (scalarVec (ξ 1))) 0 * ξ 1 = |ξ 1|^p.val at h₁
    have hm : ‖ξ‖ ^ p.val ≤ (2:ℝ)^p.val * (max |ξ 0| |ξ 1|)^p.val := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ((abs_nonneg _).trans (le_max_left _ _))]
      exact Real.rpow_le_rpow (norm_nonneg _) (hilbert_norm_le_two_max ξ) p.pos.le
    have hdiv : min ν 1 / (2:ℝ)^p.val * ‖ξ‖^p.val ≤ min ν 1 * (max |ξ 0| |ξ 1|)^p.val := by
      calc
        _ ≤ min ν 1 / (2:ℝ)^p.val * ((2:ℝ)^p.val * (max |ξ 0| |ξ 1|)^p.val) :=
          mul_le_mul_of_nonneg_left hm (by positivity [hA.ν_pos])
        _ = _ := by
          have h : (0:ℝ) < (2:ℝ)^p.val := by positivity
          field_simp
    apply hdiv.trans
    rcases le_total |ξ 0| |ξ 1| with h | h
    · rw [max_eq_right h]
      have h' := mul_le_mul_of_nonneg_right (min_le_right ν (1:ℝ))
        (Real.rpow_nonneg (abs_nonneg (ξ 1)) p.val)
      linarith only [h',h₀,h₁,show 0 ≤ ν * |ξ 0|^p.val by positivity [hA.ν_pos]]
    · rw [max_eq_left h]
      have h' := mul_le_mul_of_nonneg_right (min_le_left ν (1:ℝ))
        (Real.rpow_nonneg (abs_nonneg (ξ 0)) p.val)
      linarith only [h',h₀,h₁,show 0 ≤ |ξ 1|^p.val by positivity]
  · filter_upwards [hlift.ae hA.growth] with z hz
    intro ξ
    have h₀ := hz (scalarVec (ξ 0))
    rw [scalar_vec_norm] at h₀
    have h₁ := Equation.Internal.norm_pFlux p (scalarVec (ξ 1))
    rw [scalar_vec_norm] at h₁
    rw [intervalLiftOperator]
    apply (pair_vec_norm_le _ _).trans
    have h₀' : |(A (intervalProjection z) (scalarVec (ξ 0))) 0| ≤ Λ * ‖ξ‖^(p.val - 1) := by
      apply (le_of_eq (scalar_vec_norm ((A (intervalProjection z) (scalarVec (ξ 0))) 0)).symm).trans
      have he : scalarVec ((A (intervalProjection z) (scalarVec (ξ 0))) 0) =
          A (intervalProjection z) (scalarVec (ξ 0)) := by ext i; fin_cases i; rfl
      rw [he]
      exact h₀.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (abs_coord_le_hilbert_norm ξ 0) (sub_nonneg.mpr p.one_lt.le))
        hA.Λ_pos.le)
    have h₁' : |(Equation.pFlux p (scalarVec (ξ 1))) 0| ≤ ‖ξ‖^(p.val - 1) := by
      rw [← scalar_vec_norm]
      have he : scalarVec ((Equation.pFlux p (scalarVec (ξ 1))) 0) =
          Equation.pFlux p (scalarVec (ξ 1)) := by ext i; fin_cases i; rfl
      rw [he, h₁]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_coord_le_hilbert_norm ξ 1) (sub_nonneg.mpr p.one_lt.le)
    simpa only [add_mul, one_mul] using add_le_add h₀' h₁'
  · filter_upwards [hlift.ae hA.strictMono] with z hz
    intro ξ η hne
    have he (ξ η : HilbertVec 2) :
        inner ℝ (intervalLiftOperator p A z ξ - intervalLiftOperator p A z η) (ξ - η) =
          inner ℝ (A (intervalProjection z) (scalarVec (ξ 0)) -
            A (intervalProjection z) (scalarVec (η 0))) (scalarVec (ξ 0) - scalarVec (η 0)) +
          inner ℝ (Equation.pFlux p (scalarVec (ξ 1)) - Equation.pFlux p (scalarVec (η 1)))
            (scalarVec (ξ 1) - scalarVec (η 1)) := by
      have hd (a b c d : ℝ) : pairVec a b - pairVec c d = pairVec (a-c) (b-d) := by
        ext i
        fin_cases i <;> rfl
      rw [intervalLiftOperator, intervalLiftOperator, hd, pair_vec_inner, scalar_vec_inner, scalar_vec_inner]
      rfl
    rw [he]
    rcases eq_or_ne (ξ 0) (η 0) with h₀ | h₀ <;>
      rcases eq_or_ne (ξ 1) (η 1) with h₁ | h₁
    · exact (hne (PiLp.ext fun i => by fin_cases i <;> assumption)).elim
    · rw [h₀, sub_self, inner_zero_left, zero_add]
      exact hb₀ _ _ (fun h => h₁ (congrArg (fun v : HilbertVec 1 => v 0) h))
    · rw [h₁, sub_self, inner_zero_left, add_zero]
      exact hz _ _ (fun h => h₀ (congrArg (fun v : HilbertVec 1 => v 0) h))
    · exact add_pos (hz _ _ (fun h => h₀ (congrArg (fun v : HilbertVec 1 => v 0) h)))
        (hb₀ _ _ (fun h => h₁ (congrArg (fun v : HilbertVec 1 => v 0) h)))
  · filter_upwards [hlift.ae hA.odd] with z hz
    intro ξ
    have hs (a : ℝ) : scalarVec (-a) = -scalarVec a := rfl
    have hp (a b : ℝ) : pairVec (-a) (-b) = -pairVec a b := by
      ext i
      fin_cases i <;> rfl
    have hodd : Equation.pFlux p (-(scalarVec (ξ 1))) = -(Equation.pFlux p (scalarVec (ξ 1))) := by
      rw [Equation.pFlux, Equation.pFlux, norm_neg, smul_neg]
    change pairVec ((A (intervalProjection z) (scalarVec (-(ξ 0)))) 0)
      ((Equation.pFlux p (scalarVec (-(ξ 1)))) 0) = _
    rw [hs, hs, hz, hodd]
    exact hp _ _

open FunctionSpaces.Internal (basisVec)
open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative HasEnergyOn cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

private noncomputable def intervalSectionL : Space 1 × ℝ →L[ℝ] Space 2 × ℝ :=
  (((ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.proj (0 : Fin 1))).comp
      (ContinuousLinearMap.fst ℝ (Space 1) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (Space 1) ℝ)

private theorem interval_section_l_apply (z : Space 1 × ℝ) :
    intervalSectionL z = intervalSection 0 z := by
  apply Prod.ext
  · funext i
    fin_cases i
    · simp [intervalSectionL, intervalSection]
    · change (Pi.single (M := fun _ : Fin 2 => ℝ) (0 : Fin 2) (z.1 0)) 1 = 0
      simp
  · rfl

private theorem interval_section_add (s : ℝ) (z : Space 1 × ℝ) :
    intervalSection s z = intervalSectionL z + intervalSection s 0 := by
  rw [interval_section_l_apply]
  apply Prod.ext
  · funext i
    fin_cases i
    · change z.1 0 = z.1 0 + 0
      rw [add_zero]
    · change s = 0 + s
      rw [zero_add]
  · exact (add_zero _).symm

private theorem interval_section_contDiff (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (intervalSection s) := by
  rw [show intervalSection s = fun z => intervalSectionL z + intervalSection s 0 from
    funext (interval_section_add s)]
  exact intervalSectionL.contDiff.add contDiff_const

private theorem interval_section_chain {φ : Space 2 × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (s : ℝ) (z d : Space 1 × ℝ) :
    fderiv ℝ (φ ∘ intervalSection s) z d =
      fderiv ℝ φ (intervalSection s z) (intervalSectionL d) := by
  have he : HasFDerivAt (intervalSection s) intervalSectionL z := by
    rw [show intervalSection s = fun z => intervalSectionL z + intervalSection s 0 from
      funext (interval_section_add s)]
    exact intervalSectionL.hasFDerivAt.add_const (intervalSection s 0)
  rw [((hφ.differentiable (by simp) _).hasFDerivAt.comp z he).fderiv,
    ContinuousLinearMap.comp_apply]

private theorem interval_section_derivatives {φ : Space 2 × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (s : ℝ) (z : Space 1 × ℝ) :
    testTimeDerivative (φ ∘ intervalSection s) z = testTimeDerivative φ (intervalSection s z) ∧
    testSpatialGradient (φ ∘ intervalSection s) z 0 = testSpatialGradient φ (intervalSection s z) 0 := by
  constructor
  · change fderiv ℝ (φ ∘ intervalSection s) z (0,1) =
      fderiv ℝ φ (intervalSection s z) (0,1)
    rw [interval_section_chain hφ, interval_section_l_apply]
    congr 1
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  · change fderiv ℝ (φ ∘ intervalSection s) z (basisVec 0,0) =
      fderiv ℝ φ (intervalSection s z) (basisVec 0,0)
    rw [interval_section_chain hφ, interval_section_l_apply]
    congr 1
    apply Prod.ext
    · funext i
      fin_cases i
      · rfl
      · change 0 = (basisVec (0 : Fin 2)) 1
        simp [basisVec]
    · rfl

private theorem scalar_vec_coord (ξ : HilbertVec 1) : scalarVec (ξ 0) = ξ := by
  apply PiLp.ext
  intro i
  fin_cases i
  rfl

@[no_expose] def intervalLiftGradient (G : Space 1 × ℝ → HilbertVec 1) (z : Space 2 × ℝ) :
    HilbertVec 2 := pairVec (G (intervalProjection z) 0) 0

theorem intervalLiftIntegrand_section {p : Exponent} {A : StructureOperator 1}
    {u : Space 1 × ℝ → ℝ} {G : Space 1 × ℝ → HilbertVec 1} {φ : Space 2 × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (s : ℝ) (z : Space 1 × ℝ) :
    weakIntegrand (intervalLiftOperator p A) (u ∘ intervalProjection) (intervalLiftGradient G)
      φ (intervalSection s z) = weakIntegrand A u G (φ ∘ intervalSection s) z := by
  obtain ⟨ht,hx⟩ := interval_section_derivatives hφ s z
  rw [weakIntegrand, weakIntegrand, ht, scalar_vec_inner, hx]
  simp only [Function.comp_apply, intervalLiftOperator, intervalLiftGradient,
    intervalProjection_section, pair_vec_inner]
  change -u z * testTimeDerivative φ (intervalSection s z) +
    ((A z (scalarVec (G z 0))) 0 * testSpatialGradient φ (intervalSection s z) 0 +
      (Equation.pFlux p (0 : HilbertVec 1)) 0 * testSpatialGradient φ (intervalSection s z) 1) = _
  rw [scalar_vec_coord, Equation.Internal.pFlux_zero]
  simp only [PiLp.zero_apply, zero_mul, add_zero]

theorem intervalSection_test {U : Set (Space 1 × ℝ)}
    (φ : Analysis.smoothTestSubmodule (intervalLiftDomain U)) (s : ℝ) :
    φ.val ∘ intervalSection s ∈ Analysis.smoothTestSubmodule U := by
  have hi := interval_section_isometry s
  have hs : tsupport (φ.val ∘ intervalSection s) ⊆ intervalSection s ⁻¹' tsupport φ.val :=
    tsupport_comp_subset_preimage _ hi.continuous
  refine ⟨φ.property.1.comp (interval_section_contDiff s),
    (hi.isClosedEmbedding.isCompact_preimage φ.property.2.1.isCompact).of_isClosed_subset
      (isClosed_tsupport _) hs, ?_⟩
  intro z hz
  have h := (φ.property.2.2 (hs hz) : intervalSection s z ∈ intervalLiftDomain U)
  exact (intervalProjection_section s z) ▸ h.2

/-- Restrict each smooth test to the constant-coordinate sections and integrate the
resulting source identities. -/
private theorem interval_lift_equation_of_energy {p : Exponent} {ν Λ : ℝ} {A : StructureOperator 1}
    [IsPStructure p ν Λ A] {U : Set (Space 1 × ℝ)} {u : Space 1 × ℝ → ℝ}
    {G : Space 1 × ℝ → HilbertVec 1}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A U u G)
    (henergy : HasEnergyOnOpen p (intervalLiftDomain U) (u ∘ intervalProjection)
      (intervalLiftGradient G)) :
    PParabolic.Coefficient.IsWeakSolutionWith p (intervalLiftOperator p A) (intervalLiftDomain U)
      (u ∘ intervalProjection) (intervalLiftGradient G) := by
  let := intervalLiftOperator_structure p ν Λ A
  have hU := hu.1.isOpen
  have hdata : WeakData p (intervalLiftOperator p A) (intervalLiftDomain U)
      (u ∘ intervalProjection) (intervalLiftGradient G) 0 :=
    WeakData.of_rawEnergy (ν := min ν 1 / (2:ℝ)^p.val) (Λ := Λ+1)
      (isOpen_intervalLiftDomain hU) henergy MemLp.zero
  refine ⟨hdata, ?_⟩
  intro φ
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  let e := intervalCoordinateEquiv
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let ρ : Measure (Space 1 × ℝ) := volume.restrict U
  have he : MeasurePreserving e (volume.restrict (intervalLiftDomain U)) (μ.prod ρ) :=
    intervalCoordinates_restrict hU
  let F (q : ℝ × (Space 1 × ℝ)) := weakIntegrand A u G (φ.val ∘ intervalSection q.1) q.2
  have hi := he.symm.integrable_comp_of_integrable (hdata.integrableTests φ)
  have heq : weakIntegrand (intervalLiftOperator p A) (u ∘ intervalProjection)
      (intervalLiftGradient G) φ.val ∘ e.symm = F := by
    funext q
    exact intervalLiftIntegrand_section φ.property.1 q.1 q.2
  rw [heq] at hi
  rw [← he.symm.integral_comp e.symm.measurableEmbedding, ← Function.comp_def, heq,
    integral_prod F hi]
  apply integral_eq_zero_of_ae
  filter_upwards with s
  let ψ : Analysis.smoothTestSubmodule U := ⟨φ.val ∘ intervalSection s, intervalSection_test φ s⟩
  simpa only [F, Pi.zero_apply, zero_mul, integral_zero] using hu.2 ψ

def intervalSpatialSection (s : ℝ) (x : Space 1) : Space 2 :=
  (intervalSection s (x,0)).1

def intervalSpatialCoordinates (x : Space 2) : ℝ × Space 1 :=
  (x 1, fun _ => x 0)

private theorem interval_spatial_section_isometry (s : ℝ) : Isometry (intervalSpatialSection s) := by
  apply Isometry.of_dist_eq
  intro x y
  have h := (interval_section_isometry s).dist_eq (x,0) (y,0)
  rw [Prod.dist_eq, Prod.dist_eq] at h
  change max (dist (intervalSpatialSection s x) (intervalSpatialSection s y))
    (dist (0:ℝ) 0) = max (dist x y) (dist (0:ℝ) 0) at h
  simpa only [dist_self, max_eq_left dist_nonneg] using h

theorem intervalSpatialCoordinates_measurePreserving :
    MeasurePreserving intervalSpatialCoordinates volume ((volume : Measure ℝ).prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  have h := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  have he : (e : Space 2 → ℝ × Space 1) = intervalSpatialCoordinates := by
    funext x
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      simp [e, intervalSpatialCoordinates, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth,
        Fin.succAbove, Fin.insertNthEquiv]
  rw [← he]
  exact h

private def intervalSpatialEquiv : Space 2 ≃ᵐ (ℝ × Space 1) :=
  ⟨⟨intervalSpatialCoordinates, fun q => intervalSpatialSection q.1 q.2,
    fun x => congrArg Prod.fst (interval_section_coordinates (x,0)),
    fun q => Prod.ext rfl (congrArg Prod.fst (intervalProjection_section q.1 (q.2,0)))⟩,
    intervalSpatialCoordinates_measurePreserving.measurable,
    (continuous_interval_sections.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const))).fst.measurable⟩

private def intervalSpatialDomain (V : Set (Space 1)) : Set (Space 2) :=
  intervalSpatialEquiv ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ V)

private theorem interval_spatial_equiv_restrict {V : Set (Space 1)} (hV : IsOpen V) :
    MeasurePreserving intervalSpatialEquiv (volume.restrict (intervalSpatialDomain V))
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict V)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact intervalSpatialCoordinates_measurePreserving.restrict_preimage
    (measurableSet_Ioo.prod hV.measurableSet)

private theorem interval_spatial_section_contDiff (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (intervalSpatialSection s) :=
  contDiff_fst.comp ((interval_section_contDiff s).comp (contDiff_id.prodMk contDiff_const))

private theorem interval_spatial_section_x_derivative {φ : Space 2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (s : ℝ) (x : Space 1) :
    fderiv ℝ (φ ∘ intervalSpatialSection s) x (basisVec 0) =
      fderiv ℝ φ (intervalSpatialSection s x) (basisVec 0) := by
  let d : Space 1 →L[ℝ] Space 2 := (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.proj (0 : Fin 1))
  have hd (x : Space 1) : intervalSpatialSection s x = d x + intervalSpatialSection s 0 :=
    congrArg Prod.fst (interval_section_add s (x,0))
  have hs : HasFDerivAt (intervalSpatialSection s) d x := by
    rw [show intervalSpatialSection s = fun x => d x + intervalSpatialSection s 0 from funext hd]
    exact d.hasFDerivAt.add_const _
  rw [((hφ.differentiable (by simp) _).hasFDerivAt.comp x hs).fderiv,
    ContinuousLinearMap.comp_apply]
  congr 1

private theorem interval_spatial_section_y_derivative (x : Space 1) (s : ℝ) :
    HasDerivAt (fun y => intervalSpatialSection y x) (basisVec 1) s := by
  have h : (fun y => intervalSpatialSection y x) =
      fun y : ℝ => intervalSpatialSection 0 x + y • basisVec 1 := by
    funext y i
    fin_cases i
    · change x 0 = x 0 + y * basisVec (1 : Fin 2) 0
      simp [basisVec]
    · change y = 0 + y * basisVec (1 : Fin 2) 1
      simp [basisVec]
  rw [h]
  have hd : HasDerivAt (fun y : ℝ => y • basisVec (1 : Fin 2)) ((1:ℝ) • basisVec (1 : Fin 2)) s :=
    (hasDerivAt_id s).smul_const (basisVec (1 : Fin 2))
  simpa only [one_smul] using hd.const_add (intervalSpatialSection 0 x)

private theorem interval_spatial_section_y_integral {V : Set (Space 1)} {φ : Space 2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ intervalSpatialDomain V) (x : Space 1) :
    (∫ y in Ioo (-1 : ℝ) 1, fderiv ℝ φ (intervalSpatialSection y x) (basisVec 1)) = 0 := by
  let f (y : ℝ) := φ (intervalSpatialSection y x)
  have he : Isometry (fun y => intervalSpatialSection y x) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm, Real.dist_eq, ← Real.norm_eq_abs]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      fin_cases i
      · change ‖x 0 - x 0‖ ≤ _
        rw [sub_self, norm_zero]
        exact norm_nonneg _
      · exact le_rfl
    · exact norm_le_pi_norm (intervalSpatialSection a x - intervalSpatialSection b x) (1 : Fin 2)
  have hs : tsupport f ⊆ (fun y => intervalSpatialSection y x) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage _ he.continuous
  have hcf : HasCompactSupport f :=
    (he.isClosedEmbedding.isCompact_preimage hcφ.isCompact).of_isClosed_subset (isClosed_tsupport _) hs
  have hdf (y : ℝ) : HasDerivAt f (fderiv ℝ φ (intervalSpatialSection y x) (basisVec 1)) y :=
    (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
      (interval_spatial_section_y_derivative x y)
  have hde : deriv f = fun y => fderiv ℝ φ (intervalSpatialSection y x) (basisVec 1) :=
    funext fun y => (hdf y).deriv
  have hi : Integrable f volume :=
    (hφ.continuous.comp he.continuous).integrable_of_hasCompactSupport hcf
  have hid : Integrable (deriv f) volume := by
    rw [hde]
    have hc : Continuous (fun y => fderiv ℝ φ (intervalSpatialSection y x) (basisVec 1)) :=
      ((hφ.continuous_fderiv (by simp)).comp he.continuous).clm_apply continuous_const
    exact hc.integrable_of_hasCompactSupport (hde ▸ hcf.deriv)
  rw [← hde]
  calc
    _ = ∫ y, deriv f y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [deriv, fderiv_of_notMem_tsupport ℝ fun h => hy ((hsφ (hs h)).1)]
      rfl
    _ = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
      (fun y => (hdf y).deriv ▸ hdf y) hid hi

/-- Lift the weak spatial derivative. The transverse derivative vanishes by integrating
a compactly supported test along the interval. -/
private theorem interval_spatial_weak_gradient {V : Set (Space 1)} (hV : IsOpen V)
    {u : Space 1 → ℝ} {g : Space 1 → Space 1}
    (h : FunctionSpaces.HasWeakGradientOn V u g)
    (hu : Integrable u (volume.restrict V))
    (hg : Integrable (fun x => g x 0) (volume.restrict V)) :
    FunctionSpaces.HasWeakGradientOn (intervalSpatialDomain V)
      (fun y => u (intervalSpatialCoordinates y).2)
      (fun y => (Fin.cases (g (intervalSpatialCoordinates y).2 0) (fun _ => 0) : Space 2)) := by
  let e := intervalSpatialEquiv
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let ρ : Measure (Space 1) := volume.restrict V
  let he : MeasurePreserving e (volume.restrict (intervalSpatialDomain V)) (μ.prod ρ) :=
    interval_spatial_equiv_restrict hV
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  intro i φ hφ hcφ hsφ
  let L (y : Space 2) := u (intervalSpatialCoordinates y).2 * fderiv ℝ φ y (basisVec i)
  let R (y : Space 2) := (Fin.cases (g (intervalSpatialCoordinates y).2 0)
    (fun _ => 0) : Space 2) i * φ y
  have hL : Integrable (L ∘ e.symm) (μ.prod ρ) := by
    have hc : Continuous (fun y : Space 2 => fderiv ℝ φ y (basisVec i)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs := hcφ.fderiv_apply ℝ (basisVec i)
    obtain ⟨C,hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hcs.norm
    have hr (q : ℝ × Space 1) : (intervalSpatialCoordinates (e.symm q)).2 = q.2 :=
      congrArg Prod.snd (e.apply_symm_apply q)
    have heq : L ∘ e.symm = fun q => u q.2 * fderiv ℝ φ (e.symm q) (basisVec i) := by
      funext q
      change u (intervalSpatialCoordinates (e.symm q)).2 * fderiv ℝ φ (e.symm q) (basisVec i) = _
      rw [hr]
    rw [heq]
    exact (hu.comp_snd μ).mul_bdd
      (hc.measurable.comp e.symm.measurable).aestronglyMeasurable
      (Eventually.of_forall fun q => hC (mem_range_self (e.symm q)))
  change (∫ y, L y ∂volume.restrict (intervalSpatialDomain V)) =
    -∫ y, R y ∂volume.restrict (intervalSpatialDomain V)
  rw [← he.symm.integral_comp e.symm.measurableEmbedding,
    ← he.symm.integral_comp e.symm.measurableEmbedding]
  change (∫ q, (L ∘ e.symm) q ∂μ.prod ρ) = -(∫ q, (R ∘ e.symm) q ∂μ.prod ρ)
  have hcq (q : ℝ × Space 1) : (intervalSpatialCoordinates (e.symm q)).2 = q.2 :=
    congrArg Prod.snd (e.apply_symm_apply q)
  fin_cases i
  · have hR : Integrable (R ∘ e.symm) (μ.prod ρ) := by
      obtain ⟨C,hC⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
      have heq : R ∘ e.symm = fun q => g q.2 0 * φ (e.symm q) := by
        funext q
        change g (intervalSpatialCoordinates (e.symm q)).2 0 * φ (e.symm q) = _
        rw [hcq]
      rw [heq]
      exact (hg.comp_snd μ).mul_bdd
        (hφ.continuous.measurable.comp e.symm.measurable).aestronglyMeasurable
        (Eventually.of_forall fun q => hC (mem_range_self (e.symm q)))
    rw [integral_prod _ hL, integral_prod _ hR, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    have hi := interval_spatial_section_isometry y
    have hpre : tsupport (φ ∘ intervalSpatialSection y) ⊆
        intervalSpatialSection y ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage _ hi.continuous
    have hcs : HasCompactSupport (φ ∘ intervalSpatialSection y) :=
      (hi.isClosedEmbedding.isCompact_preimage hcφ.isCompact).of_isClosed_subset
        (isClosed_tsupport _) hpre
    have hsub : tsupport (φ ∘ intervalSpatialSection y) ⊆ V := by
      intro x hx
      have hm := (hsφ (hpre hx)).2
      change (intervalSpatialCoordinates (e.symm (y,x))).2 ∈ V at hm
      rwa [hcq] at hm
    have hh := h 0 (φ ∘ intervalSpatialSection y) (hφ.comp (interval_spatial_section_contDiff y))
      hcs hsub
    have hleft (x : Space 1) :
        (L ∘ e.symm) (y,x) = u x * fderiv ℝ (φ ∘ intervalSpatialSection y) x (basisVec 0) := by
      change u (intervalSpatialCoordinates (e.symm (y,x))).2 *
        fderiv ℝ φ (intervalSpatialSection y x) (basisVec 0) = _
      rw [hcq, interval_spatial_section_x_derivative hφ]
    have hright (x : Space 1) : (R ∘ e.symm) (y,x) = g x 0 * φ (intervalSpatialSection y x) := by
      change g (intervalSpatialCoordinates (e.symm (y,x))).2 0 * φ (intervalSpatialSection y x) = _
      rw [hcq]
    change (∫ x, (L ∘ e.symm) (y,x) ∂ρ) = -(∫ x, (R ∘ e.symm) (y,x) ∂ρ)
    simp only [hleft, hright]
    exact hh
  · have heq : R ∘ e.symm = 0 := by
      funext q
      simp only [Function.comp_apply, R, Pi.zero_apply]
      exact zero_mul _
    simp only [heq, Pi.zero_apply, integral_zero, neg_zero]
    rw [integral_prod_symm _ hL]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    have hleft (y : ℝ) :
        (L ∘ e.symm) (y,x) = u x * fderiv ℝ φ (intervalSpatialSection y x) (basisVec 1) := by
      change u (intervalSpatialCoordinates (e.symm (y,x))).2 *
        fderiv ℝ φ (intervalSpatialSection y x) (basisVec 1) = _
      rw [hcq]
    change (∫ y, (L ∘ e.symm) (y,x) ∂μ) = 0
    simp only [hleft, integral_const_mul]
    have hz : (∫ y, fderiv ℝ φ (intervalSpatialSection y x) (basisVec 1) ∂μ) = 0 :=
      interval_spatial_section_y_integral hφ hcφ hsφ x
    rw [hz, mul_zero]

private theorem interval_lift_gradient_norm (G : Space 1 × ℝ → HilbertVec 1) (z : Space 2 × ℝ) :
    ‖intervalLiftGradient G z‖ = ‖G (intervalProjection z)‖ := by
  rw [← scalar_vec_coord (G (intervalProjection z)), scalar_vec_norm]
  have hs := pair_vec_norm_sq (G (intervalProjection z) 0) 0
  change ‖intervalLiftGradient G z‖ ^ 2 = _ at hs
  nlinarith only [hs, sq_abs (G (intervalProjection z) 0),
    norm_nonneg (intervalLiftGradient G z), abs_nonneg (G (intervalProjection z) 0)]

private theorem interval_lift_box {V : Set (Space 1)} {a b : ℝ} :
    intervalLiftDomain (spaceTimeCylinder V a b) =
      spaceTimeCylinder (intervalSpatialDomain V) a b := by
  ext z
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

private theorem interval_lift_energy_box {p : Exponent} {V : Set (Space 1)} (hV : IsOpen V)
    (hcV : IsCompact (closure V)) {a b : ℝ}
    {u : Space 1 × ℝ → ℝ} {G : Space 1 × ℝ → HilbertVec 1}
    (h : HasEnergyOn p V a b u G) :
    HasEnergyOn p (intervalSpatialDomain V) a b (u ∘ intervalProjection) (intervalLiftGradient G) := by
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcV.measure_lt_top).ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure V a b) := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict V).prod (volume.restrict (Ioo a b))))
  let ρ := cylinderMeasure V a b
  have he : MeasurePreserving intervalCoordinates (cylinderMeasure (intervalSpatialDomain V) a b)
      (μ.prod ρ) := by
    have he := intervalCoordinates_restrict (U := spaceTimeCylinder V a b) (hV.prod isOpen_Ioo)
    rw [interval_lift_box] at he
    have hcyl {n : ℕ} (D : Set (Space n)) :
        cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) := by
      rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    rw [hcyl, show ρ = volume.restrict (spaceTimeCylinder V a b) from hcyl V]
    exact he
  have hGcont : Continuous (fun ξ : HilbertVec 1 => pairVec (ξ 0) 0) :=
    continuous_pair_vec.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).prodMk
      (continuous_const (y := (0:ℝ))))
  have hGm : AEStronglyMeasurable (intervalLiftGradient G)
      (cylinderMeasure (intervalSpatialDomain V) a b) :=
    hGcont.comp_aestronglyMeasurable (h.gradient_memLp.aestronglyMeasurable.comp_snd.comp_measurePreserving he)
  refine ⟨(h.value_memLp.comp_snd μ).comp_measurePreserving he,
    ((h.gradient_memLp.comp_snd μ).comp_measurePreserving he).congr_norm hGm
      (Eventually.of_forall fun z => (interval_lift_gradient_norm G z).symm), ?_⟩
  have hu := h.value_memLp.integrable p.q_one_lt.le
  have hg := (h.gradient_memLp.eval_piLp (0 : Fin 1)).integrable p.q_one_lt.le
  filter_upwards [h.weakGradient, (integrable_prod_iff' hu.aestronglyMeasurable).mp hu |>.1,
    (integrable_prod_iff' hg.aestronglyMeasurable).mp hg |>.1] with t ht hu' hg'
  exact interval_spatial_weak_gradient hV ht hu' hg'

private theorem interval_lift_buffer {U : Set (Space 1 × ℝ)} (hU : IsOpen U)
    {D : Set (Space 2)} (hcD : IsCompact (closure D)) {a b : ℝ} (hab : a ≤ b)
    (hsub : closure D ×ˢ Icc a b ⊆ intervalLiftDomain U) :
    ∃ V : Set (Space 1), IsOpen V ∧ IsCompact (closure V) ∧
      D ⊆ intervalSpatialDomain V ∧ closure V ×ˢ Icc a b ⊆ U := by
  let π := fun x : Space 2 => (intervalSpatialCoordinates x).2
  have hπ : Continuous π := continuous_pi fun _ => continuous_apply (0 : Fin 2)
  let K := π '' closure D
  have hK : IsCompact K := hcD.image hπ
  have hslab : K ×ˢ Icc a b ⊆ U := by
    rintro ⟨x,t⟩ ⟨⟨z,hz,rfl⟩,ht⟩
    exact (hsub (a := (z,t)) ⟨hz,ht⟩).2
  obtain ⟨V₀,J,hV₀,_,hKV₀,hIJ,hVJ⟩ :=
    generalized_tube_lemma hK isCompact_Icc hU hslab
  obtain ⟨V,hV,hKV,hVV₀,hcV⟩ := exists_open_between_and_isCompact_closure hK hV₀ hKV₀
  refine ⟨V,hV,hcV,?_,(Set.prod_mono hVV₀ hIJ).trans hVJ⟩
  intro z hz
  have hclose := subset_closure hz
  have ht := hsub (a := (z,a)) ⟨hclose,left_mem_Icc.mpr hab⟩
  exact ⟨ht.1,hKV ⟨z,hclose,rfl⟩⟩

theorem intervalLift_energy {p : Exponent} {U : Set (Space 1 × ℝ)} (hU : IsOpen U)
    {u : Space 1 × ℝ → ℝ} {G : Space 1 × ℝ → HilbertVec 1}
    (h : HasEnergyOnOpen p U u G) :
    HasEnergyOnOpen p (intervalLiftDomain U) (u ∘ intervalProjection) (intervalLiftGradient G) := by
  let hmp := intervalCoordinates_restrict hU
  have hGcont : Continuous (fun ξ : HilbertVec 1 => pairVec (ξ 0) 0) :=
    continuous_pair_vec.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).prodMk
      (continuous_const (y := (0:ℝ))))
  refine ⟨h.1.comp_snd.comp_measurePreserving hmp,
    hGcont.comp_aestronglyMeasurable (h.2.1.comp_snd.comp_measurePreserving hmp), ?_⟩
  intro D _ hcD a b hab hsub
  obtain ⟨V,hV,hcV,hDV,hsubV⟩ := interval_lift_buffer hU hcD hab.le hsub
  exact HasEnergyOn.Internal.restrict
    (interval_lift_energy_box hV hcV (h.2.2 V hV hcV a b hab hsubV)) hDV subset_rfl

/-- A weak solution independent of the additional coordinate solves the lifted equation
on the product domain. -/
private theorem interval_lift_weak_solution {p : Exponent} {ν Λ : ℝ} {A : StructureOperator 1}
    [IsPStructure p ν Λ A] {U : Set (Space 1 × ℝ)} {u : Space 1 × ℝ → ℝ}
    (h : PParabolic.Coefficient.IsWeakSolution p A U u) :
    PParabolic.Coefficient.IsWeakSolution p (intervalLiftOperator p A) (intervalLiftDomain U)
      (u ∘ intervalProjection) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨intervalLiftGradient G,
    interval_lift_equation_of_energy (ν := ν) (Λ := Λ) hG (intervalLift_energy hG.1.isOpen hG.1.rawEnergy)⟩

/-- The compact interior estimate in every positive spatial dimension. -/
theorem bounded_homogeneous_interior_modulus_open {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (hν : 0 < ν) (hΛ : 0 < Λ) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) (M : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ), PParabolic.Coefficient.IsWeakSolution p A U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
          ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  by_cases hn₂ : 2 ≤ n
  · exact bounded_homogeneous_interior_modulus_of_two_le hn₂ p ν Λ hν hΛ U hU K hK hKU M
  have hn₁ : n = 1 := by omega
  subst n
  have hν' : 0 < min ν 1 / (2:ℝ)^p.val :=
    div_pos (lt_min hν one_pos) (by positivity)
  have hΛ' : 0 < Λ + 1 := add_pos hΛ one_pos
  obtain ⟨α,C,hα,hα₁,hC,hmod⟩ :=
    bounded_homogeneous_interior_modulus_of_two_le (n := 2) le_rfl p _ _ hν' hΛ'
      (intervalLiftDomain U) (isOpen_intervalLiftDomain hU)
      (intervalLiftCompact K) (isCompact_interval_lift_compact hK) (interval_lift_compact_subset hKU) M
  refine ⟨α,C,hα,hα₁,hC,?_⟩
  intro A hA u hu hbound
  let := intervalLiftOperator_structure p ν Λ A
  obtain ⟨w, hw, hwu, hwmod⟩ := hmod (intervalLiftOperator p A) (u ∘ intervalProjection)
    (interval_lift_weak_solution (ν := ν) (Λ := Λ) hu) (ae_intervalLift hU hbound)
  exact interval_section_modulus hU hw hwu hwmod

set_option linter.unusedVariables false in
/-- The compact interior modulus for bounded homogeneous solutions
from Liao's Theorem 1.1. -/
theorem bounded_homogeneous_interior_modulus {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (hν : 0 < ν) (hΛ : 0 < Λ) (D : Set (Space n)) (b c : ℝ) (hD : IsOpen D) (hbc : b < c)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ (spaceTimeCylinder D b c)) (M : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (u : Space n × ℝ → ℝ),
        PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder D b c) u →
        (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |u z| ≤ M) →
        ∃ v : Space n × ℝ → ℝ, ContinuousOn v (spaceTimeCylinder D b c) ∧
          v =ᵐ[volume.restrict (spaceTimeCylinder D b c)] u ∧
          ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α := by
  obtain ⟨α,C,hα,hα₁,hC,hmod⟩ :=
    bounded_homogeneous_interior_modulus_open hn p ν Λ hν hΛ (spaceTimeCylinder D b c)
      (hD.prod isOpen_Ioo) K hK hKU M
  refine ⟨α,C,hα,hα₁,hC,?_⟩
  intro A hA u hu hbound
  exact hmod A u hu hbound

end PParabolic.Coefficient.Internal
