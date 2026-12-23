/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Coefficient.Continuity.Contraction
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Continuity.General.RegularityBackEnd
public import PParabolic.Regularity.Continuity.IterationStep
public import Mathlib.Tactic

/-! # Intrinsic interval iteration with a fixed top

Nested cylinders and one common null set give the oscillation bounds for the structural
interior Hölder estimate.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Continuity

/-- Euclidean receiving ball for the fixed-top iteration. -/
abbrev ballAt {n : ℕ} (y : Space n) (r : ℝ) : Set (Space n) :=
  {x | spatialLength (x-y) < r}

namespace Internal

/-- For each starting cylinder of positive radius and width and each eligible bounded structural
weak solution, one null set works for the oscillation bounds on all nested cylinders, outer
cubes, and terminal cylinders of the iteration. -/
def IterationEstimate (n : ℕ) (p : Exponent) (ν Λ K β θ σ χ : ℝ) : Prop :=
  ∀ (R₀ ω₀ top : ℝ) (x₀ : Space n), 0 < R₀ → 0 < ω₀ →
    let c : ℝ := 1/(2*Real.sqrt (n : ℝ))
    let R := fun j : ℕ => σ^j * R₀
    let ω := fun j : ℕ => θ^j * ω₀
    let H := fun j : ℕ => K * (ω j)^(2-p.val) * (R j)^p.val
    let S := fun j => ballAt x₀ (8*R j) ×ˢ Ioo (top-H j) top
    let C := fun j => cube (16*(c*R j)) x₀ ×ˢ Ioo (top-H j) top
    let T := fun j => cube (2*(c*R j)) x₀ ×ˢ Ioo (top-β*H j) top
    (∀ j, H j = H 0 * (θ^(2-p.val)*σ^p.val)^j ∧ H j = H 0 * σ^((j : ℝ)*χ)) ∧
    (∀ j, closure (cube (16*(c*R j)) x₀) ×ˢ Icc (top-H j) top ⊆
        closure (ballAt x₀ (8*R j)) ×ˢ Icc (top-H j) top) ∧
    (∀ j, H (j+1) < β*H j ∧
      ballAt x₀ (8*R (j+1)) ×ˢ Icc (top-H (j+1)) top ⊆
        cube (2*(c*R j)) x₀ ×ˢ Icc (top-β*H j) top) ∧
    ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
      ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSolutionWith p A U u G →
        closure (ballAt x₀ (8*R₀)) ×ˢ Icc (top-H 0) top ⊆ U →
        ∀ m : ℝ, (∀ᵐ z ∂volume.restrict (S 0), m ≤ u z ∧ u z ≤ m+ω₀) →
        ∃ low : ℕ → ℝ, low 0 = m ∧
          ∃ N : Set (Space n × ℝ), volume N = 0 ∧
            ∀ z ∉ N, ∀ j : ℕ,
              (z ∈ S j → low j ≤ u z ∧ u z ≤ low j+ω j) ∧
              (z ∈ C j → low j ≤ u z ∧ u z ≤ low j+ω j) ∧
              (z ∈ T j → low (j+1) ≤ u z ∧ u z ≤ low (j+1)+θ*ω j) ∧
              (z ∈ S (j+1) → low (j+1) ≤ u z ∧ u z ≤ low (j+1)+θ*ω j)

/-- Euclidean geometry for the outer cube. -/
private theorem cube_subset_ballAt {n : ℕ} (hn : 1 ≤ n) (R c : ℝ)
    (hR : 0 < R) (hc : c = 1/(2*Real.sqrt (n : ℝ))) (y : Space n) :
    cube (16*(c*R)) y ⊆ ballAt y (8*R) := by
  intro x hx
  change (∀ i, |x i-y i| < 16*(c*R)) at hx
  have hcR : 0 < 16*(c*R) := by rw [hc]; positivity
  have hsum : (∑ i : Fin n, ((x-y) i)^2) < (n : ℝ)*(16*(c*R))^2 := by
    have hcoord (i : Fin n) : ((x-y) i)^2 < (16*(c*R))^2 := by
      have h := hx i
      rw [← Pi.sub_apply] at h
      nlinarith [sq_abs ((x-y) i), mul_pos (sub_pos.mpr h) (by positivity :
        0 < 16*(c*R)+|(x-y) i|)]
    simpa using (Finset.sum_lt_sum (fun i _ => (hcoord i).le)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, hcoord _⟩ :
        (∑ i : Fin n, ((x-y) i)^2) < ∑ _i : Fin n, (16*(c*R))^2)
  have hscale : (n : ℝ)*(16*(c*R))^2 = (8*R)^2 := by
    have hsqrt : Real.sqrt (n : ℝ)^2 = n := Real.sq_sqrt (by positivity)
    rw [hc]
    field_simp
    nlinarith only [hsqrt]
  change spatialLength (x-y) < 8*R
  nlinarith [Analysis.spatialLength_sq (x-y), hsum, hscale,
    show 0 ≤ spatialLength (x-y) by unfold spatialLength; positivity]

/-- Euclidean containment in the terminal cube. -/
private theorem ballAt_subset_cube {n : ℕ} (R c σ : ℝ) (hR : 0 < R)
    (hσ : σ < c/4) (y : Space n) :
    ballAt y (8*(σ*R)) ⊆ cube (2*(c*R)) y := by
  intro x hx i
  have hsum : ((x-y) i)^2 ≤ (spatialLength (x-y))^2 := by
    rw [Analysis.spatialLength_sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ((x-y) j)) (Finset.mem_univ i)
  have hcoord : |(x-y) i| ≤ spatialLength (x-y) := by
    have hlen : 0 ≤ spatialLength (x-y) := by unfold spatialLength; positivity
    nlinarith only [hsum, sq_abs ((x-y) i), abs_nonneg ((x-y) i), hlen]
  have hstep : 8*(σ*R) < 2*(c*R) := by
    nlinarith only [mul_lt_mul_of_pos_right (show 8*σ < 2*c by linarith only [hσ]) hR]
  exact hcoord.trans_lt ((show spatialLength (x-y) < 8*(σ*R) from hx).trans hstep)

/-- Choose the contraction scale and the exact time exponent. -/
private theorem exists_small_iteration_scale {n : ℕ} (hn : 1 ≤ n) {p θ β : ℝ}
    (hp : 1 < p) (hβ : β ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1) :
    ∃ σ χ : ℝ, 0 < σ ∧ σ < (1/(2*Real.sqrt (n:ℝ)))/4 ∧ 8*σ < 1 ∧
      θ^(2-p)*σ^p < min β (1/2:ℝ) ∧
      χ = p + (2-p)*Real.log θ/Real.log σ ∧ 1 < χ := by
  let c : ℝ := 1/(2*Real.sqrt (n:ℝ))
  let a := θ^(2-p)
  let m := min β (1/2:ℝ)
  let v := (2-p)*Real.log θ
  let l := |v|/(p-1)+1
  have hc : 0 < c := by dsimp only [c]; positivity
  have ha : 0 < a := Real.rpow_pos_of_pos hθ.1 _
  have hm : 0 < m := lt_min hβ.1 (by norm_num)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp₁ : 0 < p-1 := sub_pos.mpr hp
  let b := (m/a)^(1/p)
  have hb : 0 < b := Real.rpow_pos_of_pos (div_pos hm ha) _
  let d := min (min (c/4) (1/8:ℝ)) (min b (Real.exp (-l)))
  have hd : 0 < d := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min hb (Real.exp_pos _))
  let σ := d/2
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσd : σ < d := by dsimp only [σ]; linarith
  have hσc : σ < c/4 := hσd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hσ₈ : σ < 1/8 := hσd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hσb : σ < b := hσd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσe : σ < Real.exp (-l) :=
    hσd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpow : b^p = m/a := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_nonneg hm.le ha.le), one_div, inv_mul_cancel₀ hp₀.ne', Real.rpow_one]
  have hρ : a*σ^p < m := by
    rw [← lt_div_iff₀' ha, ← hpow]
    exact Real.rpow_lt_rpow hσ.le hσb hp₀
  have hLog : Real.log σ < -l := by
    rw [← Real.log_exp (-l)]
    exact Real.log_lt_log hσ hσe
  have hs₀ : 0 < -Real.log σ := neg_pos.mpr (Real.log_neg hσ (by linarith))
  have hv : v / (-Real.log σ) < p-1 := by
    have hq : |v| / (p-1) < -Real.log σ := by dsimp only [l] at hLog; linarith
    rw [div_lt_iff₀ hp₁] at hq
    rw [mul_comm] at hq
    exact (div_lt_iff₀ hs₀).mpr ((le_abs_self v).trans_lt hq)
  have hχ : 1 < p + v/Real.log σ := by
    rw [div_neg] at hv
    linarith only [hv]
  exact ⟨σ, _, hσ, hσc, by linarith, hρ, rfl, hχ⟩

/-- The Euclidean receiving ball is open. -/
private theorem isOpen_ballAt {n : ℕ} (y : Space n) (r : ℝ) : IsOpen (ballAt y r) := by
  apply isOpen_lt _ continuous_const
  simpa only [Analysis.spatialLength_eq_norm, Function.comp_apply,
    HilbertVec.ofVecL_apply, Pi.sub_apply, id_eq] using
    ((HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm

/-- In dimension at least one, iterate structural oscillation contraction on nested cylinders with
intrinsic clocks and simultaneous upper and lower bounds. -/
private theorem exists_iterationEstimate_of_contraction {n : ℕ} (hn : 1 ≤ n)
    {p : Exponent} {ν Λ KD β θ : ℝ} (hKD : 0 < KD) (hβ : β ∈ Ioo 0 1)
    (hθ : θ ∈ Ioo 0 1) (hStep : ContractionEstimate n p ν Λ KD β θ) :
    ∃ K σ χ : ℝ, 0 < K ∧ K = KD*(1/(2*Real.sqrt (n : ℝ)))^p.val ∧
      0 < σ ∧ σ < (1/(2*Real.sqrt (n : ℝ)))/4 ∧ 8*σ < 1 ∧
      θ^(2-p.val)*σ^p.val < min β (1/2 : ℝ) ∧
      χ = p.val + (2-p.val)*Real.log θ/Real.log σ ∧ 1 < χ ∧
      IterationEstimate n p ν Λ K β θ σ χ := by
  classical
  obtain ⟨σ, χ, hσ, hσc, hσ8, hρ, hχ, hχ1⟩ :=
    exists_small_iteration_scale hn p.one_lt hβ hθ
  let c : ℝ := 1/(2*Real.sqrt (n:ℝ))
  let K : ℝ := KD*c^p.val
  have hc : 0 < c := by dsimp [c]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hσ1 : σ < 1 := by linarith
  have hρβ := hρ.trans_le (min_le_left β (1/2))
  have hRatioNonneg : 0 ≤ θ^(2-p.val)*σ^p.val :=
    mul_nonneg (Real.rpow_nonneg hθ.1.le _) (Real.rpow_nonneg hσ.le _)
  have hRatioLeOne : θ^(2-p.val)*σ^p.val ≤ 1 :=
    (hρ.trans_le (min_le_right β (1/2))).le.trans (by norm_num)
  refine ⟨K, σ, χ, hK, rfl, hσ, hσc, hσ8, hρ, hχ, hχ1, ?_⟩
  intro R₀ ω₀ top x₀ hR₀ hω₀ c R ω H S C T
  have hRpos (j : ℕ) : 0 < R j := mul_pos (pow_pos hσ j) hR₀
  have hωpos (j : ℕ) : 0 < ω j := mul_pos (pow_pos hθ.1 j) hω₀
  have hHpos (j : ℕ) : 0 < H j :=
    mul_pos (mul_pos hK (Real.rpow_pos_of_pos (hωpos j) _)) (Real.rpow_pos_of_pos (hRpos j) _)
  have hRsucc (j : ℕ) : R (j+1) = σ * R j := by dsimp [R]; rw [pow_succ]; ring
  have hωsucc (j : ℕ) : ω (j+1) = θ * ω j := by dsimp [ω]; rw [pow_succ]; ring
  have hHsucc (j : ℕ) : H (j+1) = H j * (θ^(2-p.val)*σ^p.val) := by
    dsimp only [H]
    rw [hRsucc, hωsucc, Real.mul_rpow hθ.1.le (hωpos j).le,
      Real.mul_rpow hσ.le (hRpos j).le]
    ring
  have hσχ : σ^χ = θ^(2-p.val)*σ^p.val := by
    rw [hχ, Real.rpow_def_of_pos hσ, Real.rpow_def_of_pos hθ.1, Real.rpow_def_of_pos hσ,
      ← Real.exp_add]
    apply congrArg Real.exp
    field_simp [ne_of_lt (Real.log_neg hσ hσ1)]
    ring
  have hClock (j : ℕ) : H j = H 0 * (θ^(2-p.val)*σ^p.val)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [hHsucc, ih, pow_succ]; ring
  have hOuter (j : ℕ) : cube (16*(c*R j)) x₀ ⊆ ballAt x₀ (8*R j) :=
    cube_subset_ballAt hn (R j) c (hRpos j) rfl x₀
  have hInside (j : ℕ) : ballAt x₀ (8*R (j+1)) ⊆ cube (2*(c*R j)) x₀ := by
    rw [hRsucc]
    exact ballAt_subset_cube (R j) c σ (hRpos j) hσc x₀
  have hTimeFit (j : ℕ) : H (j+1) < β*H j := by
    rw [hHsucc, mul_comm β]
    exact mul_lt_mul_of_pos_left hρβ (hHpos j)
  have hNext (j : ℕ) : S (j+1) ⊆ T j :=
    Set.prod_mono (hInside j) (Ioo_subset_Ioo (by linarith [hTimeFit j]) le_rfl)
  refine ⟨fun j => ⟨hClock j, ?_⟩,
    fun j => Set.prod_mono (closure_mono (hOuter j)) Subset.rfl,
    fun j => ⟨hTimeFit j, Set.prod_mono (hInside j)
      (Icc_subset_Icc (by linarith [hTimeFit j]) le_rfl)⟩, ?_⟩
  · rw [mul_comm (j : ℝ) χ, Real.rpow_mul hσ.le, Real.rpow_natCast, hσχ]
    exact hClock j
  intro A hA U u G hu hStart m hBound
  have hCover (j : ℕ) : closure (ballAt x₀ (8*R j)) ×ˢ Icc (top-H j) top ⊆ U := by
    have hRle : R j ≤ R₀ := mul_le_of_le_one_left hR₀.le (pow_le_one₀ hσ.le hσ1.le)
    have hHle : H j ≤ H 0 := by
      rw [hClock j]
      exact mul_le_of_le_one_right (hHpos 0).le
        (pow_le_one₀ hRatioNonneg hRatioLeOne)
    refine (Set.prod_mono (closure_mono ?_) (Icc_subset_Icc (by linarith) le_rfl)).trans hStart
    intro x hx
    exact (show spatialLength (x-x₀) < 8*R j from hx).trans_le
      (mul_le_mul_of_nonneg_left hRle (by norm_num))
  have hCsub (j : ℕ) : C j ⊆ S j := Set.prod_mono (hOuter j) Subset.rfl
  let State (j : ℕ) := {l : ℝ // ∀ᵐ z ∂volume.restrict (S j), l ≤ u z ∧ u z ≤ l+ω j}
  let initial : State 0 := ⟨m, by simpa [ω] using hBound⟩
  have step (j : ℕ) (st : State j) :
      ∃ l : ℝ, ∀ᵐ z ∂volume.restrict (T j), l ≤ u z ∧ u z ≤ l+θ*ω j := by
    have hScale : KD*(ω j)^(2-p.val)*(c*R j)^p.val = H j := by
      dsimp [H,K]
      rw [Real.mul_rpow hc.le (hRpos j).le]
      ring
    have hApply := hStep A hA U u G hu x₀ top st.val (c*R j) (ω j)
      (mul_pos hc (hRpos j)) (hωpos j)
    dsimp only at hApply
    rw [hScale] at hApply
    exact hApply ((Set.prod_mono (closure_mono (hOuter j)) Subset.rfl).trans (hCover j))
      (st.property.filter_mono (ae_mono (Measure.restrict_mono (hCsub j) le_rfl)))
  let next (j : ℕ) (st : State j) : State (j+1) :=
    ⟨Classical.choose (step j st), by
      rw [hωsucc]
      exact (Classical.choose_spec (step j st)).filter_mono
        (ae_mono (Measure.restrict_mono (hNext j) le_rfl))⟩
  let states : (j : ℕ) → State j := Nat.rec initial next
  let low : ℕ → ℝ := fun j => (states j).val
  have hSource (j : ℕ) :
      ∀ᵐ z ∂volume, z ∈ S j → low j ≤ u z ∧ u z ≤ low j+ω j :=
    (ae_restrict_iff' ((isOpen_ballAt _ _).prod isOpen_Ioo).measurableSet).mp (states j).property
  have hReceiver (j : ℕ) :
      ∀ᵐ z ∂volume, z ∈ T j → low (j+1) ≤ u z ∧ u z ≤ low (j+1)+θ*ω j := by
    have hMeas : MeasurableSet (T j) := by
      dsimp only [T, cube]
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn
        (by positivity : 0 < 2*(c*R j)) x₀]
      exact (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
    exact (ae_restrict_iff' hMeas).mp (Classical.choose_spec (step j (states j)))
  have hGood := (ae_all_iff.mpr hSource).and (ae_all_iff.mpr hReceiver)
  refine ⟨low, rfl, _, ae_iff.mp hGood, ?_⟩
  intro z hz j
  have h := not_not.mp hz
  exact ⟨h.1 j, fun hz => h.1 j (hCsub j hz), h.2 j, fun hz => h.2 j (hNext j hz)⟩

end Internal

/-- In dimension at least two and for p > 2, structural contraction, the change to Euclidean radius
and the fixed-top iterated bounds use the same structural constants. -/
theorem exists_degenerate_iteration (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ KD β θ σ χ K : ℝ,
      (0 < KD ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
        (∀ (A : StructureOperator n), IsPStructure p ν Λ A →
           ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
           IsWeakSolutionWith p A U u G →
           ∀ (y : Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
             let H : ℝ := KD * ω^(2-p.val) * r^p.val
             closure (cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U →
             (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m+ω) →
             ∃ l : ℝ, ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (e-β*H) e),
               l ≤ u z ∧ u z ≤ l+θ*ω) ∧
        ∀ (u : Space n × ℝ → ℝ) (y : Space n) (e m r H : ℝ), 0 < r → 0 < H →
          (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m) →
          ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (e-β*H) e), u z = m) ∧
      (0 < K ∧ K = KD*(1/(2*Real.sqrt (n : ℝ)))^p.val ∧
        0 < σ ∧ σ < (1/(2*Real.sqrt (n : ℝ)))/4 ∧ 8*σ < 1 ∧
        θ^(2-p.val)*σ^p.val < min β (1/2 : ℝ) ∧
        χ = p.val + (2-p.val)*Real.log θ/Real.log σ ∧ 1 < χ ∧
        ∀ (R₀ ω₀ top : ℝ) (x₀ : Space n), 0 < R₀ → 0 < ω₀ →
          let c : ℝ := 1/(2*Real.sqrt (n : ℝ))
          let R := fun j : ℕ => σ^j * R₀
          let ω := fun j : ℕ => θ^j * ω₀
          let H := fun j : ℕ => K * (ω j)^(2-p.val) * (R j)^p.val
          let S := fun j => ballAt x₀ (8*R j) ×ˢ Ioo (top-H j) top
          let C := fun j => cube (16*(c*R j)) x₀ ×ˢ Ioo (top-H j) top
          let T := fun j => cube (2*(c*R j)) x₀ ×ˢ Ioo (top-β*H j) top
          (∀ j, H j = H 0 * (θ^(2-p.val)*σ^p.val)^j ∧ H j = H 0 * σ^((j : ℝ)*χ)) ∧
          (∀ j, closure (cube (16*(c*R j)) x₀) ×ˢ Icc (top-H j) top ⊆
              closure (ballAt x₀ (8*R j)) ×ˢ Icc (top-H j) top) ∧
          (∀ j, H (j+1) < β*H j ∧
            ballAt x₀ (8*R (j+1)) ×ˢ Icc (top-H (j+1)) top ⊆
              cube (2*(c*R j)) x₀ ×ˢ Icc (top-β*H j) top) ∧
          ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
            ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
              IsWeakSolutionWith p A U u G →
              closure (ballAt x₀ (8*R₀)) ×ˢ Icc (top-H 0) top ⊆ U →
              ∀ m : ℝ, (∀ᵐ z ∂volume.restrict (S 0), m ≤ u z ∧ u z ≤ m+ω₀) →
              ∃ low : ℕ → ℝ, low 0 = m ∧
                ∃ N : Set (Space n × ℝ), volume N = 0 ∧
                  ∀ z ∉ N, ∀ j : ℕ,
                    (z ∈ S j → low j ≤ u z ∧ u z ≤ low j+ω j) ∧
                    (z ∈ C j → low j ≤ u z ∧ u z ≤ low j+ω j) ∧
                    (z ∈ T j → low (j+1) ≤ u z ∧ u z ≤ low (j+1)+θ*ω j) ∧
                    (z ∈ S (j+1) → low (j+1) ≤ u z ∧ u z ≤ low (j+1)+θ*ω j)) := by
  obtain ⟨KD, β, θ, hKD, hβ, hθ, hC, hZero⟩ :=
    exists_degenerate_contraction n hn p hp hν hΛ
  obtain ⟨K, σ, χ, hK, hKrel, hσ, hσc, hσ₈, hdecay, hχ, hχ₁, hIter⟩ :=
    Internal.exists_iterationEstimate_of_contraction (by omega) hKD hβ hθ hC
  exact ⟨KD, β, θ, σ, χ, K, ⟨hKD,hβ,hθ,hC,hZero⟩,
    ⟨hK,hKrel,hσ,hσc,hσ₈,hdecay,hχ,hχ₁,hIter⟩⟩

/-- The joint oscillation iteration at the p-Laplace field for degenerate exponents in dimensions
at least two. -/
example {n : ℕ} (p : Exponent) (hn : 2 ≤ n) (hp : 2 < p.val) :
    type_of% (Regularity.Internal.Resolutivity.Regularity.exists_intrinsic_interval_step
      p (show 1 ≤ n by omega)) := by
  obtain ⟨KD, β, θ, σ, q, K, ⟨hKD,hβ,hθ,hC,hZero⟩,
      ⟨_,hKrel,hσ,hσc,hσ8,hRatio,hq,hq1,hI⟩⟩ :=
    exists_degenerate_iteration n hn p hp (ν := 1) (Λ := 1) zero_lt_one zero_lt_one
  have hCube (y : Space n) (r : ℝ) (hr : 0 < r) :
      cube r y = {x : Space n | ‖x - y‖ < r} := by
    simp only [cube]
    rw [Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega) hr y]
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have hc : 0 < (1/(2*Real.sqrt (n : ℝ))) := by positivity
  refine ⟨KD, β, θ, σ, q, K, ⟨hKD,hβ,hθ,?_,?_⟩, ⟨hσ,hσc,hσ8,hRatio,hq,hq1,hKrel,?_⟩, ?_⟩
  · intro U hU u hu y e m r ω hr hω hCover hB
    rw [← hCube y _ (by positivity)] at hCover hB
    rw [← hCube y _ (by positivity)]
    obtain ⟨G, hG⟩ := (isWeakSolution_pLaplace_of_isOpen hU).2 hu
    exact hC _ (isPStructure_pLaplace p) U u G hG y e m r ω hr hω hCover hB
  · intro U _ u _ y e m r ω hr hω _ hB
    rw [← hCube y _ (by positivity)] at hB
    rw [← hCube y _ (by positivity)]
    have hH : 0 < KD*ω^(2-p.val)*r^p.val := by positivity
    have hB' : ∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo (e-KD*ω^(2-p.val)*r^p.val) e),
        m ≤ u z ∧ u z ≤ m := hB.mono (fun z hz => ⟨le_of_eq hz.symm, le_of_eq hz⟩)
    simpa only [mul_assoc] using hZero u y e m r (KD*ω^(2-p.val)*r^p.val) hr hH hB'
  · intro R ω top y hR hω Rj ωj Hj
    have hRj (j : ℕ) : 0 < Rj j := by dsimp [Rj]; positivity
    have hGeo := hI R ω top y hR hω
    refine ⟨hGeo.1, ?_, ?_⟩
    · intro j
      rw [← hCube y _ (by positivity : 0 < 16*(1/(2*Real.sqrt (n : ℝ)))*Rj j),
        mul_assoc]
      exact hGeo.2.1 j
    · intro j
      rw [← hCube y _ (by positivity : 0 < 2*(1/(2*Real.sqrt (n : ℝ)))*Rj j),
        mul_assoc]
      exact (hGeo.2.2.1 j).2
  · intro U hU u G hRaw y e R ω m hR hω c H Hnext Rj ωj Hj hCover hB
    have hu : Coefficient.IsWeakSolutionWith p (pLaplace p) U u G :=
      (isWeakSolutionWith_pLaplace_of_isOpen hU).2 ⟨hRaw.1, fun φ => (hRaw.2 φ).2⟩
    have hRj (j : ℕ) : 0 < Rj j := by dsimp [Rj]; positivity
    have hGeo := hI R ω e y hR hω
    have hOut : closure (cube (16*(c*R)) y) ×ˢ Icc (e-H) e ⊆ U :=
      (by simpa only [pow_zero,one_mul] using hGeo.2.1 0 : _ ⊆ closure (ballAt y (8*R)) ×ˢ Icc (e-H) e).trans hCover
    have hMeasC : MeasurableSet (cube (16*(c*R)) y ×ˢ Ioo (e-H) e) := by
      simp only [cube]
      rw [Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega)
        (by positivity : 0 < 16*(c*R))]
      exact (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
    have hMeasT : MeasurableSet (cube (2*(c*R)) y ×ˢ Ioo (e-β*H) e) := by
      simp only [cube]
      rw [Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega)
        (by positivity : 0 < 2*(c*R))]
      exact (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
    have hMeasS : MeasurableSet (ballAt y (8*(σ*R)) ×ˢ Ioo (e-Hnext) e) :=
      ((Internal.isOpen_ballAt _ _).prod isOpen_Ioo).measurableSet
    obtain ⟨l, hl, N, hN, hSeq⟩ := hGeo.2.2.2 _ (isPStructure_pLaplace p) U u G hu
      (by simpa only [pow_zero,one_mul] using hCover) m
      (by simpa only [pow_zero,one_mul] using hB)
    have hAEN : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), z ∉ N := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hN
    have hC0 := (ae_restrict_iff' hMeasC).2 (hAEN.mono (fun z hz hzC => by
      have hh := (hSeq z hz 0).2.1 (by simpa only [pow_zero,one_mul] using hzC)
      simpa [hl, ωj] using hh))
    have hT0 := (ae_restrict_iff' hMeasT).2 (hAEN.mono (fun z hz hzT => by
      have hh := (hSeq z hz 0).2.2.1 (by simpa only [pow_zero,one_mul] using hzT)
      simpa [ωj] using hh))
    have hS1 := (ae_restrict_iff' hMeasS).2 (hAEN.mono (fun z hz hzS => by
      have hh := (hSeq z hz 0).2.2.2 (by simpa only [Nat.zero_add,pow_one] using hzS)
      simpa [ωj] using hh))
    have hFit : Hnext < β*H := by simpa only [Nat.zero_add,pow_zero,pow_one,one_mul] using (hGeo.2.2.1 0).1
    have hClosed : ballAt y (8*(σ*R)) ×ˢ Icc (e-Hnext) e ⊆
        cube (2*(c*R)) y ×ˢ Icc (e-β*H) e := by
      simpa only [Nat.zero_add,pow_zero,pow_one,one_mul] using (hGeo.2.2.1 0).2
    have hOpen : ballAt y (8*(σ*R)) ×ˢ Ioo (e-Hnext) e ⊆
        cube (2*(c*R)) y ×ˢ Ioo (e-β*H) e := fun z hz =>
      ⟨(hClosed ⟨hz.1, Ioo_subset_Icc_self hz.2⟩).1, by
        constructor
        · linarith [hz.2.1]
        · exact hz.2.2⟩
    rw [← hCube y _ (by positivity : 0 < 16*c*R), ← hCube y _ (by positivity : 0 < 2*c*R),
      mul_assoc 16 c R, mul_assoc 2 c R]
    refine ⟨⟨hOut,hC0,hFit,hOpen,l 1,by ring,hT0,hS1⟩, ⟨l,hl,fun j => by ring,N,hN,?_⟩⟩
    intro z hz j
    rw [← hCube y _ (by positivity : 0 < 16*c*Rj j), ← hCube y _ (by positivity : 0 < 2*c*Rj j),
      mul_assoc 16 c (Rj j), mul_assoc 2 c (Rj j)]
    exact hSeq z hz j

/-- Fixed-top interval bounds from oscillation reduction at the p-Laplace field for
degenerate exponents in dimensions at least two. -/
example {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p := by
  obtain ⟨KD, β, θ, σ, χ, K, ⟨_,_,hθ,_,_⟩, ⟨hK,_,hσ,_,hσ8,hRatio,hχ,hχ₁,hI⟩⟩ :=
    exists_degenerate_iteration n hn p hp (ν := 1) (Λ := 1) zero_lt_one zero_lt_one
  refine ⟨K, θ, σ, χ, hK, hθ, hσ, hσ8, hRatio.trans_le (min_le_right _ _), hχ, hχ₁, ?_⟩
  intro R₀ ω₀ top x₀ hR₀ hω₀ R ω H B U hU hCover u G hRaw hBound j
  have hu : Coefficient.IsWeakSolutionWith p (pLaplace p) U u G :=
    (isWeakSolutionWith_pLaplace_of_isOpen hU).2 ⟨hRaw.1, fun φ => (hRaw.2 φ).2⟩
  let S := fun j => ballAt x₀ (8*R j) ×ˢ Ioo (top-H j) top
  have hInit : ∀ᵐ z ∂volume.restrict (S 0), |u z| ≤ ω₀/2 := by
    refine hBound.filter_mono (ae_mono (Measure.restrict_mono ?_ le_rfl))
    exact (Set.prod_mono (by simpa only [R,pow_zero,one_mul] using
      (subset_closure : ballAt x₀ (8*R₀) ⊆ closure (ballAt x₀ (8*R₀))))
      Ioo_subset_Icc_self).trans hCover
  have hInit' : ∀ᵐ z ∂volume.restrict (S 0), -ω₀/2 ≤ u z ∧ u z ≤ -ω₀/2+ω₀ :=
    hInit.mono fun z hz => by
      have hh := abs_le.mp hz
      constructor <;> linarith
  obtain ⟨l, _, N, hN, hSeq⟩ := (hI R₀ ω₀ top x₀ hR₀ hω₀).2.2.2
    _ (isPStructure_pLaplace p) U u G hu hCover (-ω₀/2) hInit'
  refine ⟨l j, l j + ω j, by ring, ?_⟩
  have hAEN : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), z ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hN
  exact (ae_restrict_iff' ((Internal.isOpen_ballAt _ _).prod isOpen_Ioo).measurableSet).2
    (hAEN.mono fun z hz hzS => (hSeq z hz j).1 hzS)

end PParabolic.Coefficient.Continuity
