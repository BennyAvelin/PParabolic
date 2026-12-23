/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Singular.Definitions
import PParabolic.Coefficient.Wiener.Singular.Excess
import PParabolic.Coefficient.Wiener.Singular.Scales

/-! The singular level induction on nested intrinsic balls. -/

public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
open PParabolic.Boundary.Necessity (iterationTime)
open PParabolic.Boundary.Internal.Necessity (iteration_time_identities)
open PParabolic.Capacity.Necessity (dyadicTime intrinsicRadius_pos regularizationAlpha)
open PParabolic.Capacity.Internal.Necessity (dyadicTime_pos lambda_pos)
open PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn)
open PParabolic.Equation.LocalEnergy.Weak.Trace (closedWindowInclusion restrictPath)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Trace
  (quasiMeasurePreserving_timeWindowInclusion restrictValue_ae spatialRestrictPath
    spatialRestrictPath_raw)
open PParabolic.FunctionSpaces (spatialMeasure)
open PParabolic.FunctionSpaces.Evolution (ClosedTime HPath timeMeasure)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

private theorem lateral_scale {p b s R : ℝ} (hp : p < 2) (hb : 0 < b) (hs : 0 < s)
    (hR : R ^ p = b ^ (p - 2) * s) :
    (2 * s / R ^ p) ^ (1 / (2 - p)) = (2 : ℝ) ^ (1 / (2 - p)) * b := by
  have hpow : 0 < b ^ (p - 2) := Real.rpow_pos_of_pos hb _
  have hquot : 2 * s / R ^ p = 2 * b ^ (2 - p) := by
    rw [hR, show 2 - p = -(p - 2) by ring, Real.rpow_neg hb.le]
    field_simp
  have hexp : (2 - p) * (1 / (2 - p)) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr hp)]
  rw [hquot, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hb.le _),
    ← Real.rpow_mul hb.le, hexp, Real.rpow_one]

set_option linter.unusedVariables false in
/-- Uniform levels carry the slab source mass as excess to the next ball. -/
theorem nested_level_induction (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (C₀ : ℝ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (b : ℤ → ℝ)
      (hb : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j)
      (hbs : Summable (fun k : ℕ => b ((N : ℤ) - 1 + (k : ℤ))))
      (hbr : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
        regularizationAlpha p.val * b j ≤ b (j + 1) ∧
          b (j + 1) ≤ (regularizationAlpha p.val)⁻¹ * b j),
      let c := fun j : ℤ => C * ∑ k ∈ Finset.range ((j - ((N : ℤ) - 1) + 1).toNat),
        b ((N : ℤ) - 1 + (k : ℤ))
      let r := fun j : ℤ => Capacity.Necessity.intrinsicRadius p.val (b j) j
      c ((N : ℤ) - 2) = 0 ∧
      (∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 ≤ c j ∧ c j ≤ c (j + 1) ∧
        c j ≤ C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ)))) ∧
      (∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (D : Set (Space n)) (hD : IsOpen D) (t₀ t₁ : ℝ)
        (hslabs : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
          iterationSlab (n := n) p b j ⊆ spaceTimeCylinder D t₀ t₁)
        (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (H : ℝ)
        (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D t₀ t₁) u G f)
        (henergy : HasEnergyOn p D t₀ t₁ u G)
        (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D t₀ t₁), u z ∈ Icc 0 H)
        (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D t₀ t₁), 0 ≤ f z)
        (P : HPath D t₀ t₁)
        (hP : ∀ᵐ t ∂timeMeasure t₀ t₁,
          (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
        (ht : ∀ j : ℤ, (N : ℤ) - 2 ≤ j → iterationTime j ∈ Icc t₀ t₁)
        (hstart : P ⟨iterationTime ((N : ℤ) - 2), ht _ le_rfl⟩ = 0)
        (hbudget : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
          (∫ z in iterationSlab (n := n) p b j, f z) ≤
            C₀ * b j * (Capacity.Necessity.intrinsicRadius p.val (b j) j) ^ n),
        ∀ j : ℤ, (N : ℤ) - 1 ≤ j → ∀ hj : (N : ℤ) - 2 ≤ j,
          (∫ x in euclideanBall (n := n) (r (j + 1)),
            max ((P ⟨iterationTime j, ht j hj⟩ : Space n → ℝ) x - c j) 0) ≤
            ∫ z in iterationSlab (n := n) p b j, f z) := by
  let θ : ℝ := (2 : ℝ) ^ (-1 / (2 * p.val))
  have hθ₀ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ₁ : θ < 1 := by
    dsimp [θ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  obtain ⟨K, hK, hexcess⟩ := final_time_excess hn p hp hp₂ ν Λ ν₁ θ hθ₀ hθ₁
  let α := regularizationAlpha p.val
  have hα : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  let lam := (n : ℝ) * (p.val - 2) + p.val
  have hlam : 0 < lam := by
    simpa only [lam, add_comm] using lambda_pos n p.val hn (hp.singular_threshold_and_energy hn p).1
  let q := p.val / lam
  have hq : 0 < q := div_pos p.pos hlam
  let Kmass := (max C₀ 0) ^ q * α⁻¹
  let Kside : ℝ := (2 : ℝ) ^ (1 / (2 - p.val))
  have hKmass : 0 ≤ Kmass :=
    mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (inv_nonneg.mpr hα.le)
  have hKside : 0 < Kside := Real.rpow_pos_of_pos (by norm_num) _
  let C := K * (Kmass + Kside)
  have hC : 0 < C := mul_pos hK (add_pos_of_nonneg_of_pos hKmass hKside)
  refine ⟨C, hC, ?_⟩
  intro N b hb hbs hbr c r
  let first : ℤ := (N : ℤ) - 1
  have hterm (k : ℕ) : 0 ≤ b (first + (k : ℤ)) := (hb _ (by omega)).le
  have hzero : c ((N : ℤ) - 2) = 0 := by
    have hlen : ((N : ℤ) - 2 - first + 1).toNat = 0 := by dsimp [first]; omega
    change C * (∑ k ∈ Finset.range ((N : ℤ) - 2 - first + 1).toNat,
      b (first + (k : ℤ))) = 0
    rw [hlen, Finset.range_zero, Finset.sum_empty, mul_zero]
  have hinc (j : ℤ) (hj : first ≤ j) : c j = c (j - 1) + C * b j := by
    let k := (j - first).toNat
    have hprev : (j - 1 - first + 1).toNat = k := by dsimp [k]; omega
    have hcur : (j - first + 1).toNat = k + 1 := by dsimp [k]; omega
    have hindex : first + (k : ℤ) = j := by dsimp [k]; omega
    change C * (∑ i ∈ Finset.range (j - first + 1).toNat, b (first + (i : ℤ))) =
      C * (∑ i ∈ Finset.range (j - 1 - first + 1).toNat, b (first + (i : ℤ))) + C * b j
    rw [hprev, hcur, Finset.sum_range_succ, hindex, mul_add]
  have hc (j : ℤ) : 0 ≤ c j :=
    mul_nonneg hC.le (Finset.sum_nonneg fun k _ => hterm k)
  refine ⟨hzero, ?_, ?_⟩
  · intro j hj
    refine ⟨hc j, ?_, mul_le_mul_of_nonneg_left (hbs.sum_le_tsum _ (fun k _ => hterm k)) hC.le⟩
    rw [hinc (j + 1) (by omega), add_sub_cancel_right]
    exact le_add_of_nonneg_right (mul_nonneg hC.le (hb _ (by omega)).le)
  intro A _ D hD t₀ t₁ hslabs u f G H hu henergy hub hf P hP ht hstart hbudget
  obtain ⟨hratio, _, _⟩ := iteration_radius_ratio hn p hp hp₂ N b hb hbr
  let mass : ℤ → ℝ := fun j => ∫ z in iterationSlab (n := n) p b j, f z
  let S (j : ℤ) := ∀ hj : (N : ℤ) - 2 ≤ j,
    sliceExcess (euclideanBall (r (j + 1))) (P ⟨iterationTime j, ht j hj⟩) (c j) ≤ mass j
  have hstep (j : ℤ) (hj : first ≤ j) (hprev : first ≤ j - 1 → S (j - 1)) : S j := by
    intro hjtime
    let a := iterationTime (j - 1)
    let T := 2 * dyadicTime j
    let B := euclideanBall (n := n) (r j)
    let Bθ := euclideanBall (n := n) (θ * r j)
    let Bnext := euclideanBall (n := n) (r (j + 1))
    have hr : 0 < r j := intrinsicRadius_pos _ _ _ (hb j hj)
    have hT : 0 < T := mul_pos (by norm_num) (dyadicTime_pos j)
    have haT : a ≤ a + T := le_add_of_nonneg_right hT.le
    have hend : a + T = iterationTime j := by
      obtain ⟨hbot, htop, _, _⟩ := iteration_time_identities j
      dsimp only [a, T]
      rw [hbot, htop]
      ring
    have hslab : iterationSlab (n := n) p b j = spaceTimeCylinder B a (a + T) := by
      rw [hend]
      rfl
    have hsub : spaceTimeCylinder B a (a + T) ⊆ spaceTimeCylinder D t₀ t₁ := by
      rw [← hslab]
      exact hslabs j hj
    obtain ⟨mid, hmid⟩ := nonempty_Ioo.mpr (lt_add_of_pos_right a hT)
    have hBD : B ⊆ D := fun x hx => (hsub (show (x, mid) ∈ _ from ⟨hx, hmid⟩)).1
    have hjbot : (N : ℤ) - 2 ≤ j - 1 := by dsimp [first] at hj; omega
    have hbot : t₀ ≤ a := (ht (j - 1) hjbot).1
    have htop : a + T ≤ t₁ := by
      rw [hend]
      exact (ht j hjtime).2
    have hmeasure := Measure.restrict_mono hsub
      (le_rfl : (volume : Measure (Space n × ℝ)) ≤ volume)
    -- The slab endpoints are restrictions of the corresponding ambient slices.
    let Q := spatialRestrictPath hBD (restrictPath P hbot htop)
    have hQ : ∀ᵐ t ∂timeMeasure a (a + T),
        (fun x => u (x, t.val)) =ᵐ[spatialMeasure B] (Q.interior t : Space n → ℝ) := by
      have htime := (quasiMeasurePreserving_timeWindowInclusion hbot htop).ae hP
      refine (spatialRestrictPath_raw hBD (restrictPath P hbot htop) ?_).mono fun _ ht => ht.symm
      exact htime.mono fun _ ht => ht.symm
    have hslice (s : ClosedTime a (a + T)) (t : ClosedTime t₀ t₁) (hst : s.val = t.val) :
        (Q s : Space n → ℝ) =ᵐ[spatialMeasure B] (P t : Space n → ℝ) := by
      have heq : closedWindowInclusion hbot htop s = t := Subtype.ext hst
      change (Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hBD
        (P (closedWindowInclusion hbot htop s)) : Space n → ℝ) =ᵐ[spatialMeasure B] _
      rw [heq]
      exact restrictValue_ae hBD (P t)
    let sBot : ClosedTime a (a + T) := ⟨a, left_mem_Icc.mpr haT⟩
    let sTop : ClosedTime a (a + T) := ⟨a + T, right_mem_Icc.mpr haT⟩
    let E := sliceExcess B (Q sBot) (c (j - 1))
    let L := excessLevel n p K (r j) T E (c (j - 1))
    have hbound : sliceExcess Bθ (Q sTop) L ≤ mass j := by
      change sliceExcess Bθ (Q sTop) L ≤ ∫ z in iterationSlab (n := n) p b j, f z
      rw [hslab]
      exact hexcess A (r j) T hr hT a H u f G
        (hu.restrict ((Analysis.isOpen_euclideanBall _).prod isOpen_Ioo) hsub)
        (HasEnergyOn.Internal.restrict henergy hBD (Ioo_subset_Ioo hbot htop))
        (ae_mono hmeasure hub) (ae_mono hmeasure hf) haT Q hQ (c (j - 1)) (hc _)
    have hE : E = sliceExcess B (P ⟨iterationTime (j - 1), ht _ hjbot⟩) (c (j - 1)) := by
      apply integral_congr_ae
      filter_upwards [hslice sBot ⟨iterationTime (j - 1), ht _ hjbot⟩ rfl] with x hx
      rw [hx]
    have hE₀ : 0 ≤ E := integral_nonneg fun _ => le_max_right _ _
    have hmass : T ^ (-(n : ℝ) / lam) * E ^ q ≤ Kmass * b j := by
      by_cases hjprev : first ≤ j - 1
      · have hcarry : E ≤ mass (j - 1) := by
          rw [hE]
          simpa only [S, B, sub_add_cancel] using hprev hjprev hjbot
        let m := b (j - 1) * r (j - 1) ^ n
        have hm : 0 ≤ m := mul_nonneg (hb _ hjprev).le
          (pow_nonneg (intrinsicRadius_pos _ _ _ (hb _ hjprev)).le _)
        have hbud : mass (j - 1) ≤ max C₀ 0 * m := by
          calc
            mass (j - 1) ≤ C₀ * m := by
              simpa only [m, mul_assoc] using hbudget (j - 1) hjprev
            _ ≤ max C₀ 0 * m := mul_le_mul_of_nonneg_right (le_max_left _ _) hm
        have hratio' : b (j - 1) ≤ α⁻¹ * b j := by
          have h := (hbr (j - 1) hjprev).1
          rw [sub_add_cancel] at h
          rwa [inv_mul_eq_div, le_div_iff₀ hα, mul_comm]
        have hcancel : m ^ q * T ^ (-(n : ℝ) / lam) = b (j - 1) :=
          mass_scale_cancel hn p hp hp₂ N b hb j (by dsimp [first] at hjprev; omega)
        calc
          T ^ (-(n : ℝ) / lam) * E ^ q ≤
              T ^ (-(n : ℝ) / lam) * (max C₀ 0 * m) ^ q :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE₀ (hcarry.trans hbud) hq.le)
              (Real.rpow_nonneg hT.le _)
          _ = (max C₀ 0) ^ q * b (j - 1) := by
            rw [Real.mul_rpow (le_max_right _ _) hm, ← hcancel]
            ring
          _ ≤ Kmass * b j := by
            simpa only [Kmass, mul_assoc] using
              mul_le_mul_of_nonneg_left hratio' (Real.rpow_nonneg (le_max_right C₀ 0) q)
      · have hfirst : j - 1 = (N : ℤ) - 2 := by dsimp [first] at hj hjprev; omega
        have hinit : P ⟨iterationTime (j - 1), ht _ hjbot⟩ = 0 := by
          have htEq : (⟨iterationTime (j - 1), ht _ hjbot⟩ : ClosedTime t₀ t₁) =
              ⟨iterationTime ((N : ℤ) - 2), ht _ le_rfl⟩ :=
            Subtype.ext (congrArg iterationTime hfirst)
          rw [htEq]
          exact hstart
        have hEzero : E = 0 := by
          rw [hE, hinit, show c (j - 1) = 0 from hfirst ▸ hzero]
          unfold sliceExcess
          calc
            _ = ∫ _x, (0 : ℝ) ∂spatialMeasure B := by
              apply integral_congr_ae
              filter_upwards [ae_mono (Measure.restrict_mono hBD le_rfl)
                (Lp.coeFn_zero ℝ 2 (spatialMeasure D))] with x hx
              simp only [hx, Pi.zero_apply, sub_zero, max_self]
            _ = 0 := integral_zero _ _
        rw [hEzero, Real.zero_rpow hq.ne', mul_zero]
        exact mul_nonneg hKmass (hb j hj).le
    have hside : (T / r j ^ p.val) ^ (1 / (2 - p.val)) = Kside * b j :=
      lateral_scale hp₂ (hb _ hj) (dyadicTime_pos j) (iteration_scales hn p hp hp₂ N b hb j hj).1
    have hlevel : L ≤ c j := by
      change c (j - 1) + K * (T ^ (-(n : ℝ) / lam) * E ^ q +
        (T / r j ^ p.val) ^ (1 / (2 - p.val))) ≤ c j
      rw [hside, hinc j hj, show C * b j = K * (Kmass * b j + Kside * b j) by
        dsimp only [C]; ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hmass _) hK.le) _
    have hnextθ : Bnext ⊆ Bθ := by
      have hle : r (j + 1) ≤ θ * r j := (div_le_iff₀ hr).mp (hratio j hj).2
      exact fun _ hx => (show spatialLength _ < r (j + 1) from hx).trans_le hle
    have hθB : Bθ ⊆ B := fun _ hx =>
      (show spatialLength _ < θ * r j from hx).trans (mul_lt_of_lt_one_left hr hθ₁)
    let : IsFiniteMeasure (spatialMeasure B) :=
      isFiniteMeasure_restrict.mpr (Analysis.isBounded_euclideanBall (n := n) (r j)).measure_lt_top.ne
    have hμθ : spatialMeasure Bθ ≤ spatialMeasure B := Measure.restrict_mono hθB le_rfl
    have hμnext : spatialMeasure Bnext ≤ spatialMeasure Bθ := Measure.restrict_mono hnextθ le_rfl
    have hint (l : ℝ) :
        Integrable (fun x => max (Q sTop x - l) 0) (spatialMeasure B) :=
      ((Lp.memLp (Q sTop)).sub (memLp_const l)).pos_part.integrable (by norm_num)
    calc
      _ = sliceExcess Bnext (Q sTop) (c j) := by
        apply integral_congr_ae
        filter_upwards [ae_mono (hμnext.trans hμθ)
          (hslice sTop ⟨iterationTime j, ht j hjtime⟩ hend)] with x hx
        rw [hx]
      _ ≤ sliceExcess Bnext (Q sTop) L := by
        apply integral_mono ((hint _).mono_measure (hμnext.trans hμθ))
          ((hint _).mono_measure (hμnext.trans hμθ))
        exact fun _ => max_le_max_right _ (sub_le_sub_left hlevel _)
      _ ≤ sliceExcess Bθ (Q sTop) L :=
        integral_mono_measure hμnext (Eventually.of_forall fun _ => le_max_right _ _)
          ((hint _).mono_measure hμθ)
      _ ≤ mass j := hbound
  exact Int.leInduction (motive := fun j _ => S j)
    (hstep first le_rfl (fun h => False.elim (by omega)))
    (fun j hj ih => hstep (j + 1) (by omega) (fun _ => by rwa [add_sub_cancel_right]))

/-- A continuous representative on a compact cylinder determines its closed L² path. -/
private theorem continuous_slice_path {U : Set (Space n)} {a d : ℝ}
    (hU : IsOpen U) (hcompact : IsCompact (closure U)) {u : Space n × ℝ → ℝ}
    (hu : ContinuousOn u (closure U ×ˢ Icc a d)) :
    ∃ Q : HPath U a d, ∀ t : ClosedTime a d,
      (fun x => u (x, t.val)) =ᵐ[spatialMeasure U] (Q t : Space n → ℝ) := by
  let μ := spatialMeasure U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hcompact.isBounded.subset subset_closure).measure_lt_top.ne
  let K := closure U ×ˢ Icc a d
  have hK : IsCompact K := hcompact.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hu
  have hLp (t : ClosedTime a d) : MemLp (fun x => u (x, t.val)) 2 μ := by
    have hc : ContinuousOn (fun x => u (x, t.val)) U :=
      hu.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨subset_closure hx, t.property⟩)
    exact MemLp.of_bound (hc.aestronglyMeasurable hU.measurableSet) M
      ((ae_restrict_mem hU.measurableSet).mono fun x hx =>
        hM (x, t.val) ⟨subset_closure hx, t.property⟩)
  let Q (t : ClosedTime a d) := (hLp t).toLp _
  have hQ : Continuous Q := by
    rw [Metric.continuous_iff]
    intro t ε hε
    let L : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
    have hL : 0 ≤ L := by dsimp [L]; positivity
    let η := ε / (L + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hu) η hη
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hbound : ∀ᵐ x ∂μ, ‖(Q s - Q t : FunctionSpaces.ValueLp U) x‖ ≤ η := by
      filter_upwards [(hLp s).coeFn_toLp, (hLp t).coeFn_toLp, Lp.coeFn_sub (Q s) (Q t),
        ae_restrict_mem hU.measurableSet] with x hsx htx hsub hx
      rw [hsub, Pi.sub_apply, hsx, htx, ← dist_eq_norm]
      apply (hmod (x, s.val) ⟨subset_closure hx, s.property⟩
        (x, t.val) ⟨subset_closure hx, t.property⟩ ?_).le
      change dist s.val t.val < δ at hs
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hs
    calc
      ‖Q s - Q t‖ ≤ L * η := Lp.norm_le_of_ae_bound hη.le hbound
      _ < (L + 1) * η := mul_lt_mul_of_pos_right (lt_add_of_pos_right L one_pos) hη
      _ = ε := by rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  exact ⟨⟨Q, hQ⟩, fun t => (hLp t).coeFn_toLp.symm⟩

private theorem iteration_time_tendsto :
    Tendsto (fun k : ℕ => iterationTime (k : ℤ)) atTop (𝓝 0) := by
  have hdyadic (k : ℕ) : dyadicTime (k : ℤ) = (1 / 2 : ℝ) ^ k := by
    rw [dyadicTime, Int.cast_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast,
      ← inv_pow, one_div]
  have hlim : Tendsto (fun k : ℕ => dyadicTime (k : ℤ)) atTop (𝓝 0) := by
    simpa only [hdyadic] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  simpa only [iterationTime, mul_zero] using hlim.const_mul (-2)

/-- Close the pointwise estimate using the given levels and ambient closed slices. -/
private theorem point_bound_of_slice_excess {p : Exponent} {N : ℕ} {b c : ℤ → ℝ} {C : ℝ}
    (hb : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j)
    {D : Set (Space n)} {t₀ t₁ : ℝ}
    (hslabs : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      iterationSlab (n := n) p b j ⊆ spaceTimeCylinder D t₀ t₁)
    {u f : Space n × ℝ → ℝ} {P : HPath D t₀ t₁}
    (hP : ∀ᵐ t ∂timeMeasure t₀ t₁,
      (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
    (ht : ∀ j : ℤ, (N : ℤ) - 2 ≤ j → iterationTime j ∈ Icc t₀ t₁)
    (hlevel : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
      c j ≤ C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))))
    (hcarry : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → ∀ hj : (N : ℤ) - 2 ≤ j,
      (∫ x in euclideanBall (n := n) (Capacity.Necessity.intrinsicRadius p.val (b (j + 1)) (j + 1)),
        max ((P ⟨iterationTime j, ht j hj⟩ : Space n → ℝ) x - c j) 0) ≤
        ∫ z in iterationSlab (n := n) p b j, f z) :
    ((∃ τ < (0 : ℝ), ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D t₀ t₁ ∩ {z | τ < z.2}),
        f z = 0) ∧
      (∃ O : Set (Space n × ℝ), IsOpen O ∧ 0 ∈ O ∧ O ⊆ spaceTimeCylinder D t₀ t₁ ∧
        ContinuousOn u O)) → u 0 ≤ C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) := by
  rintro ⟨⟨τ, hτ, hfzero⟩, ⟨O, hO, hOzero, hOsub, huc⟩⟩
  let r (j : ℤ) := Capacity.Necessity.intrinsicRadius p.val (b j) j
  -- Identify the ambient pivot with the continuous representative on a smaller cylinder.
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hO 0 hOzero
  let U := Metric.ball (0 : Space n) (δ / 2)
  have hUzero : (0 : Space n) ∈ U := Metric.mem_ball_self (half_pos hδ)
  have hfit : closure U ×ˢ Icc (-(δ / 2)) (δ / 2) ⊆ O := by
    intro z hz
    apply hδO
    have hx : dist z.1 (0 : Space n) ≤ δ / 2 :=
      Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz.1)
    have ht' : dist z.2 (0 : ℝ) ≤ δ / 2 := by
      rw [Real.dist_eq, sub_zero, abs_le]
      exact hz.2
    change dist z (0, 0) < δ
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hx.trans_lt (half_lt_self hδ), ht'.trans_lt (half_lt_self hδ)⟩
  have hUD : U ⊆ D := fun x hx => (hOsub (hfit
    (show (x, 0) ∈ _ from ⟨subset_closure hx, by constructor <;> linarith only [hδ]⟩))).1
  have hbot : t₀ ≤ -(δ / 2) := (hOsub (hfit
    (show ((0 : Space n), -(δ / 2)) ∈ _ from
      ⟨subset_closure hUzero, left_mem_Icc.mpr (by linarith only [hδ])⟩))).2.1.le
  have htop : δ / 2 ≤ t₁ := (hOsub (hfit
    (show ((0 : Space n), δ / 2) ∈ _ from
      ⟨subset_closure hUzero, right_mem_Icc.mpr (by linarith only [hδ])⟩))).2.2.le
  obtain ⟨Q, hQ⟩ := continuous_slice_path Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
    (huc.mono hfit)
  let P' := spatialRestrictPath hUD (restrictPath P hbot htop)
  have hpath : P' = Q := by
    apply Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw
      (R := u) (by linarith only [hδ])
    · apply spatialRestrictPath_raw
      exact ((quasiMeasurePreserving_timeWindowInclusion hbot htop).ae hP).mono
        fun _ h => h.symm
    · exact Eventually.of_forall fun t => (hQ (FunctionSpaces.Evolution.Time.toClosed t)).symm
  have hslice (s : ClosedTime (-(δ / 2)) (δ / 2)) :
      (fun x => u (x, s.val)) =ᵐ[spatialMeasure U]
        (P (closedWindowInclusion hbot htop s) : Space n → ℝ) := by
    have he := hQ s
    rw [← hpath] at he
    exact he.trans (restrictValue_ae hUD (P (closedWindowInclusion hbot htop s)))
  -- The slab after the index of a slice contains the whole next spatial ball.
  have hballD (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) :
      euclideanBall (n := n) (r j) ⊆ D := by
    have hinterval : iterationTime (j - 1) < iterationTime j := by
      rw [(iteration_time_identities j).1, (iteration_time_identities j).2.1]
      linarith only [dyadicTime_pos j]
    obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hinterval
    exact fun x hx => (hslabs j hj (show (x, s) ∈ iterationSlab p b j from ⟨hx, hs⟩)).1
  have hclock : Tendsto (fun k : ℕ => iterationTime ((k : ℤ) + 1)) atTop (𝓝 0) := by
    simpa only [Int.natCast_succ, Function.comp_def] using
      iteration_time_tendsto.comp (tendsto_add_atTop_nat 1)
  have htimes : ∀ᶠ k : ℕ in atTop, iterationTime ((k : ℤ) + 1) ∈ Ioo (-(δ / 2)) (δ / 2) :=
    hclock.eventually (Ioo_mem_nhds (by linarith only [hδ]) (half_pos hδ))
  have hpair : Tendsto (fun k : ℕ => ((0 : Space n), iterationTime ((k : ℤ) + 1)))
      atTop (𝓝 (0 : Space n × ℝ)) := tendsto_const_nhds.prodMk_nhds hclock
  apply le_of_tendsto ((huc.continuousAt (hO.mem_nhds hOzero)).tendsto.comp hpair)
  filter_upwards [eventually_ge_atTop N, htimes, (tendsto_order.1 iteration_time_tendsto).1 τ hτ]
    with k hk htk hτk
  let j : ℤ := (k : ℤ) + 1
  have hj : (N : ℤ) - 1 ≤ j := by dsimp [j]; omega
  have hj' : (N : ℤ) - 2 ≤ j := by omega
  have hmass : (∫ z in iterationSlab (n := n) p b j, f z) = 0 := by
    have hslab : iterationSlab (n := n) p b j ⊆
        spaceTimeCylinder D t₀ t₁ ∩ {z | τ < z.2} := by
      intro z hz
      have hs : iterationTime (j - 1) < z.2 := hz.2.1
      have hprev : j - 1 = k := by dsimp [j]; omega
      rw [hprev] at hs
      exact ⟨hslabs j hj hz, hτk.trans hs⟩
    exact integral_eq_zero_of_ae (ae_mono (Measure.restrict_mono hslab le_rfl) hfzero)
  let B := euclideanBall (n := n) (r (j + 1))
  let s : ClosedTime t₀ t₁ := ⟨iterationTime j, ht j hj'⟩
  have hBD : B ⊆ D := hballD _ (by omega)
  let : IsFiniteMeasure (spatialMeasure B) :=
    isFiniteMeasure_restrict.mpr (Analysis.isBounded_euclideanBall (n := n) _).measure_lt_top.ne
  have hint : Integrable (fun x => max ((P s : Space n → ℝ) x - c j) 0) (spatialMeasure B) :=
    (((Lp.memLp (P s)).mono_measure (Measure.restrict_mono hBD le_rfl)).sub
      (memLp_const (c j))).pos_part.integrable (by norm_num)
  have hE : (∫ x in B, max ((P s : Space n → ℝ) x - c j) 0) = 0 :=
    le_antisymm ((hcarry j hj hj').trans_eq hmass) (integral_nonneg fun _ => le_max_right _ _)
  have hPbound : ∀ᵐ x ∂spatialMeasure B, (P s : Space n → ℝ) x ≤ c j := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => le_max_right ((P s : Space n → ℝ) x - c j) 0) hint).mp hE]
      with x hx
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx)
  let S := B ∩ U
  let σ : ClosedTime (-(δ / 2)) (δ / 2) := ⟨iterationTime j, Ioo_subset_Icc_self htk⟩
  have hident : (fun x => u (x, iterationTime j)) =ᵐ[spatialMeasure U] (P s : Space n → ℝ) :=
    hslice σ
  have hS : IsOpen S := (Analysis.isOpen_euclideanBall _).inter Metric.isOpen_ball
  have hSzero : (0 : Space n) ∈ S := by
    refine ⟨?_, hUzero⟩
    change spatialLength (0 : Space n) < r (j + 1)
    rw [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_zero, norm_zero]
    exact intrinsicRadius_pos p.val (b (j + 1)) (j + 1) (hb _ (by omega))
  have hcontS : ContinuousOn (fun x => u (x, iterationTime j)) S :=
    huc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
      hfit (show (x, iterationTime j) ∈ _ from ⟨subset_closure hx.2, σ.property⟩)
  have hzero : (fun x => max (u (x, iterationTime j) - c j) 0) =ᵐ[spatialMeasure S] fun _ => 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hident,
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hPbound] with x hx hle
    exact max_eq_right (sub_nonpos.mpr (hx.trans_le hle))
  have hcontExcess : ContinuousOn (fun x => max (u (x, iterationTime j) - c j) 0) S :=
    continuous_max.continuousOn.comp
      ((hcontS.sub continuousOn_const).prodMk continuousOn_const) (fun _ _ => mem_univ _)
  have hzeroAt := Measure.eqOn_open_of_ae_eq hzero hS hcontExcess continuousOn_const hSzero
  exact (sub_nonpos.mp ((le_max_left _ _).trans_eq hzeroAt)).trans (hlevel j hj)

set_option linter.unusedVariables false in
/-- The nested level estimate at the origin after the source has ended. -/
theorem nested_point_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (C₀ : ℝ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (b : ℤ → ℝ)
      (hb : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j)
      (hbs : Summable (fun k : ℕ => b ((N : ℤ) - 1 + (k : ℤ))))
      (hbr : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
        regularizationAlpha p.val * b j ≤ b (j + 1) ∧
          b (j + 1) ≤ (regularizationAlpha p.val)⁻¹ * b j)
      (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (D : Set (Space n)) (hD : IsOpen D) (t₀ t₁ : ℝ)
      (hslabs : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
        iterationSlab (n := n) p b j ⊆ spaceTimeCylinder D t₀ t₁)
      (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (H : ℝ)
      (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D t₀ t₁) u G f)
      (henergy : HasEnergyOn p D t₀ t₁ u G)
      (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D t₀ t₁), u z ∈ Icc 0 H)
      (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D t₀ t₁), 0 ≤ f z)
      (P : HPath D t₀ t₁)
      (hP : ∀ᵐ t ∂timeMeasure t₀ t₁,
        (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
      (ht : ∀ j : ℤ, (N : ℤ) - 2 ≤ j → iterationTime j ∈ Icc t₀ t₁)
      (hstart : P ⟨iterationTime ((N : ℤ) - 2), ht _ le_rfl⟩ = 0)
      (hbudget : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
        (∫ z in iterationSlab (n := n) p b j, f z) ≤
          C₀ * b j * (Capacity.Necessity.intrinsicRadius p.val (b j) j) ^ n),
      ((∃ τ < (0 : ℝ), ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D t₀ t₁ ∩ {z | τ < z.2}),
          f z = 0) ∧
        (∃ O : Set (Space n × ℝ), IsOpen O ∧ 0 ∈ O ∧ O ⊆ spaceTimeCylinder D t₀ t₁ ∧
          ContinuousOn u O)) → u 0 ≤ C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) := by
  obtain ⟨C, hC, hlevels⟩ := nested_level_induction hn p hp hp₂ ν Λ ν₁ C₀
  refine ⟨C, hC, ?_⟩
  intro N b hb hbs hbr A _ D hD t₀ t₁ hslabs u f G H hu henergy hub hf P hP ht hstart hbudget
  obtain ⟨_, hlevel, hcarry⟩ := hlevels N b hb hbs hbr
  exact point_bound_of_slice_excess hb hslabs hP ht (fun j hj => (hlevel j hj).2.2)
    (hcarry A D hD t₀ t₁ hslabs u f G H hu henergy hub hf P hP ht hstart hbudget)

set_option linter.unusedVariables false in
/-- The nested excess and pointwise bounds with common levels. -/
theorem nested_final_time_iteration (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (C₀ : ℝ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (b : ℤ → ℝ)
      (hb : ∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j)
      (hbs : Summable (fun k : ℕ => b ((N : ℤ) - 1 + (k : ℤ))))
      (hbr : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
        regularizationAlpha p.val * b j ≤ b (j + 1) ∧
          b (j + 1) ≤ (regularizationAlpha p.val)⁻¹ * b j),
      ∃ c : ℤ → ℝ,
      let r := fun j : ℤ => Capacity.Necessity.intrinsicRadius p.val (b j) j
      (∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 ≤ c j ∧ c j ≤ c (j + 1) ∧
        c j ≤ C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ)))) ∧
      (∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (D : Set (Space n)) (hD : IsOpen D) (t₀ t₁ : ℝ)
        (hslabs : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
          iterationSlab (n := n) p b j ⊆ spaceTimeCylinder D t₀ t₁)
        (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (H : ℝ)
        (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D t₀ t₁) u G f)
        (henergy : HasEnergyOn p D t₀ t₁ u G)
        (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D t₀ t₁), u z ∈ Icc 0 H)
        (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D t₀ t₁), 0 ≤ f z)
        (P : HPath D t₀ t₁)
        (hP : ∀ᵐ t ∂timeMeasure t₀ t₁,
          (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
        (ht : ∀ j : ℤ, (N : ℤ) - 2 ≤ j → iterationTime j ∈ Icc t₀ t₁)
        (hstart : P ⟨iterationTime ((N : ℤ) - 2), ht _ le_rfl⟩ = 0)
        (hbudget : ∀ j : ℤ, (N : ℤ) - 1 ≤ j →
          (∫ z in iterationSlab (n := n) p b j, f z) ≤
            C₀ * b j * (Capacity.Necessity.intrinsicRadius p.val (b j) j) ^ n),
        (∀ j : ℤ, (N : ℤ) - 1 ≤ j → ∀ hj : (N : ℤ) - 2 ≤ j,
          (∫ x in euclideanBall (n := n) (r (j + 1)),
            max ((P ⟨iterationTime j, ht j hj⟩ : Space n → ℝ) x - c j) 0) ≤
            ∫ z in iterationSlab (n := n) p b j, f z) ∧
        (((∃ τ < (0 : ℝ), ∀ᵐ z ∂volume.restrict
            (spaceTimeCylinder D t₀ t₁ ∩ {z | τ < z.2}), f z = 0) ∧
          (∃ O : Set (Space n × ℝ), IsOpen O ∧ 0 ∈ O ∧ O ⊆ spaceTimeCylinder D t₀ t₁ ∧
            ContinuousOn u O)) → u 0 ≤ C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))))) := by
  obtain ⟨C, hC, hlevels⟩ := nested_level_induction hn p hp hp₂ ν Λ ν₁ C₀
  refine ⟨C, hC, ?_⟩
  intro N b hb hbs hbr
  obtain ⟨_, hlevel, hcarry⟩ := hlevels N b hb hbs hbr
  let c (j : ℤ) := C * ∑ k ∈ Finset.range (j - ((N : ℤ) - 1) + 1).toNat,
    b ((N : ℤ) - 1 + (k : ℤ))
  refine ⟨c, hlevel, ?_⟩
  intro A _ D hD t₀ t₁ hslabs u f G H hu henergy hub hf P hP ht hstart hbudget
  have hexcess := hcarry A D hD t₀ t₁ hslabs u f G H hu henergy hub hf P hP ht hstart hbudget
  exact ⟨hexcess,
    point_bound_of_slice_excess hb hslabs hP ht (fun j hj => (hlevel j hj).2.2) hexcess⟩

end PParabolic.Coefficient.Internal
