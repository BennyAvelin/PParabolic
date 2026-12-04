/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ForcedWaitingConstantChoices
import PParabolic.Boundary.Necessity.VariantGrowth
import PParabolic.Boundary.Necessity.LocalizedFirstHitInputs
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener LocalEnergy.Weak Evolution
open scoped BigOperators ENNReal Topology

/-- The actual source and endpoint norm give the budget used on a grouped window. -/
private theorem forced_waiting_actual_group_budget {n : ℕ} (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ), 0 ≤ ε → ∀ (U f : PParabolic.Space n × ℝ → ℝ),
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ ∀ z, z ∉ K → f z = 0) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) →
    ∀ (j : ℤ) (m : ℕ) (K : ℝ), 0 ≤ K →
      let b := PParabolic.Boundary.Necessity.iterationTime j
      let e := PParabolic.Boundary.Necessity.iterationTime (j+m)
      let F := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b e)
      let A₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,b))
      sSup A₀ ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) →
      BddAbove F ∧ sSup A₀ + sSup F ≤
        (K * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p + C) * ε *
          (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := by
  obtain ⟨C,hC,_,hgroup⟩ := PParabolic.Boundary.Internal.Necessity.forced_waiting_grouped_source (n := n) p hp
  refine ⟨C,hC,?_⟩
  intro ε hε U f hf hcompact hsource j m K _hK
  dsimp only
  intro hA
  have hg := hgroup ε hε f hf hcompact hsource j m
  refine ⟨hg.2.2.1,?_⟩
  let θ : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  let S : ℝ := 2 * PParabolic.Capacity.Necessity.dyadicTime j
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hS : 0 < S := by dsimp [S]; exact mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)
  have hscale : S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) = θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p *
      (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := by
    rw [hg.1, Real.mul_rpow hθ.le hS.le]
    rw [Real.rpow_neg hθ.le]
    have hθd : θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
    field_simp
  rw [show (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) =
    θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) from hscale] at hA
  nlinarith only [hA, hg.2.2.2]

/-- Extend the actual open-window radius bounds to the terminal slice by continuity. -/
private theorem continuous_ball_bound_terminal {n : ℕ} (U : PParabolic.Space n × ℝ → ℝ)
    (hU : Continuous U) (b e r w L : ℝ) (hbe : b < e)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b e, w * (∫ x in PParabolic.euclideanBall r, U (x,t.val)) ≤ L) :
    w * (∫ x in PParabolic.euclideanBall r, U (x,e)) ≤ L := by
  let H : ℝ → ℝ := fun t => w * (∫ x in PParabolic.euclideanBall r, U (x,t))
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Weak.continuousOn_integral_compact_cylinder
      (U := PParabolic.euclideanBall (n := n) r) (u := U) (a := t-1) (c := t+1)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).isCompact_closure
      (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet hU.continuousOn
    have hmem : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    exact continuousAt_const.mul ((hh t ⟨by linarith,by linarith⟩).continuousAt hmem)
  have hclosed : IsClosed {t : ℝ | H t ≤ L} := isClosed_le hH continuous_const
  have hsub : Ioo b e ⊆ {t : ℝ | H t ≤ L} := by
    intro t ht
    exact hbound ⟨t,ht⟩
  have he : e ∈ closure (Ioo b e) := by
    rw [closure_Ioo hbe.ne]
    exact ⟨hbe.le,le_rfl⟩
  exact (hclosed.closure_subset_iff.mpr hsub) he


/-- Endpoint-to-window application for the actual solution and source. -/
private theorem forced_waiting_actual_group_step {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (C c₀ C₀ : ℝ) (m : ℕ) (K ε₀ : ℝ),
      0 < C ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < m ∧ 0 < K ∧ 0 < ε₀ ∧
      C₀ * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val ≤ 1 / 4 ∧
      2 * C₀ * C ≤ K ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        ((2 : ℝ) ^ (-(m : ℝ)))⁻¹ *
          (K * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val + C) ^ (p.val-2) * ε ^ (p.val-2) ≤ c₀) ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) →
    ∀ j : ℤ,
      let b := PParabolic.Boundary.Necessity.iterationTime j
      let e := PParabolic.Boundary.Necessity.iterationTime (j+m)
      let F := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b e)
      let A₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,b))
      let B := sSup A₀ + sSup F
      BddAbove A₀ →
      sSup A₀ ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) →
      BddAbove F ∧
      B ≤ (K * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val + C) * ε *
        (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ∧
      (e-b) * B ^ (p.val-2) ≤ c₀ ∧
      C₀ * B ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ∧
      let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b e => Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val))
      (∀ t, BddAbove (A t)) ∧ BddAbove (Set.range (fun t => sSup (A t))) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b e) (r : {r : ℝ // 0 < r}),
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) ≤ C₀ * B) ∧
      sSup (Set.range (fun t => sSup (A t))) ≤ C₀ * B ∧
      let Ae := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,e))
      BddAbove Ae ∧ sSup Ae ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ∧
      (e-b) * B ^ (p.val-2) ≤
        ((2 : ℝ) ^ (-(m : ℝ)))⁻¹ *
          (K * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val + C) ^ (p.val-2) * ε ^ (p.val-2) := by
  obtain ⟨C,hC,hbudget⟩ := forced_waiting_actual_group_budget (n := n) p.val hp
  obtain ⟨c₀,C₀,hc₀,hC₀,hgrowth⟩ := PParabolic.Boundary.Internal.Necessity.localized_growth_source_target n hn p hp
  obtain ⟨m,K,ε₀,hm,hK,hε₀,hshrink,hlarge,hsmall⟩ :=
    PParabolic.Boundary.Internal.Necessity.grouped_waiting_source_constants p.val C C₀ c₀ hp hC hC₀ hc₀
  refine ⟨C,c₀,C₀,m,K,ε₀,hC,hc₀,hC₀,hm,hK,hε₀,hshrink,hlarge,hsmall,?_⟩
  intro ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource j
  dsimp only
  intro hA hAest
  let b := PParabolic.Boundary.Necessity.iterationTime j
  let e := PParabolic.Boundary.Necessity.iterationTime (j+m)
  let θ : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  let S : ℝ := 2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)
  let F := Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b e)
  let A₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,b))
  let B := sSup A₀ + sSup F
  let D := K * θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val + C
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hS : 0 < S := mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hje : (j : ℤ) < j+m := by
    have hh : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    omega
  have hbe : b < e := PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono hje
  have hb := hbudget ε hε U f hf hcompact hsource j m K hK.le hAest
  change BddAbove F ∧ B ≤ (D * ε) * S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) at hb
  have hN0 : 0 ≤ sSup A₀ := by
    have hz : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) (1 : ℝ), U (x,b) :=
      integral_nonneg (fun x => hU0 (x,b))
    have hh := le_csSup hA (show (1 : ℝ) ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
      (∫ x in PParabolic.euclideanBall (n := n) (1 : ℝ), U (x,b)) ∈ A₀ from ⟨⟨1,by norm_num⟩,rfl⟩)
    have hh' : (∫ x in PParabolic.euclideanBall (n := n) (1 : ℝ), U (x,b)) ≤ sSup A₀ := by
      simpa only [Real.one_rpow, one_mul] using hh
    exact hz.trans hh'
  have hF0 : 0 ≤ sSup F := PParabolic.Boundary.Internal.Necessity.localized_forcing_norm_nonnegative p.val f
    (Filter.Eventually.of_forall hf0) hb.1
  have hB0 : 0 ≤ B := add_nonneg hN0 hF0
  have hratio : S = θ * (2 * PParabolic.Capacity.Necessity.dyadicTime j) := PParabolic.Boundary.Internal.Necessity.grouped_endpoint_ratio j m
  have htime : e-b ≤ θ⁻¹ * S := by
    dsimp [b,e,PParabolic.Boundary.Necessity.iterationTime]
    rw [hratio]
    have hi : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ.ne'
    nlinarith [PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (j+m), hi]
  have ht := PParabolic.Boundary.Internal.Necessity.grouped_waiting_duration_bound p.val D ε S θ (e-b) B hp hD hε hS hθ hB0 htime hb.2
  have hshort : (e-b) * B ^ (p.val-2) ≤ c₀ := ht.trans (hsmall ε hε hεle)
  have habs := PParabolic.Boundary.Internal.Necessity.grouped_waiting_absorption C₀ K C (θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val)
    (ε * S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) B hC₀.le hK.le (by positivity)
    hshrink hlarge (by nlinarith only [hb.2])
  refine ⟨hb.1,hb.2,hshort,?_,?_⟩
  · simpa only [S, B, A₀, F, mul_assoc] using habs
  · obtain ⟨M,hM⟩ := hbound
    let M' := max M 0
    have hM' : 0 ≤ M' := le_max_right _ _
    have hUM : ∀ z, U z ≤ M' := fun z => (le_abs_self (U z)).trans ((hM z).trans (le_max_left _ _))
    have hc : ∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b e, y ∉ H → f y = 0 := by
      obtain ⟨H,hH,hzero⟩ := hcompact
      exact ⟨H,hH,Filter.Eventually.of_forall hzero⟩
    have hg := hgrowth b e M' hbe hM' U f G hlocal (heq b e hbe) (hf b e) hc
      (Filter.Eventually.of_forall hf0) hcont hU0 hUM hA hb.1 hshort
    refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
    let Ae := Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,e))
    have hpoint (r : {r : ℝ // 0 < r}) :
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,e) ≤ C₀ * B :=
      continuous_ball_bound_terminal U hcont b e r.val (r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)) (C₀*B)
        hbe (fun t => hg.2.2.1 t r)
    have hAe : BddAbove Ae := ⟨C₀*B, by rintro _ ⟨r,rfl⟩; exact hpoint r⟩
    refine ⟨hAe, ?_⟩
    have hsup : sSup Ae ≤ C₀*B := csSup_le (Set.range_nonempty _) (by rintro _ ⟨r,rfl⟩; exact hpoint r)
    refine ⟨hsup.trans (by simpa only [S, mul_assoc] using habs), ?_⟩
    exact ht


/-- The actual endpoint bounds propagate from any zero source endpoint. -/
private theorem forced_waiting_actual_endpoint_induction {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (m : ℕ) (K ε₀ : ℝ), 0 < m ∧ 0 < K ∧ 0 < ε₀ ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) →
    ∀ j₀ : ℤ, (∀ x, U (x,PParabolic.Boundary.Necessity.iterationTime j₀) = 0) → ∀ k : ℕ,
      let j := j₀ + (k : ℤ) * (m : ℤ)
      let A := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime j))
      BddAbove A ∧ sSup A ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
  obtain ⟨C,c₀,C₀,m,K,ε₀,hC,hc₀,hC₀,hm,hK,hε₀,hshrink,hlarge,hsmall',hstep⟩ :=
    forced_waiting_actual_group_step hn p hp
  refine ⟨m,K,ε₀,hm,hK,hε₀,?_⟩
  intro ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource j₀ hzero k
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hz : (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime j₀)) =
      (fun _ => (0 : ℝ)) := by
      funext r
      simp only [hzero, integral_zero, mul_zero]
    rw [hz]
    have hset : Set.range (fun _ : {r : ℝ // 0 < r} => (0 : ℝ)) = {0} := by
      ext x
      constructor
      · rintro ⟨_,rfl⟩
        exact Set.mem_singleton 0
      · intro hx
        have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
        exact ⟨⟨1,by norm_num⟩,hx0.symm⟩
    rw [hset]
    simp only [bddAbove_singleton, csSup_singleton, true_and]
    exact mul_nonneg (mul_nonneg hK.le hε) (Real.rpow_nonneg (mul_nonneg (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j₀).le) _)
  | succ k ih =>
    let j := j₀ + (k : ℤ) * (m : ℤ)
    have hi : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime j))) ∧
      sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime j))) ≤
        K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := ih
    have hs := hstep ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource j hi.1 hi.2
    have hend := hs.2.2.2.2.2.2.2.2
    have hj : j₀ + ((k+1 : ℕ) : ℤ) * (m : ℤ) = j + m := by dsimp [j]; ring
    have hend' := And.intro hend.1 hend.2.1
    simpa only [hj] using hend'

/-- Every grouped endpoint sequence has an endpoint before a given finite time. -/
private theorem grouped_endpoint_before (j : ℤ) (m : ℕ) (hm : 0 < m) (τ : ℝ) :
    ∃ N : ℕ, PParabolic.Boundary.Necessity.iterationTime (j - (N : ℤ) * (m : ℤ)) < τ := by
  let t := min τ (-1)
  have ht : t < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨i,hi,_⟩ := PParabolic.Boundary.Internal.Necessity.dyadic_negative_time_cover t ht
  let N : ℕ := Int.toNat (max 0 (j-i)) + 1
  have hbase : j-i ≤ (N : ℤ) := by
    dsimp [N]
    have hh : 0 ≤ max 0 (j-i) := le_max_left _ _
    rw [Int.toNat_of_nonneg hh]
    have hh' := le_max_right (0 : ℤ) (j-i)
    omega
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hN : (0 : ℤ) ≤ N := by exact_mod_cast (Nat.zero_le N)
  have hNm : (N : ℤ) ≤ (N : ℤ) * (m : ℤ) := by nlinarith
  have hindex : j - (N : ℤ) * (m : ℤ) ≤ i := by omega
  have ht' : t ≤ τ := min_le_left _ _
  exact ⟨N, lt_of_le_of_lt (PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono.monotone hindex) (lt_of_lt_of_le hi ht')⟩

/-- Endpoint bounds for every integer index from the actual finite zero prehistory. -/
private theorem forced_waiting_all_dyadic_endpoints {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (m : ℕ) (K ε₀ : ℝ), 0 < m ∧ 0 < K ∧ 0 < ε₀ ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) →
    (∃ τ : ℝ, ∀ (x : PParabolic.Space n) (t : ℝ), t < τ → U (x,t) = 0) → ∀ j : ℤ,
      let A := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime j))
      BddAbove A ∧ sSup A ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
  obtain ⟨m,K,ε₀,hm,hK,hε₀,hind⟩ := forced_waiting_actual_endpoint_induction hn p hp
  refine ⟨m,K,ε₀,hm,hK,hε₀,?_⟩
  intro ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero j
  obtain ⟨τ,hτ⟩ := hzero
  obtain ⟨N,hN⟩ := grouped_endpoint_before j m hm τ
  let j₀ := j - (N : ℤ) * (m : ℤ)
  have hz : ∀ x, U (x,PParabolic.Boundary.Necessity.iterationTime j₀) = 0 := fun x => hτ x _ hN
  have h := hind ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource j₀ hz N
  have he : j₀ + (N : ℤ) * (m : ℤ) = j := by dsimp [j₀]; ring
  simpa only [he] using h

/-- Pointwise-in-time growth from the source prehistory and the grouped growth step. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.forced_waiting_all_negative_times {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (Q ε₀ : ℝ), 0 < Q ∧ 0 < ε₀ ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) →
    (∃ τ : ℝ, ∀ (x : PParabolic.Space n) (t : ℝ), t < τ → U (x,t) = 0) → ∀ t : ℝ, t < 0 →
      let A := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t))
      BddAbove A ∧ sSup A ≤ Q * ε * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
  obtain ⟨m₁,K₁,ε₁,hm₁,hK₁,hε₁,hend⟩ := Wiener.Necessity.forced_waiting_all_dyadic_endpoints hn p hp
  obtain ⟨C,c,C₀,m,K,ε₂,hC,hc,hC₀,hm,hK,hε₂,hshrink,hlarge,hsmall',hstep⟩ := Wiener.Necessity.forced_waiting_actual_group_step hn p hp
  let α : ℝ := 1 + K₁ / K
  let θ : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  let ε₀ : ℝ := min ε₁ (ε₂ / α)
  let Q : ℝ := K * α * θ ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : 1 ≤ α := by
    dsimp [α]
    have hh : 0 ≤ K₁ / K := div_nonneg hK₁.le hK.le
    linarith
  have hKα : K₁ ≤ K * α := by
    dsimp [α]
    have hh : K * (K₁ / K) = K₁ := by field_simp
    nlinarith
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hε₀ : 0 < ε₀ := lt_min hε₁ (div_pos hε₂ hα)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q,ε₀,hQ,hε₀,?_⟩
  intro ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero t ht
  have hε₁' : ε ≤ ε₁ := hεle.trans (min_le_left _ _)
  have hε₂' : α * ε ≤ ε₂ := by
    have hh : ε ≤ ε₂ / α := hεle.trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left hh hα.le
    have he : α * (ε₂ / α) = ε₂ := by field_simp
    linarith
  have hαε : 0 ≤ α * ε := mul_nonneg hα.le hε
  have hsource' : ∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        (α * ε) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
    intro R hR k
    have hmul : ε ≤ α * ε := by nlinarith
    have hr : 0 ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val := Real.rpow_nonneg hR.le _
    have hd : 0 ≤ PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := Real.rpow_nonneg (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos k).le _
    exact (hsource R hR k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hr) hd)
  obtain ⟨j,hjt,htj⟩ := PParabolic.Boundary.Internal.Necessity.dyadic_negative_time_cover t ht
  have hjm : PParabolic.Boundary.Necessity.iterationTime (j+1) ≤ PParabolic.Boundary.Necessity.iterationTime (j+m) := by
    apply PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono.monotone
    have hh : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    omega
  have hte : t ≤ PParabolic.Boundary.Necessity.iterationTime (j+m) := htj.trans hjm
  have hjlt : j < j+m := by
    have hh : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    omega
  have hbe := PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono hjlt
  let A₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime j))
  have he := hend ε hε hε₁' U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero j
  change BddAbove A₀ ∧ sSup A₀ ≤ K₁ * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) at he
  have hstart : sSup A₀ ≤ K * (α * ε) * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
    have hpow : 0 ≤ (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := Real.rpow_nonneg (mul_nonneg (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j).le) _
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKα hε) hpow
    nlinarith only [he.2, hh]
  have hs := hstep (α*ε) hαε hε₂' U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource' j he.1 hstart
  let S : ℝ := 2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)
  let A := Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t))
  have hpoint : ∀ r : {r : ℝ // 0 < r},
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t) ≤
        K * (α*ε) * S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
    intro r
    by_cases hlt : t < PParabolic.Boundary.Necessity.iterationTime (j+m)
    · exact (hs.2.2.2.2.2.2.1 ⟨t,⟨hjt,hlt⟩⟩ r).trans hs.2.2.2.1
    · have heq : t = PParabolic.Boundary.Necessity.iterationTime (j+m) := le_antisymm hte (le_of_not_gt hlt)
      subst t
      exact (le_csSup hs.2.2.2.2.2.2.2.2.1 ⟨r,rfl⟩).trans hs.2.2.2.2.2.2.2.2.2.1
  have hA : BddAbove A := ⟨K * (α*ε) * S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val),by rintro _ ⟨r,rfl⟩; exact hpoint r⟩
  have hAsup := csSup_le (Set.range_nonempty _) (by rintro _ ⟨r,rfl⟩; exact hpoint r)
  have hS : 0 < S := mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _)
  have hneg : 0 < -t := by linarith
  have hratio : S = θ * (2 * PParabolic.Capacity.Necessity.dyadicTime j) := PParabolic.Boundary.Internal.Necessity.grouped_endpoint_ratio j m
  have htime : -t ≤ θ⁻¹ * S := by
    rw [hratio]
    have hi : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ.ne'
    dsimp [PParabolic.Boundary.Necessity.iterationTime] at hjt
    nlinarith [hi]
  have hd : 0 ≤ PParabolic.Capacity.Internal.Necessity.growthDelta p.val := by dsimp [PParabolic.Capacity.Internal.Necessity.growthDelta]; positivity
  have hrpow := Real.rpow_le_rpow_of_nonpos hneg htime (neg_nonpos.mpr hd)
  have hpower : (θ⁻¹ * S) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) =
      θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val * S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hθ.le) hS.le, Real.inv_rpow hθ.le]
    rw [Real.rpow_neg hθ.le, inv_inv]
  rw [hpower] at hrpow
  have hscale : S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ≤ θ ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
    have hh := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hθ.le (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val))
    have hunit : θ ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) * θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val = 1 := by
      rw [← Real.rpow_add hθ]
      simp
    have hh' : (θ ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) * θ ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val) *
        S ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ≤ θ ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
      simpa only [mul_assoc] using hh
    simpa only [hunit, one_mul] using hh'
  refine ⟨hA, hAsup.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hscale (mul_nonneg hK.le hαε)
  dsimp [Q]
  nlinarith only [hh]

/-- Source-level composition of grouped induction and waiting growth. -/
private theorem forced_waiting_induction_composition {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (C c₀ C₀ : ℝ) (m : ℕ) (K Q ε₀ : ℝ),
      0 < C ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < m ∧ 0 < K ∧ 0 < Q ∧ 0 < ε₀ ∧
      C₀ * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val ≤ 1 / 4 ∧
      2 * C₀ * C ≤ K ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        ((2 : ℝ) ^ (-(m : ℝ)))⁻¹ *
          (K * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val + C) ^ (p.val-2) * ε ^ (p.val-2) ≤ c₀) ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) →
    (∃ τ : ℝ, ∀ (x : PParabolic.Space n) (t : ℝ), t < τ → U (x,t) = 0) →
    ((∀ j : ℤ,
      let b := PParabolic.Boundary.Necessity.iterationTime j
      let e := PParabolic.Boundary.Necessity.iterationTime (j+m)
      let F := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b e)
      let A₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,b))
      let B := sSup A₀ + sSup F
      BddAbove A₀ →
      sSup A₀ ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) →
      BddAbove F ∧
      B ≤ (K * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val + C) * ε *
        (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ∧
      (e-b) * B ^ (p.val-2) ≤ c₀ ∧
      C₀ * B ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ∧
      let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b e => Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val))
      (∀ t, BddAbove (A t)) ∧ BddAbove (Set.range (fun t => sSup (A t))) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b e) (r : {r : ℝ // 0 < r}),
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) ≤ C₀ * B) ∧
      sSup (Set.range (fun t => sSup (A t))) ≤ C₀ * B ∧
      let Ae := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,e))
      BddAbove Ae ∧ sSup Ae ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ∧
      (e-b) * B ^ (p.val-2) ≤
        ((2 : ℝ) ^ (-(m : ℝ)))⁻¹ *
          (K * ((2 : ℝ) ^ (-(m : ℝ))) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val + C) ^ (p.val-2) * ε ^ (p.val-2)) ∧
      (∀ j : ℤ,
        let Aj := Set.range (fun r : {r : ℝ // 0 < r} =>
          r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime j))
        BddAbove Aj ∧ sSup Aj ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) ∧
      (∀ t : ℝ, t < 0 →
      let A := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t))
      BddAbove A ∧ sSup A ≤ Q * ε * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) ∧
      (∀ (j : ℤ) (t : ℝ), PParabolic.Boundary.Necessity.iterationTime j < t → t ≤ PParabolic.Boundary.Necessity.iterationTime (j+m) →
        2 * PParabolic.Capacity.Necessity.dyadicTime (j+m) ≤ -t ∧
        -t ≤ ((2 : ℝ) ^ (-(m : ℝ)))⁻¹ * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)))) := by
  obtain ⟨C,c₀,C₀,m,K,ε₁,hC,hc₀,hC₀,hm,hK,hε₁,hshrink,hlarge,hsmall,hstep⟩ := forced_waiting_actual_group_step hn p hp
  obtain ⟨Q,ε₂,hQ,hε₂,hall⟩ := PParabolic.Boundary.Internal.Necessity.forced_waiting_all_negative_times hn p hp
  let ε₀ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  refine ⟨C,c₀,C₀,m,K,Q,ε₀,hC,hc₀,hC₀,hm,hK,hQ,hε₀,hshrink,hlarge,?_,?_⟩
  · intro ε hε hεle
    exact hsmall ε hε (hεle.trans (min_le_left _ _))
  · intro ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hstep ε hε (hεle.trans (min_le_left _ _)) U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource
    · intro j
      obtain ⟨τ,hτ⟩ := hzero
      obtain ⟨N,hN⟩ := grouped_endpoint_before j m hm τ
      let j₀ := j - (N : ℤ) * (m : ℤ)
      have hz : ∀ x, U (x,PParabolic.Boundary.Necessity.iterationTime j₀) = 0 := fun x => hτ x _ hN
      have hind : ∀ k : ℕ,
          let i := j₀ + (k : ℤ) * (m : ℤ)
          let A := Set.range (fun r : {r : ℝ // 0 < r} =>
            r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime i))
          BddAbove A ∧ sSup A ≤ K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime i) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, add_zero]
          have hz' : (fun r : {r : ℝ // 0 < r} =>
            r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime j₀)) =
            (fun _ => (0 : ℝ)) := by
            funext r
            simp only [hz, integral_zero, mul_zero]
          rw [hz']
          have hset : Set.range (fun _ : {r : ℝ // 0 < r} => (0 : ℝ)) = {0} := by
            ext x
            constructor
            · rintro ⟨_,rfl⟩
              exact Set.mem_singleton 0
            · intro hx
              exact ⟨⟨1,by norm_num⟩,(Set.mem_singleton_iff.mp hx).symm⟩
          rw [hset]
          simp only [bddAbove_singleton, csSup_singleton, true_and]
          exact mul_nonneg (mul_nonneg hK.le hε) (Real.rpow_nonneg (mul_nonneg (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j₀).le) _)
        | succ k ih =>
          let i := j₀ + (k : ℤ) * (m : ℤ)
          have hi : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
              r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime i))) ∧
              sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
              r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,PParabolic.Boundary.Necessity.iterationTime i))) ≤
                K * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime i) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := ih
          have hs := hstep ε hε (hεle.trans (min_le_left _ _)) U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource i hi.1 hi.2
          have he := hs.2.2.2.2.2.2.2.2
          have he' := And.intro he.1 he.2.1
          have hii : j₀ + ((k+1 : ℕ) : ℤ) * (m : ℤ) = i + m := by dsimp [i]; ring
          simpa only [hii] using he'
      have hj : j₀ + (N : ℤ) * (m : ℤ) = j := by dsimp [j₀]; ring
      simpa only [hj] using hind N
    · exact hall ε hε (hεle.trans (min_le_right _ _)) U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero
    · intro j t hj ht
      have hθ : 0 < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have hr := PParabolic.Boundary.Internal.Necessity.grouped_endpoint_ratio j m
      have hi : ((2 : ℝ) ^ (-(m : ℝ)))⁻¹ * (2 : ℝ) ^ (-(m : ℝ)) = 1 := inv_mul_cancel₀ hθ.ne'
      dsimp [PParabolic.Boundary.Necessity.iterationTime] at hj ht
      constructor
      · linarith
      · rw [hr, ← mul_assoc, hi, one_mul]
        linarith

end Wiener.Necessity
