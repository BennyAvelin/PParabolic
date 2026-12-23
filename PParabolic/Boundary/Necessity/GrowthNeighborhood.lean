/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceOuterContinuityGrowth
import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity
open scoped ENNReal Topology

/-- For `0 < r` some dyadic radius `2 ^ N * r / 2` exceeds `2 * R`. This fixes the finitely many dyadic radii
in the proof of `lem:growth-neighborhood`. -/
private theorem exists_dyadic_radius_gt (r R : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, 2*R < (2 : ℝ)^N*r/2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * R / r)
  have hpow : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N))
  have hratio : 4 * R / r < (2 : ℝ) ^ N :=
    hN.trans ((lt_add_one (N : ℝ)).trans_le hpow)
  have hmul := (div_lt_iff₀ hr).mp hratio
  exact ⟨N, by linarith only [hmul]⟩

/-- The finite intersection retains every single-radius neighborhood. -/
private theorem finite_dyadic_neighborhood_geometry {n : ℕ}
    (F U : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U)
    (r : ℝ) (hr : 0 < r) (N : ℕ) (O : ℕ → Set (PParabolic.Space n × ℝ))
    (hO : ∀ i ≤ N, IsOpen (O i))
    (hFO : ∀ i ≤ N, F ∩ (closure (PParabolic.euclideanBall (2*((2 : ℝ)^i*r/2))) ×ˢ univ) ⊆ O i)
    (hFar : ∀ z ∈ F, r/2 < PParabolic.spatialLength z.1)
    (hFbound : ∀ z ∈ F, PParabolic.spatialLength z.1 < (2 : ℝ)^N*r/2) :
    ∃ G : Set (PParabolic.Space n × ℝ), IsCompact G ∧ F ⊆ interior G ∧
      let W : Set (PParabolic.Space n × ℝ) := ⋂ i : Fin (N+1),
        O i.val ∪ {z | (2 : ℝ)^i.val*r/2 < PParabolic.spatialLength z.1}
      IsOpen W ∧ F ⊆ W ∧ G ⊆ W ∧ G ⊆ U ∧
      (∀ z ∈ G, r/2 < PParabolic.spatialLength z.1 ∧ PParabolic.spatialLength z.1 < (2 : ℝ)^N*r/2) ∧
      (∀ i ≤ N, G ∩ (closure (PParabolic.euclideanBall ((2 : ℝ)^i*r/2)) ×ˢ univ) ⊆ closure (O i)) ∧
      G ⊆ O N ∧
      (∀ R : ℝ, 0 < R → R < r/2 → G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ) = ∅) := by
  have hc : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  let ρ : ℕ → ℝ := fun i => (2 : ℝ)^i*r/2
  have hρ (i : ℕ) : 0 < ρ i := by dsimp [ρ]; positivity
  let W : Set (PParabolic.Space n × ℝ) := ⋂ i : Fin (N+1), O i.val ∪ {z | ρ i.val < PParabolic.spatialLength z.1}
  have hWopen : IsOpen W := by
    apply isOpen_iInter_of_finite
    intro i
    exact (hO i.val (by omega)).union (isOpen_lt continuous_const hc)
  have hFW : F ⊆ W := by
    intro z hz
    apply mem_iInter.mpr
    intro i
    by_cases hx : ρ i.val < PParabolic.spatialLength z.1
    · exact Or.inr hx
    · apply Or.inl
      apply hFO i.val (by omega)
      refine ⟨hz, ?_, mem_univ _⟩
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source (2*ρ i.val) (by positivity)]
      change PParabolic.spatialLength z.1 ≤ 2*ρ i.val
      linarith [hρ i.val]
  let X : Set (PParabolic.Space n × ℝ) := W ∩ U ∩
    {z | r/2 < PParabolic.spatialLength z.1} ∩ {z | PParabolic.spatialLength z.1 < ρ N}
  have hXopen : IsOpen X :=
    ((hWopen.inter hU).inter (isOpen_lt continuous_const hc)).inter (isOpen_lt hc continuous_const)
  have hFX : F ⊆ X := by
    intro z hz
    exact ⟨⟨⟨hFW hz,hFU hz⟩,hFar z hz⟩,hFbound z hz⟩
  obtain ⟨G,hG,hFG,hGX⟩ := exists_compact_between hF hXopen hFX
  have hGW : G ⊆ W := fun z hz => (hGX hz).1.1.1
  have hGU : G ⊆ U := fun z hz => (hGX hz).1.1.2
  have hGbounds : ∀ z ∈ G, r/2 < PParabolic.spatialLength z.1 ∧ PParabolic.spatialLength z.1 < ρ N :=
    fun z hz => ⟨(hGX hz).1.2,(hGX hz).2⟩
  have hgrid : ∀ i ≤ N, G ∩ (closure (PParabolic.euclideanBall (ρ i)) ×ˢ univ) ⊆ closure (O i) := by
    intro i hi z hz
    have hzW := mem_iInter.mp (hGW hz.1) ⟨i, by omega⟩
    have hzlen : PParabolic.spatialLength z.1 ≤ ρ i := by
      have hzball := hz.2.1
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source (ρ i) (hρ i)] at hzball
      exact hzball
    exact subset_closure (hzW.resolve_right (not_lt_of_ge hzlen))
  have hGN : G ⊆ O N := by
    intro z hz
    have hzW := mem_iInter.mp (hGW hz) ⟨N, by omega⟩
    exact hzW.resolve_right (not_lt_of_ge (hGbounds z hz).2.le)
  have hsmall : ∀ R : ℝ, 0 < R → R < r/2 → G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ) = ∅ := by
    intro R hR hRsmall
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzball := hz.2.1
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR] at hzball
    change PParabolic.spatialLength z.1 ≤ R at hzball
    have hfar := (hGbounds z hz.1).1
    linarith
  exact ⟨G,hG,hFG,hWopen,hFW,hGW,hGU,hGbounds,hgrid,hGN,hsmall⟩


/-- Every radius between the first and last dyadic scales is covered by the
next grid point, at a ratio of at most two. -/
private theorem dyadic_radius_next (r R : ℝ) (hr : 0 < r) (N : ℕ)
    (hfirst : r/2 ≤ R) (hlast : R ≤ (2 : ℝ)^N*r/2) :
    ∃ i ≤ N, R ≤ (2 : ℝ)^i*r/2 ∧ (2 : ℝ)^i*r/2 ≤ 2*R := by
  let ρ : ℕ → ℝ := fun i => (2 : ℝ)^i*r/2
  have hex : ∃ i, R ≤ ρ i := ⟨N,hlast⟩
  let i := Nat.find hex
  have hi : R ≤ ρ i := Nat.find_spec hex
  have hiN : i ≤ N := Nat.find_min' hex hlast
  refine ⟨i,hiN,hi,?_⟩
  cases hval : i with
  | zero =>
      norm_num
      linarith
  | succ j =>
      have hjlt : j < Nat.find hex := by change j < i; omega
      have hj : ρ j < R := lt_of_not_ge (Nat.find_min hex hjlt)
      have hsucc : ρ (j+1) = 2 * ρ j := by dsimp [ρ]; rw [pow_succ]; ring
      change ρ (j+1) ≤ 2*R
      rw [hsucc]
      linarith


/-- The displayed dyadic factor is independent of the number of scales. -/
private theorem dyadic_growth_budget_bound (B s ν δ ρ R : ℝ)
    (hB : 0 ≤ B) (hs : 0 < s) (hν : 0 ≤ ν) (hρ : 0 < ρ) (hR : 0 < R)
    (hρR : ρ ≤ 2*R) :
    2*(B*(2*ρ)^ν*s^(-δ)) ≤ (2*(4:ℝ)^ν)*B*R^ν*s^(-δ) := by
  have hpow : (2*ρ)^ν ≤ ((4:ℝ)*R)^ν :=
    Real.rpow_le_rpow (by positivity) (by linarith) hν
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR.le] at hpow
  have hfac : 0 ≤ 2*B*s^(-δ) := by positivity
  have h := mul_le_mul_of_nonneg_left hpow hfac
  nlinarith only [h]


/-- If the capacity of a compact `F` in the balls `closure (euclideanBall (ρ i))` is at most `A i` for every `i ≤ N`,
then one thickening `Metric.cthickening ε F` with `0 < ε ≤ ε₀` has capacity at most `2 * A i` in the same balls,
for all `i ≤ N` at once. This is the continuity of capacity on decreasing compact sets, applied at finitely many
radii, in the proof of `lem:growth-neighborhood`. -/
private theorem exists_cthickening_capacity_le_two_mul {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (N : ℕ) (ρ A : ℕ → ℝ) (hρ : ∀ i, 0 < ρ i) (hA : ∀ i, 0 < A i)
    (hcap : ∀ i ≤ N,
      PParabolic.wholeSpaceCapacity hn p (F ∩ (closure (PParabolic.euclideanBall (ρ i)) ×ˢ univ)) a
        (hF.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤ ENNReal.ofReal (A i)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ i ≤ N,
      PParabolic.wholeSpaceCapacity hn p
        (Metric.cthickening ε F ∩ (closure (PParabolic.euclideanBall (ρ i)) ×ˢ univ)) a
        ((hF.cthickening).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (2 * A i) := by
  let radii : ℕ → ℝ := fun k => ε₀ / ((k : ℝ) + 1)
  have hden (k : ℕ) : 1 ≤ (k : ℝ) + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hpos (k : ℕ) : 0 < radii k :=
    div_pos hε₀ (zero_lt_one.trans_le (hden k))
  have hle (k : ℕ) : radii k ≤ ε₀ := div_le_self hε₀.le (hden k)
  have hanti : Antitone radii := by
    intro j k hjk
    exact div_le_div_of_nonneg_left hε₀.le (zero_lt_one.trans_le (hden j))
      (add_le_add (Nat.cast_le.mpr hjk) le_rfl)
  have hsmall (δ : ℝ) (hδ : 0 < δ) : (range radii ∩ Ioc 0 δ).Nonempty := by
    obtain ⟨k, hk⟩ := exists_nat_gt (ε₀ / δ)
    have hk' : ε₀ / δ ≤ (k : ℝ) + 1 :=
      hk.le.trans (le_add_of_nonneg_right zero_le_one)
    have hmul := (div_le_iff₀ hδ).mp hk'
    have hrad : radii k ≤ δ := by
      apply (div_le_iff₀ (zero_lt_one.trans_le (hden k))).mpr
      rwa [mul_comm]
    exact ⟨radii k, mem_range_self k, hpos k, hrad⟩
  have hinterF : (⋂ k, Metric.cthickening (radii k) F) = F := by
    have h := Metric.closure_eq_iInter_cthickening' F (range radii) hsmall
    rw [hF.isClosed.closure_eq, biInter_range] at h
    exact h.symm
  let C : ℕ → Set (PParabolic.Space n × ℝ) :=
    fun i => closure (PParabolic.euclideanBall (ρ i)) ×ˢ univ
  let K : ℕ → ℕ → Set (PParabolic.Space n × ℝ) :=
    fun i k => Metric.cthickening (radii k) F ∩ C i
  have hC (i : ℕ) : IsClosed (C i) := by
    change IsClosed (closure (PParabolic.euclideanBall (ρ i)) ×ˢ (univ : Set ℝ))
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source (ρ i) (hρ i)]
    exact (isClosed_le PParabolic.Analysis.continuous_spatialLength continuous_const).prod
      isClosed_univ
  have hK (i k : ℕ) : IsCompact (K i k) := hF.cthickening.inter_right (hC i)
  have hevent (i : ℕ) (hi : i ≤ N) : ∀ᶠ k in atTop,
      PParabolic.wholeSpaceCapacity hn p (K i k) a (hK i k) ha <
        ENNReal.ofReal (2 * A i) := by
    have hsub (k : ℕ) : K i k ⊆ Metric.cthickening ε₀ F :=
      inter_subset_left.trans (Metric.cthickening_mono (hle k) F)
    have hdec : Antitone (K i) := fun j k hjk =>
      inter_subset_inter_left (C i) (Metric.cthickening_mono (hanti hjk) F)
    have hinter : (⋂ k, K i k) = F ∩ C i := by
      change (⋂ k, Metric.cthickening (radii k) F ∩ C i) = F ∩ C i
      rw [← iInter_inter, hinterF]
    have hlim := (PParabolic.Capacity.Internal.Necessity.wholeSpace_decreasing_compact_capacity
      hn p a ha (Metric.cthickening ε₀ F) (F ∩ C i) hF.cthickening
      (hF.inter_right (hC i)) (K i) (hK i) hsub hdec hinter).2
    have hstrict : ENNReal.ofReal (A i) < ENNReal.ofReal (2 * A i) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos two_pos (hA i))).mpr (lt_two_mul_self (hA i))
    exact hlim.eventually_lt_const ((hcap i hi).trans_lt hstrict)
  have hall : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (N + 1),
      PParabolic.wholeSpaceCapacity hn p (K i k) a (hK i k) ha <
        ENNReal.ofReal (2 * A i) :=
    (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun i hi =>
      hevent i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  obtain ⟨k, hk⟩ := hall.exists
  exact ⟨radii k, hpos k, hle k, fun i hi =>
    (hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).le⟩


/-- For `ρ ≤ 2 * R` and `0 ≤ ν`, the bound `2 * (B * ρ ^ ν * s ^ (-δ))` at the next dyadic radius is at most
`2 ^ (ν + 1) * B * R ^ ν * s ^ (-δ)`. This is the extension to every radius in the proof of
`lem:growth-neighborhood`. -/
private theorem two_mul_growth_budget_le (B s ν δ ρ R : ℝ)
    (hB : 0 ≤ B) (hs : 0 < s) (hν : 0 ≤ ν) (hρ : 0 < ρ) (hR : 0 < R)
    (hρR : ρ ≤ 2*R) :
    2*(B*ρ^ν*s^(-δ)) ≤ (2 : ℝ)^(ν+1)*B*R^ν*s^(-δ) := by
  have hpow : ρ ^ ν ≤ (2 * R) ^ ν :=
    Real.rpow_le_rpow hρ.le hρR hν
  calc
    2 * (B * ρ ^ ν * s ^ (-δ)) ≤ 2 * (B * (2 * R) ^ ν * s ^ (-δ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB) (by positivity))
        zero_le_two
    _ = (2 : ℝ) ^ (ν + 1) * B * R ^ ν * s ^ (-δ) := by
      rw [Real.mul_rpow zero_le_two hR.le, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      ac_rfl


/-- A compact set `F` in the annulus `closure (euclideanBall R₀) \ euclideanBall r`, whose capacity in the dyadic
balls of radius `2 ^ i * r / 2` is at most `B * ρ ^ ν * s ^ (-δ)`, has a compact thickening
`Metric.cthickening ε F` inside the open set `W` that contains `F` in its interior, stays outside the ball of
radius `r / 2`, and has capacity at most `2 ^ (ν + 1) * B * R ^ ν * s ^ (-δ)` in every ball of radius `R`.
This is `lem:growth-neighborhood` for a general compact set, with the paper's constant `2 ^ (ν + 1)`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.growth_neighborhood_thickening {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (r R₀ B s b c : ℝ) (hr : 0 < r) (hB : 0 < B) (hs : 0 < s)
    (hFbox : F ⊆ (closure (PParabolic.euclideanBall R₀) \ PParabolic.euclideanBall r) ×ˢ univ)
    (hcap : ∀ i : ℕ,
      PParabolic.wholeSpaceCapacity hn p (F ∩ (closure (PParabolic.euclideanBall ((2 : ℝ)^i*r/2)) ×ˢ univ)) a
        (hF.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (B * ((2 : ℝ)^i*r/2)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)))
    (W : Set (PParabolic.Space n × ℝ)) (hW : IsOpen W) (hFW : F ⊆ W) (hWbc : W ⊆ univ ×ˢ Ioo b c) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ hG : IsCompact (Metric.cthickening ε F),
      F ⊆ interior (Metric.cthickening ε F) ∧ Metric.cthickening ε F ⊆ W ∧
      (∀ z ∈ Metric.cthickening ε F, r/2 < PParabolic.spatialLength z.1) ∧
      ∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (Metric.cthickening ε F ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal ((2 : ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val + 1) * B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  let ρ : ℕ → ℝ := fun i => (2 : ℝ) ^ i * r / 2
  have hρ (i : ℕ) : 0 < ρ i := by
    dsimp [ρ]
    positivity
  obtain ⟨N, hN⟩ : ∃ N, 2 * R₀ < ρ N := exists_dyadic_radius_gt r R₀ hr
  let W' : Set (PParabolic.Space n × ℝ) :=
    W ∩ {z | r / 2 < PParabolic.spatialLength z.1} ∩ {z | PParabolic.spatialLength z.1 < ρ N}
  have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hz : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) :=
    hx.comp continuous_fst
  have hW' : IsOpen W' :=
    (hW.inter (isOpen_lt continuous_const hz)).inter (isOpen_lt hz continuous_const)
  have hclosure : closure (PParabolic.euclideanBall R₀) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} :=
    closure_minimal (fun _ hball => (show PParabolic.spatialLength _ < R₀ from hball).le)
      (isClosed_le hx continuous_const)
  have hFW' : F ⊆ W' := by
    intro z hzF
    have hzbox := (hFbox hzF).1
    have hzr : r ≤ PParabolic.spatialLength z.1 := le_of_not_gt hzbox.2
    have hzR₀ : PParabolic.spatialLength z.1 ≤ R₀ := hclosure hzbox.1
    have hR₀ : 0 ≤ R₀ := hr.le.trans (hzr.trans hzR₀)
    exact ⟨⟨hFW hzF, (half_lt_self hr).trans_le hzr⟩,
      hzR₀.trans_lt ((by linarith only [hR₀] : R₀ ≤ 2 * R₀).trans_lt hN)⟩
  obtain ⟨ε₀, hε₀, hε₀W'⟩ := hF.exists_cthickening_subset_open hW' hFW'
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val
  let δ := PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val
  have hν : 0 ≤ ν := by
    dsimp [ν]
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val.val p.property).1]
    have hp : 2 < p.val.val := p.property
    exact add_nonneg (Nat.cast_nonneg n) (div_nonneg (by linarith only [hp]) (sub_nonneg.mpr hp.le))
  let A : ℕ → ℝ := fun i => B * ρ i ^ ν * s ^ (-δ)
  have hA (i : ℕ) : 0 < A i := by
    dsimp [A]
    have hi := hρ i
    positivity
  obtain ⟨ε, hε, hεle, hgrid⟩ :=
    exists_cthickening_capacity_le_two_mul hn p a ha F hF ε₀ hε₀ N ρ A hρ hA (fun i _ => hcap i)
  let G := Metric.cthickening ε F
  have hG : IsCompact G := hF.cthickening
  have hGW' : G ⊆ W' := (Metric.cthickening_mono hεle F).trans hε₀W'
  have hGW : G ⊆ W := hGW'.trans (inter_subset_left.trans inter_subset_left)
  have hGbc : G ⊆ univ ×ˢ Ioo b c := hGW.trans hWbc
  have hFar (z : PParabolic.Space n × ℝ) (hzG : z ∈ G) :
      r / 2 < PParabolic.spatialLength z.1 :=
    (hGW' hzG).1.2
  have hFG : F ⊆ interior G :=
    (Metric.self_subset_thickening hε F).trans (Metric.thickening_subset_interior_cthickening ε F)
  refine ⟨ε, hε, hG, hFG, hGW, hFar, ?_⟩
  let K (R : ℝ) := G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)
  have hK (R : ℝ) : IsCompact (K R) := hG.inter_right (isClosed_closure.prod isClosed_univ)
  have hcap_grid (R : ℝ) (i : ℕ) (hi : i ≤ N) (hsub : K R ⊆ K (ρ i)) :
      PParabolic.wholeSpaceCapacity hn p (K R) a (hK R) ha ≤ ENNReal.ofReal (2 * A i) :=
    (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_subset_from_outer
      hn p a ha b c (K R) (K (ρ i)) (hK R) (hK (ρ i))
      (inter_subset_left.trans hGbc) hsub).trans (hgrid i hi)
  intro R hR
  change PParabolic.wholeSpaceCapacity hn p (K R) a (hK R) ha ≤
    ENNReal.ofReal ((2 : ℝ) ^ (ν + 1) * B * R ^ ν * s ^ (-δ))
  by_cases hsmall : R < r / 2
  · have hempty : K R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hzK
      have hzR := hzK.2.1
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR] at hzR
      exact (hFar z hzK.1).not_ge (hzR.trans hsmall.le)
    have hzero : PParabolic.wholeSpaceCapacity hn p (K R) a (hK R) ha = 0 := by
      simpa only [hempty] using
        PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_empty hn p a ha
    rw [hzero]
    exact zero_le
  by_cases hlast : R ≤ ρ N
  · obtain ⟨i, hi, hRi, hiR⟩ := dyadic_radius_next r R hr N (le_of_not_gt hsmall) hlast
    have hsub : K R ⊆ K (ρ i) := by
      have hball : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (ρ i) :=
        fun _ hx => (show PParabolic.spatialLength _ < R from hx).trans_le hRi
      intro z hzK
      exact ⟨hzK.1, closure_mono hball hzK.2.1, hzK.2.2⟩
    exact (hcap_grid R i hi hsub).trans (ENNReal.ofReal_le_ofReal
      (two_mul_growth_budget_le B s ν δ (ρ i) R hB.le hs hν (hρ i) hR hiR))
  · have hGlast : G ⊆ K (ρ N) := by
      intro z hzG
      refine ⟨hzG, ?_, mem_univ _⟩
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source (ρ N) (hρ N)]
      have hlen : PParabolic.spatialLength z.1 < ρ N := (hGW' hzG).2
      exact hlen.le
    have hpow : ρ N ^ ν ≤ R ^ ν := Real.rpow_le_rpow (hρ N).le (le_of_not_ge hlast) hν
    have hfactor : (2 : ℝ) ≤ (2 : ℝ) ^ (ν + 1) := by
      rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hν) zero_le_two
    apply (hcap_grid R N le_rfl (inter_subset_left.trans hGlast)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      2 * A N ≤ 2 * (B * R ^ ν * s ^ (-δ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB.le) (by positivity))
          zero_le_two
      _ = 2 * B * R ^ ν * s ^ (-δ) := by ac_rfl
      _ ≤ (2 : ℝ) ^ (ν + 1) * B * R ^ ν * s ^ (-δ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hB.le) (by positivity))
          (by positivity)


/-- The finite intersection construction with every displayed capacity bound. -/
private theorem growth_neighborhood_intersection_step {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (r R₀ t₁ t₂ B s : ℝ) (hr : 0 < r) (hB : 0 < B) (hs : 0 < s)
    (hFbox : F ⊆ (closure (PParabolic.euclideanBall R₀) \ PParabolic.euclideanBall r) ×ˢ Icc t₁ t₂)
    (hcap : ∀ R : ℝ, 0 < R →
      PParabolic.wholeSpaceCapacity hn p (F ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hF.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)))
    (U : Set ℝ) (hU : IsOpen U) (hUT : Icc t₁ t₂ ⊆ U) :
    ∃ (N : ℕ) (O : ℕ → Set (PParabolic.Space n × ℝ)) (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
      let ρ : ℕ → ℝ := fun i => (2 : ℝ)^i*r/2
      let W : Set (PParabolic.Space n × ℝ) := ⋂ i : Fin (N+1),
        O i.val ∪ {z | ρ i.val < PParabolic.spatialLength z.1}
      2*R₀ < ρ N ∧ (∀ i ≤ N, IsOpen (O i)) ∧
      (∀ i ≤ N, F ∩ (closure (PParabolic.euclideanBall (2*ρ i)) ×ˢ univ) ⊆ O i) ∧
      IsOpen W ∧ F ⊆ W ∧ F ⊆ interior G ∧ G ⊆ W ∧
      G ⊆ univ ×ˢ U ∧
      (∀ z ∈ G, r/2 < PParabolic.spatialLength z.1 ∧ PParabolic.spatialLength z.1 < ρ N) ∧
      (∀ i ≤ N, G ∩ (closure (PParabolic.euclideanBall (ρ i)) ×ˢ univ) ⊆ closure (O i)) ∧
      G ⊆ O N ∧
      F ∩ (closure (PParabolic.euclideanBall (2*ρ N)) ×ˢ univ) = F ∧
      (∀ R : ℝ, 0 < R → R < r/2 → G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ) = ∅) ∧
      (∀ i ≤ N, ∃ hOi : IsCompact (closure (O i)),
        closure (O i) ⊆ univ ×ˢ Ioo (t₁-1) (t₂+1) ∧
        PParabolic.wholeSpaceCapacity hn p (closure (O i)) a hOi ha ≤
          ENNReal.ofReal (2 * (B * (2*ρ i)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)))) ∧
      (∀ R : ℝ, 0 < R → ρ N ≤ R →
        PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (2*(B*(2*ρ N)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val)*s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)))) ∧
      (∀ R : ℝ, 0 < R → ∀ i ≤ N, R ≤ ρ i → ρ i ≤ 2*R →
        PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (2*(B*(2*ρ i)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val)*s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        2*(B*(2*ρ i)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val)*s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ≤
          (2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val))*B*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val)*s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal ((2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val))*B*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val)*s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) := by
  classical
  let ρ : ℕ → ℝ := fun i => (2 : ℝ)^i*r/2
  have hρ (i : ℕ) : 0 < ρ i := by dsimp [ρ]; positivity
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val
  let δ := PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val
  have hν : 0 ≤ ν := by
    dsimp [ν]
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val.val p.property).1]
    have hp : 2 < p.val.val := p.property
    have hp0 : 0 < p.val.val := by linarith
    have hden : 0 < p.val.val-2 := by linarith
    exact add_nonneg (Nat.cast_nonneg n) (div_nonneg hp0.le hden.le)
  have hsource := PParabolic.Capacity.Internal.Necessity.growth_neighborhood_dyadic_outer_step hn p a ha F hF r R₀ t₁ t₂ B s
    hr hB hs hFbox hcap (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  obtain ⟨_hempty,N,hN,O,hOdata⟩ := hsource
  have hOopen : ∀ i ≤ N, IsOpen (O i) := by
    intro i hi
    obtain ⟨_hFi,_hFiCap,hOi,_⟩ := hOdata i hi
    exact hOi
  have hFO : ∀ i ≤ N, F ∩ (closure (PParabolic.euclideanBall (2*ρ i)) ×ˢ univ) ⊆ O i := by
    intro i hi
    obtain ⟨_hFi,_hFiCap,_hOi,hFiO,_⟩ := hOdata i hi
    exact hFiO
  have hOcap : ∀ i ≤ N, ∃ hOi : IsCompact (closure (O i)),
      closure (O i) ⊆ univ ×ˢ Ioo (t₁-1) (t₂+1) ∧
      PParabolic.wholeSpaceCapacity hn p (closure (O i)) a hOi ha ≤
        ENNReal.ofReal (2*(B*(2*ρ i)^ν*s^(-δ))) := by
    intro i hi
    obtain ⟨_hFi,_hFiCap,_hOi,_hFiO,hOi,hOiU,hOiCap,_⟩ := hOdata i hi
    exact ⟨hOi, hOiU.trans inter_subset_right, hOiCap⟩
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} := isClosed_le hc continuous_const
  have hclosure : closure (PParabolic.euclideanBall R₀) ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} := by
    apply closure_minimal _ hclosed
    intro x hx
    exact (show PParabolic.spatialLength x < R₀ from hx).le
  have hFar : ∀ z ∈ F, r/2 < PParabolic.spatialLength z.1 := by
    intro z hz
    have hz' := hFbox hz
    have hx : r ≤ PParabolic.spatialLength z.1 := le_of_not_gt hz'.1.2
    linarith
  have hFbound : ∀ z ∈ F, PParabolic.spatialLength z.1 < ρ N := by
    intro z hz
    have hz' := hFbox hz
    have hx : PParabolic.spatialLength z.1 ≤ R₀ := hclosure hz'.1.1
    have hfar := hFar z hz
    change 2*R₀ < ρ N at hN
    linarith
  have hFU : F ⊆ univ ×ˢ U := by
    intro z hz
    exact ⟨mem_univ _,hUT (hFbox hz).2⟩
  obtain ⟨G,hG,hFG,hWopen,hFW,hGW,hGU,hGbounds,hgrid,hGN,hsmall⟩ :=
    finite_dyadic_neighborhood_geometry F (univ ×ˢ U) hF (isOpen_univ.prod hU) hFU
      r hr N O hOopen hFO hFar hFbound
  have hFN : F ∩ (closure (PParabolic.euclideanBall (2*ρ N)) ×ˢ univ) = F := by
    apply inter_eq_left.mpr
    intro z hz
    refine ⟨?_,mem_univ _⟩
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source (2*ρ N) (by positivity)]
    change PParabolic.spatialLength z.1 ≤ 2*ρ N
    linarith [hFbound z hz, hρ N]
  have hcap_sub : ∀ R i, 0 < R → i ≤ N →
      G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ) ⊆ closure (O i) →
      PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (2*(B*(2*ρ i)^ν*s^(-δ))) := by
    intro R i _hR hi hsub
    obtain ⟨hOi,hOiT,hOiCap⟩ := hOcap i hi
    exact (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_subset_from_outer hn p a ha (t₁-1) (t₂+1)
      (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) (closure (O i))
      (hG.inter_right (isClosed_closure.prod isClosed_univ)) hOi hOiT hsub).trans hOiCap
  have hlarge : ∀ R : ℝ, 0 < R → ρ N ≤ R →
      PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (2*(B*(2*ρ N)^ν*s^(-δ))) := by
    intro R hR _hRN
    exact hcap_sub R N hR le_rfl (inter_subset_left.trans (hGN.trans subset_closure))
  have hsubgrid : ∀ R i, 0 < R → i ≤ N → R ≤ ρ i →
      G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ) ⊆ closure (O i) := by
    intro R i hR hi hRi z hz
    apply hgrid i hi
    refine ⟨hz.1,?_,mem_univ _⟩
    have hzR := hz.2.1
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR] at hzR
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source (ρ i) (hρ i)]
    change PParabolic.spatialLength z.1 ≤ R at hzR
    change PParabolic.spatialLength z.1 ≤ ρ i
    exact hzR.trans hRi
  have hmid : ∀ R : ℝ, 0 < R → ∀ i ≤ N, R ≤ ρ i → ρ i ≤ 2*R →
      PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (2*(B*(2*ρ i)^ν*s^(-δ))) ∧
      2*(B*(2*ρ i)^ν*s^(-δ)) ≤ (2*(4:ℝ)^ν)*B*R^ν*s^(-δ) := by
    intro R hR i hi hRi hiR
    exact ⟨hcap_sub R i hR hi (hsubgrid R i hR hi hRi),
      dyadic_growth_budget_bound B s ν δ (ρ i) R hB.le hs hν (hρ i) hR hiR⟩
  have hall : ∀ R : ℝ, 0 < R →
      PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal ((2*(4:ℝ)^ν)*B*R^ν*s^(-δ)) := by
    intro R hR
    by_cases hsmallR : R < r/2
    · have he := hsmall R hR hsmallR
      have hecap : PParabolic.wholeSpaceCapacity hn p
          (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha = 0 := by
        simpa only [he] using PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_empty hn p a ha
      rw [hecap]
      exact zero_le
    · have hfirst : r/2 ≤ R := le_of_not_gt hsmallR
      by_cases hlast : R ≤ ρ N
      · obtain ⟨i,hi,hRi,hiR⟩ := dyadic_radius_next r R hr N hfirst hlast
        exact (hmid R hR i hi hRi hiR).1.trans (ENNReal.ofReal_le_ofReal (hmid R hR i hi hRi hiR).2)
      · have hρR : ρ N ≤ 2*R := by linarith [hρ N]
        have hsub : G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ) ⊆ closure (O N) :=
          inter_subset_left.trans (hGN.trans subset_closure)
        exact (hcap_sub R N hR le_rfl hsub).trans (ENNReal.ofReal_le_ofReal
          (dyadic_growth_budget_bound B s ν δ (ρ N) R hB.le hs hν (hρ N) hR hρR))
  exact ⟨N,O,G,hG,hN,hOopen,hFO,hWopen,hFW,hFG,hGW,hGU,hGbounds,hgrid,hGN,hFN,hsmall,hOcap,hlarge,hmid,hall⟩


/-- Compact outer neighborhoods preserve the source capacity-growth bound. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.growth_neighborhood_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (r R₀ t₁ t₂ B s : ℝ) (hr : 0 < r) (hB : 0 < B) (hs : 0 < s)
    (hFbox : F ⊆ (closure (PParabolic.euclideanBall R₀) \ PParabolic.euclideanBall r) ×ˢ Icc t₁ t₂)
    (hcap : ∀ R : ℝ, 0 < R →
      PParabolic.wholeSpaceCapacity hn p (F ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hF.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)))
    (U : Set ℝ) (hU : IsOpen U) (hUT : Icc t₁ t₂ ⊆ U) :
    ∃ C : ℝ, C = (2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val + 1) ∧ 0 < C ∧
      ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
        F ⊆ interior G ∧ G ⊆ (PParabolic.euclideanBall (r/2))ᶜ ×ˢ U ∧
        ∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  let W : Set (PParabolic.Space n × ℝ) := univ ×ˢ (U ∩ Ioo (t₁-1) (t₂+1))
  have hW : IsOpen W := isOpen_univ.prod (hU.inter isOpen_Ioo)
  have hFW : F ⊆ W := by
    intro z hz
    have ht := (hFbox hz).2
    exact ⟨mem_univ _, hUT ht, by linarith [ht.1], by linarith [ht.2]⟩
  have hWbc : W ⊆ univ ×ˢ Ioo (t₁-1) (t₂+1) := fun z hz => ⟨mem_univ _, hz.2.2⟩
  have hFbox' : F ⊆ (closure (PParabolic.euclideanBall R₀) \ PParabolic.euclideanBall r) ×ˢ univ :=
    fun z hz => ⟨(hFbox hz).1, mem_univ _⟩
  obtain ⟨ε, _hε, hG, hFG, hGW, hfar, hcapG⟩ :=
    PParabolic.Boundary.Internal.Necessity.growth_neighborhood_thickening hn p a ha F hF r R₀ B s (t₁-1) (t₂+1)
      hr hB hs hFbox' (fun i => hcap _ (by positivity)) W hW hFW hWbc
  refine ⟨(2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val + 1), rfl, by positivity,
    Metric.cthickening ε F, hG, hFG, ?_, hcapG⟩
  intro z hz
  refine ⟨?_, (hGW hz).2.1⟩
  change ¬ PParabolic.spatialLength z.1 < r/2
  exact not_lt.mpr (hfar z hz).le

end Wiener.Necessity
end
