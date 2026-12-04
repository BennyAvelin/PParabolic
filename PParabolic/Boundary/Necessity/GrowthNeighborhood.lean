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
    ∃ C : ℝ, C = 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) ∧ 0 < C ∧
      ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
        F ⊆ interior G ∧ G ⊆ (PParabolic.euclideanBall (r/2))ᶜ ×ˢ U ∧
        ∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  obtain ⟨_N,_O,G,hG,_hN,_hOopen,_hFO,_hWopen,_hFW,hFG,_hGW,hGU,hGbounds,_hgrid,_hGN,_hFN,
    _hsmall,_hOcap,_hlarge,_hmid,hall⟩ :=
    Wiener.Necessity.growth_neighborhood_intersection_step hn p a ha F hF r R₀ t₁ t₂ B s
      hr hB hs hFbox hcap U hU hUT
  refine ⟨2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val),rfl,by positivity,G,hG,hFG,?_,hall⟩
  intro z hz
  have hztime := (hGU hz).2
  have hzfar := (hGbounds z hz).1
  refine ⟨?_,hztime⟩
  change ¬ PParabolic.spatialLength z.1 < r/2
  linarith

end Wiener.Necessity
end
