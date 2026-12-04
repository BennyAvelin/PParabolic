/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacity
public import PParabolic.Capacity.WholeSpace.WholeSpaceRestrictedDensityCapacity
public import PParabolic.Capacity.Infrastructure.Necessity.CompactContinuityCapacityUse
public import PParabolic.Capacity.DecreasingCompactCutoffs
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacityEmpty
public import PParabolic.Capacity.Infrastructure.Necessity.GrowthNormalization
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology

/-- A single stabilized continuation ball transfers decreasing compact
capacity continuity to the actual whole-space compact capacities. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.wholeSpace_decreasing_compact_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (S K : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S) (hK : IsCompact K)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hsub : ∀ j, Kj j ⊆ S) (hdec : Antitone Kj) (hinter : (⋂ j, Kj j) = K) :
    Antitone (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha) ∧
    Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha)
      atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p K a hK ha)) := by
  have hKS : K ⊆ S := by
    rw [← hinter]
    exact (iInter_subset Kj 0).trans (hsub 0)
  obtain ⟨R,b,t₁,t₂,hR,_hb,hbt,htt,hSbox⟩ := PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab S hS 0
  let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1)+3
  let L := max L₀ (R+1)
  let T := t₂+1
  have hL₀L : L₀ ≤ L := le_max_left _ _
  have hRL : R < L := by dsimp [L]; linarith [le_max_right L₀ (R+1)]
  have hL : 0 < L := hR.trans hRL
  have hbT : b < T := by dsimp [T]; linarith
  have hSboxL : S ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T := by
    intro z hz
    have hz' := hSbox hz
    exact ⟨hz'.1.trans hRL, hbt.trans_le hz'.2.1, by dsimp [T]; linarith [hz'.2.2]⟩
  let d : PParabolic.CapacityDatum n := ⟨L,b,T,a,K,hL,hbT,ha,hK,hKS.trans hSboxL⟩
  let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
    { d with compactSet := Kj j, isCompact := hKj j, subset := (hsub j).trans hSboxL }
  have hstableK := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn p R a b t₁ t₂
    hR ha hbt htt K hK (hKS.trans hSbox)
  have heqK : PParabolic.wholeSpaceCapacity hn p K a hK ha =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) d := by
    have hLbound : hstableK.choose ≤ d.radius := by
      simpa only [hstableK.choose_spec.1, d, L₀] using hL₀L
    exact (hstableK.choose_spec.2 d rfl rfl rfl hLbound (by dsimp [d, T]; linarith)).1
  have heqj (j : ℕ) : PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) (dj j) := by
    have hstable := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn p R a b t₁ t₂
      hR ha hbt htt (Kj j) (hKj j) ((hsub j).trans hSbox)
    have hLbound : hstable.choose ≤ (dj j).radius := by
      simpa only [hstable.choose_spec.1, dj, d, L₀] using hL₀L
    exact (hstable.choose_spec.2 (dj j) rfl rfl rfl hLbound (by dsimp [dj, d, T]; linarith)).1
  have hlimit := PParabolic.Capacity.Internal.Capacity.compact_capacity_decreasing_mass_limit_source hn p.val (Or.inr p.property)
    d Kj hKj (fun j => (hsub j).trans hSboxL) hdec hinter
  have hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b := by
    intro z hz
    have hz' := hSboxL hz
    exact ⟨hz'.1,hz'.2.1⟩
  have hmono := ((PParabolic.Capacity.Internal.Necessity.compact_continuity_capacity_use_source hn p.val (Or.inr p.property)
    L b a hL ha S hS hSΩ Kj hKj hsub hdec).2 T hbT hSboxL).1
  constructor
  · intro i j hij
    change PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha ≤
      PParabolic.wholeSpaceCapacity hn p (Kj i) a (hKj i) ha
    rw [heqj i, heqj j]
    simpa only [dj, d] using hmono i j hij
  · have heqfun : (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha) =
        (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) (dj j)) := funext heqj
    rw [heqfun, heqK]
    simpa only [PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity, dj] using hlimit.2.2.1


/-- Decreasing compact neighborhoods remain in the prescribed open set and
converge in the capacity of the actual compact obstacle. -/
private theorem wholeSpace_compact_neighborhood_sequence {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j)),
      (∀ j, K ⊆ interior (Kj j)) ∧ (∀ j, Kj j ⊆ U) ∧
      Antitone Kj ∧ (⋂ j, Kj j) = K ∧
      Antitone (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha) ∧
      Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha)
        atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p K a hK ha)) := by
  obtain ⟨χ, S, hScompact, hSU, hχ, hχanti, hχevent⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs U hU K hK hKU
  let Kj : ℕ → Set (PParabolic.Space n × ℝ) := fun j => tsupport (χ j)
  have hKj (j : ℕ) : IsCompact (Kj j) := (hχ j).2.1
  have hKjS (j : ℕ) : Kj j ⊆ S := (hχ j).2.2.1
  have hKjU (j : ℕ) : Kj j ⊆ U := (hKjS j).trans hSU
  have hinner (j : ℕ) : K ⊆ interior (Kj j) := by
    have hlevel : {z : PParabolic.Space n × ℝ | χ j z = 1} ⊆ Kj j := by
      intro z hz
      apply subset_tsupport
      change χ j z ≠ 0
      rw [hz]
      norm_num
    exact (hχ j).2.2.2.1.trans (interior_mono hlevel)
  have hdec : Antitone Kj := by
    intro i j hij
    apply closure_mono
    intro z hz
    change χ j z ≠ 0 at hz
    change χ i z ≠ 0
    intro hi
    have hle := hχanti z hij
    change χ j z ≤ χ i z at hle
    have hnonneg := ((hχ j).2.2.2.2 z).1
    rw [hi] at hle
    have hj : χ j z = 0 := le_antisymm hle hnonneg
    exact hz hj
  have hinter : (⋂ j, Kj j) = K := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hzK
      let O : Set (PParabolic.Space n × ℝ) := ({z} : Set (PParabolic.Space n × ℝ))ᶜ
      have hO : IsOpen O := isClosed_singleton.isOpen_compl
      have hKO : K ⊆ O := by
        intro y hy
        change y ≠ z
        intro hEq
        subst y
        exact hzK hy
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hχevent O hO hKO)
      have hzN : z ∈ Kj N := Set.mem_iInter.mp hz N
      have hzO : z ∈ O := hN N le_rfl hzN
      exact hzO (Set.mem_singleton z)
    · intro z hz
      apply Set.mem_iInter.mpr
      intro j
      exact interior_subset (hinner j hz)
  have hcap := PParabolic.Capacity.Internal.Necessity.wholeSpace_decreasing_compact_capacity hn p a ha S K hScompact hK
    Kj hKj hKjS hdec hinter
  exact ⟨Kj,hKj,hinner,hKjU,hdec,hinter,hcap.1,hcap.2⟩

/-- Outer compact neighborhoods with arbitrarily small excess capacity. -/
private theorem wholeSpace_compact_outer_neighborhood {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
      K ⊆ interior G ∧ G ⊆ U ∧
      PParabolic.wholeSpaceCapacity hn p G a hG ha ≤
        PParabolic.wholeSpaceCapacity hn p K a hK ha + ENNReal.ofReal ε := by
  obtain ⟨Kj,hKj,hinner,hsub,_hdec,_hinter,_hanti,hlim⟩ :=
    wholeSpace_compact_neighborhood_sequence hn p a ha K U hK hU hKU
  have hfinK := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p K a hK ha).2.2
  have hreal := (ENNReal.tendsto_toReal (ne_of_lt hfinK)).comp hlim
  have hevent := hreal.eventually (Iio_mem_nhds
    (show (PParabolic.wholeSpaceCapacity hn p K a hK ha).toReal <
      (PParabolic.wholeSpaceCapacity hn p K a hK ha).toReal + ε by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hevent
  refine ⟨Kj N,hKj N,hinner N,hsub N,?_⟩
  have hNreal := hN N le_rfl
  have hfinN := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p (Kj N) a (hKj N) ha).2.2
  calc
    PParabolic.wholeSpaceCapacity hn p (Kj N) a (hKj N) ha =
        ENNReal.ofReal (PParabolic.wholeSpaceCapacity hn p (Kj N) a (hKj N) ha).toReal :=
      (ENNReal.ofReal_toReal (ne_of_lt hfinN)).symm
    _ ≤ ENNReal.ofReal ((PParabolic.wholeSpaceCapacity hn p K a hK ha).toReal + ε) :=
      ENNReal.ofReal_le_ofReal hNreal.le
    _ = PParabolic.wholeSpaceCapacity hn p K a hK ha + ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal (ne_of_lt hfinK)]

/-- One continuation cylinder realizes all whole-space capacities in the family. -/
private theorem wholeSpace_uniform_capacity_ball {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (S K : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S) (hK : IsCompact K)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hsub : ∀ j, Kj j ⊆ S) (hinter : (⋂ j, Kj j) = K) :
    ∃ (d : PParabolic.CapacityDatum n) (dj : ℕ → PParabolic.CapacityDatum n),
      d.compactSet = K ∧ d.height = a ∧
      (∀ j, (dj j).compactSet = Kj j ∧ (dj j).radius = d.radius ∧
        (dj j).bottom = d.bottom ∧ (dj j).top = d.top ∧ (dj j).height = a) ∧
      PParabolic.wholeSpaceCapacity hn p K a hK ha = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) d ∧
      (∀ j, PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha =
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) (dj j)) := by
  have hKS : K ⊆ S := by
    rw [← hinter]
    exact (iInter_subset Kj 0).trans (hsub 0)
  obtain ⟨R,b,t₁,t₂,hR,_hb,hbt,htt,hSbox⟩ := PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab S hS 0
  let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1)+3
  let L := max L₀ (R+1)
  let T := t₂+1
  have hL₀L : L₀ ≤ L := le_max_left _ _
  have hRL : R < L := by dsimp [L]; linarith [le_max_right L₀ (R+1)]
  have hL : 0 < L := hR.trans hRL
  have hbT : b < T := by dsimp [T]; linarith
  have hSboxL : S ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T := by
    intro z hz
    have hz' := hSbox hz
    exact ⟨hz'.1.trans hRL, hbt.trans_le hz'.2.1, by dsimp [T]; linarith [hz'.2.2]⟩
  let d : PParabolic.CapacityDatum n := ⟨L,b,T,a,K,hL,hbT,ha,hK,hKS.trans hSboxL⟩
  let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
    { d with compactSet := Kj j, isCompact := hKj j, subset := (hsub j).trans hSboxL }
  have hstableK := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn p R a b t₁ t₂
    hR ha hbt htt K hK (hKS.trans hSbox)
  have heqK : PParabolic.wholeSpaceCapacity hn p K a hK ha =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) d := by
    have hLbound : hstableK.choose ≤ d.radius := by
      simpa only [hstableK.choose_spec.1, d, L₀] using hL₀L
    exact (hstableK.choose_spec.2 d rfl rfl rfl hLbound (by dsimp [d, T]; linarith)).1
  have heqj (j : ℕ) : PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) (dj j) := by
    have hstable := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn p R a b t₁ t₂
      hR ha hbt htt (Kj j) (hKj j) ((hsub j).trans hSbox)
    have hLbound : hstable.choose ≤ (dj j).radius := by
      simpa only [hstable.choose_spec.1, dj, d, L₀] using hL₀L
    exact (hstable.choose_spec.2 (dj j) rfl rfl rfl hLbound (by dsimp [dj, d, T]; linarith)).1
  exact ⟨d,dj,rfl,rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,heqK,heqj⟩


/-- Outer continuity and growth for the original whole-space compact capacity. -/
private theorem nproof_whole_space_outer_continuity {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a) :
      (∀ (b c : ℝ) (S K : Set (PParabolic.Space n × ℝ)) (Kj : ℕ → Set (PParabolic.Space n × ℝ))
        (_hS : IsCompact S) (_hSbc : S ⊆ univ ×ˢ Ioo b c)
        (hK : IsCompact K) (hKj : ∀ j, IsCompact (Kj j)),
        (∀ j, Kj j ⊆ S) → Antitone Kj → (⋂ j, Kj j) = K →
        Antitone (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha) ∧
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p K a hK ha))) ∧
      (∀ (b c : ℝ) (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
        K ⊆ univ ×ˢ Ioo b c → IsOpen U → K ⊆ U →
        ∀ ε : ℝ, 0 < ε →
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          K ⊆ interior G ∧ G ⊆ U ∧
          PParabolic.wholeSpaceCapacity hn p G a hG ha ≤
            PParabolic.wholeSpaceCapacity hn p K a hK ha + ENNReal.ofReal ε) := by
  constructor
  · intro b c S K Kj hS _hSbc hK hKj hsub hdec hinter
    exact PParabolic.Capacity.Internal.Necessity.wholeSpace_decreasing_compact_capacity hn p a ha S K hS hK Kj hKj hsub hdec hinter
  · intro b c K U hK _hKbc hU hKU ε hε
    exact wholeSpace_compact_outer_neighborhood hn p a ha K U hK hU hKU ε hε

/-- The full proof step: one ball for the original decreasing family, and
a decreasing sequence of compact neighborhoods yielding the outer bound. -/
private theorem nproof_whole_space_outer_continuity_proof_step {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a : ℝ) (ha : 0 < a)
    (b c : ℝ) (S K U : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (_hSbc : S ⊆ univ ×ˢ Ioo b c) (hK : IsCompact K)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hsub : ∀ j, Kj j ⊆ S) (hdec : Antitone Kj) (hinter : (⋂ j, Kj j) = K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    (∃ (d : PParabolic.CapacityDatum n) (dj : ℕ → PParabolic.CapacityDatum n),
      d.compactSet = K ∧ d.height = a ∧
      (∀ j, (dj j).compactSet = Kj j ∧ (dj j).radius = d.radius ∧
        (dj j).bottom = d.bottom ∧ (dj j).top = d.top ∧ (dj j).height = a) ∧
      PParabolic.wholeSpaceCapacity hn p K a hK ha = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) d ∧
      (∀ j, PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha =
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) (dj j))) ∧
    (Antitone (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha) ∧
      Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (Kj j) a (hKj j) ha)
        atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p K a hK ha))) ∧
    (∃ (Gj : ℕ → Set (PParabolic.Space n × ℝ)) (hGj : ∀ j, IsCompact (Gj j)),
      (∀ j, K ⊆ interior (Gj j)) ∧ (∀ j, Gj j ⊆ U) ∧
      Antitone Gj ∧ (⋂ j, Gj j) = K ∧
      Antitone (fun j => PParabolic.wholeSpaceCapacity hn p (Gj j) a (hGj j) ha) ∧
      Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (Gj j) a (hGj j) ha)
        atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p K a hK ha)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ j,
        PParabolic.wholeSpaceCapacity hn p (Gj j) a (hGj j) ha ≤
          PParabolic.wholeSpaceCapacity hn p K a hK ha + ENNReal.ofReal ε) := by
  refine ⟨wholeSpace_uniform_capacity_ball hn p a ha S K hS hK Kj hKj hsub hinter,
    PParabolic.Capacity.Internal.Necessity.wholeSpace_decreasing_compact_capacity hn p a ha S K hS hK Kj hKj hsub hdec hinter, ?_⟩
  obtain ⟨Gj,hGj,hinner,hGU,hGdec,hGinter,hGanti,hGlim⟩ :=
    wholeSpace_compact_neighborhood_sequence hn p a ha K U hK hU hKU
  refine ⟨Gj,hGj,hinner,hGU,hGdec,hGinter,hGanti,hGlim,?_⟩
  intro ε hε
  have hfinK := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p K a hK ha).2.2
  have hreal := (ENNReal.tendsto_toReal (ne_of_lt hfinK)).comp hGlim
  have hevent := hreal.eventually (Iio_mem_nhds
    (show (PParabolic.wholeSpaceCapacity hn p K a hK ha).toReal <
      (PParabolic.wholeSpaceCapacity hn p K a hK ha).toReal + ε by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hevent
  refine ⟨N,?_⟩
  have hNreal := hN N le_rfl
  have hfinN := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p (Gj N) a (hGj N) ha).2.2
  calc
    PParabolic.wholeSpaceCapacity hn p (Gj N) a (hGj N) ha =
        ENNReal.ofReal (PParabolic.wholeSpaceCapacity hn p (Gj N) a (hGj N) ha).toReal :=
      (ENNReal.ofReal_toReal (ne_of_lt hfinN)).symm
    _ ≤ ENNReal.ofReal ((PParabolic.wholeSpaceCapacity hn p K a hK ha).toReal + ε) :=
      ENNReal.ofReal_le_ofReal hNreal.le
    _ = PParabolic.wholeSpaceCapacity hn p K a hK ha + ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal (ne_of_lt hfinK)]


variable {n : ℕ} (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val})
    (a : ℝ) (ha : 0 < a)

theorem _root_.PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_subset_from_outer
    (b c : ℝ) (K L : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hL : IsCompact L)
    (hLbc : L ⊆ univ ×ˢ Ioo b c) (hKL : K ⊆ L) :
    PParabolic.wholeSpaceCapacity hn p K a hK ha ≤
      PParabolic.wholeSpaceCapacity hn p L a hL ha := by
  let Kj : ℕ → Set (PParabolic.Space n × ℝ) := fun j => if j = 0 then L else K
  have hKj : ∀ j, IsCompact (Kj j) := by
    intro j
    by_cases hj : j = 0
    · simpa only [Kj, hj, ↓reduceIte] using hL
    · simpa only [Kj, hj, ↓reduceIte] using hK
  have hsub : ∀ j, Kj j ⊆ L := by
    intro j
    by_cases hj : j = 0
    · simpa only [Kj, hj, ↓reduceIte] using (Subset.rfl : L ⊆ L)
    · simpa only [Kj, hj, ↓reduceIte] using hKL
  have hant : Antitone Kj := by
    apply antitone_nat_of_succ_le
    intro j
    by_cases hj : j = 0
    · subst j
      simpa [Kj] using hKL
    · simp [Kj, hj]
  have hint : (⋂ j, Kj j) = K := by
    ext x
    constructor
    · intro hx
      have hx' := mem_iInter.mp hx 1
      simpa [Kj] using hx'
    · intro hx
      apply mem_iInter.mpr
      intro j
      by_cases hj : j = 0
      · simpa [Kj, hj] using hKL hx
      · simpa [Kj, hj] using hx
  have h := ((Wiener.Necessity.nproof_whole_space_outer_continuity hn p a ha).1 b c L K Kj hL hLbc hK hKj hsub hant hint).1 (show 0 ≤ 1 by omega)
  simpa [Kj] using h


private theorem exists_open_compact_closure_capacity_bound
    (b c : ℝ) (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hUbc : U ⊆ univ ×ˢ Ioo b c)
    (A : ℝ) (hA : 0 < A)
    (hcap : PParabolic.wholeSpaceCapacity hn p K a hK ha ≤ ENNReal.ofReal A) :
    ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ K ⊆ O ∧
      ∃ hO : IsCompact (closure O), closure O ⊆ U ∧
        PParabolic.wholeSpaceCapacity hn p (closure O) a hO ha ≤ ENNReal.ofReal (2*A) ∧
        (K = ∅ → O = ∅) := by
  by_cases hempty : K = ∅
  · subst K
    refine ⟨∅, isOpen_empty, empty_subset _, ?_, ?_, ?_, fun _ => rfl⟩
    · simpa only [closure_empty] using (isCompact_empty : IsCompact (∅ : Set (PParabolic.Space n × ℝ)))
    · simp only [closure_empty, empty_subset]
    · simpa only [closure_empty, PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_empty] using
        (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (2*A))
  · obtain ⟨G, hG, hKG, hGU, hGcap⟩ :=
      (nproof_whole_space_outer_continuity hn p a ha).2 b c K U hK (hKU.trans hUbc) hU hKU A hA
    have hCG : closure (interior G) ⊆ G := closure_minimal interior_subset hG.isClosed
    have hC : IsCompact (closure (interior G)) := hG.of_isClosed_subset isClosed_closure hCG
    refine ⟨interior G, isOpen_interior, hKG, hC, hCG.trans hGU, ?_, ?_⟩
    · have hmono := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_subset_from_outer hn p a ha b c
        (closure (interior G)) G hC hG (hGU.trans hUbc) hCG
      calc
        PParabolic.wholeSpaceCapacity hn p (closure (interior G)) a hC ha ≤
            PParabolic.wholeSpaceCapacity hn p G a hG ha := hmono
        _ ≤ PParabolic.wholeSpaceCapacity hn p K a hK ha + ENNReal.ofReal A := hGcap
        _ ≤ ENNReal.ofReal A + ENNReal.ofReal A := add_le_add hcap le_rfl
        _ = ENNReal.ofReal (2*A) := by rw [← ENNReal.ofReal_add hA.le hA.le]; congr 1; ring
    · intro h
      exact (hempty h).elim


private theorem exists_dyadic_radius_above (r R : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, 2*R < (2 : ℝ)^N*r/2 := by
  have hpow : ∀ i : ℕ, (i : ℝ) + 1 ≤ (2 : ℝ)^i := by
    intro i
    induction i with
    | zero => norm_num
    | succ i hi =>
      rw [pow_succ, Nat.cast_succ]
      have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4*R/r)
  refine ⟨N, ?_⟩
  have hmul := (div_lt_iff₀ hr).mp hN
  have hp := hpow N
  nlinarith


theorem _root_.PParabolic.Capacity.Internal.Necessity.growth_neighborhood_dyadic_outer_step
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (r R₀ t₁ t₂ B s : ℝ) (hr : 0 < r) (hB : 0 < B) (hs : 0 < s)
    (hFbox : F ⊆ (closure (PParabolic.euclideanBall R₀) \ PParabolic.euclideanBall r) ×ˢ Icc t₁ t₂)
    (hcap : ∀ R : ℝ, 0 < R →
      PParabolic.wholeSpaceCapacity hn p (F ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hF.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)))
    (V : ℕ → Set (PParabolic.Space n × ℝ)) (hV : ∀ i, IsOpen (V i))
    (hFV : ∀ i, F ∩ (closure (PParabolic.euclideanBall (2*((2 : ℝ)^i*r/2))) ×ˢ univ) ⊆ V i) :
    (F = ∅ → ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G), G = ∅ ∧ F ⊆ interior G ∧
      PParabolic.wholeSpaceCapacity hn p G a hG ha = 0) ∧
    ∃ N : ℕ, 2*R₀ < (2 : ℝ)^N*r/2 ∧
      ∃ O : ℕ → Set (PParabolic.Space n × ℝ), ∀ i ≤ N,
        let ρ := (2 : ℝ)^i*r/2
        let Fi := F ∩ (closure (PParabolic.euclideanBall (2*ρ)) ×ˢ univ)
        ∃ hFi : IsCompact Fi,
          PParabolic.wholeSpaceCapacity hn p Fi a hFi ha ≤
            ENNReal.ofReal (B * (2*ρ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ∧
          IsOpen (O i) ∧ Fi ⊆ O i ∧
          ∃ hOi : IsCompact (closure (O i)),
            closure (O i) ⊆ V i ∩ (univ ×ˢ Ioo (t₁-1) (t₂+1)) ∧
            PParabolic.wholeSpaceCapacity hn p (closure (O i)) a hOi ha ≤
              ENNReal.ofReal (2 * (B * (2*ρ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
            (Fi = ∅ → O i = ∅) := by
  constructor
  · intro h
    subst F
    refine ⟨∅, isCompact_empty, rfl, empty_subset _, ?_⟩
    exact PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_empty hn p a ha
  · obtain ⟨N, hN⟩ := Wiener.Necessity.exists_dyadic_radius_above r R₀ hr
    have hbuild : ∀ i : ℕ, ∃ O : Set (PParabolic.Space n × ℝ),
        let ρ := (2 : ℝ)^i*r/2
        let Fi := F ∩ (closure (PParabolic.euclideanBall (2*ρ)) ×ˢ univ)
        ∃ hFi : IsCompact Fi,
          PParabolic.wholeSpaceCapacity hn p Fi a hFi ha ≤
            ENNReal.ofReal (B * (2*ρ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ∧
          IsOpen O ∧ Fi ⊆ O ∧
          ∃ hO : IsCompact (closure O),
            closure O ⊆ V i ∩ (univ ×ˢ Ioo (t₁-1) (t₂+1)) ∧
            PParabolic.wholeSpaceCapacity hn p (closure O) a hO ha ≤
              ENNReal.ofReal (2 * (B * (2*ρ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
            (Fi = ∅ → O = ∅) := by
      intro i
      let ρ := (2 : ℝ)^i*r/2
      let Fi := F ∩ (closure (PParabolic.euclideanBall (2*ρ)) ×ˢ univ)
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      have hFi : IsCompact Fi := hF.inter_right (isClosed_closure.prod isClosed_univ)
      have hFiV : Fi ⊆ V i := hFV i
      have hFiT : Fi ⊆ univ ×ˢ Ioo (t₁-1) (t₂+1) := by
        intro z hz
        have hz' := hFbox hz.1
        exact ⟨mem_univ _, by constructor <;> linarith [hz'.2.1, hz'.2.2]⟩
      have hA : 0 < B * (2*ρ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by positivity
      have hFiCap := hcap (2*ρ) (by positivity)
      obtain ⟨O, hOopen, hFiO, hOcompact, hOU, hOcap, hOempty⟩ :=
        Wiener.Necessity.exists_open_compact_closure_capacity_bound hn p a ha (t₁-1) (t₂+1)
          Fi (V i ∩ (univ ×ˢ Ioo (t₁-1) (t₂+1))) hFi
          ((hV i).inter (isOpen_univ.prod isOpen_Ioo)) (subset_inter hFiV hFiT)
          inter_subset_right _ hA hFiCap
      exact ⟨O, hFi, hFiCap, hOopen, hFiO, hOcompact, hOU, hOcap, hOempty⟩
    classical
    refine ⟨N, hN, fun i => Classical.choose (hbuild i), ?_⟩
    intro i _hi
    exact Classical.choose_spec (hbuild i)

end Wiener.Necessity
end
