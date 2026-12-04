/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Regular.BarrierCharacterization
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

theorem _root_.PParabolic.Boundary.Internal.Comparison.strong_growth_boundary_separation_on_closure {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hbdd : Bornology.IsBounded U) (ξ : PParabolic.Space n × ℝ)
    (d : PParabolic.Space n × ℝ → ℝ) (hcont : ContinuousOn d (closure U))
    (hd : ∀ z ∈ closure U, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ))
    (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hgrowth : ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ U, ((k : ℝ)*d z : EReal) ≤ w j z) :
    ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, ∀ ζ ∈ frontier U,
      1 / (k : ℝ) ≤ Real.sqrt (PParabolic.spatialLength (ζ.1 - ξ.1)^2 + (ζ.2 - ξ.2)^2) →
      (k : EReal) ≤ Filter.liminf (w j) (𝓝[U] ζ) := by
  classical
  intro k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
  have hrad : Continuous (fun z : PParabolic.Space n × ℝ =>
      Real.sqrt (PParabolic.spatialLength (z.1-ξ.1)^2 + (z.2-ξ.2)^2)) := by
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    fun_prop
  let K : Set (PParabolic.Space n × ℝ) := frontier U ∩ {z | 1/(k : ℝ) ≤
    Real.sqrt (PParabolic.spatialLength (z.1-ξ.1)^2 + (z.2-ξ.2)^2)}
  have hclosed : IsClosed {z : PParabolic.Space n × ℝ | 1/(k : ℝ) ≤
      Real.sqrt (PParabolic.spatialLength (z.1-ξ.1)^2 + (z.2-ξ.2)^2)} :=
    isClosed_le continuous_const hrad
  have hcompact : IsCompact K := (hbdd.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure).inter_right hclosed
  by_cases hne : K.Nonempty
  · obtain ⟨z0,hz0,hmin⟩ := hcompact.exists_isMinOn hne (hcont.mono (fun z hz => frontier_subset_closure hz.1))
    have hzneq : z0 ≠ ξ := by
      intro he
      subst z0
      have hr := hz0.2
      simp [PParabolic.Analysis.spatialLength_eq_norm] at hr
      omega
    have hz0cl : z0 ∈ closure U := frontier_subset_closure hz0.1
    have hc : 0 < d z0 := lt_of_le_of_ne (hd z0 hz0cl).1 (Ne.symm (fun h => hzneq ((hd z0 hz0cl).2.mp h)))
    obtain ⟨J,hJ⟩ := exists_nat_gt (max ((k : ℝ) / d z0) 1)
    have hJ1 : 1 ≤ J := by
      have h := (le_max_right ((k : ℝ) / d z0) 1).trans_lt hJ
      exact_mod_cast h.le
    obtain ⟨j,hj⟩ := hgrowth J hJ1
    refine ⟨j, ?_⟩
    intro ζ hζ hsep
    have hζK : ζ ∈ K := ⟨hζ,hsep⟩
    have hmd : d z0 ≤ d ζ := hmin hζK
    have hheight : (k : ℝ) ≤ (J : ℝ)*d ζ := by
      have hh := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hJ)
      nlinarith [mul_nonneg (Nat.cast_nonneg J) (sub_nonneg.mpr hmd)]
    have ht : Tendsto (fun z => (((J : ℝ)*d z : ℝ) : EReal))
        (𝓝[U] ζ) (𝓝 (((J : ℝ)*d ζ : ℝ) : EReal)) :=
      ((continuous_coe_real_ereal.comp_continuousOn (continuousOn_const.mul hcont)) ζ
        (frontier_subset_closure hζ)).mono_left (nhdsWithin_mono ζ subset_closure)
    have hineq : (fun z => (((J : ℝ)*d z : ℝ) : EReal)) ≤ᶠ[𝓝[U] ζ] w j := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hj z hz
    let : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hζ)
    have hlim := Filter.liminf_le_liminf hineq
    rw [ht.liminf_eq] at hlim
    exact (EReal.coe_le_coe_iff.mpr hheight).trans hlim
  · refine ⟨0, ?_⟩
    intro ζ hζ hsep
    exact (hne ⟨ζ, hζ,hsep⟩).elim


private theorem superparabolic_restrict_open_locality {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz


/-- Restricting a source strong barrier family to an open subdomain
preserves every part of the strong-family condition. -/
private theorem strong_barrier_family_restrict_open {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V) (hVU : V ⊆ U)
    (hbdd : Bornology.IsBounded U) (ξ : PParabolic.Space n × ℝ)
    (w : ℕ → PParabolic.Space n × ℝ → EReal) (hw : PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ξ w) :
    PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p V ξ w := by
  obtain ⟨hbar,hcont,d,hdcont,hd,hgrowth⟩ := hw
  have hcl : closure V ⊆ closure U := closure_mono hVU
  have hdist : ContinuousOn d (closure V) := hdcont.mono hcl
  have hdV : ∀ z ∈ closure V, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ) :=
    fun z hz => hd z (hcl hz)
  have hgV : ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ V, ((k : ℝ)*d z : EReal) ≤ w j z := by
    intro k hk
    obtain ⟨j,hj⟩ := hgrowth k hk
    exact ⟨j, fun z hz => hj z (hVU hz)⟩
  have hsep := PParabolic.Boundary.Internal.Comparison.strong_growth_boundary_separation_on_closure V (hbdd.subset hVU) ξ d hdist hdV w hgV
  refine ⟨⟨?_,hsep⟩, ?_, d, hdist, hdV, hgV⟩
  · intro j
    refine ⟨fun z hz => (hbar.1 j).1 z (hVU hz),
      superparabolic_restrict_open_locality (hbar.1 j).2.1 hV hVU, ?_⟩
    exact (hbar.1 j).2.2.mono_left (nhdsWithin_mono ξ hVU)
  · intro j
    exact (hcont j).mono hVU

/-- Restrict the source strong barrier family to the chosen ball and
apply the barrier characterization on the intersection. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_locality_forward_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (ξ c : PParabolic.Space n × ℝ) (r : ℝ)
    (hξ : ξ ∈ frontier U) (hξball : ξ ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall c r)
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ,hξ⟩) :
    let G := U ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall c r
    ∃ hξG : ξ ∈ frontier G,
      (∃ (w : ℕ → PParabolic.Space n × ℝ → EReal) (d : PParabolic.Space n × ℝ → ℝ),
        PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ξ w ∧ PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p G ξ w ∧
        ContinuousOn d (closure U) ∧
        (∀ z ∈ closure U, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ)) ∧
        (∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ U, ((k : ℝ)*d z : EReal) ≤ w j z) ∧
        ContinuousOn d (closure G) ∧
        (∀ z ∈ closure G, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ)) ∧
        (∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ G, ((k : ℝ)*d z : EReal) ≤ w j z)) ∧
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p G ⟨ξ,hξG⟩ := by
  let B := PParabolic.Analysis.Internal.Comparison.spaceTimeBall c r
  let G := U ∩ B
  have hBopen : IsOpen B := PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall c r
  have hGopen : IsOpen G := hopen.inter hBopen
  have hGcl : ξ ∈ closure G := by
    apply mem_closure_iff_nhds.mpr
    intro N hN
    have hnb : N ∩ B ∈ 𝓝 ξ := inter_mem hN (hBopen.mem_nhds hξball)
    obtain ⟨z,hzN,hzU⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hξ) (N ∩ B) hnb
    exact ⟨z,hzN.1,hzU,hzN.2⟩
  have hnotU : ξ ∉ U := by
    rw [hopen.frontier_eq] at hξ
    exact hξ.2
  have hξG : ξ ∈ frontier G := by
    rw [hGopen.frontier_eq]
    exact ⟨hGcl, fun h => hnotU h.1⟩
  have hGne : G.Nonempty := by
    by_contra h
    have he : G = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [he, closure_empty] at hGcl
    exact hGcl
  obtain ⟨w,hw⟩ := ((PParabolic.Boundary.Internal.Comparison.barrier_characterization_source hn p hp U hne hopen hbdd ξ hξ).2).mp hreg
  have hwG : PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p G ξ w :=
    Wiener.Comparison.strong_barrier_family_restrict_open p U G hGopen inter_subset_left hbdd ξ w hw
  obtain ⟨d,hdc,hd,hgrowth⟩ := hw.2.2
  have hcl : closure G ⊆ closure U := closure_mono inter_subset_left
  have hdG : ∀ z ∈ closure G, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ) :=
    fun z hz => hd z (hcl hz)
  have hgG : ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ G, ((k : ℝ)*d z : EReal) ≤ w j z := by
    intro k hk
    obtain ⟨j,hj⟩ := hgrowth k hk
    exact ⟨j,fun z hz => hj z hz.1⟩
  refine ⟨hξG, ⟨w,d,hw,hwG,hdc,hd,hgrowth,hdc.mono hcl,hdG,hgG⟩, ?_⟩
  exact ((PParabolic.Boundary.Internal.Comparison.barrier_characterization_source hn p hp G hGne hGopen (hbdd.subset inter_subset_left) ξ hξG).2).mpr ⟨w,hwG⟩

end Wiener.Comparison
