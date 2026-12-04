/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.LocalMajorantComparison
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
open Wiener.Comparison

/-- The full local-majorant boundary and comparison paragraph. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.local_majorant_boundary_paragraph_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.IsSuperparabolic p (PParabolic.euclideanBall R ×ˢ Ioo b c) w)
    (hw0 : ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioo b c, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ K, (a : EReal) ≤ w z) :
    let Q := PParabolic.euclideanBall R ×ˢ Ioo b c
    let O := Q \ K
    let P := fun z => PParabolic.balayage p R b (K.indicator (fun _ => a)) z
    (∀ ζ ∈ frontier O, ζ.2 < c →
      (ζ ∈ K → Filter.limsup P (𝓝[O] ζ) ≤ (a : EReal) ∧
        (a : EReal) ≤ w ζ ∧ w ζ ≤ Filter.liminf w (𝓝[O] ζ)) ∧
      (ζ ∉ K → Tendsto P (𝓝[O] ζ) (𝓝 (0 : EReal)) ∧
        Filter.limsup P (𝓝[O] ζ) = (0 : EReal) ∧
        (0 : EReal) ≤ Filter.liminf w (𝓝[O] ζ))) ∧
    (∀ z ∈ Q \ K, P z ≤ w z) ∧ (∀ z ∈ K, P z ≤ (a : EReal) ∧ (a : EReal) ≤ w z) ∧
    (∀ z ∈ Q, P z ≤ w z) := by
  let d : PParabolic.CapacityDatum n := {
    radius := R
    bottom := b
    top := c
    height := a
    compactSet := K
    radius_pos := hR
    bottom_lt_top := hbc
    height_pos := ha
    isCompact := hK
    subset := by
      simpa only [PParabolic.spaceTimeCylinder] using hKQ
  }
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b c
  let O : Set (PParabolic.Space n × ℝ) := Q \ K
  let P : PParabolic.Space n × ℝ → EReal :=
    fun z => PParabolic.balayage p R b (K.indicator (fun _ => a)) z
  let PReal : PParabolic.Space n × ℝ → ℝ := fun z => (P z).toReal
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQsub : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b c := by
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hQcontainer : IsCompact (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) :=
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure.prod isCompact_Icc
  have hQcompact : IsCompact (closure Q) :=
    hQcontainer.of_isClosed_subset isClosed_closure
      (closure_minimal hQsub hQcontainer.isClosed)
  have hclQcontainer : closure Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b c :=
    closure_minimal hQsub hQcontainer.isClosed
  have hOopen : IsOpen O := hQopen.sdiff hK.isClosed
  have hOQ : O ⊆ Q := sdiff_subset
  have hOcompact : IsCompact (closure O) :=
    hQcompact.of_isClosed_subset isClosed_closure (closure_mono hOQ)
  have hObounded : Bornology.IsBounded O := hOcompact.isBounded.subset subset_closure
  have hOcont : O ⊆ PParabolic.Capacity.continuation d \ K := by
    intro z hz
    change z ∈ Q ∧ z ∉ K at hz
    rcases hz.1 with ⟨hzx, hzt⟩
    change (z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2) ∧ z ∉ K
    exact ⟨⟨hzx, hzt.1⟩, hz.2⟩
  have hBoundsE : ∀ z ∈ O, (0 : EReal) ≤ P z ∧ P z ≤ (a : EReal) := by
    intro z hz
    have hzΩ : z ∈ PParabolic.Capacity.continuation d := (hOcont hz).1
    have h := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z, hzΩ⟩
    simpa [P, d, PParabolic.Capacity.reducedContinuation, PParabolic.Capacity.obstacle] using h
  have hPidentity : EqOn (fun z => ((P z).toReal : EReal)) P O := by
    intro z hz
    have hbounds := hBoundsE z hz
    have htop : P z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) hbounds.2
    have hbot : P z ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbounds.1)
    exact EReal.coe_toReal htop hbot
  have hPparΩ : PParabolic.IsPParabolic p
      (PParabolic.Capacity.continuation d \ K) PReal := by
    simpa [PReal, P, d, PParabolic.Capacity.obstacle] using
      PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_homogeneous_off_set hn p hp d
  have hPparO : PParabolic.IsPParabolic p O PReal :=
    PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (PParabolic.Capacity.continuation d \ K)
      O hOcont PReal hPparΩ
  have hBoundary : ∀ ζ ∈ frontier O, ζ.2 < c →
      (ζ ∈ K → Filter.limsup P (𝓝[O] ζ) ≤ (a : EReal) ∧
        (a : EReal) ≤ w ζ ∧ w ζ ≤ Filter.liminf w (𝓝[O] ζ)) ∧
      (ζ ∉ K → Tendsto P (𝓝[O] ζ) (𝓝 (0 : EReal)) ∧
        Filter.limsup P (𝓝[O] ζ) = (0 : EReal) ∧
        (0 : EReal) ≤ Filter.liminf w (𝓝[O] ζ)) := by
    intro ζ hζ hζc
    have hζclO : ζ ∈ closure O := hζ.1
    have hζclQ : ζ ∈ closure Q := closure_mono hOQ hζclO
    have hζnotO : ζ ∉ O := by
      rw [hOopen.frontier_eq] at hζ
      exact hζ.2
    have hO_ne : (𝓝[O] ζ).NeBot := by
      apply nhdsWithin_neBot.mpr
      intro S hS
      obtain ⟨y, hyS, hyO⟩ := mem_closure_iff_nhds.mp hζclO S hS
      exact ⟨y, hyS, hyO⟩
    let : (𝓝[O] ζ).NeBot := hO_ne
    by_cases hζK : ζ ∈ K
    · have hζQ : ζ ∈ Q := hKQ hζK
      have hWlsc : LowerSemicontinuousWithinAt w O ζ :=
        (hw.1 ζ hζQ).mono hOQ
      have hWpositive : (a : EReal) ≤ Filter.liminf w (𝓝[O] ζ) := by
        apply le_of_forall_lt
        intro e he
        obtain ⟨r, her, hrA⟩ := EReal.exists_between_coe_real he
        have hrW : (r : EReal) < w ζ := hrA.trans_le (hwa ζ hζK)
        have hWevent : ∀ᶠ y in 𝓝[O] ζ, (r : EReal) < w y :=
          lowerSemicontinuousWithinAt_iff.mp hWlsc (r : EReal) hrW
        exact her.trans_le (Filter.le_liminf_of_le
          (h := hWevent.mono fun _ h => h.le))
      have hPotUpper : ∀ᶠ y in 𝓝[O] ζ, P y ≤ (a : EReal) := by
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        exact (hBoundsE y hy).2
      have hlimP : Filter.limsup P (𝓝[O] ζ) ≤ (a : EReal) :=
        Filter.limsup_le_of_le (by isBoundedDefault) hPotUpper
      refine ⟨?_, fun hnK => (hnK hζK).elim⟩
      intro _
      exact ⟨hlimP,hwa ζ hζK,lowerSemicontinuousWithinAt_iff_le_liminf.mp hWlsc⟩
    · have hζnotQ : ζ ∉ Q := by
        intro hζQ
        exact hζnotO ⟨hζQ, hζK⟩
      have hζprod : ζ ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b c :=
        hclQcontainer hζclQ
      have htime : b ≤ ζ.2 ∧ ζ.2 ≤ c := hζprod.2
      have hζsourceBoundary : ζ ∈
          (frontier (PParabolic.euclideanBall R) ×ˢ Icc b c) ∪
            (closure (PParabolic.euclideanBall R) ×ˢ {b}) := by
        by_cases hbottom : ζ.2 = b
        · right
          exact ⟨hζprod.1, hbottom⟩
        · left
          have hbt : b < ζ.2 := lt_of_le_of_ne htime.1 (Ne.symm hbottom)
          have hxnot : ζ.1 ∉ PParabolic.euclideanBall R := by
            intro hx
            apply hζnotQ
            exact ⟨hx, hbt, hζc⟩
          have hxfront : ζ.1 ∈ frontier (PParabolic.euclideanBall R) := by
            rw [(PParabolic.Analysis.isOpen_euclideanBall R).frontier_eq]
            exact ⟨hζprod.1, hxnot⟩
          exact ⟨hxfront, htime.1, htime.2⟩
      obtain ⟨⟨ε₀, hε₀, hzero⟩, houter⟩ :=
        PParabolic.Capacity.Internal.Necessity.compactPotential_initial_and_lateral_boundary hn p hp d
      have hPzero : Tendsto P (𝓝[O] ζ) (𝓝 (0 : EReal)) := by
        by_cases hbottom : ζ.2 = b
        · have htimeEvent : ∀ᶠ y in 𝓝[O] ζ, y.2 < b + ε₀ := by
            have htimeEventN : {y : PParabolic.Space n × ℝ | y.2 < b + ε₀} ∈ 𝓝 ζ :=
              continuous_snd.continuousAt.eventually
                (Iio_mem_nhds (by linarith : ζ.2 < b + ε₀))
            exact (show ∀ᶠ y in 𝓝 ζ, y.2 < b + ε₀ from htimeEventN).filter_mono
              nhdsWithin_le_nhds
          apply tendsto_const_nhds.congr'
          filter_upwards [htimeEvent, eventually_mem_nhdsWithin] with y hyTime hyO
          have hyQ := hOQ hyO
          have hyInterval : y.2 ∈ Ioo b (b + ε₀) := ⟨hyQ.2.1, hyTime⟩
          have hzero' := hzero y.1 hyQ.1 y.2 hyInterval
          simpa [P, d, PParabolic.Capacity.obstacle] using hzero'.symm
        · have hleft : ζ.1 ∈ frontier (PParabolic.euclideanBall R) ∧ ζ.2 ∈ Icc b c := by
            rcases hζsourceBoundary with hleft | hright
            · exact hleft
            · exact (hbottom hright.2).elim
          have hbt : b < ζ.2 := lt_of_le_of_ne hleft.2.1 (Ne.symm hbottom)
          have hxnot : ζ.1 ∉ PParabolic.euclideanBall R := by
            rw [(PParabolic.Analysis.isOpen_euclideanBall (n := n) R).frontier_eq] at hleft
            exact hleft.1.2
          have hRle : R ≤ PParabolic.spatialLength ζ.1 := by
            by_contra hRle
            have hxball : PParabolic.spatialLength ζ.1 < R := lt_of_not_ge hRle
            have hxball' : ζ.1 ∈ PParabolic.euclideanBall R := by
              simpa [PParabolic.euclideanBall] using hxball
            exact hxnot hxball'
          have hrealTendsto : Tendsto PReal (𝓝[O] ζ) (𝓝 (0 : ℝ)) := by
            apply Metric.tendsto_nhds.2
            intro δ hδ
            obtain ⟨r, hr, hdecay⟩ := houter δ hδ
            have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
              simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
                (PParabolic.HilbertVec.ofVecL n).continuous.norm
            have hthreshold : R - r < PParabolic.spatialLength ζ.1 := by linarith
            have hnear : ∀ᶠ y in 𝓝[O] ζ,
                R - r < PParabolic.spatialLength y.1 := by
              have hnearN : {y : PParabolic.Space n × ℝ | R - r < PParabolic.spatialLength y.1} ∈ 𝓝 ζ :=
                (hlen.comp continuous_fst).continuousAt.eventually
                (Ioi_mem_nhds hthreshold)
              exact (show ∀ᶠ y in 𝓝 ζ, R-r < PParabolic.spatialLength y.1 from hnearN).filter_mono
                nhdsWithin_le_nhds
            filter_upwards [hnear, eventually_mem_nhdsWithin] with y hynear hyO
            have hyQ := hOQ hyO
            have hsmall := hdecay y.1 hyQ.1 hynear y.2 hyQ.2.1
            simpa [PReal, P, d, PParabolic.Capacity.obstacle, Real.dist_eq, sub_zero] using hsmall
          have hrealCoerce : Tendsto (fun y => (PReal y : EReal))
              (𝓝[O] ζ) (𝓝 (0 : EReal)) := by
            simpa only [Function.comp_def, EReal.coe_zero] using
              (continuous_coe_real_ereal.continuousAt.tendsto.comp hrealTendsto)
          have hsame : (fun y => P y) =ᶠ[𝓝[O] ζ] (fun y => (PReal y : EReal)) := by
            filter_upwards [eventually_mem_nhdsWithin] with y hy
            exact (hPidentity hy).symm
          exact hrealCoerce.congr' hsame.symm
      have hlimP : Filter.limsup P (𝓝[O] ζ) = (0 : EReal) := hPzero.limsup_eq
      have hWnonnegEvent : ∀ᶠ y in 𝓝[O] ζ, (0 : EReal) ≤ w y := by
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        exact hw0 y (hOQ hy)
      have hWnonneg : (0 : EReal) ≤ Filter.liminf w (𝓝[O] ζ) :=
        Filter.le_liminf_of_le (h := hWnonnegEvent)
      exact ⟨fun hK => (hζK hK).elim, fun _ => ⟨hPzero,hlimP,hWnonneg⟩⟩
  have hout : ∀ z ∈ O, P z ≤ w z :=
    PParabolic.Boundary.Internal.Sufficiency.local_majorant_comparison_e1_use_source hn p hp R b c a hR hbc ha K hK hKQ w hw hw0 hwa
  have hKbound : ∀ z ∈ K, P z ≤ (a : EReal) ∧ (a : EReal) ≤ w z := by
    intro z hz
    have hzΩ : z ∈ PParabolic.Capacity.continuation d := by
      have hh := hKQ hz
      exact ⟨hh.1,hh.2.1⟩
    have hh := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hzΩ⟩
    exact ⟨by simpa [P,d,PParabolic.Capacity.reducedContinuation,PParabolic.Capacity.obstacle] using hh.2,hwa z hz⟩
  refine ⟨hBoundary,hout,hKbound,?_⟩
  intro z hz
  by_cases hk : z ∈ K
  · exact (hKbound z hk).1.trans (hKbound z hk).2
  · exact hout z ⟨hz,hk⟩
end Wiener.Sufficiency
