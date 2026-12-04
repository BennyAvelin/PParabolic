/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Topology.LowerSemicontinuousMinorants
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import PParabolic.Analysis.SmoothCompactApproximation
import PParabolic.Regularity.Continuity.Argument.CutoffProduct
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Compactness.LocallyCompact

/-! Compactly supported continuous and smooth minorants on open spacetime sets. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace PParabolic.Internal.TierD

/-- Zero extension from the physical open set (manuscript, `full:thm:weak-harnack`). -/
noncomputable def _root_.PParabolic.Analysis.extendByZero {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (f : {z : PParabolic.Space n × ℝ // z ∈ Q} → ℝ) :
    PParabolic.Space n × ℝ → ℝ := by
  classical
  exact fun z => if hz : z ∈ Q then f ⟨z, hz⟩ else 0


private def _root_.PParabolic.Analysis.continuousMinorantsH {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (χ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (g : ℕ → {z : PParabolic.Space n × ℝ // z ∈ Q} → ℝ)
    (j : ℕ) : PParabolic.Space n × ℝ → ℝ := by
  classical
  exact fun z => if hz : z ∈ Q then χ j z * g j ⟨z, hz⟩ else 0


private theorem _root_.PParabolic.Analysis.continuous_minorants_h_eq_mul_extend {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (χ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (g : ℕ → {z : PParabolic.Space n × ℝ // z ∈ Q} → ℝ) (j : ℕ) :
    PParabolic.Analysis.continuousMinorantsH Q χ g j =
      fun z => χ j z *
        PParabolic.Analysis.extendByZero Q (g j) z := by
  classical
  funext z
  by_cases hz : z ∈ Q
  · simp [PParabolic.Analysis.continuousMinorantsH,
      PParabolic.Analysis.extendByZero, hz]
  · simp [PParabolic.Analysis.continuousMinorantsH,
      PParabolic.Analysis.extendByZero, hz]


private theorem _root_.PParabolic.Analysis.continuous_minorants_continuous {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (χ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (g : ℕ → {z : PParabolic.Space n × ℝ // z ∈ Q} → ℝ)
    (hχcont : ∀ j, Continuous (χ j))
    (hχsupport : ∀ j, tsupport (χ j) ⊆ Q)
    (hgcont : ∀ j, Continuous (g j)) (j : ℕ) :
    Continuous (PParabolic.Analysis.continuousMinorantsH Q χ g j) := by
  classical
  let f := PParabolic.Analysis.continuousMinorantsH Q χ g j
  have hfOn : ContinuousOn f Q := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hprod : Continuous (fun z : {z : PParabolic.Space n × ℝ // z ∈ Q} =>
        χ j z.1 * g j z) :=
      (hχcont j).comp continuous_subtype_val |>.mul (hgcont j)
    convert hprod using 1
    ext z
    simp [f, PParabolic.Analysis.continuousMinorantsH]
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ Q
  · exact (hQopen.continuousOn_iff.mp hfOn) hz
  · have hzout : z ∉ tsupport (χ j) := fun h => hz (hχsupport j h)
    have hzero : ∀ᶠ y in 𝓝 z, f y = 0 := by
      have hnhds : (tsupport (χ j))ᶜ ∈ 𝓝 z :=
        (isClosed_tsupport (χ j)).isOpen_compl.mem_nhds hzout
      filter_upwards [hnhds] with y hy
      have hχy : χ j y = 0 := by
        by_contra hne
        exact hy (subset_closure (Function.mem_support.mpr hne))
      by_cases hyQ : y ∈ Q
      · simp [f, PParabolic.Analysis.continuousMinorantsH, hyQ, hχy]
      · simp [f, PParabolic.Analysis.continuousMinorantsH, hyQ]
    exact (continuousAt_const (x := z) (y := (0 : ℝ))).congr_of_eventuallyEq hzero

/-- (manuscript, `full:thm:weak-harnack`): Choose one compact exhaustion and
one pointwise increasing smooth cutoff sequence whose members are compactly
supported in the open set and eventually equal one at each of its points. -/
theorem _root_.PParabolic.Analysis.exists_monotone_smooth_cutoff_exhaustion {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (_hne : U.Nonempty) :
    ∃ (K : ℕ → Set (PParabolic.Space n × ℝ))
      (η χ : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, IsCompact (K j) ∧ K j ⊆ U) ∧
      Monotone K ∧
      (∀ E, IsCompact E → E ⊆ U → ∃ j, E ⊆ interior (K j)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (η j) ∧ HasCompactSupport (η j) ∧
        tsupport (η j) ⊆ U ∧ (∀ z, η j z ∈ Icc 0 1) ∧
        ∀ᶠ z in 𝓝ˢ (K j), η j z = 1) ∧
      (∀ j, χ j = (fun z => 1 - ∏ i ∈ Finset.range j, (1 - η i z)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧
        tsupport (χ j) ⊆ U ∧ (∀ z, χ j z ∈ Icc 0 1)) ∧
      Monotone χ ∧
      ∀ z ∈ U, ∃ j, ∀ m, j ≤ m → χ m z = 1 := by
  classical
  obtain ⟨K, η, χ, hK, hKmono, hKcover, hη, hχ, hχmono, hχevent, _hχU⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.exists_source_cutoff_products hU
      (Subset.rfl : U ⊆ U)
  have hpoint : ∀ z ∈ U, ∃ j, ∀ m, j ≤ m → χ m z = 1 := by
    intro z hz
    have hsingle : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ U := by
      intro y hy
      simpa only [Set.mem_singleton_iff.mp hy] using hz
    obtain ⟨j, hj⟩ := hχevent {z} isCompact_singleton hsingle
    refine ⟨j, ?_⟩
    intro m hjm
    exact hj.self_of_nhdsSet z (by simp) m hjm
  exact ⟨K, η, χ, hK, hKmono, hKcover, hη, hχ, hχmono, hpoint⟩


/-- The fixed metric infima multiplied by one compact cutoff family give
ambient continuous nonnegative minorants, compact support collars, monotone
EReal convergence to `q`, and the pointwise bound by `q`; see (manuscript,
`full:thm:weak-harnack`). -/
theorem _root_.PParabolic.Analysis.exists_monotone_continuous_minorants_with_compact_support {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (hQnonempty : Q.Nonempty)
    (q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal)
    (hq : ∀ z, 0 ≤ q z) (hqlsc : LowerSemicontinuous q) :
    let g : ℕ → {z : PParabolic.Space n × ℝ // z ∈ Q} → ℝ :=
      PParabolic.Analysis.spaceTimeInfimalMinorant Q q
    ∃ (χ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (h : ℕ → PParabolic.Space n × ℝ → ℝ)
      (L : ℕ → Set (PParabolic.Space n × ℝ)),
      (∀ j, HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ Q ∧
        ∀ z, χ j z ∈ Icc 0 1) ∧
      Monotone χ ∧
      (∀ z ∈ Q, ∃ J, ∀ m, J ≤ m → χ m z = 1) ∧
      (∀ j, h j = PParabolic.Analysis.extendByZero Q
        (fun z => χ j z.1 * g j z)) ∧
      (∀ j, Continuous (h j)) ∧
      (∀ j z, 0 ≤ h j z) ∧
      (∀ j, IsCompact (tsupport (h j)) ∧ tsupport (h j) ⊆ Q) ∧
      (∀ j z (hz : z ∈ Q), ((h j z : ℝ) : EReal) ≤ q ⟨z, hz⟩) ∧
      (∀ z, Monotone (fun j => ((h j z : ℝ) : EReal))) ∧
      (∀ z (hz : z ∈ Q), Tendsto (fun j => ((h j z : ℝ) : EReal)) atTop
        (𝓝 (q ⟨z, hz⟩))) ∧
      (∀ j, IsCompact (L j) ∧ tsupport (h j) ⊆ interior (L j) ∧
        interior (L j) ⊆ L j ∧ L j ⊆ Q) := by
  classical
  dsimp only
  let g : ℕ → {z : PParabolic.Space n × ℝ // z ∈ Q} → ℝ :=
    PParabolic.Analysis.spaceTimeInfimalMinorant Q q
  obtain ⟨_, _, χ, _, _, _, _, hχ, hχmono, hχevent⟩ :=
    PParabolic.Analysis.exists_monotone_smooth_cutoff_exhaustion Q hQopen hQnonempty
  have hχcont : ∀ j, Continuous (χ j) := fun j => (hχ j).2.1.continuous
  have hχcompact : ∀ j, HasCompactSupport (χ j) := fun j => (hχ j).2.2.1
  have hχsupport : ∀ j, tsupport (χ j) ⊆ Q := fun j => (hχ j).2.2.2.1
  have hχrange : ∀ j z, χ j z ∈ Icc 0 1 := fun j z => (hχ j).2.2.2.2 z
  have hmetric := PParabolic.Analysis.spaceTimeInfimalMinorant_physical_properties
    Q hQopen hQnonempty q hq
  have hmetricLimit := PParabolic.Analysis.tendsto_spaceTimeInfimalMinorant
    Q hQopen hQnonempty q hq hqlsc
  have hgcont : ∀ j, Continuous (g j) := hmetric.2.2.2.1
  have hgmono : ∀ z, Monotone (fun j => g j z) := hmetric.2.1
  have hgnonneg : ∀ j z, 0 ≤ g j z := fun j z =>
    EReal.coe_nonneg.mp (hmetric.1 j z).1
  have hgle : ∀ j z, ((g j z : ℝ) : EReal) ≤ q z := fun j z =>
    (hmetric.1 j z).2.trans (min_le_left _ _)
  let h : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j => PParabolic.Analysis.continuousMinorantsH Q χ g j
  have hform (j : ℕ) : h j = PParabolic.Analysis.extendByZero Q
      (fun z => χ j z.1 * g j z) := by
    rfl
  have hval (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      h j z = χ j z * g j ⟨z, hz⟩ := by
    rw [hform]
    simp [PParabolic.Analysis.extendByZero, hz]
  have hval_out (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) :
      h j z = 0 := by
    rw [hform]
    simp [PParabolic.Analysis.extendByZero, hz]
  have hcont : ∀ j, Continuous (h j) := fun j =>
    PParabolic.Analysis.continuous_minorants_continuous Q hQopen χ g hχcont hχsupport hgcont j
  have hnonneg : ∀ j z, 0 ≤ h j z := by
    intro j z
    by_cases hz : z ∈ Q
    · rw [hval j z hz]
      exact mul_nonneg ((hχrange j z).1) (hgnonneg j ⟨z, hz⟩)
    · simp [hval_out j z hz]
  have hsupport : ∀ j, tsupport (h j) ⊆ Q := by
    intro j
    have hfactor : h j = fun z => χ j z *
        PParabolic.Analysis.extendByZero Q (g j) z := by
      dsimp [h]
      exact PParabolic.Analysis.continuous_minorants_h_eq_mul_extend Q χ g j
    rw [hfactor]
    exact (tsupport_mul_subset_left :
      tsupport (fun z => χ j z *
        PParabolic.Analysis.extendByZero Q (g j) z) ⊆ tsupport (χ j)).trans
          (hχsupport j)
  have hcompact : ∀ j, HasCompactSupport (h j) := by
    intro j
    have hfactor : h j = fun z => χ j z *
        PParabolic.Analysis.extendByZero Q (g j) z := by
      dsimp [h]
      exact PParabolic.Analysis.continuous_minorants_h_eq_mul_extend Q χ g j
    rw [hfactor]
    exact (hχcompact j).mul_right
  have hle : ∀ j z (hz : z ∈ Q), ((h j z : ℝ) : EReal) ≤ q ⟨z, hz⟩ := by
    intro j z hz
    rw [hval j z hz]
    apply (EReal.coe_le_coe_iff).mpr ?_ |>.trans (hgle j ⟨z, hz⟩)
    calc
      χ j z * g j ⟨z, hz⟩ ≤ 1 * g j ⟨z, hz⟩ :=
        mul_le_mul_of_nonneg_right (hχrange j z).2 (hgnonneg j ⟨z, hz⟩)
      _ = g j ⟨z, hz⟩ := one_mul _
  have hmono : ∀ z,
      Monotone (fun j => ((h j z : ℝ) : EReal)) := by
    intro z j k hjk
    by_cases hzQ : z ∈ Q
    · apply EReal.coe_le_coe_iff.mpr
      rw [hval j z hzQ, hval k z hzQ]
      calc
        χ j z * g j ⟨z, hzQ⟩ ≤ χ k z * g j ⟨z, hzQ⟩ :=
          mul_le_mul_of_nonneg_right (hχmono hjk z) (hgnonneg j ⟨z, hzQ⟩)
        _ ≤ χ k z * g k ⟨z, hzQ⟩ :=
          mul_le_mul_of_nonneg_left (hgmono ⟨z, hzQ⟩ hjk) ((hχrange k z).1)
    · apply EReal.coe_le_coe_iff.mpr
      rw [hval_out j z hzQ, hval_out k z hzQ]
  have hlimit : ∀ z (hz : z ∈ Q), Tendsto
      (fun j => ((h j z : ℝ) : EReal)) atTop (𝓝 (q ⟨z, hz⟩)) := by
    intro z hz
    obtain ⟨J, hJ⟩ := hχevent z hz
    have heq : (fun j => ((h j z : ℝ) : EReal)) =ᶠ[atTop]
        (fun j => ((g j ⟨z, hz⟩ : ℝ) : EReal)) := by
      filter_upwards [eventually_ge_atTop J] with j hj
      rw [hval j z hz]
      rw [hJ j hj]
      simp
    exact (hmetricLimit ⟨z, hz⟩).congr' heq.symm
  have hcollar : ∀ j, ∃ L, IsCompact L ∧
      tsupport (h j) ⊆ interior L ∧ L ⊆ Q := by
    intro j
    exact exists_compact_between (hcompact j).isCompact hQopen (hsupport j)
  choose L hLcompact hLinterior hLQ using hcollar
  refine ⟨χ, h, L, ?_, ?_, ?_, ?_, hcont, hnonneg, ?_, hle, hmono, hlimit, ?_⟩
  · intro j
    exact ⟨hχcompact j, hχsupport j, hχrange j⟩
  · exact hχmono
  · exact hχevent
  · exact hform
  · intro j
    exact ⟨(hcompact j).isCompact, hsupport j⟩
  · intro j
    exact ⟨hLcompact j, hLinterior j, interior_subset, hLQ j⟩


/-- (manuscript, `full:thm:weak-harnack`): For the fixed continuous minorants
and their compact collars, choose one nonnegative smooth obstacle sequence, its
prescribed errors, and one finite ambient cap for each obstacle. -/
theorem _root_.PParabolic.Analysis.exists_smooth_minorants_of_compactly_supported_minorants {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal)
    (h : ℕ → PParabolic.Space n × ℝ → ℝ)
    (L : ℕ → Set (PParabolic.Space n × ℝ))
    (hcont : ∀ j, Continuous (h j))
    (hcompact : ∀ j, IsCompact (tsupport (h j)))
    (hnonneg : ∀ j z, 0 ≤ h j z)
    (hle : ∀ j z (hz : z ∈ Q), ((h j z : ℝ) : EReal) ≤ q ⟨z, hz⟩)
    (hcollar : ∀ j, IsCompact (L j) ∧ tsupport (h j) ⊆ interior (L j) ∧
      interior (L j) ⊆ L j ∧ L j ⊆ Q) :
    let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (a : ℕ → ℝ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        IsCompact (tsupport (ψ j)) ∧ tsupport (ψ j) ⊆ Q ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a j) ∧ 0 ≤ a j) ∧
      (∀ j, 0 < ε j) ∧
      (∀ j z, |ψ j z - h j z| ≤ ε j) ∧
      (∀ j z (hz : z ∈ Q),
        ((h j z - ε j : ℝ) : EReal) ≤ (ψ j z : EReal) ∧
        (ψ j z : EReal) ≤ q ⟨z, hz⟩ + (ε j : EReal)) := by
  classical
  dsimp only
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    apply one_div_pos.mpr
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_one
  choose ψ hψsmooth hψcompact hψsupport hψnonneg herr using fun j =>
    PParabolic.Analysis.Internal.exists_nonneg_smooth_approximation_in_compact
      (hcont j) (by change IsCompact (tsupport (h j)); exact hcompact j)
      (hnonneg j) (hcollar j).1 (hcollar j).2.1 (hε j)
  have hψbound_exists : ∀ j, ∃ C : ℝ, ∀ z, ψ j z ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := (hψsmooth j).continuous.bounded_above_of_compact_support
      (hψcompact j)
    refine ⟨C, ?_⟩
    intro z
    have hnorm : ‖ψ j z‖ ≤ C := hC z
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hψnonneg j z)] using hnorm
  choose a ha using hψbound_exists
  have ha_nonneg (j : ℕ) : 0 ≤ a j := by
    exact le_trans (hψnonneg j 0) (ha j 0)
  refine ⟨ψ, a, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hψsmooth j, hψcompact j,
      hψcompact j,
      (hψsupport j).trans (hcollar j).2.2.2,
      fun z => ⟨hψnonneg j z, ha j z⟩, ha_nonneg j⟩
  · exact hε
  · exact herr
  · intro j z hz
    have herr' := abs_le.mp (herr j z)
    have hlo : h j z - ε j ≤ ψ j z := by linarith
    have hhi : ψ j z ≤ h j z + ε j := by linarith
    constructor
    · exact EReal.coe_le_coe_iff.mpr hlo
    · calc
        (ψ j z : EReal) ≤ ((h j z + ε j : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hhi
        _ = (h j z : EReal) + (ε j : EReal) := EReal.coe_add _ _
        _ ≤ q ⟨z, hz⟩ + (ε j : EReal) := by
          simpa only [add_comm] using add_le_add_left (hle j z hz) (ε j : EReal)


end PParabolic.Internal.TierD
