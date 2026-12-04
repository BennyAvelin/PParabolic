/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
public import PParabolic.Obstacle.Capacity.SuperToWeak
public import PParabolic.Analysis.TestFunctions.BoundedSupremum
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Analysis.EssentialLowerLimit
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {Ω : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p Ω v) (he : EqOn v w Ω) :
    PParabolic.IsSuperparabolic p Ω w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, he hz ▸ hfin⟩
  · intro lo hi s t hlohi hst hbox h hcont hpar hbd z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 lo hi s t hlohi hst hbox h hcont hpar ?_ z hz
    intro y hy
    rw [he (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      lo hi s t hst hy))]
    exact hbd y hy

/-- On a compact set, pointwise domination by an increasing continuous sequence
gives one index for which the stated lower bound holds everywhere. -/
theorem _root_.PParabolic.Obstacle.Internal.Necessity.continuous_penalty_compact_boundary_minorant_source {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (q : PParabolic.Space n × ℝ → ℝ) (seq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hq : ContinuousOn q K) (hs : ∀ k, ContinuousOn (seq k) K)
    (hmono : ∀ z ∈ K, Monotone (fun k => seq k z))
    (hbd : ∀ z ∈ K, (q z : EReal) ≤ ⨆ k : ℕ, (seq k z : EReal))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ z ∈ K, q z - ε < seq N z := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let O : ℕ → Set K := fun k => {z | q z - ε < seq k z}
  have hqK : Continuous (fun z : K => q z.val) :=
    continuousOn_iff_continuous_domRestrict.mp hq
  have hsK (k : ℕ) : Continuous (fun z : K => seq k z.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hs k)
  have hO (k : ℕ) : IsOpen (O k) := isOpen_lt (hqK.sub continuous_const) (hsK k)
  have hcover : (univ : Set K) ⊆ ⋃ k, O k := by
    intro z _
    have hh : ((q z.val - ε : ℝ) : EReal) < ⨆ k : ℕ, (seq k z.val : EReal) :=
      (EReal.coe_lt_coe_iff.mpr (sub_lt_self (q z.val) hε)).trans_le (hbd z.val z.property)
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hh
    exact mem_iUnion.mpr ⟨k, EReal.coe_lt_coe_iff.mp hk⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover O hO hcover
  refine ⟨I.sup id, fun z hz => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hI (mem_univ (⟨z, hz⟩ : K)))
  obtain ⟨hkI, hkO⟩ := mem_iUnion.mp hk
  exact hkO.trans_le (hmono z hz (Finset.le_sup (f := id) hkI))

/-- Assuming `hweak`, `huContinuous`, `hzero`, `hupper`, and `hmono`, the
pointwise supremum of the sequence is lower semicontinuous, takes values in
`[0,a]`, and is superparabolic on the continuation cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Necessity.continuous_penalty_supremum_step_five_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R b a : ℝ) (_hR : 0 < R) (_ha : 0 ≤ a)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hweak : ∀ N, PParabolic.IsWeakSupersolution p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) (u N))
    (huContinuous : ∀ N, ContinuousOn (u N) (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hzero : ∀ N z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u N z)
    (hupper : ∀ N z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → u N z ≤ a)
    (hmono : ∀ z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
      Monotone (fun N => u N z)) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let U : PParabolic.Space n × ℝ → EReal := fun z => ⨆ N : ℕ, (u N z : EReal)
    LowerSemicontinuousOn U Ω ∧
      (∀ z ∈ Ω, (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal)) ∧
      PParabolic.IsSuperparabolic p Ω U := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let U : PParabolic.Space n × ℝ → EReal := fun z => ⨆ N : ℕ, (u N z : EReal)
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hNsuper (N : ℕ) : PParabolic.IsSuperparabolic p Ω
      (fun z => (u N z : EReal)) := by
    have hlower : ∀ z ∈ Ω, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Ω).restrict V, m ≤ u N y := by
      intro z hz
      refine ⟨Ω, hΩ.mem_nhds hz, 0, ?_⟩
      filter_upwards [ae_restrict_mem hΩ.measurableSet]
        with y hy
      exact hzero N y hy
    obtain ⟨v, hv, hvSuper⟩ := PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf
      hn p Ω hΩ (u N) (hweak N) hlower
    have hEq : EqOn v (fun z => (u N z : EReal)) Ω := by
      intro z hz
      rw [hv ⟨z, hz⟩]
      exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
        Ω hΩ (u N) ⟨z, hz⟩
        ((huContinuous N z hz).continuousAt (hΩ.mem_nhds hz))
    exact Wiener.Necessity.superparabolic_congr_on hvSuper hEq
  let uE : ℕ → Ω → EReal := fun N z => (u N z.val : EReal)
  have huELsc (N : ℕ) : LowerSemicontinuous (uE N) := by
    change LowerSemicontinuous (Ω.domRestrict (fun z => (u N z : EReal)))
    apply lowerSemicontinuous_restrict_iff.mpr
    exact (continuous_coe_real_ereal.comp_continuousOn (huContinuous N)).lowerSemicontinuousOn
  have huEbound (N : ℕ) (z : Ω) :
      (0 : EReal) ≤ uE N z ∧ uE N z ≤ (a : EReal) := by
    exact ⟨EReal.coe_le_coe_iff.mpr (hzero N z.val z.property),
      EReal.coe_le_coe_iff.mpr (hupper N z.val z.property)⟩
  obtain ⟨hUsubLsc, hUsubBounds⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.bounded_lsc_supremum Ω uE a huELsc huEbound
  have hULsc : LowerSemicontinuousOn U Ω := by
    have hUsubLsc' : LowerSemicontinuous (Ω.domRestrict U) := by
      change LowerSemicontinuous (fun z : Ω => ⨆ j, uE j z)
      exact hUsubLsc
    exact lowerSemicontinuous_restrict_iff.mp hUsubLsc'
  have hUrange (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal) := by
    have hh := hUsubBounds ⟨z, hz⟩
    exact ⟨by simpa only [uE, U] using hh.1,
      by simpa only [uE, U] using hh.2.1⟩
  have hUsuper : PParabolic.IsSuperparabolic p Ω U := by
    refine ⟨hULsc, ?_, ?_, ?_⟩
    · intro z hz
      exact (EReal.bot_lt_coe 0).trans_le (hUrange z hz).1 |>.ne'
    · intro z hz
      apply subset_closure
      have hfinite : U z ≠ ⊤ :=
        ne_of_lt ((hUrange z hz).2.trans_lt (EReal.coe_lt_top a))
      exact ⟨hz, hfinite⟩
    · intro lo hi s t hlohi hst hbox h hcont hpar hbd z hz
      let K := PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t
      have hpointΩ : z ∈ Ω := hbox (subset_closure hz)
      have hUfiniteTop : U z ≠ ⊤ := by
        have hh := (hUrange z hpointΩ).2.trans_lt (EReal.coe_lt_top a)
        exact ne_of_lt hh
      have hUfiniteBot : U z ≠ ⊥ := by
        have hh := (EReal.bot_lt_coe 0).trans_le (hUrange z hpointΩ).1
        exact ne_of_gt hh
      let ureal := (U z).toReal
      have hUreal : (ureal : EReal) = U z := EReal.coe_toReal hUfiniteTop hUfiniteBot
      apply le_of_not_gt
      intro hgt
      have hgtReal : ureal < h z := by
        have hh : (ureal : EReal) < (h z : EReal) := by simpa only [hUreal] using hgt
        exact EReal.coe_lt_coe_iff.mp hh
      let ε : ℝ := (h z - ureal) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hK : IsCompact K := by
        apply IsCompact.union
        · exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_singleton
        · exact ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).of_isClosed_subset
            isClosed_frontier frontier_subset_closure).prod isCompact_Icc
      have hKclosure : K ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) :=
        PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst
      have hKΩ : K ⊆ Ω := hKclosure.trans hbox
      have hqCont : ContinuousOn h K := fun y hy =>
        (hcont y (hKclosure hy)).mono hKclosure
      have hseqCont (N : ℕ) : ContinuousOn (u N) K :=
        fun y hy => (huContinuous N y (hKΩ hy)).mono hKΩ
      have hseqMono (y : PParabolic.Space n × ℝ) (hy : y ∈ K) : Monotone (fun N => u N y) :=
        hmono y (hKΩ hy)
      obtain ⟨N, hN⟩ := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_compact_boundary_minorant_source
        K hK h u hqCont hseqCont hseqMono
        (fun y hy => hbd y hy) ε hε
      have hshiftC : ContinuousOn (fun y => h y - ε)
          (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) := by
        change ContinuousOn (fun y => h y + -ε)
          (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t))
        exact hcont.add (continuousOn_const :
          ContinuousOn (fun _ : PParabolic.Space n × ℝ => (-ε : ℝ))
            (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)))
      have hshiftP : PParabolic.IsPParabolic p
          (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) (fun y => h y - ε) := by
        refine ⟨hshiftC.mono subset_closure, ?_⟩
        have hboxEq : PParabolic.Analysis.Comparison.comparisonBox lo hi s t =
            PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s t := by
          ext y
          simp [PParabolic.Analysis.Comparison.comparisonBox, PParabolic.Analysis.Comparison.spatialBox,
            PParabolic.spaceTimeCylinder]
        have hweakH : PParabolic.IsWeakSolution p
            (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox lo hi) s t) h := by
          exact hpar.2
        have hweakShift := PParabolic.Obstacle.Internal.Comparison.weak_solution_add_constant_source hweakH (-ε)
        have hweakShift' : PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) (fun y => h y + -ε) := by
          rw [hboxEq]
          exact hweakShift
        simpa only [sub_eq_add_neg] using hweakShift'
      have hshiftBd : ∀ y ∈ K, ((h y - ε : ℝ) : EReal) ≤ (u N y : EReal) := by
        intro y hy
        exact EReal.coe_le_coe_iff.mpr (le_of_lt (hN y hy))
      have hcompare := (hNsuper N).2.2.2 lo hi s t hlohi hst hbox
        (fun y => h y - ε) hshiftC hshiftP hshiftBd z hz
      have hleN : (u N z : EReal) ≤ U z := le_iSup (fun k => (u k z : EReal)) N
      have hshiftU : ((h z - ε : ℝ) : EReal) ≤ U z := hcompare.trans hleN
      have hshiftU' : ((h z - ε : ℝ) : EReal) ≤ (ureal : EReal) := by
        simpa only [hUreal] using hshiftU
      have hle := EReal.coe_le_coe_iff.mp hshiftU'
      dsimp only [ε] at hle
      linarith
  exact ⟨hULsc, hUrange, hUsuper⟩

end Wiener.Necessity
end
