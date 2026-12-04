/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Supersolutions.Properties
import PParabolic.Perron.Comparison.LowerPoissonTail
import PParabolic.Equation.Weak.OpenDomainNecessity
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

private theorem exists_comparisonBox_inside_open {n : ℕ} (z : PParabolic.Space n × ℝ)
    {O : Set (PParabolic.Space n × ℝ)} (hO : IsOpen O) (hz : z ∈ O) :
    ∃ lo hi : PParabolic.Space n, ∃ s t : ℝ,
      (∀ i, lo i < hi i) ∧ s < t ∧
      z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∧
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ O := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hz)
  let d : ℝ := r / 4
  let lo : PParabolic.Space n := fun i => z.1 i - d
  let hi : PParabolic.Space n := fun i => z.1 i + d
  let s : ℝ := z.2 - d
  let t : ℝ := z.2 + d
  have hd : 0 < d := by dsimp [d]; linarith [hr]
  have hst : s < t := by dsimp [s, t]; linarith [hd]
  have hlohi : ∀ i, lo i < hi i := by
    intro i
    dsimp [lo, hi]
    linarith [hr]
  have hzbox : z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t := by
    change (∀ i, lo i < z.1 i ∧ z.1 i < hi i) ∧ s < z.2 ∧ z.2 < t
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [lo, hi]
      constructor <;> dsimp [d] <;> linarith [hr]
    · dsimp [s, d]; linarith [hr]
    · dsimp [t, d]; linarith [hr]
  refine ⟨lo, hi, s, t, hlohi, hst, hzbox, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] at hy
  rcases hy with ⟨hyx, hyt⟩
  have hcoord (i : Fin n) : lo i ≤ y.1 i ∧ y.1 i ≤ hi i := by
    have hsub : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ (fun x : PParabolic.Space n => x i) ⁻¹' Icc (lo i) (hi i) := by
      intro x hx
      exact ⟨(hx i).1.le, (hx i).2.le⟩
    exact closure_minimal hsub
      (isClosed_Icc.preimage (continuous_apply i)) hyx
  have hspace : dist y.1 z.1 ≤ d := by
    rw [dist_pi_le_iff hd.le]
    intro i
    rw [Real.dist_eq, abs_le]
    constructor <;> dsimp [lo, hi, d] at hcoord ⊢ <;> linarith [hcoord i]
  have htime : dist y.2 z.2 ≤ d := by
    rw [Real.dist_eq]
    have hyt' : s ≤ y.2 ∧ y.2 ≤ t := hyt
    rw [abs_le]
    constructor <;> dsimp [s, t, d] at hyt' ⊢ <;> linarith [hyt']
  rw [Prod.dist_eq]
  apply lt_of_le_of_lt (max_le hspace htime)
  dsimp [d]
  linarith [hr]

theorem _root_.PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
 :
    (∀ u : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) →
      (∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M) →
      PParabolic.IsWeakSupersolution p U u ∧
      ∀ z : U, PParabolic.essLiminf U u z = (u z.val : EReal)) ∧
    (∀ u : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSupersolution p U u →
      (∃ M : ℝ, ∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
      ∃ v : PParabolic.Space n × ℝ → EReal,
        (∀ z : U, v z.val = PParabolic.essLiminf U u z) ∧
        PParabolic.IsSuperparabolic p U v) ∧
    (∀ v w : PParabolic.Space n × ℝ → EReal,
      PParabolic.IsSuperparabolic p U v → PParabolic.IsSuperparabolic p U w →
      PParabolic.IsSuperparabolic p U (fun z => min (v z) (w z))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu hb
    obtain ⟨M, hM⟩ := hb
    have hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M := by
      intro z hz
      exact ⟨U, hU.mem_nhds hz, M, fun y hy => hM y hy.2⟩
    have hweak := PParabolic.IsSuperparabolic.isWeakSupersolution hn p hp U hU u hu hloc
    refine ⟨hweak, ?_⟩
    have hlower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y := by
      intro z hz
      refine ⟨U, hU.mem_nhds hz, -M, ?_⟩
      have hrestrict : (volume.restrict U).restrict U = volume.restrict U :=
        Measure.restrict_restrict_of_subset subset_rfl
      rw [hrestrict]
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      exact (abs_le.mp (hM y hy)).1
    obtain ⟨_hRepLsc, _hLebesgue, _hRepAe⟩ :=
      PParabolic.Supersolutions.Internal.LocalEnergy.Weak.canonical_representative_source hn p U hU u hweak hlower
    intro z
    have hu_le_canonical : (u z.val : EReal) ≤
        PParabolic.essLiminf U u z := by
      apply le_of_forall_lt
      intro b hb
      obtain ⟨c, hbc, hcu⟩ := EReal.exists_between_coe_real hb
      have hnearE : ∀ᶠ y in 𝓝[U] z.val, (c : EReal) < (u y : EReal) :=
        (lowerSemicontinuousWithinAt_iff.mp (hu.1 z.val z.property)) (c : EReal) hcu
      have hnearE' : ∀ᶠ y in 𝓝 z.val, (c : EReal) < (u y : EReal) := by
        rwa [hU.nhdsWithin_eq z.property] at hnearE
      have hnear : ∀ᶠ y in 𝓝 z.val, c < u y :=
        hnearE'.mono fun y hy => EReal.coe_lt_coe_iff.mp hy
      obtain ⟨o, hos, ho, hzo⟩ := mem_nhds_iff.mp hnear
      have hbarrier :=
        PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf U u
          (fun _ => c) z o (ho.mem_nhds hzo) continuousAt_const
          ((ae_restrict_mem ho.measurableSet).mono fun y hy => (hos hy).le)
      exact hbc.trans_le hbarrier
    apply le_antisymm
    · apply le_of_not_gt
      intro hpoint
      obtain ⟨c, huc, hccan⟩ := EReal.exists_between_coe_real hpoint
      have hloc : ∀ y ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 y ∧
          ∃ M : ℝ, ∀ x ∈ V ∩ U, |u x| ≤ M := by
        intro y hy
        exact ⟨U, hU.mem_nhds hy, M, fun x hx => hM x hx.2⟩
      obtain ⟨V, hVopen, hzV, hVcompact, hVU, hVsuper, hVbound,
          hVball, hVcanonical⟩ :=
        PParabolic.Supersolutions.Internal.Comparison.exists_bounded_superparabolic_restriction p U hU u hu hloc z.val z.property
      have hcanonicalV := (hVcanonical hzV).1
      rw [← hcanonicalV] at hccan
      rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball] at hccan
      obtain ⟨r, hccan⟩ := (lt_iSup_iff).mp hccan
      obtain ⟨hr, hcess⟩ := (lt_iSup_iff).mp hccan
      let B : Set (PParabolic.Space n × ℝ) := Metric.ball z.val r
      have hbelowB : ∀ᵐ y ∂(volume.restrict V).restrict B, c ≤ u y := by
        filter_upwards [ae_lt_of_lt_essInf hcess] with y hy
        exact (EReal.coe_lt_coe_iff.mp hy).le
      obtain ⟨rV, hrV, hballV⟩ := hVball
      let ρ : ℝ := min r rV / 2
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      have hρr : ρ ≤ r := by
        dsimp [ρ]
        have := min_le_left r rV
        linarith
      have hρrV : ρ ≤ rV := by
        dsimp [ρ]
        have := min_le_right r rV
        linarith
      let O : Set (PParabolic.Space n × ℝ) := Metric.ball z.val ρ
      have hOopen : IsOpen O := by dsimp [O]; exact Metric.isOpen_ball
      have hzO : z.val ∈ O := by
        dsimp [O]
        exact Metric.mem_ball_self hρ
      have hOB : O ⊆ B := by
        intro y hy
        change dist y z.val < r
        have hy' : dist y z.val < ρ := by simpa [O, Metric.mem_ball] using hy
        exact hy'.trans_le hρr
      have hOV : O ⊆ V := by
        intro y hy
        apply hballV
        change dist y z.val < rV
        have hy' : dist y z.val < ρ := by simpa [O, Metric.mem_ball] using hy
        exact hy'.trans_le hρrV
      have hbelowO : ∀ᵐ y ∂(volume.restrict V).restrict O, c ≤ u y :=
        ae_restrict_of_ae_restrict_of_subset hOB hbelowB
      obtain ⟨lo, hi, s, t, hlohi, hst, hzQ, hQO⟩ :=
        Wiener.Comparison.exists_comparisonBox_inside_open z.val hOopen hzO
      have hQopen : IsOpen (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) := by
        change IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo s t)
        exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
      have hQU : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ V := by
        intro y hy
        exact hOV (hQO hy)
      obtain ⟨a, d, s₀, b, had, hs₀b, hzInner, hInnerOuter⟩ :=
        Wiener.Comparison.exists_comparisonBox_inside_open z.val hQopen hzQ
      have hInnerOpen : IsOpen (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b) := by
        change IsOpen (PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioo s₀ b)
        exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
      have hInnerV : closure (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b) ⊆ V := by
        intro y hy
        exact hQU (subset_closure (hInnerOuter hy))
      have hVbounded : Bornology.IsBounded V :=
        hVcompact.isBounded.subset subset_closure
      let w : PParabolic.Space n × ℝ → ℝ := fun y => min (u y) c
      have hcoemin : (fun y => (w y : EReal)) =
          (fun y => min (u y : EReal) (c : EReal)) := by
        funext y
        by_cases hy : u y ≤ c
        · simp [w, min_eq_left hy, min_eq_left
            (EReal.coe_le_coe_iff.mpr hy)]
        · have hy' : c ≤ u y := le_of_not_ge hy
          simp [w, min_eq_right hy', min_eq_right
            (EReal.coe_le_coe_iff.mpr hy')]
      have hwSuper : PParabolic.IsSuperparabolic p V (fun y => (w y : EReal)) := by
        rw [hcoemin]
        exact hVsuper.min (PParabolic.IsSuperparabolic.const p V hVopen c)
      let K : ℝ := max M |c|
      have hwBound : ∃ K' : ℝ, ∀ y ∈ V, |w y| ≤ K' := by
        refine ⟨K, ?_⟩
        intro y hy
        have huy := hM y (hVU (subset_closure hy))
        have hlow : -K ≤ min (u y) c := by
          apply le_min
          · exact (neg_le_neg (show M ≤ K from le_max_left _ _)).trans
              (abs_le.mp huy).1
          · exact (neg_le_neg (show |c| ≤ K from le_max_right _ _)).trans
              (neg_abs_le c)
        have hupp : min (u y) c ≤ K :=
          (min_le_left _ _).trans ((abs_le.mp huy).2.trans (le_max_left _ _))
        simpa [w] using (abs_le.mpr ⟨hlow, hupp⟩)
      have hVnonempty : V.Nonempty := ⟨z.val, hzV⟩
      have hQinnerBound : closure (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b) ⊆ V := hInnerV
      obtain ⟨cExt, hs₀cExt, hneBoundary, hbExt, hQext, P, hPfamily, _hPmono⟩ :=
        PParabolic.Perron.Internal.Comparison.exists_lower_poisson_modification_with_boundary_and_order hn p hp V
          hVnonempty hVbounded hVopen a d s₀ b had hs₀b hQinnerBound
      let wSub : {f : PParabolic.Space n × ℝ → ℝ //
          PParabolic.IsSuperparabolic p V (fun y => (f y : EReal)) ∧
          ∃ M' : ℝ, ∀ y ∈ V, |f y| ≤ M'} := ⟨w, hwSuper, hwBound⟩
      obtain ⟨hlowerP, hseqP, h, hseqProp, hseqMono, hcont, hparabolic,
          hpatch, hPsuper, hPbounded, hPorder, _hPboundary, _hPperron⟩ := hPfamily wSub
      let v : PParabolic.Space n × ℝ → ℝ := P wSub
      obtain ⟨Mv, hMv⟩ := hPbounded
      have hlocalP : ∀ y ∈ V, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 y ∧
          ∃ M' : ℝ, ∀ x ∈ S ∩ V, |v x| ≤ M' := by
        intro y hy
        exact ⟨V, hVopen.mem_nhds hy, Mv,
          fun x hx => hMv x hx.2⟩
      have hPweak := PParabolic.IsSuperparabolic.isWeakSupersolution hn p hp V hVopen v hPsuper hlocalP
      have hPvAE : ∀ᵐ y ∂volume.restrict V, |v y| ≤ Mv := by
        filter_upwards [ae_restrict_mem hVopen.measurableSet] with y hy
        exact hMv y hy
      let N : Set (PParabolic.Space n × ℝ) := O \ closure (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b)
      have hNopen : IsOpen N := by
        dsimp [N]
        exact hOopen.sdiff isClosed_closure
      have hPvLower : ∀ᵐ y ∂(volume.restrict V).restrict N, c ≤ v y := by
        have hbelowN : ∀ᵐ y ∂(volume.restrict V).restrict N, c ≤ u y :=
          ae_restrict_of_ae_restrict_of_subset (fun y hy => hy.1) hbelowO
        have hNmem : ∀ᵐ y ∂(volume.restrict V).restrict N, y ∈ N :=
          ae_restrict_mem hNopen.measurableSet
        filter_upwards [hbelowN, hNmem] with y hyLow hyN
        have hyV : y ∈ V := hOV hyN.1
        have hnotPatch : y ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s₀ b := by
          intro hyPatch
          have hyClosure : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b) := by
            rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hs₀b]
            exact ⟨subset_closure hyPatch.1, ⟨hyPatch.2.1.le, hyPatch.2.2⟩⟩
          exact hyN.2 hyClosure
        have hvw : v y = w y := by
          dsimp [v]
          rw [hpatch y hyV]
          simp [hnotPatch, wSub]
        rw [hvw]
        dsimp [w]
        rw [min_eq_right hyLow]
      have hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, ∀ hy : y ∈ V,
          (c : EReal) ≤ PParabolic.essLiminf V v ⟨y, hy⟩ := by
        intro y hyBoundary hyV
        have hyClosure : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) := by
          rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst]
          change y ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ {s}) ∪
            (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s t) at hyBoundary
          rcases hyBoundary with hyBottom | hySide
          · rcases hyBottom with ⟨hyx, hyt⟩
            have hyt' : y.2 = s := mem_singleton_iff.mp hyt
            exact ⟨hyx, by rw [hyt']; exact ⟨le_rfl, hst.le⟩⟩
          · exact ⟨frontier_subset_closure hySide.1, hySide.2⟩
        have hyO : y ∈ O := hQO hyClosure
        have hyNotOuter : y ∉ PParabolic.Analysis.Comparison.comparisonBox lo hi s t := by
          intro hyOuter
          rcases hyBoundary with hyBottom | hySide
          · rcases hyBottom with ⟨_, hyt⟩
            have hyt' : y.2 = s := mem_singleton_iff.mp hyt
            exact (not_lt_of_ge (hyt' ▸ le_rfl)) hyOuter.2.1
          · rcases hySide with ⟨hyFront, _⟩
            have hyFront' : y.1 ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ∧
                y.1 ∉ PParabolic.Analysis.Comparison.spatialBox lo hi := by
              rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq] at hyFront
              exact hyFront
            exact hyFront'.2 hyOuter.1
        have hyNotInner : y ∉ closure (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b) := by
          intro hyInner
          exact hyNotOuter (hInnerOuter hyInner)
        have hyN : y ∈ N := ⟨hyO, hyNotInner⟩
        exact PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
          V v (fun _ => c) ⟨y, hyV⟩ N (hNopen.mem_nhds hyN)
          continuousAt_const hPvLower
      have hconstWeak : PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) (fun _ => c) := by
        have hconstPar := PParabolic.Equation.Internal.Comparison.constant_parabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) c
        exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.weak_definitions_on_open_domain p
          (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) hQopen (fun _ => c)).2.2.2.2.mp hconstPar).2
      have hcompare := PParabolic.IsWeakSolution.le_of_bounded hn p V hVopen
        v hPweak Mv hPvAE lo hi s t hlohi hst hQU (fun _ => c)
        continuousOn_const hconstWeak hbd
      have hinnerAE : ∀ᵐ y ∂volume.restrict (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b), c ≤ v y :=
        ae_restrict_of_ae_restrict_of_subset
          (fun y hy => hInnerOuter (subset_closure hy)) hcompare
      have hAEh : ∀ᵐ y ∂volume.restrict (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b), c ≤ h y := by
        filter_upwards [hinnerAE, ae_restrict_mem hInnerOpen.measurableSet] with y hvy hy
        have hyV : y ∈ V := hInnerV (subset_closure hy)
        have hyPatch : y ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s₀ b := by
          change (∀ i, a i < y.1 i ∧ y.1 i < d i) ∧ s₀ < y.2 ∧ y.2 < b at hy
          exact ⟨hy.1, ⟨hy.2.1, hy.2.2.le⟩⟩
        have hpatchAt : v y = h y := by
          dsimp [v]
          rw [hpatch y hyV]
          simp [hyPatch]
        exact hpatchAt ▸ hvy
      have hAEhUniv : ∀ᵐ y ∂(volume.restrict (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b)).restrict univ,
          c ≤ h y := by
        simpa using hAEh
      have hcleCanonical :=
        PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
          (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b) h (fun _ => c) ⟨z.val, hzInner⟩ univ
          Filter.univ_mem continuousAt_const hAEhUniv
      have hzExt : z.val ∈ PParabolic.Analysis.Comparison.comparisonBox a d s₀ cExt := by
        change (∀ i, a i < z.val.1 i ∧ z.val.1 i < d i) ∧
          s₀ < z.val.2 ∧ z.val.2 < b at hzInner
        exact ⟨hzInner.1, hzInner.2.1, lt_trans hzInner.2.2 hbExt⟩
      have hExtOpen : IsOpen (PParabolic.Analysis.Comparison.comparisonBox a d s₀ cExt) := by
        change IsOpen (PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioo s₀ cExt)
        exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
      have hAt : ContinuousAt h z.val :=
        (hcont z.val hzExt).continuousAt (hExtOpen.mem_nhds hzExt)
      have hcanonicalEq :=
        PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
          (PParabolic.Analysis.Comparison.comparisonBox a d s₀ b) hInnerOpen h ⟨z.val, hzInner⟩ hAt
      have hcleh : (c : EReal) ≤ (h z.val : EReal) := hcleCanonical.trans_eq hcanonicalEq
      have hzV' : z.val ∈ V := hInnerV (subset_closure hzInner)
      have hpatchAtZ : v z.val = h z.val := by
        dsimp [v]
        rw [hpatch z.val hzV']
        have hzPatch : z.val ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s₀ b := by
          change (∀ i, a i < z.val.1 i ∧ z.val.1 i < d i) ∧
            s₀ < z.val.2 ∧ z.val.2 < b at hzInner
          exact ⟨hzInner.1, ⟨hzInner.2.1, hzInner.2.2.le⟩⟩
        simp [hzPatch]
      have hcv : (c : EReal) ≤ (v z.val : EReal) := by
        rw [hpatchAtZ]
        exact hcleh
      have hvu : (v z.val : EReal) ≤ (u z.val : EReal) := by
        apply EReal.coe_le_coe_iff.mpr
        exact (hPorder z.val hzV').trans (min_le_left (u z.val) c)
      exact (not_lt_of_ge (hcv.trans hvu)) huc
    · exact hu_le_canonical
  · intro u hu hb
    obtain ⟨M, hM⟩ := hb
    have hrestrict : (volume.restrict U).restrict U = volume.restrict U :=
      Measure.restrict_restrict_of_subset subset_rfl
    have hlower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y := by
      intro z hz
      refine ⟨U, hU.mem_nhds hz, -M, ?_⟩
      rw [hrestrict]
      filter_upwards [hM] with y hy
      exact (abs_le.mp hy).1
    exact PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p U hU u hu hlower
  · intro v w hv hw
    exact hv.min hw

end Wiener.Comparison
