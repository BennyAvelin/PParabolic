/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Perron.Comparison.LowerPoissonTail
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Equation.Weak.OpenDomainNecessity
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Capacity.CountableSelectionSource
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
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
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hbox h hc hp hb z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hbox h hc hp ?_ z hz
    intro y hy
    rw [he (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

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

private theorem bounded_canonical_bridge_internal {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
        exists_comparisonBox_inside_open z.val hOopen hzO
      have hQopen : IsOpen (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) := by
        change IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo s t)
        exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
      have hQU : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ V := by
        intro y hy
        exact hOV (hQO hy)
      obtain ⟨a, d, s₀, b, had, hs₀b, hzInner, hInnerOuter⟩ :=
        exists_comparisonBox_inside_open z.val hQopen hzQ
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



/-- Canonical weak witnesses are conclusions of the bounded reduction construction.
Canonical weak witnesses are conclusions, not supplied majorant assumptions. -/
theorem _root_.PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a)
 :
    PParabolic.IsSuperparabolic p U (PParabolic.boundedBalayage p U ψ a) ∧
    (∀ᵐ z ∂volume.restrict U,
      PParabolic.boundedBalayage p U ψ a z = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z) ∧
    ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.IsWeakSupersolution p U (v j)) ∧
      (∀ j z, z ∈ U → 0 ≤ v j z ∧ v j z ≤ a) ∧
      (∀ z ∈ U, Antitone (fun j => v j z) ∧
        Tendsto (fun j => v j z) atTop (𝓝 (u z))) ∧
      PParabolic.IsWeakSupersolution p U u ∧
      (∀ z : U,
        PParabolic.boundedBalayage p U ψ a z.val = PParabolic.essLiminf U u z ∧
        PParabolic.boundedBalayage p U ψ a z.val ≤ PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z.val ∧
        PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z.val ≤ (u z.val : EReal)) ∧
      (∀ᵐ z ∂volume.restrict U, (u z : EReal) = PParabolic.boundedBalayage p U ψ a z) := by
  classical
  obtain ⟨_f, vE, uE, _hf, _hvIndex, hvMajorant, hselection, hsourceEnvelope⟩ :=
    PParabolic.Capacity.Internal.Comparison.bounded_reduction_countable_selection_source hn p U hU a ha ψ hψ
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (vE j z).toReal
  let u : PParabolic.Space n × ℝ → ℝ := fun z => (uE z).toReal
  have hvfinite (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (v j z : EReal) = vE j z := by
    dsimp [v]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) ((hvMajorant j).2 z hz))
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le ((hvMajorant j).1.2 z hz).1))
  have huBoundsE (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (0 : EReal) ≤ uE z ∧ uE z ≤ (a : EReal) := by
    rw [(hselection z hz).2.1]
    constructor
    · apply le_iInf
      intro j
      exact (hvMajorant j).1.2 z hz |>.1
    · exact (iInf_le (fun j => vE j z) 0).trans ((hvMajorant 0).2 z hz)
  have hufinite (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (u z : EReal) = uE z := by
    dsimp [u]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) (huBoundsE z hz).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (huBoundsE z hz).1))
  have hvBounds (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      0 ≤ v j z ∧ v j z ≤ a := by
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hvfinite j z hz]
      simpa only [EReal.coe_zero] using ((hvMajorant j).1.2 z hz).1
    · apply EReal.coe_le_coe_iff.mp
      rw [hvfinite j z hz]
      exact (hvMajorant j).2 z hz
  have huBounds (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      0 ≤ u z ∧ u z ≤ a := by
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hufinite z hz]
      exact (huBoundsE z hz).1
    · apply EReal.coe_le_coe_iff.mp
      rw [hufinite z hz]
      exact (huBoundsE z hz).2
  have hvSuper (j : ℕ) :
      PParabolic.IsSuperparabolic p U (fun z => (v j z : EReal)) := by
    apply Wiener.Comparison.superparabolic_congr_on (hvMajorant j).1.1
    intro z hz
    exact (hvfinite j z hz).symm
  have hlocal (j : ℕ) : ∀ z ∈ U,
      ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ U, |v j y| ≤ M := by
    intro z hz
    refine ⟨U, hU.mem_nhds hz, a, ?_⟩
    intro y hy
    rw [abs_of_nonneg (hvBounds j y hy.2).1]
    exact (hvBounds j y hy.2).2
  have hweakSeq (j : ℕ) : PParabolic.IsWeakSupersolution p U (v j) :=
    PParabolic.IsSuperparabolic.isWeakSupersolution hn p hp U hU (v j) (hvSuper j) (hlocal j)
  have hRawExists (j : ℕ) :
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U (v j) G :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU (v j)).mp (hweakSeq j)
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => Classical.choose (hRawExists j)
  have hRawSeq (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p U (v j) (G j) :=
    Classical.choose_spec (hRawExists j)
  have hAntitone (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : Antitone (fun j => v j z) := by
    intro i j hij
    apply EReal.coe_le_coe_iff.mp
    rw [hvfinite i z hz, hvfinite j z hz]
    exact (hselection z hz).1 hij
  have huLeV (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : u z ≤ v j z := by
    apply EReal.coe_le_coe_iff.mp
    rw [hufinite z hz, hvfinite j z hz, (hselection z hz).2.1]
    exact iInf_le (fun j => vE j z) j
  have hTendstoPoint (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => v j z) atTop (𝓝 (u z)) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      filter_upwards [] with j
      exact lt_of_lt_of_le hb (huLeV j z hz)
    · intro b hb
      have hltE : uE z < (b : EReal) := by
        have hlt : (u z : EReal) < (b : EReal) := EReal.coe_lt_coe_iff.mpr hb
        rw [hufinite z hz] at hlt
        exact hlt
      have hex : ∃ j, vE j z < (b : EReal) := by
        by_contra hnot
        have hall : ∀ j, (b : EReal) ≤ vE j z := by
          intro j
          exact le_of_not_gt (fun hj => hnot ⟨j, hj⟩)
        have hle : (b : EReal) ≤ uE z := by
          rw [(hselection z hz).2.1]
          exact le_iInf hall
        exact (not_lt_of_ge hle) hltE
      obtain ⟨j, hj⟩ := hex
      have hjR : v j z < b := by
        apply EReal.coe_lt_coe_iff.mp
        rw [hvfinite j z hz]
        exact hj
      filter_upwards [eventually_atTop.2 ⟨j, fun N hN =>
        lt_of_le_of_lt (hAntitone z hz hN) hjR⟩] with N hN
      exact hN
  have hBoundsAE : ∀ j, ∀ᵐ z ∂volume.restrict U,
      0 ≤ v j z ∧ v j z ≤ a := by
    intro j
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hvBounds j z hz
  have hLimitAE : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z)) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hTendstoPoint z hz
  obtain ⟨H, hRawLimit, _hLimitDetails⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p U hU a v G u
      hRawSeq hBoundsAE hLimitAE
  have hweakLimit : PParabolic.IsWeakSupersolution p U u :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mpr ⟨H, hRawLimit⟩
  have hlowerLimit : ∀ z ∈ U,
      ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y := by
    intro z hz
    refine ⟨U, hU.mem_nhds hz, 0, ?_⟩
    have hrestrict : (volume.restrict U).restrict U = volume.restrict U :=
      Measure.restrict_restrict_of_subset subset_rfl
    rw [hrestrict]
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact (huBounds y hy).1
  have hcanonical :=
    PParabolic.Supersolutions.Internal.LocalEnergy.Weak.canonical_representative_source hn p U hU u hweakLimit hlowerLimit
  obtain ⟨uStar, hStarRep, hStarSuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p U hU u hweakLimit hlowerLimit
  have hBridge := Wiener.Comparison.bounded_canonical_bridge_internal hn p hp U hU
  have hStarLeV (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : uStar z ≤ vE j z := by
    have hOrderAE : (fun y => u y) ≤ᵐ[volume.restrict U] (v j) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      apply EReal.coe_le_coe_iff.mp
      rw [hufinite y hy, hvfinite j y hy, (hselection y hy).2.1]
      exact iInf_le (fun j => vE j y) j
    have hcanonicalOrder :=
      PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae U hOrderAE ⟨z, hz⟩
    have hBridgeJ := (hBridge.1 (v j) (hvSuper j) ⟨a, fun y hy => by
      rw [abs_of_nonneg (hvBounds j y hy).1]
      exact (hvBounds j y hy).2⟩)
    calc
      uStar z = PParabolic.essLiminf U u ⟨z, hz⟩ :=
        hStarRep ⟨z, hz⟩
      _ ≤ PParabolic.essLiminf U (v j) ⟨z, hz⟩ :=
        hcanonicalOrder
      _ = (v j z : EReal) := hBridgeJ.2 ⟨z, hz⟩
      _ = vE j z := hvfinite j z hz
  have hStarLeU (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : uStar z ≤ uE z := by
    calc
      uStar z ≤ ⨅ j, vE j z := le_iInf (fun j => hStarLeV j z hz)
      _ = uE z := (hselection z hz).2.1.symm
  have hStarLeReal (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      uStar z ≤ (u z : EReal) := by
    rw [hufinite z hz]
    exact hStarLeU z hz
  have hEnvelopeLsc := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU (fun y => (u y : EReal))
  have hOrdLeCanonical (z : U) :
      PParabolic.Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val ≤
        PParabolic.essLiminf U u z := by
    unfold PParabolic.Analysis.Comparison.lowerRegularization
    refine iSup_le fun r => ?_
    let B := PParabolic.Analysis.Internal.Comparison.spaceTimeBall z.val r.val
    have hBmem : B ∈ 𝓝 z.val :=
      (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z.val r.val).mem_nhds
        (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z.val r.property.1)
    have hBmeas : MeasurableSet B := (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z.val r.val).measurableSet
    have hBpoint : ∀ᵐ y ∂((volume.restrict U).restrict B),
        PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) z.val r.val ≤ (u y : EReal) := by
      filter_upwards [ae_restrict_mem hBmeas] with y hy
      exact iInf_le (fun y : B => (u y.1 : EReal)) ⟨y, hy⟩
    have hess := le_essInf_of_ae_le _ hBpoint
    exact le_iSup_of_le B (le_iSup_of_le hBmem hess)
  have hRegularizationEq (z : PParabolic.Space n × ℝ) :
      PParabolic.Analysis.Comparison.lowerRegularization U uE z = PParabolic.Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z := by
    unfold PParabolic.Analysis.Comparison.lowerRegularization
    apply congrArg (fun g => iSup g)
    funext r
    apply congrArg (fun g => iInf g)
    funext y
    exact (hufinite y (r.property.2 y.property)).symm
  have hBalayageCanonical (z : U) :
      PParabolic.boundedBalayage p U ψ a z.val =
        PParabolic.essLiminf U u z := by
    have hStarReg := hEnvelopeLsc.2.2 uStar hStarSuper.1 hStarLeReal z.val z.property
    calc
      PParabolic.boundedBalayage p U ψ a z.val = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U uE z.val :=
        (hsourceEnvelope z.val z.property).symm
      _ = PParabolic.Analysis.Comparison.lowerRegularization U uE z.val :=
        (PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψ hψ).2.2.2.1 uE z.val z.property
      _ = PParabolic.Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val := hRegularizationEq z.val
      _ = PParabolic.essLiminf U u z :=
        le_antisymm (hOrdLeCanonical z) (by
          calc
            PParabolic.essLiminf U u z = uStar z.val :=
              (hStarRep z).symm
            _ ≤ PParabolic.Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val := hStarReg)
  have hBalayageLeReduction : ∀ z ∈ U,
      PParabolic.boundedBalayage p U ψ a z ≤ PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z := by
    intro z hz
    have hcomp := (PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψ hψ).2.2.2.1
      (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z hz
    have hreg :=
      (PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a)).2.1 z hz
    calc
      PParabolic.boundedBalayage p U ψ a z = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z := rfl
      _ = PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z := hcomp
      _ ≤ PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z := hreg
  have hReductionLeLimit : ∀ z ∈ U,
      PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z ≤ (u z : EReal) := by
    intro z hz
    rw [hufinite z hz]
    exact (hselection z hz).2.2
  have hSuperBalayage : PParabolic.IsSuperparabolic p U (PParabolic.boundedBalayage p U ψ a) := by
    apply Wiener.Comparison.superparabolic_congr_on hStarSuper
    intro z hz
    exact (hStarRep ⟨z, hz⟩).trans (hBalayageCanonical ⟨z, hz⟩).symm
  have hAEBalayage : ∀ᵐ z ∂volume.restrict U,
      PParabolic.boundedBalayage p U ψ a z = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z := by
    filter_upwards [hcanonical.2.2, ae_restrict_mem hU.measurableSet] with z hcan hz
    have hbalcan := hBalayageCanonical ⟨z, hz⟩
    have hbalU : PParabolic.boundedBalayage p U ψ a z = (u z : EReal) := hbalcan.trans (hcan hz)
    apply le_antisymm (hBalayageLeReduction z hz)
    calc
      PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z ≤ (u z : EReal) := hReductionLeLimit z hz
      _ = PParabolic.boundedBalayage p U ψ a z := hbalU.symm
  have huEqBalAE : ∀ᵐ z ∂volume.restrict U,
      (u z : EReal) = PParabolic.boundedBalayage p U ψ a z := by
    filter_upwards [hcanonical.2.2, ae_restrict_mem hU.measurableSet] with z hcan hz
    exact (hcan hz).symm.trans (hBalayageCanonical ⟨z, hz⟩).symm
  refine ⟨hSuperBalayage, hAEBalayage, ⟨v, u, hweakSeq, ?_, ?_, hweakLimit, ?_, huEqBalAE⟩⟩
  · intro j z hz
    exact hvBounds j z hz
  · intro z hz
    exact ⟨hAntitone z hz, hTendstoPoint z hz⟩
  · intro z
    exact ⟨hBalayageCanonical z, hBalayageLeReduction z z.property,
      hReductionLeLimit z z.property⟩

end Wiener.Comparison
