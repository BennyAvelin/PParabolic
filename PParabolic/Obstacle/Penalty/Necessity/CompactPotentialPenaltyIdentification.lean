/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Obstacle.Penalty.SmoothObstacle
import PParabolic.Obstacle.Reduction.ContinuousBallObstacleMinimality
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Dirichlet.Comparison.OpenSetComparison
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal ContDiff
private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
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
    exact ⟨hz, (he hz ▸ hfin)⟩
  · intro a b s t hab hst hcl h hc hp hb z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

private theorem superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hyNG⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hyNG.1.1, ⟨hyNG.1.2, hyNG.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

private theorem continuous_obstacle_reduction_of_contact {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (ψ U : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hCont : ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hWeak : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) U)
    (hBounds : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z)
    (hBottom : ∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0)
    (hLateral : ∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0)
    (hContact : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {z | ψ z < U z}) U) :
    ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z = (U z : EReal) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hQsubsetK : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b T at hz
    exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hQbounded : Bornology.IsBounded Q := by
    change Bornology.IsBounded (PParabolic.euclideanBall R ×ˢ Ioo b T)
    exact (PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo b T)
  have hUcont : ContinuousOn U Q := hCont.mono hQsubsetK
  let G := Q ∩ {z | ψ z < U z}
  have hGsubsetQ : G ⊆ Q := inter_subset_left
  have hGsubsetK : G ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := hGsubsetQ.trans hQsubsetK
  have hDiff : ContinuousOn (fun z => U z - ψ z) Q := hUcont.sub hψ.continuousOn
  have hGopen : IsOpen G := by
    have hG' : IsOpen (Q ∩ {z | 0 < U z - ψ z}) :=
      hDiff.isOpen_inter_preimage hQopen isOpen_Ioi
    convert hG' using 1
    ext z
    simp [G, sub_pos]
  have hGbounded : Bornology.IsBounded G := hQbounded.subset hGsubsetQ
  have hContactG : PParabolic.IsWeakSolution p G U := by
    simpa only [G] using hContact
  have hLowerU : ∀ z ∈ Q, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Q).restrict V, m ≤ U y := by
    intro z hz
    refine ⟨univ, univ_mem, 0, ?_⟩
    have hAEQ : ∀ᵐ y ∂volume.restrict Q, y ∈ Q :=
      ae_restrict_mem hQopen.measurableSet
    have hAE : ∀ᵐ y ∂(volume.restrict Q).restrict univ, y ∈ Q := by
      simpa only [Measure.restrict_univ] using hAEQ
    filter_upwards [hAE] with y hy
    exact (hBounds y hy).1
  obtain ⟨Ucan, hUcan, hUcanSuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p Q hQopen U hWeak hLowerU
  have hUEq : EqOn Ucan (fun z => (U z : EReal)) Q := by
    intro z hz
    rw [hUcan ⟨z, hz⟩]
    apply PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      Q hQopen U ⟨z, hz⟩
    exact (hCont z (hQsubsetK hz)).continuousAt
      (mem_of_superset (hQopen.mem_nhds hz) hQsubsetK)
  have hUSuper : PParabolic.IsSuperparabolic p Q (fun z => (U z : EReal)) :=
    superparabolic_congr_on hUcanSuper hUEq
  have hNegWeak : PParabolic.IsWeakSupersolution p G (fun z => -U z) := by
    obtain ⟨g, hg⟩ := PParabolic.Equation.Internal.Comparison.openSolution_neg_exists_raw hContactG
    exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p G hGopen
      (fun z => -U z)).mpr ⟨g, hg⟩
  have hLowerNeg : ∀ z ∈ G, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict G).restrict V, m ≤ -U y := by
    intro z hz
    refine ⟨univ, univ_mem, -a, ?_⟩
    have hAEG : ∀ᵐ y ∂volume.restrict G, y ∈ G :=
      ae_restrict_mem hGopen.measurableSet
    have hAE : ∀ᵐ y ∂(volume.restrict G).restrict univ, y ∈ G := by
      simpa only [Measure.restrict_univ] using hAEG
    filter_upwards [hAE] with y hy
    exact neg_le_neg (hBounds y (hGsubsetQ hy)).2.1
  obtain ⟨NegUcan, hNegUcan, hNegUSuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p G hGopen (fun z => -U z) hNegWeak hLowerNeg
  have hNegEq : EqOn NegUcan (fun z => -(U z : EReal)) G := by
    intro z hz
    rw [hNegUcan ⟨z, hz⟩]
    have hAt : ContinuousAt (fun y => -U y) z := by
      exact (hCont z (hGsubsetK hz)).neg.continuousAt
        (mem_of_superset (hGopen.mem_nhds hz) hGsubsetK)
    simpa using PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      G hGopen (fun y => -U y) ⟨z, hz⟩ hAt
  have hUSub : PParabolic.IsSubparabolic p G (fun z => (U z : EReal)) := by
    change PParabolic.IsSuperparabolic p G (fun z => -(U z : EReal))
    exact superparabolic_congr_on hNegUSuper hNegEq
  have hUscK : UpperSemicontinuousOn (fun z => (U z : EReal))
      (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) := by
    exact (continuous_coe_real_ereal.comp_continuousOn hCont).upperSemicontinuousOn
  have hULimsup (ζ : PParabolic.Space n × ℝ) (hζ : ζ ∈ frontier G) :
      Filter.limsup (fun z => (U z : EReal)) (𝓝[G] ζ) ≤ (U ζ : EReal) := by
    have hζK : ζ ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
      closure_minimal hGsubsetK (isClosed_closure.prod isClosed_Icc) hζ.1
    have hUsc : UpperSemicontinuousWithinAt (fun z => (U z : EReal))
        (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ζ := hUscK ζ hζK
    exact upperSemicontinuousWithinAt_iff_limsup_le.mp (hUsc.mono hGsubsetK)
  have hBoundary (v : PParabolic.Space n × ℝ → EReal)
      (hv : v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ) :
      ∀ ζ ∈ frontier G, ζ.2 < T →
      ⊥ < Filter.liminf (fun z => (v z : EReal)) (𝓝[G] ζ) ∧
      Filter.limsup (fun z => (U z : EReal)) (𝓝[G] ζ) < ⊤ ∧
      Filter.limsup (fun z => (U z : EReal)) (𝓝[G] ζ) ≤
        Filter.liminf (fun z => (v z : EReal)) (𝓝[G] ζ) := by
    intro ζ hζ hζT
    have hζK : ζ ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
      closure_minimal hGsubsetK (isClosed_closure.prod isClosed_Icc) hζ.1
    have hVnonneg : (0 : EReal) ≤
        Filter.liminf (fun z => (v z : EReal)) (𝓝[G] ζ) := by
      apply Filter.le_liminf_of_le (by isBoundedDefault)
      filter_upwards [eventually_mem_nhdsWithin] with y hy
      exact (hv.2 y (hGsubsetQ hy)).1
    have hVfinite : ⊥ < Filter.liminf (fun z => (v z : EReal)) (𝓝[G] ζ) :=
      (EReal.bot_lt_coe 0).trans_le hVnonneg
    have hUlim := hULimsup ζ hζ
    have hUfinite : Filter.limsup (fun z => (U z : EReal)) (𝓝[G] ζ) < ⊤ :=
      hUlim.trans_lt (EReal.coe_lt_top (U ζ))
    have hOrder : Filter.limsup (fun z => (U z : EReal)) (𝓝[G] ζ) ≤
        Filter.liminf (fun z => (v z : EReal)) (𝓝[G] ζ) := by
      by_cases hζQ : ζ ∈ Q
      · have hζnotG : ζ ∉ G := by
          have hfront := hζ
          rw [hGopen.frontier_eq] at hfront
          exact hfront.2
        have hnotStrict : ¬ ψ ζ < U ζ := by
          intro hstrict
          exact hζnotG ⟨hζQ, hstrict⟩
        have hUψ : U ζ = ψ ζ := le_antisymm (le_of_not_gt hnotStrict)
          (hBounds ζ hζQ).2.2
        have hψv : (ψ ζ : EReal) ≤ v ζ := (hv.2 ζ hζQ).2
        have hvζ : (U ζ : EReal) ≤ v ζ := by
          rw [hUψ]
          exact hψv
        have hNegVusc : UpperSemicontinuousOn (fun z => -(v z : EReal)) Q :=
          (continuous_neg : Continuous (fun x : EReal => -x)).comp_lowerSemicontinuousOn_antitone
            hv.1.1 EReal.neg_strictAnti.antitone
        have hVlim : v ζ ≤ Filter.liminf (fun z => (v z : EReal)) (𝓝[G] ζ) := by
          have hlim := upperSemicontinuousWithinAt_iff_limsup_le.mp
            ((hNegVusc ζ hζQ).mono hGsubsetQ)
          rw [show (fun z => -(v z : EReal)) = -fun z => (v z : EReal) from rfl,
            EReal.limsup_neg] at hlim
          exact EReal.neg_le_neg_iff.mp hlim
        exact hUlim.trans (hvζ.trans hVlim)
      · have hbottomOrLateral : U ζ = 0 := by
          rcases hζK with ⟨hx, htlo, hthi⟩
          by_cases htime : ζ.2 = b
          · have hζpair : ζ = (ζ.1, b) := Prod.ext rfl htime
            rw [hζpair]
            exact hBottom ζ.1 hx
          · have hbt : b < ζ.2 := lt_of_le_of_ne htlo (Ne.symm htime)
            have hxball : ζ.1 ∉ PParabolic.euclideanBall R := by
              intro hxball
              exact hζQ ⟨hxball, ⟨hbt, hζT⟩⟩
            have hxlateral : ζ.1 ∈ frontier (PParabolic.euclideanBall R) := by
              rw [(PParabolic.Analysis.isOpen_euclideanBall (n := n) R).frontier_eq]
              exact ⟨hx, hxball⟩
            exact hLateral ζ.1 hxlateral ζ.2 ⟨htlo, hthi⟩
        have hUlim0 : Filter.limsup (fun z => (U z : EReal)) (𝓝[G] ζ) ≤ 0 := by
          simpa [hbottomOrLateral] using hUlim
        exact hUlim0.trans hVnonneg
    exact ⟨hVfinite, hUfinite, hOrder⟩
  have hCompared : ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ Q,
      (U z : EReal) ≤ v z := by
    intro v hv z hz
    by_cases hzG : z ∈ G
    · have hcmp := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp G hGopen hGbounded v (fun y => (U y : EReal))
        (superparabolic_restrict_open hv.1 hGopen hGsubsetQ) hUSub T
        (hBoundary v hv) z hzG (by exact hz.2.2)
      exact hcmp
    · have hUZ : U z ≤ ψ z := by
        apply le_of_not_gt
        intro hstrict
        exact hzG ⟨hz, hstrict⟩
      exact (EReal.coe_le_coe_iff.mpr hUZ).trans (hv.2 z hz).2
  have hUmember : (fun z => (U z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ := by
    refine ⟨hUSuper, ?_⟩
    intro z hz
    rcases hBounds z hz with ⟨h0, _ha, hψU⟩
    exact ⟨EReal.coe_le_coe_iff.mpr h0, EReal.coe_le_coe_iff.mpr hψU⟩
  have hReductionLower (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      (U z : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z := by
    change (U z : EReal) ≤ ⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, w.val z
    refine le_iInf fun w => ?_
    exact hCompared w.val w.property z hz
  have hReductionUpper (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z ≤ (U z : EReal) := by
    change (⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, w.val z) ≤ (U z : EReal)
    exact iInf_le_of_le ⟨fun y => (U y : EReal), hUmember⟩ le_rfl
  have hULsc : LowerSemicontinuousOn (fun z => (U z : EReal)) Q :=
    (continuous_coe_real_ereal.comp_continuousOn hUcont).lowerSemicontinuousOn
  have hEnvelope := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQopen
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ)
  have hRegularization (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z = (U z : EReal) := by
    apply le_antisymm
    · exact (hEnvelope.2.1 z hz).trans (hReductionUpper z hz)
    · exact hEnvelope.2.2 (fun y => (U y : EReal)) hULsc
        (fun y hy => hReductionLower y hy) z hz
  intro z hz
  exact le_antisymm (hReductionUpper z hz) (hReductionLower z hz)

/-- The original clipped penalty sequence converges to the exact continuation
obstacle potential on every closed horizon containing the smooth obstacle. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.smooth_continuation_obstacle_penalized_limit_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
      (v : ℕ → PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u j)) ∧
      (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          v j (x,t.val) = u j t x) ∧
      TendstoUniformlyOn v U atTop (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) U ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        (U z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
        (U z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    rcases hp with hp | hp
    · exact (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)).trans hp.1
    · have ht : 2*(n:ℝ)/((n:ℝ)+2) < 2 :=
        (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).2 (by nlinarith)
      exact ht.trans hp
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let C : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun z hz => ⟨hz.1,hz.2.1⟩
  obtain ⟨U, hUc, hUw, hUb, hUbottom, hUlat, _hUtrace, hUcontact,
      _hUoff, _hUsuper, _hUleast, hUred, _hUstrip, _hUdecay⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha ψ hψ.continuous
      hcψ (hsψ.trans hQΩ) hbψ
  have hUcC : ContinuousOn U C := hUc.mono (fun z hz => ⟨hz.1,hz.2.1⟩)
  have hUwQ : PParabolic.IsWeakSupersolution p Q U :=
    PParabolic.IsWeakSupersolution.restrict_open p Ω Q hΩ hQ hQΩ U hUw
  have hUcontactQ : PParabolic.IsWeakSolution p (Q ∩ {z | ψ z < U z}) U := by
    have hpar : PParabolic.IsPParabolic p (Ω ∩ {z | ψ z < U z}) U :=
      ⟨hUc.mono (fun z hz => ⟨subset_closure hz.1.1,(show b < z.2 from hz.1.2).le⟩), hUcontact⟩
    exact (PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (Ω ∩ {z | ψ z < U z}) (Q ∩ {z | ψ z < U z})
      (fun z hz => ⟨hQΩ hz.1,hz.2⟩) U hpar).2
  have hUfinite := Wiener.Comparison.continuous_obstacle_reduction_of_contact hn p hp R b T a ψ U
    hψ.continuous hUcC hUwQ (fun z hz => hUb z (hQΩ hz)) hUbottom
    (fun x hx t ht => hUlat x hx t ht.1) hUcontactQ
  obtain ⟨u,v,V,hsol,hrep,_hvb,hlim,hVc,hVw,hVb,hVbottom,hVlat,
      _hVtrace,hVcontact,_hVoff,_hVleast⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_energy_obstacle_source hn p hpE R b T a hR hbT ha ψ hψ hcψ hsψ hbψ
  have hVfinite := Wiener.Comparison.continuous_obstacle_reduction_of_contact hn p hp R b T a ψ V
    hψ.continuous hVc hVw (fun z hz => hVb z ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩)
    hVbottom hVlat hVcontact
  have hVU : EqOn V U Q := by
    intro z hz
    exact EReal.coe_injective ((hVfinite z hz).symm.trans (hUfinite z hz))
  have hClosure : closure Q = C := by
    dsimp only [Q,C,PParabolic.spaceTimeCylinder]
    rw [closure_prod_eq,closure_Ioo hbT.ne]
  have hVUC : EqOn V U C :=
    hVU.of_subset_closure hVc hUcC (by rw [← hClosure]; exact subset_closure)
      (by rw [← hClosure])
  have hlimU : TendstoUniformlyOn v U atTop C := by
    intro ε hε
    filter_upwards [hlim ε hε] with j hj
    intro z hz
    rw [← hVUC hz]
    exact hj z hz
  refine ⟨hpE,u,v,U,hsol,hrep,hlimU,hUc,hUw,hUb,?_,?_⟩
  · intro z hz
    exact (hUred z hz).1.symm
  · intro z hz
    exact (hUfinite z hz).symm

end Wiener.Comparison
