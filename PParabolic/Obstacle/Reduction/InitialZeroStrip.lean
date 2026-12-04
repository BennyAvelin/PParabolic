/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Balayage
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
import PParabolic.Equation.Weak.SignAndConstants
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
import PParabolic.Obstacle.Reduction.CompactSupport
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! The initial zero strip for the canonical obstacle balayage on a reference domain. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

private def upwardStep {n : ℕ} (s a : ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s 0 (-a) z

private theorem upwardStep_nonneg {n : ℕ} {s a : ℝ} (ha : 0 ≤ a)
    (z : PParabolic.Space n × ℝ) : 0 ≤ upwardStep s a z := by
  by_cases hz : z.2 ≤ s
  · simp [upwardStep, PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, hz]
  · simp [upwardStep, PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, hz, ha]

private theorem upwardStep_before {n : ℕ} {s a : ℝ}
    (z : PParabolic.Space n × ℝ) (hz : z.2 ≤ s) : upwardStep s a z = 0 := by
  simp [upwardStep, PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, hz]

private theorem upwardStep_after {n : ℕ} {s a : ℝ}
    (z : PParabolic.Space n × ℝ) (hz : s < z.2) : upwardStep s a z = a := by
  simp [upwardStep, PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep,
    not_le.mpr hz]

private theorem upwardStep_weakSupersolution {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b s a : ℝ) (ha : 0 ≤ a) :
    PParabolic.IsWeakSupersolution p (D ×ˢ Ioi b) (upwardStep s a) := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi b
  let v : PParabolic.Space n × ℝ → ℝ := upwardStep s a
  have hmeas : Measurable v := by
    change Measurable (fun z : PParabolic.Space n × ℝ =>
      -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s 0 (-a) z)
    exact (measurable_const.add
      ((measurable_const.indicator measurableSet_Iic).comp measurable_snd)).neg
  have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
      p U v (fun _ => 0) := by
    refine ⟨hmeas.aestronglyMeasurable, aestronglyMeasurable_const, ?_⟩
    intro V hV hVc c T hcT hsub
    have hlocal := PParabolic.Equation.Internal.LocalEnergy.Weak.hasLocalEnergy_downwardStep
      p (Set.univ : Set (PParabolic.Space n)) (c - 1) (T + 1) s 0 (-a)
    have hE := hlocal.localEnergy V hV hVc (subset_univ _) c T (by linarith) hcT
      (by linarith)
    change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V c T
      (fun y => -PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep s 0 (-a) y)
      (fun _ => 0)
    simpa using
      (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient
        (h := hE))
  have hweak : PParabolic.IsWeakSupersolutionWith p U v (fun _ => 0) := by
    refine ⟨henergy, ?_⟩
    intro φ hφ
    have hKcompact : IsCompact (tsupport φ.val) := φ.property.2.1.isCompact
    have hKtime : IsCompact (Prod.snd '' tsupport φ.val) := hKcompact.image continuous_snd
    obtain ⟨M, hM⟩ := hKtime.bddAbove
    let T : ℝ := max b M + 1
    have hbT : b < T := by
      dsimp [T]
      linarith [le_max_left b M]
    have htimeT : ∀ z ∈ tsupport φ.val, z.2 < T := by
      intro z hz
      have hzM : z.2 ≤ M := hM ⟨z, hz, rfl⟩
      dsimp [T]
      linarith [le_max_right b M]
    let Q : Set (PParabolic.Space n × ℝ) :=
      (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo b T
    let φQ : PParabolic.Analysis.smoothTestSubmodule Q := by
      refine ⟨φ.val, φ.property.1, φ.property.2.1, ?_⟩
      intro z hz
      have hzU : z ∈ U := φ.property.2.2 hz
      exact ⟨Set.mem_univ _, hzU.2, htimeT z hz⟩
    have hsubLocal :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.isLocalWeakSubsolution_downwardStep
        (n := n) p (D := (Set.univ : Set (PParabolic.Space n))) isOpen_univ
        (b := b) (T := T) hbT s 0 (-a) (by linarith)
    have hUeq : (∫ z in U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φ.val z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p v (fun _ => 0) φ.val (fun hm => hz (φ.property.2.2 hm))
    have hQeq : (∫ z in Q,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φQ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φ.val z := by
      change (∫ z in Q,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φ.val z) = _
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p v (fun _ => 0) φ.val (fun hm => hz (φQ.property.2.2 hm))
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (Set.univ : Set (PParabolic.Space n)) b T = volume.restrict Q := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hsubSign : (∫ z in Q,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -v y)
          (fun _ => 0) φQ.val z) ≤ 0 := by
      have htemp := hsubLocal.inequality φQ (fun y => hφ y)
      rw [hμ] at htemp
      simpa only [Q, PParabolic.spaceTimeCylinder, v, upwardStep, neg_neg] using htemp
    have hφSign0 : 0 ≤ ∫ z in Q,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φQ.val z := by
      have hEqInt : (∫ z in Q,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -v y)
            (fun _ => 0) φQ.val z) =
          -(∫ z in Q,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φQ.val z) := by
        calc
          _ = ∫ z in Q,
              -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φQ.val z := by
                apply integral_congr_ae
                filter_upwards [] with z
                simpa using PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient
                  p v (fun _ => (0 : PParabolic.HilbertVec n)) φQ.val z
          _ = -_ := integral_neg _
      have hneg : -(∫ z in Q,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (fun _ => 0) φQ.val z) ≤ 0 := by
        rw [← hEqInt]
        exact hsubSign
      exact neg_nonpos.mp hneg
    rw [hQeq, ← hUeq] at hφSign0
    exact hφSign0
  exact PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution hweak

private theorem essLiminf_upwardStep_eq {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (x : PParabolic.Space n)
    (s a t : ℝ) (ha : 0 ≤ a) (hz : (x, t) ∈ U) :
    PParabolic.essLiminf U (upwardStep s a) ⟨(x, t), hz⟩ =
      (if t ≤ s then (0 : EReal) else (a : EReal)) := by
  by_cases hts : t = s
  · subst t
    have hnonneg : ∀ y : PParabolic.Space n × ℝ, 0 ≤ upwardStep s a y := by
      intro y
      by_cases hy : y.2 ≤ s
      · rw [upwardStep_before y hy]
      · rw [upwardStep_after y (lt_of_not_ge hy)]
        exact ha
    have hlow := PParabolic.Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds
      U (upwardStep s a) ⟨(x, s), hz⟩ 0 univ univ_mem (by
        filter_upwards [] with y
        exact hnonneg y)
    rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball] at hlow ⊢
    apply le_antisymm
    · apply iSup_le
      intro r
      apply iSup_le
      intro hr
      rw [essInf_eq_sSup]
      apply sSup_le
      rintro c hcset
      by_contra hcle
      have hcpos : (0 : EReal) < c := by
        apply lt_of_not_ge
        simpa [if_pos (le_rfl : s ≤ s)] using hcle
      let z₀ : PParabolic.Space n × ℝ := (x, s)
      let O : Set (PParabolic.Space n × ℝ) := Metric.ball z₀ r ∩ U
      have hOopen : IsOpen O := Metric.isOpen_ball.inter hU
      have hzO : z₀ ∈ O := ⟨Metric.mem_ball_self hr, hz⟩
      let γ : ℝ → PParabolic.Space n × ℝ := fun q => (x, q)
      have hγOopen : IsOpen (γ ⁻¹' O) := hOopen.preimage (continuous_const.prodMk continuous_id)
      have hsγO : s ∈ γ ⁻¹' O := hzO
      obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp (hγOopen.mem_nhds hsγO)
      let t₀ : ℝ := s - η / 2
      have ht₀ball : dist t₀ s < η := by
        rw [Real.dist_eq]
        dsimp [t₀]
        rw [abs_of_neg (by linarith [hη])]
        linarith
      have ht₀O : (x, t₀) ∈ O := hηsub ht₀ball
      have ht₀s : t₀ < s := by dsimp [t₀]; linarith [hη]
      let V : Set (PParabolic.Space n × ℝ) := O ∩ {y | y.2 < s}
      have hVopen : IsOpen V := hOopen.inter (isOpen_lt continuous_snd continuous_const)
      have hyV : (x, t₀) ∈ V := ⟨ht₀O, ht₀s⟩
      have hVpos : 0 < volume V := Measure.measure_pos_of_mem_nhds volume
        (hVopen.mem_nhds hyV)
      have hVsub : V ⊆ Metric.ball z₀ r ∩ U := fun _ hy => hy.1
      have hmeasure : volume.restrict V ≤
          (volume.restrict U).restrict (Metric.ball z₀ r) := by
        rw [Measure.restrict_restrict measurableSet_ball]
        exact Measure.restrict_mono hVsub le_rfl
      let A : Set (PParabolic.Space n × ℝ) :=
        {y | (upwardStep s a y : EReal) < c}
      have hVsubA : V ⊆ A := by
        intro y hy
        have hy0 : upwardStep s a y = 0 := upwardStep_before y (le_of_lt hy.2)
        simp [A, hy0, hcpos]
      have hzeroV : (volume.restrict V) A = 0 := by
        have hcset' : ((volume.restrict U).restrict (Metric.ball z₀ r)) A = 0 := by
          simpa only [A, Set.mem_ofPred_eq] using hcset
        apply le_antisymm
        · calc
            (volume.restrict V) A ≤ ((volume.restrict U).restrict (Metric.ball z₀ r)) A := hmeasure A
            _ = 0 := hcset'
        · exact bot_le
      have hVmeasure : (volume.restrict V) V = volume V := by
        rw [Measure.restrict_apply hVopen.measurableSet]
        simp only [inter_self]
      have hcontradiction : volume V ≤ 0 := by
        calc
          volume V = (volume.restrict V) V := hVmeasure.symm
          _ ≤ (volume.restrict V) A := measure_mono hVsubA
          _ = 0 := hzeroV
      exact (not_lt_of_ge hcontradiction) hVpos
    · simpa using hlow
  · have hcont : ContinuousAt (upwardStep s a) (x, t) := by
      by_cases hlt : t < s
      · have hnear : {y : PParabolic.Space n × ℝ | y.2 < s} ∈ 𝓝 (x, t) :=
          (isOpen_lt continuous_snd continuous_const).mem_nhds hlt
        have heq : upwardStep s a =ᶠ[𝓝 (x, t)] fun _ => 0 := by
          filter_upwards [hnear] with y hy
          rw [upwardStep_before y hy.le]
        exact continuousAt_const.congr_of_eventuallyEq heq
      · have hgt : s < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hts)
        have hnear : {y : PParabolic.Space n × ℝ | s < y.2} ∈ 𝓝 (x, t) :=
          (isOpen_lt continuous_const continuous_snd).mem_nhds hgt
        have heq : upwardStep s a =ᶠ[𝓝 (x, t)] fun _ => a := by
          filter_upwards [hnear] with y hy
          rw [upwardStep_after y hy]
        exact continuousAt_const.congr_of_eventuallyEq heq
    rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      U hU (upwardStep s a) ⟨(x, t), hz⟩ hcont]
    change (upwardStep s a (x, t) : EReal) = _
    by_cases hle : t ≤ s
    · rw [if_pos hle, upwardStep_before (x, t) hle, EReal.coe_zero]
    · rw [if_neg hle, upwardStep_after (x, t) (lt_of_not_ge hle)]

/-- (manuscript, `subsec:capacity-foundations`): the same canonical balayage representative is
bounded above by one nonnegative upward time step; its positive threshold is selected from the
compact support's initial margin. The step is proved superparabolic on the full continuation,
including every local comparison cylinder. -/
theorem obstacle_initial_strip {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation D b,
        (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      IsSuperparabolic p (GeneralReference.continuation D b) (fun z => (u z : EReal)) ∧
      IsWeakSupersolution p (GeneralReference.continuation D b) u ∧
      (∀ z : GeneralReference.continuation D b, 0 ≤ u z.val) ∧
      (∀ c : ℝ, (∀ y : Space n × ℝ, ψ.function y ≤ c) →
        ∀ z : GeneralReference.continuation D b, u z.val ≤ c) ∧
      ∃ δ a : ℝ, ∃ V : Space n × ℝ → EReal,
        0 < δ ∧ 0 ≤ a ∧
        (∀ z, V z = if z.2 ≤ b + δ then (0 : EReal) else (a : EReal)) ∧
        IsSuperparabolic p (GeneralReference.continuation D b) V ∧
        (∀ z : GeneralReference.continuation D b,
          0 ≤ V z.val ∧ (ψ.function z.val : EReal) ≤ V z.val ∧
            (u z.val : EReal) ≤ V z.val) ∧
        (∀ z ∈ D.carrier ×ˢ Ioo b (b + δ), u z = 0) := by
  classical
  let U := GeneralReference.continuation D b
  obtain ⟨u, huformula, husuper, huweak, hunonneg, hubounded⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  obtain ⟨_, _, _, _, ε, hε, hdisjoint, _, _, _, _, _, _, _, _, _⟩ :=
    PParabolic.GeneralReference.ObstacleDatum.exists_compact_obstacle_support_buffers D b ψ
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbδ : b < b + δ := by dsimp [δ]; linarith
  have hbδtop : b + δ < b + ε := by dsimp [δ]; linarith
  let a : ℝ := max (sSup (Set.range ψ.function)) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hψa (z : Space n × ℝ) : ψ.function z ≤ a := by
    dsimp [a]
    exact le_max_of_le_left (le_csSup ψ.bounded ⟨z, rfl⟩)
  let v : Space n × ℝ → ℝ := upwardStep (b + δ) a
  have hvWeak := upwardStep_weakSupersolution p D.carrier b (b + δ) a ha
  have hlower : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ v y := by
    intro z hz
    refine ⟨univ, univ_mem, 0, ?_⟩
    filter_upwards [] with y
    exact upwardStep_nonneg ha y
  obtain ⟨w, hw, hwsuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p U
      (by simpa [U, GeneralReference.continuation] using D.geometry.1.prod isOpen_Ioi)
      v hvWeak hlower
  have hvEq (z : Space n × ℝ) :
      (v z : EReal) = if z.2 ≤ b + δ then (0 : EReal) else (a : EReal) := by
    change (upwardStep (b + δ) a z : EReal) = _
    by_cases hz : z.2 ≤ b + δ
    · rw [if_pos hz, upwardStep_before z hz, EReal.coe_zero]
    · rw [if_neg hz, upwardStep_after z (lt_of_not_ge hz)]
  have hEq : EqOn w (fun z => (v z : EReal)) U := by
    intro z hz
    rw [hw ⟨z, hz⟩]
    exact (essLiminf_upwardStep_eq U
      (by simpa [U, GeneralReference.continuation] using D.geometry.1.prod isOpen_Ioi)
      z.1 (b + δ) a z.2 ha hz).trans (hvEq z).symm
  have hvSuper : IsSuperparabolic p U (fun z => (v z : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on hwsuper hEq
  have hmajor (z : U) : 0 ≤ (v z.val : EReal) ∧
      (ψ.function z.val : EReal) ≤ (v z.val : EReal) := by
    have hz := z.property
    constructor
    · change (0 : EReal) ≤ (upwardStep (b + δ) a z.val : EReal)
      exact_mod_cast upwardStep_nonneg ha z.val
    · by_cases hzt : z.val.2 ≤ b + δ
      · have hstrip : z.val ∈ D.carrier ×ˢ Ioo b (b + ε) :=
          ⟨hz.1, hz.2, lt_of_le_of_lt hzt hbδtop⟩
        have hnot : z.val ∉ tsupport ψ.function := by
          intro hzsup
          exact (Set.disjoint_left.mp hdisjoint) hzsup hstrip
        have hψzero : ψ.function z.val = 0 := by
          by_contra hne
          exact hnot (subset_closure hne)
        change (ψ.function z.val : EReal) ≤
          (upwardStep (b + δ) a z.val : EReal)
        rw [hψzero, upwardStep_before z.val hzt]
      · change (ψ.function z.val : EReal) ≤
          (upwardStep (b + δ) a z.val : EReal)
        rw [upwardStep_after z.val (lt_of_not_ge hzt)]
        exact_mod_cast hψa z.val
  have hredStep (z : Space n × ℝ) (hz : z ∈ U) :
      GeneralReference.balayage p D b ψ ⟨z, hz⟩ ≤ (v z : EReal) := by
    change PParabolic.Analysis.Comparison.lowerRegularization U
      (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z ≤ (v z : EReal)
    have hreg := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
      U (by simpa [U, GeneralReference.continuation] using D.geometry.1.prod isOpen_Ioi)
      (Supersolutions.Comparison.pointwiseReduction p U ψ.function)
    have hred : Supersolutions.Comparison.pointwiseReduction p U ψ.function z ≤
        (v z : EReal) := by
      change (⨅ w : Supersolutions.Comparison.pointwiseMajorants p U ψ.function, w.val z) ≤ _
      have hvMajor : (fun y => (v y : EReal)) ∈
          Supersolutions.Comparison.pointwiseMajorants p U ψ.function := by
        refine ⟨hvSuper, ?_⟩
        intro y hy
        exact hmajor ⟨y, hy⟩
      exact iInf_le_of_le ⟨fun y => (v y : EReal), hvMajor⟩ le_rfl
    exact hreg.2.1 z hz |>.trans hred
  refine ⟨u, huformula, husuper, huweak, hunonneg, hubounded,
    δ, a, (fun z => (v z : EReal)), hδ, ha, ?_, hvSuper, ?_, ?_⟩
  · intro z
    exact hvEq z
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · exact hmajor z |>.1
    · exact hmajor z |>.2
    · rw [huformula z]
      exact hredStep z.val z.property
  · intro z hz
    have hzU : z ∈ U := ⟨hz.1, hz.2.1⟩
    have h := hredStep z hzU
    have hstep : (v z : EReal) = 0 := by
      change (upwardStep (b + δ) a z : EReal) = 0
      rw [upwardStep_before z (le_of_lt hz.2.2)]
      exact EReal.coe_zero
    have huupper : (u z : EReal) ≤ 0 := by
      rw [huformula ⟨z, hzU⟩]
      exact h.trans_eq hstep
    have hulower : (0 : EReal) ≤ (u z : EReal) := by
      exact_mod_cast hunonneg ⟨z, hzU⟩
    have heq : (u z : EReal) = 0 := le_antisymm huupper hulower
    exact EReal.coe_injective heq

end PParabolic.GeneralReference
