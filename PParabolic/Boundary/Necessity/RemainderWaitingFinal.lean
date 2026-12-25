/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ForcedWaitingVanishing
public import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
public import PParabolic.Boundary.Necessity.RemainderWaitingPotentialsUse
public import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpacePenaltySequence
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacity
public import PParabolic.Boundary.Necessity.StagedRemainderWaitingStatement
import PParabolic.Obstacle.Penalty.ContinuationObstacle
import PParabolic.Capacity.Necessity.SmoothPenaltyGlobalWeakReaction
import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
import PParabolic.Regularity.Singular.Reception.SourceFree
import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceCompleteSource
import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestrictionUnstaged
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Boundary.Necessity.RemainderGrowthCapacityDisplay
import PParabolic.Capacity.WholeSpace.WholeSpaceHeightComparisonParent
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology

/-- Choose the source-independent reduction factor in the remainder argument. -/
private theorem remainder_waiting_choose_height_factor (p C B₀ ε₀ : ℝ)
    (hp : 2 < p) (hC : 0 < C) (hB₀ : 0 < B₀) (hε₀ : 0 < ε₀) :
    ∃ A : ℝ, 1 < A ∧
      0 < C * B₀ * (1 / A) ^ (1 / (p-1)) ∧
      C * B₀ * (1 / A) ^ (1 / (p-1)) ≤ ε₀ ∧
      ∀ a : ℝ, 0 < a → (a / A) / a = 1 / A := by
  let γ : ℝ := 1 / (p-1)
  have hγ : 0 < γ := by dsimp [γ]; exact one_div_pos.mpr (by linarith)
  have hlim : Tendsto (fun x : ℝ => C * B₀ * x ^ (-γ)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop hγ).const_mul (C * B₀)
    simpa only [mul_zero] using ht
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε₀))
  let A := max L 2
  have hA : 1 < A := by dsimp [A]; linarith [le_max_right L (2:ℝ)]
  have hAL : L ≤ A := le_max_left _ _
  have hApos : 0 < A := by linarith
  have heq : (1 / A) ^ γ = A ^ (-γ) := by
    rw [one_div, Real.inv_rpow hApos.le, Real.rpow_neg hApos.le]
  have hsmall : C * B₀ * (1 / A) ^ γ < ε₀ := by rw [heq]; exact hL A hAL
  refine ⟨A,hA,?_,hsmall.le,?_⟩
  · exact mul_pos (mul_pos hC hB₀) (Real.rpow_pos_of_pos (one_div_pos.mpr hApos) _)
  · intro a ha
    field_simp


/-- One coherent whole-space sequence of the actual penalties for every
finite source family, including the empty family. -/
private theorem remainder_finite_coherent_penalty_sequence {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ z, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z, U z ≤ h) ∧ Continuous U ∧
      (I = ∅ → ∀ z, U z = 0) ∧
      (∀ i ∈ I, ∀ z, ψi i z = h → U z = h) ∧
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, let f := (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)
        0 ≤ f ∧ f ≤ ((j+1 : ℕ) : ℝ) * h ∧
        (z ∉ tsupport ψ → f = 0) ∧ (t₂ < z.2 → f = 0)) ∧
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ ∀ j z, z ∉ K →
        ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 = 0) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨hc,hcompact,hb,hdom,hempty,b,t₁,t₂,hbt,ht,hend,hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψi F hdata
  have hba : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z
    by_cases hi : I.Nonempty
    · have hae : a = h := by simp only [a,if_pos hi]
      rw [hae]
      exact hb z
    · have hz : ψ = 0 := hempty (Finset.not_nonempty_iff_eq_empty.mp hi)
      simp [a,hi,hz]
  have ha : 0 ≤ a := by dsimp [a]; split <;> positivity
  have hR : 0 < 3*R₀ := by positivity
  obtain ⟨U,u,hzero,hpin,huzero,hpaths,hconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_penalty_sequence hn p (3*R₀) a b t₁ t₂ hR hbt ht ψ hc hba hs
  have hbounds : ∀ z, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z := by
    intro z
    by_cases hz : z.2 ≤ b
    · have hzψ : ψ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hz'
        have hh' := hs hz'
        linarith [hh'.2.1]
      rw [hzero z hz,hzψ]
      exact ⟨le_rfl,ha,le_rfl⟩
    · have hzbt : b < z.2 := lt_of_not_ge hz
      let T := z.2
      let H := max T t₂ + 1
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
      have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
      have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
      have hbH : b < H := hbt.trans (ht.trans_lt htH)
      have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 2 < L := by dsimp [L]; linarith
      have hRL : 3*R₀ < L := by
        have hhR := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) a b H ha hbH.le
        dsimp [L]
        linarith
      obtain ⟨_hpE,_P,_Q,_u,_v,V,_W,_hP,_hQ,_hu,_hv,_hV,_hW,_huq,_hvq,_hUq,_hVq,hVred,_⟩ :=
        PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p (3*R₀) L L a b t₁ t₂ H
          hR hbt ht htH hL le_rfl ψ hc hba hs
      have hpz := (hpin T).2 z le_rfl
      change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at hpz
      rw [if_neg hz] at hpz
      by_cases hx : z.1 ∈ PParabolic.euclideanBall L
      · rw [indicator_of_mem hx] at hpz
        have hV := hVred z ⟨hx,hzbt,by exact hTH.le⟩
        rw [hV.1] at hpz
        rw [hpz]
        exact hV.2.2
      · rw [indicator_of_notMem hx] at hpz
        have hψz : ψ z = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hzs
          have hzs' := hs hzs
          have hxin : z.1 ∈ PParabolic.euclideanBall L := lt_trans hzs'.1 hRL
          exact hx hxin
        rw [hpz,hψz]
        exact ⟨le_rfl,ha,le_rfl⟩
  have hUpper : ∀ z, U z ≤ h := by
    intro z
    have ha_h : a ≤ h := by dsimp [a]; split <;> simp_all
    exact (hbounds z).2.1.trans ha_h
  have hcontFuture : ∀ z, b < z.2 → ContinuousAt U z := by
    intro z hz
    let T := z.2 + 1
    let H := max T t₂ + 1
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
    let L' := max L (PParabolic.spatialLength z.1 + 1)
    have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
    have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
    have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 2 < L := by dsimp [L]; linarith
    have hLL : L ≤ L' := le_max_left _ _
    obtain ⟨_hpE,_P,_Q,_u,_v,V,W,_hP,_hQ,_hu,_hv,_hV,hWcont,_huq,_hvq,_hUq,_hVq,hVred,_hWred,_hVzero,_hWzero,_hveq,hext⟩ :=
      PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p (3*R₀) L L' a b t₁ t₂ H
        hR hbt ht htH hL hLL ψ hc hba hs
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T
    have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
    have hzQ : z ∈ Q := by
      refine ⟨?_,hz,?_⟩
      · change PParabolic.spatialLength z.1 < L'
        dsimp [L']
        linarith [le_max_right L (PParabolic.spatialLength z.1 + 1)]
      · dsimp [T]; linarith
    have hUV : EqOn U W Q := by
      intro y hy
      have h := (hpin T).2 y hy.2.2.le
      change U y = if y.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) y.1 at h
      rw [if_neg (not_le.mpr hy.2.1)] at h
      have hid : (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) =
          (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) := by
        apply indicator_congr
        intro x hx
        have hv := hVred (x,y.2) ⟨hx,hy.2.1,hy.2.2.le.trans hTH.le⟩
        change (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal = V (x,y.2)
        rw [hv.1]
        exact EReal.toReal_coe _
      rw [hid] at h
      have he := congrFun (hext y.2 ⟨hy.2.1.le,hy.2.2.le.trans hTH.le⟩) y.1
      rw [indicator_of_mem hy.1] at he
      exact h.trans he
    have hWc : ContinuousOn W Q := hWcont.mono (fun y hy =>
      ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le.trans hTH.le⟩)
    have hUc : ContinuousOn U Q := hWc.congr (fun y hy => hUV hy)
    exact hUc.continuousAt (hQopen.mem_nhds hzQ)
  have hinitial : ∃ δ : ℝ, 0 < δ ∧ ∀ z, z.2 < b + δ → U z = 0 := by
    let T : ℝ := 0
    let H := max T t₂ + 1
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
    have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
    have hbH : b < H := hbt.trans (ht.trans_lt htH)
    have hRL : 3*R₀ < L := by
      have hhR := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) a b H ha hbH.le
      dsimp [L]
      linarith
    have hLpos : 0 < L := hR.trans hRL
    have hsΩ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b := by
      intro z hz
      have hz' := hs hz
      exact ⟨lt_trans hz'.1 hRL,hbt.trans_le hz'.2.1⟩
    obtain ⟨V,_hVc,_hVw,_hVb,_hVbot,_hVlat,_hVtrace,_hVoff,_hVoff',_hVsp,_hVmin,hVred,hstrip,_⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p.val (Or.inr p.property) L b a hLpos ha ψ hc hcompact hsΩ hba
    obtain ⟨ε,hε,hVzero⟩ := hstrip
    have hb0 : b < 0 := hbt.trans_le (ht.trans hend.le)
    let δ := min ε (-b) / 2
    have hδ : 0 < δ := by
      have hm : 0 < min ε (-b) := lt_min hε (neg_pos.mpr hb0)
      dsimp [δ]
      linarith
    have hδeps : δ < ε := by dsimp [δ]; have hm := min_le_left ε (-b); linarith
    have hδb : b + δ < 0 := by dsimp [δ]; have hm := min_le_right ε (-b); linarith
    refine ⟨δ,hδ,?_⟩
    intro z hz
    by_cases hzb : z.2 ≤ b
    · exact hzero z hzb
    · have hbtz : b < z.2 := lt_of_not_ge hzb
      have hzT : z.2 ≤ T := by dsimp [T]; linarith
      have hpz := (hpin T).2 z hzT
      change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at hpz
      rw [if_neg hzb] at hpz
      by_cases hx : z.1 ∈ PParabolic.euclideanBall L
      · rw [indicator_of_mem hx] at hpz
        have hred := (hVred z ⟨hx,hbtz⟩).1
        rw [hred] at hpz
        have hV0 := hVzero z.1 hx z.2 ⟨hbtz,by linarith⟩
        rw [hpz,hV0]
        exact EReal.toReal_coe 0
      · rw [indicator_of_notMem hx] at hpz
        exact hpz
  have hglobal : Continuous U := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : b < z.2
    · exact hcontFuture z hz
    · obtain ⟨δ,hδ,hstrip⟩ := hinitial
      let O : Set (PParabolic.Space n × ℝ) := {z | z.2 < b + δ}
      have hO : IsOpen O := isOpen_lt continuous_snd continuous_const
      have hzO : z ∈ O := by change z.2 < b+δ; linarith [le_of_not_gt hz]
      have hcon : ContinuousOn U O :=
        continuousOn_const.congr (fun y hy => hstrip y hy)
      exact hcon.continuousAt (hO.mem_nhds hzO)
  have hubounds : ∀ j z, 0 ≤ u j z ∧ u j z ≤ a := by
    intro j z
    by_cases hzb : z.2 ≤ b
    · rw [huzero j z hzb]
      exact ⟨le_rfl,ha⟩
    · have hbtz : b < z.2 := lt_of_not_ge hzb
      let T := max z.2 t₂ + 2
      let H := max T t₂ + 1
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
      let c := t₂ + 1
      have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
      have hzT : z.2 < T := by dsimp [T]; linarith [le_max_left z.2 t₂]
      have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
      have hbH : b < H := hbt.trans (ht.trans_lt htH)
      have hbc : b < c := by dsimp [c]; linarith
      have hcH : c < H := by dsimp [c,H,T]; linarith [le_max_right (max z.2 t₂ + 2) t₂,le_max_right z.2 t₂]
      have hRL : 3*R₀ < L := by
        have hhR := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) a b H ha hbH.le
        dsimp [L]
        linarith
      have hL : 0 < L := hR.trans hRL
      have hsL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
        intro y hy
        have hy' := hs hy
        exact ⟨lt_trans hy'.1 hRL,hbt.trans_le hy'.2.1,by dsimp [c]; linarith [hy'.2.2]⟩
      obtain ⟨hpE,paths,v,hsol,_hcompat,hrep,huid⟩ := hpaths T
      obtain ⟨hpE',paths',w,_G,hsol',_hweak,hwbound,hrep',_hint,_hoff⟩ :=
        PParabolic.Capacity.Internal.Necessity.smooth_penalty_global_weak_reaction_source hn p.val p.property L b c a hL hbc ha ψ hc hcompact hsL hba
      have hhp : hpE' = hpE := Subsingleton.elim _ _
      subst hpE'
      have hQ : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b H ⊆ closure (PParabolic.euclideanBall L) ×ˢ Icc b H := by
        intro y hy
        exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
      have heq := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p.val hpE (PParabolic.euclideanBall L)
        (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) b H a hbH ha ψ hc hba (j+1)
        (paths j H hbH) (paths' j H hbH) (v j) (w j)
        (hsol j H hbH) (hsol' j H hbH) ((hrep j H hbH).1.mono hQ) ((hrep' j H hbH).1.mono hQ)
        (hrep j H hbH).2 (hrep' j H hbH).2
      have hval := huid j z ⟨hbtz,hzT⟩
      by_cases hx : z.1 ∈ PParabolic.euclideanBall L
      · rw [indicator_of_mem hx] at hval
        rw [hval, heq ⟨hx,hbtz,hzT.trans hTH⟩]
        exact hwbound j z ⟨hx,hbtz⟩
      · rw [indicator_of_notMem hx] at hval
        rw [hval]
        exact ⟨le_rfl,ha⟩
  have hae : a ≤ h := by
    by_cases hi : I.Nonempty
    · simp only [a,if_pos hi,le_refl]
    · simp only [a,if_neg hi]
      exact hh
  have hfacts : ∀ j z, let f := (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)
      0 ≤ f ∧ f ≤ ((j+1 : ℕ) : ℝ) * h ∧
      (z ∉ tsupport ψ → f = 0) ∧ (t₂ < z.2 → f = 0) := by
    intro j z
    dsimp only
    have hN : 0 ≤ (((j+1 : ℕ) : ℝ)) := by positivity
    have hmax : max (ψ z-u j z) 0 ≤ h := by
      apply max_le
      · linarith only [(hba z).2,(hubounds j z).1,hae]
      · exact hh
    have hoff : z ∉ tsupport ψ → (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) = 0 := by
      intro hz
      have hψ0 := image_eq_zero_of_notMem_tsupport hz
      rw [hψ0, max_eq_right (sub_nonpos.mpr (hubounds j z).1),mul_zero]
    exact ⟨mul_nonneg hN (le_max_right _ _),mul_le_mul_of_nonneg_left hmax hN,
      hoff, fun hz => hoff (fun hzs => not_lt_of_ge (hs hzs).2.2 hz)⟩
  refine ⟨b,t₁,t₂,hbt,ht,hend,U,u,hbounds,hUpper,hglobal,?_,?_,hzero,hpin,hubounds,hfacts,⟨tsupport ψ,hcompact,fun j z hz => (hfacts j z).2.2.1 hz⟩,huzero,hpaths,hconv⟩
  · intro hi z
    have hz := hbounds z
    have ha0 : a = 0 := by simp [a,hi]
    rw [ha0] at hz
    exact le_antisymm hz.2.1 hz.1
  · intro i hi z hzi
    have hbound := hbounds z
    have hiI : I.Nonempty := ⟨i,hi⟩
    have hai : a = h := by simp only [a,if_pos hiI]
    rw [hai] at hbound
    exact le_antisymm hbound.2.1 (by rw [← hzi]; exact (hdom i hi z).trans hbound.2.2)
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology

/-- The original penalty sources vanish in one common time neighborhood of
zero, and the same penalties converge to the identified whole-space potential. -/
private theorem remainder_penalty_common_source_free_strip {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₂ δ : ℝ, b < 0 ∧ t₂ < 0 ∧ 0 < δ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ z, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z, U z ≤ h) ∧ Continuous U ∧
      (I = ∅ → ∀ z, U z = 0) ∧
      (∀ i ∈ I, ∀ z, ψi i z = h → U z = h) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ h) ∧
      (∀ j z, z.2 ∈ Ioo (-δ) δ →
        ((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0 = 0) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨b,t₁,t₂,hbt,ht,hend,U,u,hbounds,hUpper,hglobal,hempty,hequal,
    _hzero,hpin,hubounds,hfacts,_hcompact,huzero,hpaths,hconv⟩ :=
    remainder_finite_coherent_penalty_sequence hn p R₀ h hR₀ hh I s ψi F hdata
  have hb0 : b < 0 := hbt.trans_le (ht.trans hend.le)
  let δ := -t₂/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hae : a ≤ h := by
    by_cases hi : I.Nonempty
    · simp only [a,if_pos hi,le_refl]
    · simp only [a,if_neg hi]
      exact hh
  refine ⟨b,t₂,δ,hb0,hend,hδ,U,u,hbounds,hUpper,hglobal,hempty,hequal,?_,?_,huzero,hpin,hpaths,hconv⟩
  · intro j z
    exact ⟨(hubounds j z).1,(hubounds j z).2.trans hae⟩
  · intro j z hz
    have hzt : t₂ < z.2 := by dsimp [δ] at hz; linarith [hz.1]
    exact (hfacts j z).2.2.2 hzt
end Wiener.Necessity

namespace Wiener.Necessity
open Set Wiener

/-- Even at the endpoints of the source interval, an enlarged band can
meet only its three neighboring dyadic intervals. -/
private theorem remainder_closed_dyadic_band_neighbors (i j : ℤ) (t : ℝ)
    (ht : t ∈ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime j) (-2 * PParabolic.Capacity.Necessity.dyadicTime j))
    (hs : t ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime i / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime i / 2)) :
    j - 1 ≤ i ∧ i ≤ j + 1 := by
  have hmono (k l : ℤ) (hkl : k ≤ l) : PParabolic.Capacity.Necessity.dyadicTime l ≤ PParabolic.Capacity.Necessity.dyadicTime k := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -l ≤ -k by omega)
  have hquad (k : ℤ) : 4 * PParabolic.Capacity.Necessity.dyadicTime (k+2) = PParabolic.Capacity.Necessity.dyadicTime k := by
    have h1 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (k+2)
    have h2 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (k+1)
    have h1' : 2 * PParabolic.Capacity.Necessity.dyadicTime (k+2) = PParabolic.Capacity.Necessity.dyadicTime (k+1) := by
      simpa only [show k+2-1=k+1 by omega] using h1
    have h2' : 2 * PParabolic.Capacity.Necessity.dyadicTime (k+1) = PParabolic.Capacity.Necessity.dyadicTime k := by simpa using h2
    linarith
  constructor
  · by_contra hn
    have hij : i + 2 ≤ j := by omega
    have hb := hmono (i+2) j hij
    have hq := hquad i
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos i
    linarith [ht.1, hs.2]
  · by_contra hn
    have hij : j + 2 ≤ i := by omega
    have hb := hmono (j+2) i hij
    have hq := hquad j
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
    linarith [ht.2, hs.1]
end Wiener.Necessity

namespace Wiener.Necessity
open Set Wiener

/-- Exact normalization of the three neighboring dyadic source bands. -/
private theorem remainder_neighboring_band_power_sum (i : ℤ) (δ : ℝ) :
    PParabolic.Capacity.Necessity.dyadicTime (i-1) ^ (-δ) + PParabolic.Capacity.Necessity.dyadicTime i ^ (-δ) +
      PParabolic.Capacity.Necessity.dyadicTime (i+1) ^ (-δ) =
      ((2 : ℝ) ^ (-δ) + 1 + (2 : ℝ) ^ δ) * PParabolic.Capacity.Necessity.dyadicTime i ^ (-δ) := by
  have hs : 0 < PParabolic.Capacity.Necessity.dyadicTime i := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos i
  have hprev : PParabolic.Capacity.Necessity.dyadicTime (i-1) = 2 * PParabolic.Capacity.Necessity.dyadicTime i := by
    exact (PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor i).symm
  have hnext : PParabolic.Capacity.Necessity.dyadicTime (i+1) = (1/2 : ℝ) * PParabolic.Capacity.Necessity.dyadicTime i := by
    have h := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (i+1)
    have h' : 2 * PParabolic.Capacity.Necessity.dyadicTime (i+1) = PParabolic.Capacity.Necessity.dyadicTime i := by simpa using h
    linarith
  rw [hprev,hnext,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hs.le]
  have hhalf : (1/2 : ℝ) ^ (-δ) = (2 : ℝ) ^ δ := by
    rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_inv]
  rw [hhalf]
  ring
end Wiener.Necessity

namespace Wiener.Necessity
open Set Wiener
open scoped Topology

/-- Height reduction and the original outer-capacity growth give the
three-band capacity bound, uniformly in the index and radius. The two
quantified inputs are the whole-space height estimate and the source's
outer-neighborhood capacity bound. -/
private theorem remainder_three_band_height_capacity_staged {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
 :
    ∀ Cg : ℝ, 0 < Cg → ∃ C : ℝ, 0 < C ∧
    ∀ (a h B₀ : ℝ) (ha : 0 < a) (hh : 0 < h) (_hha : h ≤ a) (_hB : 0 < B₀)
      (I : Finset ℤ) (F : ℤ → Set (PParabolic.Space n × ℝ)) (_hF : ∀ i ∈ I, IsCompact (F i))
      (_hGj : ∀ (j : ℤ), j ∈ I → ∀ (R : ℝ), 0 < R →
        ∀ hK : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
          (PParabolic.wholeSpaceCapacity hn p
            (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) a hK ha).toReal ≤
            Cg * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime j ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)),
    let K := fun (j : ℤ) (R : ℝ) =>
      if j ∈ I then F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅
    ∀ (i : ℤ) (R : ℝ), 0 < R →
      ∃ hm : IsCompact (K (i-1) R),
      ∃ h0 : IsCompact (K i R),
      ∃ hp : IsCompact (K (i+1) R),
        (PParabolic.wholeSpaceCapacity hn p (K (i-1) R) h hm hh).toReal +
        (PParabolic.wholeSpaceCapacity hn p (K i R) h h0 hh).toReal +
        (PParabolic.wholeSpaceCapacity hn p (K (i+1) R) h hp hh).toReal ≤
        C * B₀ * (h/a) ^ (1/(p.val.val-1)) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val *
          PParabolic.Capacity.Necessity.dyadicTime i ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
  classical
  obtain ⟨Ch,hCh,hHeight⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_height_comparison_parent_source hn p.val p.property
  intro Cg hCg
  let D : ℝ := (2 : ℝ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) + 1 + (2 : ℝ) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val
  have hD : 0 < D := by dsimp [D]; positivity
  let C := Ch * Cg * D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a h B₀ ha hh hha hB I F hF hGj
  dsimp only
  let K := fun (j : ℤ) (R : ℝ) =>
    if j ∈ I then F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅
  intro i R hR
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : IsClosed ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (univ : Set ℝ)) :=
    (isClosed_le hlen continuous_const).prod isClosed_univ
  have hK (j : ℤ) : IsCompact (K j R) := by
    by_cases hj : j ∈ I
    · simpa only [K,if_pos hj] using (hF j hj).inter_right hclosed
    · simpa only [K,if_neg hj] using (isCompact_empty : IsCompact (∅ : Set (PParabolic.Space n × ℝ)))
  refine ⟨hK (i-1),hK i,hK (i+1),?_⟩
  let q : ℝ := (h/a) ^ (1/(p.val.val-1))
  let r : ℝ := R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val
  let d : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.dyadicTime j ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)
  have hq : 0 ≤ q := by dsimp [q]; exact Real.rpow_nonneg (div_nonneg hh.le ha.le) _
  have hr : 0 ≤ r := by dsimp [r]; exact Real.rpow_nonneg hR.le _
  have hscale : 0 ≤ Ch*q := mul_nonneg hCh.le hq
  have hbnd (j : ℤ) :
      (PParabolic.wholeSpaceCapacity hn p (K j R) h (hK j) hh).toReal ≤
        (Ch*q) * (Cg*B₀* r * d j) := by
    by_cases hj : j ∈ I
    · have hK' : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) := by
        simpa only [K,if_pos hj] using hK j
      have hheight := (hHeight (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) hK' a h ha hh hha).2.1
      have hsource := hGj j hj R hR hK' 
      have hm := mul_le_mul_of_nonneg_left hsource hscale
      calc
        _ ≤ Ch*q * (PParabolic.wholeSpaceCapacity hn p (K j R) a (hK j) ha).toReal := by
          simpa only [K,if_pos hj,q] using hheight
        _ ≤ Ch*q * (Cg*B₀*r*d j) := by
          simpa only [K,if_pos hj,q,r,d] using hm
    · have hempty : PParabolic.wholeSpaceCapacity hn p ∅ h isCompact_empty hh = 0 := by
        obtain ⟨G,hG⟩ := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p ∅ h isCompact_empty hh).1
        simpa only [MeasureTheory.measure_empty] using hG
      have hleft : (PParabolic.wholeSpaceCapacity hn p (K j R) h (hK j) hh).toReal = 0 := by
        simpa only [K,if_neg hj,ENNReal.toReal_zero] using congrArg ENNReal.toReal hempty
      rw [hleft]
      have hd : 0 ≤ d j := (Real.rpow_pos_of_pos (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j) _).le
      exact mul_nonneg hscale (mul_nonneg (mul_nonneg (mul_nonneg hCg.le hB.le) hr) hd)
  have hsum := add_le_add (add_le_add (hbnd (i-1)) (hbnd i)) (hbnd (i+1))
  have hid : d (i-1) + d i + d (i+1) = D * d i := by
    exact remainder_neighboring_band_power_sum i (PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)
  calc
    _ ≤ (Ch*q)*(Cg*B₀*r*d (i-1)) + (Ch*q)*(Cg*B₀*r*d i) + (Ch*q)*(Cg*B₀*r*d (i+1)) := hsum
    _ = (Ch*q)*(Cg*B₀*r) * (d (i-1)+d i+d (i+1)) := by ring
    _ = C * B₀ * q * r * d i := by rw [hid]; dsimp [C]; ring
end Wiener.Necessity

namespace Wiener.Necessity
open Set Wiener

/-- A nonzero finite-maximum obstacle in a closed dyadic time interval
comes from one of the three neighboring source bands. -/
private theorem remainder_obstacle_support_three_bands {n : ℕ}
    (I : Finset ℕ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ j ∈ I, IsCompact (F j) ∧ tsupport (ψi j) ⊆ F j ∧
      F j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ
        Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) / 2)) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    ∀ (k : ℤ) (z : PParabolic.Space n × ℝ),
      z.2 ∈ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k) → ψ z ≠ 0 →
      ∃ j ∈ I, z ∈ F j ∧ k-1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ k+1 := by
  classical
  dsimp only
  by_cases hI : I.Nonempty
  · simp only [dif_pos hI]
    let ψ : PParabolic.Space n × ℝ → ℝ := I.sup' hI ψi
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ I, F j
    have hK : IsCompact K := I.isCompact_biUnion fun j hj => (hdata j hj).1
    have hs : Function.support ψ ⊆ K := by
      refine Finset.sup'_induction hI ψi
        (p := fun f : PParabolic.Space n × ℝ → ℝ => Function.support f ⊆ K) ?_ ?_
      · intro f hf g hg
        exact (Function.support_sup f g).trans (union_subset hf hg)
      · intro j hj z hz
        exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,
          (hdata j hj).2.1 (subset_closure hz)⟩⟩
    intro k z ht hz
    have hzK : z ∈ K := (closure_minimal hs hK.isClosed) (subset_closure hz)
    rcases Set.mem_iUnion.mp hzK with ⟨j,hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨hjI,hzF⟩
    have hband := (hdata j hjI).2.2 hzF
    have hn := remainder_closed_dyadic_band_neighbors (j : ℤ) k z.2 ht hband.2
    exact ⟨j,hjI,hzF,hn.1,hn.2⟩
  · simp only [dif_neg hI]
    intro k z ht hz
    exact False.elim (hz rfl)
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology

private theorem remainder_penalty_source_in_three_bands {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h)
    (hdyadic : ∀ i ∈ I, s i = PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₂ δ : ℝ, b < 0 ∧ t₂ < 0 ∧ 0 < δ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ z, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z, U z ≤ h) ∧ Continuous U ∧
      (I = ∅ → ∀ z, U z = 0) ∧
      (∀ i ∈ I, ∀ z, ψi i z = h → U z = h) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ h) ∧
      (∀ j z, z.2 ∈ Ioo (-δ) δ →
        ((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0 = 0) ∧
      (∀ (k : ℤ) (N : ℕ) (z : PParabolic.Space n × ℝ),
        z.2 ∈ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k) →
        ((N+1 : ℕ) : ℝ) * max (ψ z - u N z) 0 ≠ 0 →
        ∃ j ∈ I, z ∈ F j ∧ k-1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ k+1) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  have hbands : ∀ j ∈ I, IsCompact (F j) ∧ tsupport (ψi j) ⊆ F j ∧
      F j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ
        Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) / 2) := by
    intro j hj
    obtain ⟨_,hF,hbox,_,hψ,_⟩ := hdata j hj
    refine ⟨hF,hψ,?_⟩
    intro z hz
    have ht := (hbox hz).2
    rw [hdyadic j hj] at ht
    exact ⟨trivial,by constructor <;> linarith [ht.1,ht.2]⟩
  obtain ⟨b,t₂,δ,hb0,hend,hδ,U,u,hbounds,hUpper,hglobal,hempty,hequal,
    hubounds,hstrip,huzero,hpin,hpaths,hconv⟩ :=
    remainder_penalty_common_source_free_strip hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₂,δ,hb0,hend,hδ,U,u,hbounds,hUpper,hglobal,hempty,hequal,
    hubounds,hstrip,?_,huzero,hpin,hpaths,hconv⟩
  intro k N z ht hf
  have hψnz : ψ z ≠ 0 := by
    intro hz
    have hu := (hubounds N z).1
    have hz' : max (ψ z-u N z) 0 = 0 := max_eq_right (by linarith)
    exact hf (by rw [hz',mul_zero])
  exact remainder_obstacle_support_three_bands I ψi F hbands k z ht hψnz
end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory

/-- A nonnegative integrable source covered by finitely many measurable sets
has mass at most the sum of its masses on those sets. -/
private theorem remainder_source_integral_le_cover {α ι : Type*} [MeasurableSpace α]
    [DecidableEq ι] (μ : Measure α) (f : α → ℝ) (A : Set α)
    (I : Finset ι) (K : ι → Set α) (hA : MeasurableSet A)
    (hK : ∀ i ∈ I, MeasurableSet (K i)) (hf : Integrable f μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hcover : ∀ x ∈ A, f x ≠ 0 → ∃ i ∈ I, x ∈ K i) :
    (∫ x in A, f x ∂μ) ≤ ∑ i ∈ I, ∫ x in K i, f x ∂μ := by
  classical
  have hfi : ∀ i ∈ I, Integrable ((K i).indicator f) μ :=
    fun i hi => hf.indicator (hK i hi)
  have hle : A.indicator f ≤ᵐ[μ] fun x => ∑ i ∈ I, (K i).indicator f x := by
    filter_upwards [hnonneg] with x hx
    have hs : ∀ i ∈ I, 0 ≤ (K i).indicator f x := by
      intro i _hi
      by_cases h : x ∈ K i <;> simp [h, hx]
    by_cases hxA : x ∈ A
    · by_cases hz : f x = 0
      · simp only [indicator_of_mem hxA, hz]
        exact Finset.sum_nonneg hs
      · obtain ⟨i,hi,hxi⟩ := hcover x hxA hz
        simpa only [indicator_of_mem hxA, indicator_of_mem hxi] using
          (Finset.single_le_sum hs hi)
    · simp only [indicator_of_notMem hxA]
      exact Finset.sum_nonneg hs
  have h := integral_mono_ae (hf.indicator hA) (integrable_finsetSum I hfi) hle
  rw [integral_indicator hA, integral_finsetSum I hfi] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_indicator (hK i hi)

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement
open scoped ENNReal Topology

/-- A penalty path and its actual representative supply the full-energy
forced equation with its actual clipped reaction density. -/
private theorem remainder_penalty_path_forced_witness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ) (ψ v : PParabolic.Space n × ℝ → ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ)) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
        (fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (v (y.1,y.2.val))) z d := by
  obtain ⟨_hinit,z,d,hw⟩ := hP
  refine ⟨fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t), d,
    hw.toFullEnergyWitness hp, ?_⟩
  filter_upwards [hw.2.2.2.2,hv] with t ht hs
  intro w
  change d t w +
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (w.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
  rw [ht w]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx]

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement
open scoped ENNReal Topology

/-- For a nonnegative representative, the clipped path reaction is the
literal penalty source. -/
private theorem remainder_penalty_path_literal_forced_witness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ) (ψ v : PParabolic.Space n × ℝ → ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (hvpos : ∀ z, 0 ≤ v z) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
        (fun y => (N : ℝ) * max (ψ (y.1,y.2.val) - v (y.1,y.2.val)) 0) z d := by
  obtain ⟨z,d,hfull,he⟩ := remainder_penalty_path_forced_witness hn p D ho hb hp b T hbt N ψ v P hP hv
  refine ⟨z,d,hfull,?_⟩
  filter_upwards [he] with t ht
  intro w
  convert ht w using 1
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, max_eq_left (hvpos (x,t.val))]

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement
open scoped ENNReal Topology

/-- The coherent zero extension inherits the forced equation of its
finite-cylinder penalty path, with the literal coherent source. -/
private theorem remainder_coherent_penalty_path_literal_forced_witness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R b S T : ℝ) (hbS : b < S) (hST : S ≤ T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (N : ℕ) (ψ u v : PParabolic.Space n × ℝ → ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (P.interior t : PParabolic.Space n → ℝ))
    (hident : ∀ z, z.2 ∈ Ioo b T → u z =
      (PParabolic.euclideanBall R).indicator (fun x => v (x,z.2)) z.1)
    (hpos : ∀ z, 0 ≤ u z) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
      (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
        (fun y => (N : ℝ) * max (ψ (y.1,y.2.val) - u (y.1,y.2.val)) 0) z d := by
  have hu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (P.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hrep] with t ht
    filter_upwards [ht, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx hxR
    rw [hident (x,t.val) ⟨t.property.1, t.property.2.trans_le hST⟩]
    simpa only [indicator_of_mem hxR] using hx
  exact remainder_penalty_path_literal_forced_witness hn p (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp b S hbS N ψ u P hP hu hpos

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology

/-- One physical gradient represents all open local energy witnesses of a
single locally Sobolev function. -/
private theorem remainder_global_energy_gradient_glue {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Set.univ u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ u G ∧
      ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
        ∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q u H →
          G =ᵐ[volume.restrict Q] H := by
  obtain ⟨G,hGm,hGE,_hint,_huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p isOpen_univ u hlocal
  have hcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Set.univ u G := by
    refine ⟨hGm,?_⟩
    intro D hD a b hab hc hs
    exact (hGE D hD a b hab hc hs).1
  refine ⟨G,PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hlocal.1 hcoh,?_⟩
  intro Q hQ H hH
  have hlocalQ : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q u := by
    refine ⟨hlocal.1.mono_measure (Measure.restrict_mono (subset_univ Q) le_rfl),?_⟩
    intro D hD a b hab hc hs
    exact hlocal.2 D hD a b hab hc (hs.trans (subset_univ Q))
  obtain ⟨K,_hKm,_hKE,_hKi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hQ u hlocalQ
  have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u G := by
    refine ⟨hGm.mono_measure (Measure.restrict_mono (subset_univ Q) le_rfl),?_⟩
    intro D hD a b hab hc hs
    exact (hGE D hD a b hab hc (hs.trans (subset_univ Q))).1
  have hHcoh := hH.coherent
  exact ((huniq G hGQ.1 hGQ.2).1).symm.trans ((huniq H hHcoh.1 hHcoh.2).1)

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener
open scoped ENNReal Topology

/-- The literal penalty reaction inherits measurable compact support and the
source height bound from its nonnegative representative. -/
private theorem remainder_literal_penalty_source_measurable {n : ℕ}
    (ψ u : PParabolic.Space n × ℝ → ℝ) (N : ℕ) (h : ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hu : AEStronglyMeasurable u (volume.prod volume))
    (hψbound : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h)
    (hubound : ∀ z, 0 ≤ u z) :
    let f : PParabolic.Space n × ℝ → ℝ := fun z => (N : ℝ) * max (ψ z-u z) 0
    AEStronglyMeasurable f (volume.prod volume) ∧ HasCompactSupport f ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ (N : ℝ)*h) := by
  dsimp only
  let f : PParabolic.Space n × ℝ → ℝ := fun z => (N : ℝ) * max (ψ z-u z) 0
  have hm : AEStronglyMeasurable f (volume.prod volume) := by
    have hd := (hψ.aestronglyMeasurable.sub hu).aemeasurable
    exact (hd.max aemeasurable_const).aestronglyMeasurable.const_mul (N : ℝ)
  have hs : tsupport f ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro z hz
    by_contra hnot
    have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hz
    simp only [f,hzero,zero_sub,max_eq_right (neg_nonpos.mpr (hubound z)),mul_zero]
  have hfc : HasCompactSupport f := hcψ.isCompact.of_isClosed_subset (isClosed_tsupport f) hs
  refine ⟨hm,hfc,?_⟩
  intro z
  constructor
  · exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    exact max_le (by linarith [(hψbound z).2,hubound z]) (by linarith [(hψbound z).1,(hψbound z).2])

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology

/-- Compatible local forced equations use the one glued physical gradient. -/
private theorem remainder_global_forced_equation_glue {n : ℕ} (p : PParabolic.Exponent)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Set.univ u)
    (hwindows : ∀ b T : ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder Set.univ b T) u H ∧
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T u f H) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ u G ∧
      ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T u f G := by
  obtain ⟨G,hG,hagree⟩ := remainder_global_energy_gradient_glue p u hlocal
  refine ⟨G,hG,?_⟩
  intro b T
  obtain ⟨H,hH,he⟩ := hwindows b T
  have hQ : IsOpen (PParabolic.spaceTimeCylinder (Set.univ : Set (PParabolic.Space n)) b T) :=
    isOpen_univ.prod isOpen_Ioo
  have hGH := hagree (PParabolic.spaceTimeCylinder Set.univ b T) hQ H hH
  intro φ
  have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val := by
    have hGH' : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T] H := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,← Measure.volume_eq_prod] using hGH
    filter_upwards [hGH'] with y hy
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
  exact (integral_congr_ae hpair).trans (he φ)

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology

/-- Measurable finite-window forced witnesses glue to one global witness. -/
private theorem remainder_global_forced_equation_from_windows {n : ℕ} (p : PParabolic.Exponent)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (hmeas : AEStronglyMeasurable u volume)
    (hwindows : ∀ b T : ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder Set.univ b T) u H ∧
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T u f H) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ u G ∧
      ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T u f G := by
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Set.univ u := by
    refine ⟨by simpa only [Measure.restrict_univ] using hmeas,?_⟩
    intro D hD a b hab hc _hs
    obtain ⟨H,hH,_he⟩ := hwindows (a-1) (b+1)
    have hsub : closure (PParabolic.spaceTimeCylinder D a b) ⊆ PParabolic.spaceTimeCylinder (Set.univ : Set (PParabolic.Space n)) (a-1) (b+1) := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
      intro y hy
      exact ⟨trivial,by linarith [hy.2.1],by linarith [hy.2.2]⟩
    exact hH.localBochnerSobolev.2 D hD a b hab hc hsub
  exact remainder_global_forced_equation_glue p u f hlocal hwindows

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- The original finite family supplies the coherent penalty paths together
with their literal forced equations on every contained finite horizon. -/
private theorem remainder_finite_coherent_penalty_local_equations {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) := by
  classical
  dsimp only
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,U,u,_hUbounds,_hUheight,_hUcont,_hempty,_hequal,
    _hUzero,hpin,hubounds,_hfacts,_hcompact,huzero,hpaths,hconv⟩ :=
    remainder_finite_coherent_penalty_sequence hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,U,u,hubounds,huzero,?_,(fun T => (hpin T).2),hconv⟩
  intro T
  obtain ⟨hpE,paths,v,hsol,hcompat,hrep,huid⟩ := hpaths T
  refine ⟨hpE,paths,v,hsol,hcompat,hrep,huid,?_⟩
  intro j S hS hST
  exact remainder_coherent_penalty_path_literal_forced_witness hn p.val _ b S T hS hST hpE
    (j+1) _ (u j) (v j) (paths j S hS) (hsol j S hS) (hrep j S hS).2
    (huid j) (fun z => (hubounds j z).1)

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Finite-horizon continuous representatives and zero prehistory make the
coherent zero extension globally measurable. -/
private theorem remainder_coherent_penalty_measurable {n : ℕ}
    (b : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hzero : ∀ z, z.2 ≤ b → u z = 0)
    (hrep : ∀ T : ℝ, b < T → ∃ (L : ℝ) (v : PParabolic.Space n × ℝ → ℝ),
      ContinuousOn v (PParabolic.euclideanBall L ×ˢ Ioo b T) ∧
      ∀ z, z.2 ∈ Ioo b T → u z = (PParabolic.euclideanBall L).indicator (fun x => v (x,z.2)) z.1) :
    AEStronglyMeasurable u volume := by
  classical
  let A : Option ℕ → Set (PParabolic.Space n × ℝ)
    | none => (univ : Set (PParabolic.Space n)) ×ˢ Iic b
    | some k => (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b + (k : ℝ) + 1)
  have hcover : (⋃ i, A i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z.2 ≤ b
    · exact mem_iUnion.mpr ⟨none, ⟨trivial,hz⟩⟩
    · obtain ⟨k,hk⟩ := exists_nat_gt (z.2-b)
      exact mem_iUnion.mpr ⟨some k, ⟨trivial,lt_of_not_ge hz,by linarith⟩⟩
  have hall : ∀ i, AEStronglyMeasurable u (volume.restrict (A i)) := by
    intro i
    cases i with
    | none =>
      apply aestronglyMeasurable_const.congr
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Iic)] with z hz
      exact (hzero z hz.2).symm
    | some k =>
      let T : ℝ := b + (k : ℝ) + 1
      have hbT : b < T := by dsimp [T]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      obtain ⟨L,v,hv,hident⟩ := hrep T hbT
      let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall L ×ˢ Ioo b T
      have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet.prod measurableSet_Ioo
      have hm : AEStronglyMeasurable (Q.indicator v) volume :=
        (aestronglyMeasurable_indicator_iff hQ).2 (hv.aestronglyMeasurable hQ)
      apply (hm.mono_measure Measure.restrict_le_self).congr
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with z hz
      have htime : z.2 ∈ Ioo b T := hz.2
      rw [hident z htime]
      by_cases hx : z.1 ∈ PParabolic.euclideanBall L
      · simp [Q,hx,htime]
      · simp [Q,hx]
  have h := aestronglyMeasurable_iUnion_iff.mpr hall
  rwa [hcover,Measure.restrict_univ] at h

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_coherent_penalty_measurable_equations {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨hψc,hψcompact,hψbounds,_hdom,_hempty,_b,_t₁,_t₂,_hbt,_ht,_hend,_hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψi F hdata
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,U,u,hubounds,huzero,hpaths,hpin,hconv⟩ :=
    remainder_finite_coherent_penalty_local_equations hn p R₀ h hR₀ hh I s ψi F hdata
  have hmeas : ∀ j, AEStronglyMeasurable (u j) volume := by
    intro j
    apply remainder_coherent_penalty_measurable b (u j) (huzero j)
    intro T hbT
    obtain ⟨hpE,paths,v,hsol,hcompat,hrep,huid,_hforced⟩ := hpaths T
    refine ⟨_,v j,?_,huid j⟩
    apply (hrep j T hbT).1.mono
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hsource : ∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
      HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
      ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
        ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h := by
    intro j
    have hj : AEStronglyMeasurable (u j) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hmeas j
    exact remainder_literal_penalty_source_measurable ψ (u j) (j+1) h hψc hψcompact hj hψbounds
      (fun z => (hubounds j z).1)
  exact ⟨b,t₁,t₂,hbt,ht,ht0,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- The finite family's coherent paths have zero initial data on a genuine
initial time strip, and the strip also precedes the obstacle support. -/
private theorem remainder_finite_coherent_penalty_initial_paths {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      ∃ (T L : ℝ) (hT : b < T),
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
      ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
          (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
        ∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
          (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ →
            paths j T hT t = 0 := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨hc,hcompact,hbounds,_hdom,hempty,b,t₁,t₂,hbt,ht,hend,hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψi F hdata
  have hba : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z
    by_cases hi : I.Nonempty
    · simpa only [a,if_pos hi] using hbounds z
    · have hz : ψ = 0 := hempty (Finset.not_nonempty_iff_eq_empty.mp hi)
      simp [a,hi,hz]
  have ha : 0 ≤ a := by dsimp [a]; split <;> positivity
  have hR : 0 < 3*R₀ := by positivity
  obtain ⟨U,u,_hUzero,hpin,huzero,hpaths,hconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_penalty_sequence hn p (3*R₀) a b t₁ t₂ hR hbt ht ψ hc hba hs
  refine ⟨b,t₁,t₂,hbt,ht,hend,U,u,huzero,(fun T => (hpin T).2),hconv,?_⟩
  let T := t₂+1
  let H := max T t₂+1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H+3
  have hbT : b < T := by dsimp [T]; linarith
  have hbH : b < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hRL : 3*R₀ < L := by
    have h := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) a b H ha hbH.le
    dsimp [L]
    linarith
  have hsL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro z hz
    have h := hs hz
    exact ⟨lt_trans h.1 hRL, hbt.trans_le h.2.1, by dsimp [T]; linarith [h.2.2]⟩
  obtain ⟨hpE,paths,v,hsol,_hcompat,hrep,huid⟩ := hpaths T
  refine ⟨T,L,hbT,hpE,paths,v,hsol,hrep,huid,?_⟩
  intro j
  obtain ⟨δ,hδ,hδT,hψ,hzero⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_initial_zero_strip hn p.val (PParabolic.euclideanBall L)
    (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE b T hbT (j+1) a ha
    ψ hc hcompact hsL hba (paths j T hbT) (hsol j T hbT)
  exact ⟨δ,hδ,hδT,hψ,hzero⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Zero initial path data transfer to the coherent zero extension on the
same spatial ball and the same almost-everywhere time sections. -/
private theorem remainder_penalty_initial_representative_ae {n : ℕ}
    (R b T δ : ℝ) (u v : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P.interior t : PParabolic.Space n → ℝ))
    (hident : ∀ z, z.2 ∈ Ioo b T → u z =
      (PParabolic.euclideanBall R).indicator (fun x => v (x,z.2)) z.1)
    (hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → P t = 0) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ≤ b+2*δ →
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), u (x,t.val) = 0 := by
  filter_upwards [hrep] with t ht
  intro htime
  have hP : P.interior t = 0 := by
    change P ⟨t.val,t.property.1.le,t.property.2.le⟩ = 0
    exact hzero ⟨t.val,t.property.1.le,t.property.2.le⟩ htime
  filter_upwards [ht,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet,
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))] with x hx hxR hz
  rw [hident (x,t.val) ⟨t.property.1,t.property.2⟩, indicator_of_mem hxR, hx, hP]
  exact hz

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_coherent_penalty_initial_sections {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      ∃ (T L : ℝ) (hT : b < T),
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
      ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
          (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
        (∀ j z, z.2 ∈ Ioo b T → z.1 ∉ PParabolic.euclideanBall L → u j z = 0) ∧
        ∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
          (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ≤ b+2*δ →
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L), u j (x,t.val) = 0) := by
  classical
  dsimp only
  obtain ⟨b,t₁,t₂,hbt,ht,hend,U,u,huzero,hpin,hconv,T,L,hT,hpE,paths,v,hsol,hrep,huid,hzero⟩ :=
    remainder_finite_coherent_penalty_initial_paths hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,hend,U,u,huzero,hpin,hconv,T,L,hT,hpE,paths,v,hsol,hrep,huid,?_,?_⟩
  · intro j z hz hx
    rw [huid j z hz, indicator_of_notMem hx]
  intro j
  obtain ⟨δ,hδ,hδT,hψ,hpath⟩ := hzero j
  exact ⟨δ,hδ,hδT,hψ,hpath,
    remainder_penalty_initial_representative_ae L b T δ (u j) (v j) (paths j T hT)
      (hrep j T hT).2 (huid j) hpath⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- On one common cylinder, uniqueness identifies the two zero-extended
coherent representatives, including their zero prehistory. -/
private theorem remainder_same_horizon_coherent_penalties_agree {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (L b T a : ℝ) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ)
    (P Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (v w u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) Q)
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T))
    (hw : ContinuousOn w (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
      (P.interior t : PParabolic.Space n → ℝ))
    (hwrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
      (Q.interior t : PParabolic.Space n → ℝ))
    (hu₁zero : ∀ z, z.2 ≤ b → u₁ z = 0)
    (hu₂zero : ∀ z, z.2 ≤ b → u₂ z = 0)
    (hu₁rep : ∀ z, z.2 ∈ Ioo b T → u₁ z = (PParabolic.euclideanBall L).indicator (fun x => v (x,z.2)) z.1)
    (hu₂rep : ∀ z, z.2 ∈ Ioo b T → u₂ z = (PParabolic.euclideanBall L).indicator (fun x => w (x,z.2)) z.1) :
    EqOn u₁ u₂ ((univ : Set (PParabolic.Space n)) ×ˢ Iio T) := by
  have he := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hp (PParabolic.euclideanBall L)
    (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) b T a hbT ha ψ hψ hψb N P Q v w
    hP hQ hv hw hvrep hwrep
  intro z hz
  by_cases ht : z.2 ≤ b
  · rw [hu₁zero z ht,hu₂zero z ht]
  · have ht' : z.2 ∈ Ioo b T := ⟨lt_of_not_ge ht,hz.2⟩
    rw [hu₁rep z ht',hu₂rep z ht']
    by_cases hx : z.1 ∈ PParabolic.euclideanBall L
    · simpa only [indicator_of_mem hx] using he ⟨hx,ht'⟩
    · simp [hx]

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Coherent penalty sequences on the same initial time and stabilizing
horizon balls coincide everywhere. -/
private theorem remainder_coherent_penalty_sequences_agree {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (b a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (L : ℝ → ℝ) (u₁ u₂ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hzero₁ : ∀ j z, z.2 ≤ b → u₁ j z = 0)
    (hzero₂ : ∀ j z, z.2 ≤ b → u₂ j z = 0)
    (hpaths : ∀ (u : ℕ → PParabolic.Space n × ℝ → ℝ), u = u₁ ∨ u = u₂ → ∀ T : ℝ,
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n (L T) b,
      ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (L T))
          (PParabolic.Analysis.isBounded_euclideanBall (L T)) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall (L T)) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (L T))]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        ∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall (L T)).indicator (fun x => v j (x,z.2)) z.1) :
    u₁ = u₂ := by
  funext j z
  by_cases hzb : z.2 ≤ b
  · rw [hzero₁ j z hzb,hzero₂ j z hzb]
  · let T := max z.2 b + 2
    let S := max z.2 b + 1
    have hbS : b < S := by dsimp [S]; linarith [le_max_right z.2 b]
    have hST : S ≤ T := by dsimp [S,T]; linarith
    have hzS : z.2 < S := by dsimp [S]; linarith [le_max_left z.2 b]
    obtain ⟨hp₁,P,v,hP,hv,huid₁⟩ := hpaths u₁ (Or.inl rfl) T
    obtain ⟨hp₂,Q,w,hQ,hw,huid₂⟩ := hpaths u₂ (Or.inr rfl) T
    have hhp : hp₂ = hp₁ := Subsingleton.elim _ _
    subst hp₂
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (L T)) b S ⊆ closure (PParabolic.euclideanBall (n := n) (L T)) ×ˢ Icc b S := by
      intro y hy
      exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have he := remainder_same_horizon_coherent_penalties_agree hn p hp₁ (L T) b S a hbS ha
      ψ hψ hψb (j+1) (P j S hbS) (Q j S hbS) (v j) (w j) (u₁ j) (u₂ j)
      (hP j S hbS) (hQ j S hbS) ((hv j S hbS).1.mono hsub) ((hw j S hbS).1.mono hsub)
      (hv j S hbS).2 (hw j S hbS).2 (hzero₁ j) (hzero₂ j)
      (fun y hy => huid₁ j y ⟨hy.1,hy.2.trans_le hST⟩)
      (fun y hy => huid₂ j y ⟨hy.1,hy.2.trans_le hST⟩)
    exact he ⟨trivial,hzS⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem remainder_finite_coherent_penalty_sequence_with_support {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ z, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z, U z ≤ h) ∧ Continuous U ∧
      (I = ∅ → ∀ z, U z = 0) ∧
      (∀ i ∈ I, ∀ z, ψi i z = h → U z = h) ∧
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, let f := (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)
        0 ≤ f ∧ f ≤ ((j+1 : ℕ) : ℝ) * h ∧
        (z ∉ tsupport ψ → f = 0) ∧ (t₂ < z.2 → f = 0)) ∧
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ ∀ j z, z ∉ K →
        ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 = 0) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨hc,hcompact,hb,hdom,hempty,b,t₁,t₂,hbt,ht,hend,hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψi F hdata
  have hba : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z
    by_cases hi : I.Nonempty
    · have hae : a = h := by simp only [a,if_pos hi]
      rw [hae]
      exact hb z
    · have hz : ψ = 0 := hempty (Finset.not_nonempty_iff_eq_empty.mp hi)
      simp [a,hi,hz]
  have ha : 0 ≤ a := by dsimp [a]; split <;> positivity
  have hR : 0 < 3*R₀ := by positivity
  obtain ⟨U,u,hzero,hpin,huzero,hpaths,hconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_penalty_sequence hn p (3*R₀) a b t₁ t₂ hR hbt ht ψ hc hba hs
  have hbounds : ∀ z, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z := by
    intro z
    by_cases hz : z.2 ≤ b
    · have hzψ : ψ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hz'
        have hh' := hs hz'
        linarith [hh'.2.1]
      rw [hzero z hz,hzψ]
      exact ⟨le_rfl,ha,le_rfl⟩
    · have hzbt : b < z.2 := lt_of_not_ge hz
      let T := z.2
      let H := max T t₂ + 1
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
      have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
      have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
      have hbH : b < H := hbt.trans (ht.trans_lt htH)
      have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 2 < L := by dsimp [L]; linarith
      have hRL : 3*R₀ < L := by
        have hhR := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) a b H ha hbH.le
        dsimp [L]
        linarith
      obtain ⟨_hpE,_P,_Q,_u,_v,V,_W,_hP,_hQ,_hu,_hv,_hV,_hW,_huq,_hvq,_hUq,_hVq,hVred,_⟩ :=
        PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p (3*R₀) L L a b t₁ t₂ H
          hR hbt ht htH hL le_rfl ψ hc hba hs
      have hpz := (hpin T).2 z le_rfl
      change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at hpz
      rw [if_neg hz] at hpz
      by_cases hx : z.1 ∈ PParabolic.euclideanBall L
      · rw [indicator_of_mem hx] at hpz
        have hV := hVred z ⟨hx,hzbt,by exact hTH.le⟩
        rw [hV.1] at hpz
        rw [hpz]
        exact hV.2.2
      · rw [indicator_of_notMem hx] at hpz
        have hψz : ψ z = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hzs
          have hzs' := hs hzs
          have hxin : z.1 ∈ PParabolic.euclideanBall L := lt_trans hzs'.1 hRL
          exact hx hxin
        rw [hpz,hψz]
        exact ⟨le_rfl,ha,le_rfl⟩
  have hUpper : ∀ z, U z ≤ h := by
    intro z
    have ha_h : a ≤ h := by dsimp [a]; split <;> simp_all
    exact (hbounds z).2.1.trans ha_h
  have hcontFuture : ∀ z, b < z.2 → ContinuousAt U z := by
    intro z hz
    let T := z.2 + 1
    let H := max T t₂ + 1
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
    let L' := max L (PParabolic.spatialLength z.1 + 1)
    have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
    have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
    have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 2 < L := by dsimp [L]; linarith
    have hLL : L ≤ L' := le_max_left _ _
    obtain ⟨_hpE,_P,_Q,_u,_v,V,W,_hP,_hQ,_hu,_hv,_hV,hWcont,_huq,_hvq,_hUq,_hVq,hVred,_hWred,_hVzero,_hWzero,_hveq,hext⟩ :=
      PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p (3*R₀) L L' a b t₁ t₂ H
        hR hbt ht htH hL hLL ψ hc hba hs
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T
    have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
    have hzQ : z ∈ Q := by
      refine ⟨?_,hz,?_⟩
      · change PParabolic.spatialLength z.1 < L'
        dsimp [L']
        linarith [le_max_right L (PParabolic.spatialLength z.1 + 1)]
      · dsimp [T]; linarith
    have hUV : EqOn U W Q := by
      intro y hy
      have h := (hpin T).2 y hy.2.2.le
      change U y = if y.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) y.1 at h
      rw [if_neg (not_le.mpr hy.2.1)] at h
      have hid : (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) =
          (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) := by
        apply indicator_congr
        intro x hx
        have hv := hVred (x,y.2) ⟨hx,hy.2.1,hy.2.2.le.trans hTH.le⟩
        change (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal = V (x,y.2)
        rw [hv.1]
        exact EReal.toReal_coe _
      rw [hid] at h
      have he := congrFun (hext y.2 ⟨hy.2.1.le,hy.2.2.le.trans hTH.le⟩) y.1
      rw [indicator_of_mem hy.1] at he
      exact h.trans he
    have hWc : ContinuousOn W Q := hWcont.mono (fun y hy =>
      ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le.trans hTH.le⟩)
    have hUc : ContinuousOn U Q := hWc.congr (fun y hy => hUV hy)
    exact hUc.continuousAt (hQopen.mem_nhds hzQ)
  have hinitial : ∃ δ : ℝ, 0 < δ ∧ ∀ z, z.2 < b + δ → U z = 0 := by
    let T : ℝ := 0
    let H := max T t₂ + 1
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
    have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
    have hbH : b < H := hbt.trans (ht.trans_lt htH)
    have hRL : 3*R₀ < L := by
      have hhR := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) a b H ha hbH.le
      dsimp [L]
      linarith
    have hLpos : 0 < L := hR.trans hRL
    have hsΩ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b := by
      intro z hz
      have hz' := hs hz
      exact ⟨lt_trans hz'.1 hRL,hbt.trans_le hz'.2.1⟩
    obtain ⟨V,_hVc,_hVw,_hVb,_hVbot,_hVlat,_hVtrace,_hVoff,_hVoff',_hVsp,_hVmin,hVred,hstrip,_⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p.val (Or.inr p.property) L b a hLpos ha ψ hc hcompact hsΩ hba
    obtain ⟨ε,hε,hVzero⟩ := hstrip
    have hb0 : b < 0 := hbt.trans_le (ht.trans hend.le)
    let δ := min ε (-b) / 2
    have hδ : 0 < δ := by
      have hm : 0 < min ε (-b) := lt_min hε (neg_pos.mpr hb0)
      dsimp [δ]
      linarith
    have hδeps : δ < ε := by dsimp [δ]; have hm := min_le_left ε (-b); linarith
    have hδb : b + δ < 0 := by dsimp [δ]; have hm := min_le_right ε (-b); linarith
    refine ⟨δ,hδ,?_⟩
    intro z hz
    by_cases hzb : z.2 ≤ b
    · exact hzero z hzb
    · have hbtz : b < z.2 := lt_of_not_ge hzb
      have hzT : z.2 ≤ T := by dsimp [T]; linarith
      have hpz := (hpin T).2 z hzT
      change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at hpz
      rw [if_neg hzb] at hpz
      by_cases hx : z.1 ∈ PParabolic.euclideanBall L
      · rw [indicator_of_mem hx] at hpz
        have hred := (hVred z ⟨hx,hbtz⟩).1
        rw [hred] at hpz
        have hV0 := hVzero z.1 hx z.2 ⟨hbtz,by linarith⟩
        rw [hpz,hV0]
        exact EReal.toReal_coe 0
      · rw [indicator_of_notMem hx] at hpz
        exact hpz
  have hglobal : Continuous U := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : b < z.2
    · exact hcontFuture z hz
    · obtain ⟨δ,hδ,hstrip⟩ := hinitial
      let O : Set (PParabolic.Space n × ℝ) := {z | z.2 < b + δ}
      have hO : IsOpen O := isOpen_lt continuous_snd continuous_const
      have hzO : z ∈ O := by change z.2 < b+δ; linarith [le_of_not_gt hz]
      have hcon : ContinuousOn U O :=
        continuousOn_const.congr (fun y hy => hstrip y hy)
      exact hcon.continuousAt (hO.mem_nhds hzO)
  have hubounds : ∀ j z, 0 ≤ u j z ∧ u j z ≤ a := by
    intro j z
    by_cases hzb : z.2 ≤ b
    · rw [huzero j z hzb]
      exact ⟨le_rfl,ha⟩
    · have hbtz : b < z.2 := lt_of_not_ge hzb
      let T := max z.2 t₂ + 2
      let H := max T t₂ + 1
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
      let c := t₂ + 1
      have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
      have hzT : z.2 < T := by dsimp [T]; linarith [le_max_left z.2 t₂]
      have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
      have hbH : b < H := hbt.trans (ht.trans_lt htH)
      have hbc : b < c := by dsimp [c]; linarith
      have hcH : c < H := by dsimp [c,H,T]; linarith [le_max_right (max z.2 t₂ + 2) t₂,le_max_right z.2 t₂]
      have hRL : 3*R₀ < L := by
        have hhR := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) a b H ha hbH.le
        dsimp [L]
        linarith
      have hL : 0 < L := hR.trans hRL
      have hsL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
        intro y hy
        have hy' := hs hy
        exact ⟨lt_trans hy'.1 hRL,hbt.trans_le hy'.2.1,by dsimp [c]; linarith [hy'.2.2]⟩
      obtain ⟨hpE,paths,v,hsol,_hcompat,hrep,huid⟩ := hpaths T
      obtain ⟨hpE',paths',w,_G,hsol',_hweak,hwbound,hrep',_hint,_hoff⟩ :=
        PParabolic.Capacity.Internal.Necessity.smooth_penalty_global_weak_reaction_source hn p.val p.property L b c a hL hbc ha ψ hc hcompact hsL hba
      have hhp : hpE' = hpE := Subsingleton.elim _ _
      subst hpE'
      have hQ : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b H ⊆ closure (PParabolic.euclideanBall L) ×ˢ Icc b H := by
        intro y hy
        exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
      have heq := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p.val hpE (PParabolic.euclideanBall L)
        (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) b H a hbH ha ψ hc hba (j+1)
        (paths j H hbH) (paths' j H hbH) (v j) (w j)
        (hsol j H hbH) (hsol' j H hbH) ((hrep j H hbH).1.mono hQ) ((hrep' j H hbH).1.mono hQ)
        (hrep j H hbH).2 (hrep' j H hbH).2
      have hval := huid j z ⟨hbtz,hzT⟩
      by_cases hx : z.1 ∈ PParabolic.euclideanBall L
      · rw [indicator_of_mem hx] at hval
        rw [hval, heq ⟨hx,hbtz,hzT.trans hTH⟩]
        exact hwbound j z ⟨hx,hbtz⟩
      · rw [indicator_of_notMem hx] at hval
        rw [hval]
        exact ⟨le_rfl,ha⟩
  have hae : a ≤ h := by
    by_cases hi : I.Nonempty
    · simp only [a,if_pos hi,le_refl]
    · simp only [a,if_neg hi]
      exact hh
  have hfacts : ∀ j z, let f := (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)
      0 ≤ f ∧ f ≤ ((j+1 : ℕ) : ℝ) * h ∧
      (z ∉ tsupport ψ → f = 0) ∧ (t₂ < z.2 → f = 0) := by
    intro j z
    dsimp only
    have hN : 0 ≤ (((j+1 : ℕ) : ℝ)) := by positivity
    have hmax : max (ψ z-u j z) 0 ≤ h := by
      apply max_le
      · linarith only [(hba z).2,(hubounds j z).1,hae]
      · exact hh
    have hoff : z ∉ tsupport ψ → (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) = 0 := by
      intro hz
      have hψ0 := image_eq_zero_of_notMem_tsupport hz
      rw [hψ0, max_eq_right (sub_nonpos.mpr (hubounds j z).1),mul_zero]
    exact ⟨mul_nonneg hN (le_max_right _ _),mul_le_mul_of_nonneg_left hmax hN,
      hoff, fun hz => hoff (fun hzs => not_lt_of_ge (hs hzs).2.2 hz)⟩
  refine ⟨b,t₁,t₂,hbt,ht,hend,hs,U,u,hbounds,hUpper,hglobal,?_,?_,hzero,hpin,hubounds,hfacts,⟨tsupport ψ,hcompact,fun j z hz => (hfacts j z).2.2.1 hz⟩,huzero,hpaths,hconv⟩
  · intro hi z
    have hz := hbounds z
    have ha0 : a = 0 := by simp [a,hi]
    rw [ha0] at hz
    exact le_antisymm hz.2.1 hz.1
  · intro i hi z hzi
    have hbound := hbounds z
    have hiI : I.Nonempty := ⟨i,hi⟩
    have hai : a = h := by simp only [a,if_pos hiI]
    rw [hai] at hbound
    exact le_antisymm hbound.2.1 (by rw [← hzi]; exact (hdom i hi z).trans hbound.2.2)
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_construction {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')))) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨hψc,hψcompact,hψbounds,_hdom,hempty,_b,_t₁,_t₂,_hbt,_ht,_hend,_hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψi F hdata
  have hba : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z
    by_cases hi : I.Nonempty
    · simpa only [a,if_pos hi] using hψbounds z
    · have hz : ψ = 0 := hempty (Finset.not_nonempty_iff_eq_empty.mp hi)
      simp [a,hi,hz]
  have ha : 0 ≤ a := by dsimp [a]; split <;> positivity
  have hR : 0 < 3*R₀ := by positivity
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,_hUbounds,_hUheight,_hUcont,_hempty,_hequal,
    _hUzero,hpin,hubounds,_hfacts,_hcompact,huzero,hpaths,hconv⟩ :=
    remainder_finite_coherent_penalty_sequence_with_support hn p R₀ h hR₀ hh I s ψi F hdata
  have hmeas : ∀ j, AEStronglyMeasurable (u j) volume := by
    intro j
    apply remainder_coherent_penalty_measurable b (u j) (huzero j)
    intro T hbT
    obtain ⟨_hpE,_paths,v,_hsol,_hcompat,hrep,huid⟩ := hpaths T
    refine ⟨_,v j,?_,huid j⟩
    apply (hrep j T hbT).1.mono
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hsource : ∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
      HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
      ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
        ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h := by
    intro j
    have hj : AEStronglyMeasurable (u j) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hmeas j
    exact remainder_literal_penalty_source_measurable ψ (u j) (j+1) h hψc hψcompact hj hψbounds
      (fun z => (hubounds j z).1)
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,?_,(fun T => (hpin T).2),hconv,?_⟩
  · intro T
    obtain ⟨hpE,paths,v,hsol,hcompat,hrep,huid⟩ := hpaths T
    refine ⟨hpE,paths,v,hsol,hcompat,hrep,huid,?_⟩
    intro j S hS hST
    exact remainder_coherent_penalty_path_literal_forced_witness hn p.val _ b S T hS hST hpE
      (j+1) ψ (u j) (v j) (paths j S hS) (hsol j S hS) (hrep j S hS).2
      (huid j) (fun z => (hubounds j z).1)
  · intro T htT
    let H := max T t₂+1
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H+3
    have hbT : b < T := hbt.trans (ht.trans_lt htT)
    have hbH : b < H := by dsimp [H]; linarith [le_max_right T t₂]
    have hRL : 3*R₀ < L := by
      have h := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) a b H ha hbH.le
      dsimp [L]
      linarith
    have hsL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
      intro z hz
      have hz' := hs hz
      exact ⟨lt_trans hz'.1 hRL, hbt.trans_le hz'.2.1, hz'.2.2.trans_lt htT⟩
    have hsR : tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Ioo b T := by
      intro z hz
      have hz' := hs hz
      exact ⟨hz'.1,hbt.trans_le hz'.2.1,hz'.2.2.trans_lt htT⟩
    obtain ⟨hpE,paths,v,hsol,_hcompat,hrep,huid⟩ := hpaths T
    refine ⟨L,hbT,rfl,hpE,paths,v,hsol,hrep,huid,?_,?_⟩
    · intro j
      obtain ⟨δ,hδ,hδT,hψzero,hpath⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_initial_zero_strip hn p.val (PParabolic.euclideanBall L)
        (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE b T hbT (j+1) a ha
        ψ hψc hψcompact hsL hba (paths j T hbT) (hsol j T hbT)
      exact ⟨δ,hδ,hδT,hψzero,hpath⟩
    · intro j L' hLL'
      have hTH : T ≤ H := by dsimp [H]; linarith [le_max_left T t₂]
      have hmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property (3*R₀) a b ha hTH
      have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 2 < L := by
        dsimp [L]
        linarith
      have hpEq : hpE = PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property := Subsingleton.elim _ _
      subst hpE
      have hc := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_zero_collar_extension hn p (3*R₀) L L' a b T hR hbT hL hLL'
        ((j+1 : ℕ) : ℝ) (Nat.cast_nonneg _) ψ hψc hba hsR (paths j T hbT) (hsol j T hbT)
      refine ⟨hc.1, ?_⟩
      change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
        (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hbT 0
        (fun x t s => ((j+1 : ℕ) : ℝ) * max (ψ (x,t.val) - max s 0) 0) _
      exact hc.2

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- A forced equation on a sufficiently large ball for each compact test
implies the whole-space equation for the same value and gradient. -/
private theorem remainder_forced_equation_from_ball_tests {n : ℕ} (p : PParabolic.Exponent)
    (b T : ℝ) (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hball : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (Set.univ : Set (PParabolic.Space n)) b T),
      ∃ L : ℝ, tsupport φ.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T ∧
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall L) b T u f G) :
    PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T u f G := by
  intro φ
  obtain ⟨L,hφL,hlocal⟩ := hball φ
  let φL : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) :=
    ⟨φ.val,φ.property.1,φ.property.2.1,hφL⟩
  have hsource (D : Set (PParabolic.Space n)) (hs : tsupport φ.val ⊆ PParabolic.spaceTimeCylinder D b T) :
      (∫ y, f y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * φ.val y ∂(volume.prod volume) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hs hm)),mul_zero]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G φ.property.2.2,
    hsource Set.univ φ.property.2.2]
  have he := hlocal φL
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G hφL, hsource (PParabolic.euclideanBall L) hφL] at he
  exact he

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement
open scoped Topology ENNReal

/-- The global zero extension has the extended path as its representative on
any larger ball, and hence inherits its literal forced equation there. -/
private theorem remainder_extended_penalty_path_forced_witness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (L L' b T : ℝ) (hbT : b < T) (hLL' : L ≤ L')
    (N : ℕ) (ψ u v : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
      hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ)
      (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
      (P.interior t : PParabolic.Space n → ℝ))
    (hident : ∀ z, z.2 ∈ Ioo b T → u z =
      (PParabolic.euclideanBall L).indicator (fun x => v (x,z.2)) z.1)
    (hpos : ∀ z, 0 ≤ u z) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall L'))
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hp
        (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')) z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hp
        (fun y => (N : ℝ)*max (ψ (y.1,y.2.val)-u (y.1,y.2.val)) 0) z d := by
  have hu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
      ((P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hrep] with t ht
    have hglobal : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), x ∈ PParabolic.euclideanBall L → v (x,t.val) = P.interior t x :=
      (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet).mp ht
    have hext : ((P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')] (PParabolic.euclideanBall L).indicator (P.interior t : PParabolic.Space n → ℝ) := by
      exact PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae (PParabolic.Analysis.isOpen_euclideanBall L)
        (removal_euclideanBall_subset hLL') (P.interior t)
    filter_upwards [ae_restrict_of_ae hglobal,hext] with x hx he
    rw [hident (x,t.val) ⟨t.property.1,t.property.2⟩,he]
    by_cases hxL : x ∈ PParabolic.euclideanBall L
    · simp only [indicator_of_mem hxL]
      exact hx hxL
    · simp [hxL]
  exact remainder_penalty_path_literal_forced_witness hn p (PParabolic.euclideanBall L')
    (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hp b T hbT N ψ u _ hP hu hpos

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_extended_balls {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d)) := by
  classical
  dsimp only
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall⟩ :=
    remainder_finite_penalty_master_construction hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,?_⟩
  intro T htT
  obtain ⟨L,hT,hLeq,hpE,paths,v,hsol,hrep,huid,hinit,hcollar⟩ := hall T htT
  refine ⟨L,hT,hLeq,hpE,paths,v,hsol,hrep,huid,hinit,?_⟩
  intro j L' hLL'
  obtain ⟨hzero,hP⟩ := hcollar j L' hLL'
  refine ⟨hzero,hP,?_⟩
  exact remainder_extended_penalty_path_forced_witness hn p.val hpE L L' b T hT hLL'
    (j+1) _ (u j) (v j) (paths j T hT) hP (hrep j T hT).2 (huid j)
    (fun z => (hubounds j z).1)

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- A full-energy path equation supplies a raw forced equation for its
specified measurable physical representative on the finite cylinder. -/
private theorem remainder_full_energy_raw_forced_representative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (u f : PParabolic.Space n × ℝ → ℝ) (M : ℝ)
    (hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun y => f (y.1,y.2.val)) z d)
    (hf : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hfbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f (y.1,y.2.val)| ≤ M)
    (hu : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hurep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ)) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder D b T) u G ∧
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T u f G := by
  obtain ⟨q,G,hraw,hshare,hjoint⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_raw_of_forced_fullEnergy
    hn p ho hb hp hbt P z d (fun y => f (y.1,y.2.val)) M hfull heq hf hfbound
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val) := by
    filter_upwards [hshare,hurep] with t hq hu'
    exact hq.1.trans hu'.symm
  have hqu : q =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] u :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hraw.value_memLp.aestronglyMeasurable
      hu (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsections)
  have hrawU := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hraw) hqu EventuallyEq.rfl)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hcar := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hrawU)).open_carriers
  have hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder D b T) u G :=
    PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy (by rw [← hμ]; exact hrawU.value_memLp.aestronglyMeasurable) hcar.2
  refine ⟨G,hE,?_⟩
  intro φ
  calc
    _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p q G φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      apply integral_congr_ae
      filter_upwards [hqu] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
    _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f (y.1,y.2.val) * φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hjoint φ
    _ = _ := by
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T (fun y => f y * φ.val y)

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal

/-- A coherent zero extension represents the same extended energy path
on every larger ball. -/
private theorem remainder_zero_extension_representative {n : ℕ}
    (L L' b T : ℝ) (hLL' : L ≤ L') (u v : PParabolic.Space n × ℝ → ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
      (P.interior t : PParabolic.Space n → ℝ))
    (hident : ∀ z, z.2 ∈ Ioo b T → u z =
      (PParabolic.euclideanBall L).indicator (fun x => v (x,z.2)) z.1) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
      ((P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ) := by
  filter_upwards [hrep] with t ht
  have hglobal : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), x ∈ PParabolic.euclideanBall L → v (x,t.val) = P.interior t x :=
    (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet).mp ht
  have hext : ((P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
      (removal_euclideanBall_subset hLL')).interior t : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')] (PParabolic.euclideanBall L).indicator (P.interior t : PParabolic.Space n → ℝ) := by
    exact PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae (PParabolic.Analysis.isOpen_euclideanBall L)
      (removal_euclideanBall_subset hLL') (P.interior t)
  filter_upwards [ae_restrict_of_ae hglobal,hext] with x hx he
  rw [hident (x,t.val) ⟨t.property.1,t.property.2⟩,he]
  by_cases hxL : x ∈ PParabolic.euclideanBall L
  · simp only [indicator_of_mem hxL]
    exact hx hxL
  · simp [hxL]

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_raw_balls {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall⟩ :=
    remainder_finite_penalty_master_extended_balls hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,?_⟩
  intro T htT
  obtain ⟨L,hT,hLeq,hpE,paths,v,hsol,hrep,huid,hinit,hcollar⟩ := hall T htT
  refine ⟨L,hT,hLeq,hpE,paths,v,hsol,hrep,huid,hinit,?_⟩
  intro j L' hLL'
  obtain ⟨hzero,hP,z,d,hfull,heq⟩ := hcollar j L' hLL'
  refine ⟨hzero,hP,z,d,hfull,heq,?_⟩
  let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0
  have hfm : AEStronglyMeasurable f (volume.prod volume) := (hsource j).1
  have hcm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T ≤ volume.prod volume := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hfST : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L') b T) := by
    change AEStronglyMeasurable (f ∘ (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := T))) _
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    exact hfm.mono_measure hcm
  have hfbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L') b T,
      |f (y.1,y.2.val)| ≤ ((j+1 : ℕ) : ℝ)*h := by
    apply Eventually.of_forall
    intro y
    rw [abs_of_nonneg ((hsource j).2.2 (y.1,y.2.val)).1]
    exact ((hsource j).2.2 (y.1,y.2.val)).2
  have hu : AEStronglyMeasurable (u j) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T) := by
    apply (hmeas j).mono_measure
    simpa only [Measure.volume_eq_prod] using hcm
  have hurep := remainder_zero_extension_representative L L' b T hLL' (u j) (v j)
    (paths j T hT) (hrep j T hT).2 (huid j)
  exact remainder_full_energy_raw_forced_representative hn p.val (PParabolic.euclideanBall L')
    (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE b T hT _ z d (u j) f
    (((j+1 : ℕ) : ℝ)*h) hfull heq hfST hfbound hu hurep

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Locally available raw-energy witnesses for one measurable function glue
to one physical gradient on an open set. -/
private theorem remainder_raw_gradient_from_local_cover {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hcover : ∀ (D : Set (PParabolic.Space n)), IsOpen D → ∀ a c : ℝ, a < c →
      IsCompact (closure (PParabolic.spaceTimeCylinder D a c)) → closure (PParabolic.spaceTimeCylinder D a c) ⊆ Ω →
      ∃ (Q : Set (PParabolic.Space n × ℝ)) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        closure (PParabolic.spaceTimeCylinder D a c) ⊆ Q ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q u H) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω u G ∧
      ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q → Q ⊆ Ω →
        ∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q u H → G =ᵐ[volume.restrict Q] H := by
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u := by
    refine ⟨hu,?_⟩
    intro D hD a c hac hc hsub
    obtain ⟨Q,H,hQ,hraw⟩ := hcover D hD a c hac hc hsub
    exact hraw.localBochnerSobolev.2 D hD a c hac hc hQ
  obtain ⟨G,hGm,hGE,_hi,_huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩ u hlocal
  have hGcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G := by
    refine ⟨hGm,?_⟩
    intro D hD a c hac hc hsub
    exact (hGE D hD a c hac hc hsub).1
  refine ⟨G,PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu hGcoh,?_⟩
  intro Q hQ hQΩ H hH
  have hlocalQ : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q u := by
    refine ⟨hu.mono_measure (Measure.restrict_mono hQΩ le_rfl),?_⟩
    intro D hD a c hac hc hsub
    exact hlocal.2 D hD a c hac hc (hsub.trans hQΩ)
  obtain ⟨K,_hKm,_hKE,_hKi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hQ u hlocalQ
  have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u G := by
    refine ⟨hGm.mono_measure (Measure.restrict_mono hQΩ le_rfl),?_⟩
    intro D hD a c hac hc hsub
    exact (hGE D hD a c hac hc (hsub.trans hQΩ)).1
  have hHcoh := hH.coherent
  exact ((huniq G hGQ.1 hGQ.2).1).symm.trans ((huniq H hHcoh.1 hHcoh.2).1)

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Larger-ball raw witnesses glue to one gradient on the full future
half-space and retain each of the ball equations. -/
private theorem remainder_future_gradient_from_expanding_balls {n : ℕ} (p : PParabolic.Exponent)
    (b t₂ : ℝ) (u f : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u volume)
    (hballs : ∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) u H ∧
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall L') b T u f H) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) u G ∧
      ∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall L') b T u f G := by
  let Ω : Set (PParabolic.Space n × ℝ) := (univ : Set (PParabolic.Space n)) ×ˢ Ioi b
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioi
  have hΩm : AEStronglyMeasurable u (volume.restrict Ω) := hu.mono_measure Measure.restrict_le_self
  have hcover : ∀ (D : Set (PParabolic.Space n)), IsOpen D → ∀ a c : ℝ, a < c →
      IsCompact (closure (PParabolic.spaceTimeCylinder D a c)) → closure (PParabolic.spaceTimeCylinder D a c) ⊆ Ω →
      ∃ (Q : Set (PParabolic.Space n × ℝ)) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        closure (PParabolic.spaceTimeCylinder D a c) ⊆ Q ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q u H := by
    intro D _hD a c hac hc hsub
    have hlen : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
      have hspace : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
      exact hspace.comp continuous_fst
    obtain ⟨B,hB⟩ := hc.bddAbove_image hlen.continuousOn
    let T := max c t₂ + 1
    have ht₂T : t₂ < T := by dsimp [T]; linarith [le_max_right c t₂]
    have hcT : c < T := by dsimp [T]; linarith [le_max_left c t₂]
    obtain ⟨L,hL⟩ := hballs T ht₂T
    let L' := max L (B+1)
    have hLL' : L ≤ L' := le_max_left _ _
    obtain ⟨H,hH,_he⟩ := hL L' hLL'
    refine ⟨PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T,H,?_,hH⟩
    intro y hy
    have hyb := (hsub hy).2
    have hyB : PParabolic.spatialLength y.1 ≤ B := hB ⟨y,hy,rfl⟩
    have hyc : y.2 ≤ c := by
      have he : closure (PParabolic.spaceTimeCylinder D a c) = closure D ×ˢ Icc a c := by
        rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hac.ne]
      rw [he] at hy
      exact hy.2.2
    exact ⟨by change PParabolic.spatialLength y.1 < L'; dsimp [L']; linarith [le_max_right L (B+1)],
      hyb,hyc.trans_lt hcT⟩
  obtain ⟨G,hG,huniq⟩ := remainder_raw_gradient_from_local_cover p Ω hΩ u hΩm hcover
  refine ⟨G,hG,?_⟩
  intro T ht₂T
  obtain ⟨L,hL⟩ := hballs T ht₂T
  refine ⟨L,?_⟩
  intro L' hLL'
  obtain ⟨H,hH,he⟩ := hL L' hLL'
  have hQ : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T) := (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
  have hQΩ : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T ⊆ Ω := fun _ hy => ⟨trivial,hy.2.1⟩
  have hGH := huniq (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) hQ hQΩ H hH
  intro φ
  have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val := by
    have hGH' : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T] H := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,← Measure.volume_eq_prod] using hGH
    filter_upwards [hGH'] with y hy
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
  exact (integral_congr_ae hpair).trans (he φ)

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_future_gradient {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        ∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall⟩ :=
    remainder_finite_penalty_master_raw_balls hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,?_⟩
  intro j
  apply remainder_future_gradient_from_expanding_balls p.val b t₂ (u j)
    (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) (hmeas j)
  intro T htT
  obtain ⟨L,_hT,_hLeq,_hpE,_paths,_v,_hsol,_hrep,_huid,_hinit,hcollar⟩ := hall T htT
  refine ⟨L,?_⟩
  intro L' hLL'
  obtain ⟨_hzero,_hP,_z,_d,_hfull,_heq,G,hraw,he⟩ := hcollar j L' hLL'
  exact ⟨G,hraw,he⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Initial zero path values imply zero almost everywhere on the whole
space, using the same spatial zero extension. -/
private theorem remainder_penalty_initial_global_sections {n : ℕ}
    (R b T δ : ℝ) (u v : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P.interior t : PParabolic.Space n → ℝ))
    (hident : ∀ z, z.2 ∈ Ioo b T → u z =
      (PParabolic.euclideanBall R).indicator (fun x => v (x,z.2)) z.1)
    (hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → P t = 0) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ≤ b+2*δ →
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u (x,t.val) = 0 := by
  have hlocal := remainder_penalty_initial_representative_ae R b T δ u v P hrep hident hzero
  filter_upwards [hlocal] with t ht
  intro htime
  have hinside : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), x ∈ PParabolic.euclideanBall R → u (x,t.val) = 0 :=
    (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet).mp (ht htime)
  filter_upwards [hinside] with x hx
  by_cases hxR : x ∈ PParabolic.euclideanBall R
  · exact hx hxR
  · rw [hident (x,t.val) ⟨t.property.1,t.property.2⟩,indicator_of_notMem hxR]

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_future_and_initial {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        ∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture⟩ :=
    remainder_finite_penalty_master_future_gradient hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,hfuture,?_⟩
  intro j
  have htT : t₂ < t₂+1 := by linarith
  obtain ⟨L,hT,_hLeq,_hpE,paths,v,_hsol,hrep,huid,hinit,_hcollar⟩ := hall (t₂+1) htT
  obtain ⟨δ,hδ,hδT,hψzero,hpath⟩ := hinit j
  refine ⟨δ,hδ,hδT,?_,?_⟩
  · intro x t htime
    have hψ := hψzero x t htime
    rw [hψ,max_eq_right (sub_nonpos.mpr (hubounds j (x,t)).1),mul_zero]
  · exact remainder_penalty_initial_global_sections L b (t₂+1) δ (u j) (v j) (paths j (t₂+1) hT)
      (hrep j (t₂+1) hT).2 (huid j) hpath

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Compact tests let consistent larger-ball equations act on the entire
space over each future horizon. -/
private theorem remainder_future_whole_space_equations {n : ℕ} (p : PParabolic.Exponent)
    (b t₂ : ℝ) (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hballs : ∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall L') b T u f G) :
    ∀ T : ℝ, t₂ < T → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T u f G := by
  intro T ht₂T
  obtain ⟨L,hL⟩ := hballs T ht₂T
  apply remainder_forced_equation_from_ball_tests p b T u f G
  intro φ
  have hlen : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
    have hspace : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hspace.comp continuous_fst
  obtain ⟨B,hB⟩ := φ.property.2.1.bddAbove_image hlen.continuousOn
  let L' := max L (B+1)
  have hLL' : L ≤ L' := le_max_left _ _
  refine ⟨L',?_,hL L' hLL'⟩
  intro y hy
  have hyB : PParabolic.spatialLength y.1 ≤ B := hB ⟨y,hy,rfl⟩
  have hyt := φ.property.2.2 hy
  exact ⟨by change PParabolic.spatialLength y.1 < L'; dsimp [L']; linarith [le_max_right L (B+1)],hyt.2⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_future_whole_space {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial⟩ :=
    remainder_finite_penalty_master_future_and_initial hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,?_,hinitial⟩
  intro j
  obtain ⟨G,hraw,hballs⟩ := hfuture j
  exact ⟨G,hraw,hballs,remainder_future_whole_space_equations p.val b t₂ (u j)
    (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G hballs⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Future equations on an unbounded sequence of horizons give the equation
on every later whole-space time window. -/
private theorem remainder_future_whole_space_all_windows {n : ℕ} (p : PParabolic.Exponent)
    (b t₂ : ℝ) (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfuture : ∀ T : ℝ, t₂ < T → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T u f G) :
    ∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a c u f G := by
  intro a c hba
  let T := max c t₂ + 1
  have ht₂T : t₂ < T := by dsimp [T]; linarith [le_max_right c t₂]
  have hcT : c ≤ T := by dsimp [T]; linarith [le_max_left c t₂]
  exact (hfuture T ht₂T).restrict (subset_univ _) hba hcT

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_later_windows {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial⟩ :=
    remainder_finite_penalty_master_future_whole_space hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,?_,hinitial⟩
  intro j
  obtain ⟨G,hraw,hballs,hwhole⟩ := hfuture j
  exact ⟨G,hraw,hballs,hwhole,remainder_future_whole_space_all_windows p.val b t₂ (u j)
    (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G hwhole⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- A raw physical gradient vanishes on a compact set on which its value
is almost everywhere zero. -/
private theorem remainder_raw_gradient_zero_on_ae_zero_compact {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω u G)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu : ∀ᵐ y ∂volume.restrict K, u y = 0) :
    ∀ᵐ y ∂volume.restrict K, G y = 0 := by
  have hlevel := hraw.gradient_zero_on_level_compact hΩ K hK hKΩ 0
  filter_upwards [hu,hlevel] with y hy hz
  exact hz hy

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Almost-everywhere zero time sections give zero on every compact subset
of the corresponding initial strip. -/
private theorem remainder_initial_sections_zero_on_compact {n : ℕ}
    (b c T : ℝ) (hcT : c ≤ T) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u volume)
    (hzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ≤ c → ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u (x,t.val) = 0)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKstrip : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b c) :
    ∀ᵐ y ∂volume.restrict K, u y = 0 := by
  let S : Set (PParabolic.Space n × ℝ) := (univ : Set (PParabolic.Space n)) ×ˢ Iic c
  let w : PParabolic.Space n × ℝ → ℝ := S.indicator u
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iic
  have hw : AEStronglyMeasurable w volume := hu.indicator hS
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), w (x,t.val) = 0 := by
    filter_upwards [hzero] with t ht
    by_cases htc : t.val ≤ c
    · filter_upwards [ht htc] with x hx
      simpa [w,S,htc] using hx
    · exact Eventually.of_forall (fun x => by simp [w,S,htc])
  have hμ : (volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo b T)) =
      volume.restrict (PParabolic.spaceTimeCylinder (Set.univ : Set (PParabolic.Space n)) b T) := by
    change (volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo b T)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hwμ : AEStronglyMeasurable w
      ((volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo b T))) := by
    rw [hμ]
    exact hw.mono_measure Measure.restrict_le_self
  have hprod : w =ᵐ[(volume : Measure (PParabolic.Space n)).prod (volume.restrict (Ioo b T))] (0 : PParabolic.Space n × ℝ → ℝ) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hwμ aestronglyMeasurable_const
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsections)
  rw [hμ] at hprod
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (Set.univ : Set (PParabolic.Space n)) b T := by
    intro y hy
    have hh := hKstrip hy
    exact ⟨trivial,hh.2.1,hh.2.2.trans_le hcT⟩
  have hprodK := hprod.filter_mono (ae_mono (Measure.restrict_mono hKQ le_rfl))
  filter_upwards [hprodK,ae_restrict_mem hK.isClosed.measurableSet] with y hy hyK
  have hyc := (hKstrip hyK).2.2.le
  simpa [w,S,hyc] using hy

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_initial_gradient_zero {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial⟩ :=
    remainder_finite_penalty_master_later_windows hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,hfuture,hinitial,?_⟩
  intro j
  obtain ⟨G,hraw,_hballs,_hwhole,hlater⟩ := hfuture j
  obtain ⟨δ,hδ,hδT,_hfzero,hsections⟩ := hinitial j
  refine ⟨G,δ,hδ,hraw,hlater,?_⟩
  intro K hK hKstrip
  have huK := remainder_initial_sections_zero_on_compact b (b+2*δ) (t₂+1) hδT.le
    (u j) (hmeas j) hsections K hK hKstrip
  have hKΩ : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b := by
    intro y hy
    exact ⟨trivial,(hKstrip hy).2.1⟩
  have hGK := remainder_raw_gradient_zero_on_ae_zero_compact p.val
    ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (isOpen_univ.prod isOpen_Ioi)
    (u j) G hraw K hK hKΩ huK
  filter_upwards [huK,hGK] with y hy hz
  exact ⟨hy,hz⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology ENNReal

/-- Compact-subset almost-everywhere statements exhaust the whole open
initial strip. -/
private theorem remainder_initial_strip_ae_from_compacts {n : ℕ}
    (b δ : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hK : ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
      K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
      ∀ᵐ y ∂volume.restrict K, u y = 0 ∧ G y = 0) :
    ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)),
      u y = 0 ∧ G y = 0 := by
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
    Metric.closedBall (0 : PParabolic.Space n × ℝ) ((k : ℝ)+1) ∩
      ((univ : Set (PParabolic.Space n)) ×ˢ Icc (b+1/((k : ℝ)+1)) (b+2*δ-1/((k : ℝ)+1)))
  have hcompact (k : ℕ) : IsCompact (K k) := by
    apply (isCompact_closedBall (0 : PParabolic.Space n × ℝ) ((k : ℝ)+1)).inter_right
    exact isClosed_univ.prod isClosed_Icc
  have hsub (k : ℕ) : K k ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) := by
    intro y hy
    have hden : 0 < (k : ℝ)+1 := by positivity
    have hpos : 0 < 1/((k : ℝ)+1) := one_div_pos.mpr hden
    exact ⟨trivial,by linarith [hy.2.2.1],by linarith [hy.2.2.2]⟩
  have hcover : (⋃ k, K k) = (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨k,hyk⟩ := mem_iUnion.mp hy
      exact hsub k hyk
    · intro y hy
      have heps : 0 < min (y.2-b) (b+2*δ-y.2) := lt_min (sub_pos.mpr hy.2.1) (sub_pos.mpr hy.2.2)
      obtain ⟨i,hi⟩ := exists_nat_one_div_lt heps
      obtain ⟨j,hj⟩ := exists_nat_gt (dist y (0 : PParabolic.Space n × ℝ))
      let k := max i j
      have hik : (i : ℝ)+1 ≤ (k : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (le_max_left i j)
      have hrec : 1/((k : ℝ)+1) ≤ 1/((i : ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) hik
      have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right i j
      apply mem_iUnion.mpr
      refine ⟨k,?_,trivial,?_,?_⟩
      · apply Metric.mem_closedBall.mpr
        linarith
      · have hi' : 1/((i : ℝ)+1) < y.2-b := hi.trans_le (min_le_left _ _)
        linarith
      · have hi' : 1/((i : ℝ)+1) < b+2*δ-y.2 := hi.trans_le (min_le_right _ _)
        linarith
  rw [← hcover,ae_restrict_iUnion_iff]
  intro k
  exact hK (K k) (hcompact k) (hsub k)

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_initial_strip_zero {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero⟩ :=
    remainder_finite_penalty_master_initial_gradient_zero hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,?_⟩
  intro j
  obtain ⟨G,δ,hδ,hraw,heq,hK⟩ := hcompactzero j
  exact ⟨G,δ,hδ,hraw,heq,remainder_initial_strip_ae_from_compacts b δ (u j) G hK⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Zero-extending the future physical gradient gives a globally measurable
field which agrees on the future and vanishes with the value on the past
and the initial zero strip. -/
private theorem remainder_initial_zero_extended_gradient {n : ℕ}
    (b δ : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : AEStronglyMeasurable G (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)))
    (huzero : ∀ y, y.2 ≤ b → u y = 0)
    (hstrip : ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)),
      u y = 0 ∧ G y = 0) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable H volume ∧
      EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
      ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)),
        u y = 0 ∧ H y = 0 := by
  let Ω : Set (PParabolic.Space n × ℝ) := (univ : Set (PParabolic.Space n)) ×ˢ Ioi b
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := Ω.indicator G
  have hΩ : MeasurableSet Ω := MeasurableSet.univ.prod measurableSet_Ioi
  have hH : AEStronglyMeasurable H volume := (aestronglyMeasurable_indicator_iff hΩ).2 hG
  have heq : EqOn H G Ω := fun y hy => indicator_of_mem hy G
  have hstripGlobal := (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)).mp hstrip
  refine ⟨H,hH,heq,?_⟩
  filter_upwards [ae_restrict_of_ae hstripGlobal,
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Iio)] with y hy hyT
  by_cases htime : y.2 ≤ b
  · exact ⟨huzero y htime,indicator_of_notMem (by simpa [Ω] using not_lt_of_ge htime) G⟩
  · have hb : b < y.2 := lt_of_not_ge htime
    have hzero := hy ⟨trivial,hb,hyT.2⟩
    refine ⟨hzero.1,?_⟩
    change Ω.indicator G y = 0
    rw [indicator_of_mem (show y ∈ Ω from ⟨trivial,hb⟩)]
    exact hzero.2

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_zero_extended_gradient {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) := by
  classical
  dsimp only
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip⟩ :=
    remainder_finite_penalty_master_initial_strip_zero hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,?_⟩
  intro j
  obtain ⟨G,δ,hδ,hraw,heq,hstripj⟩ := hstrip j
  obtain ⟨H,hHm,hHG,hzero⟩ := remainder_initial_zero_extended_gradient b δ (u j) G hraw.2.1 (huzero j) hstripj
  exact ⟨G,H,δ,hδ,hraw,heq,hHm,hHG,hzero⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Replacing a future gradient by an equal field preserves raw energy and
the forced equation on every future window. -/
private theorem remainder_future_gradient_replacement {n : ℕ} (p : PParabolic.Exponent)
    (b : ℝ) (u f : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) u G)
    (heq : EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b))
    (hforced : ∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a c u f G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) u H ∧
    ∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a c u f H := by
  let Ω : Set (PParabolic.Space n × ℝ) := (univ : Set (PParabolic.Space n)) ×ˢ Ioi b
  have hΩ : MeasurableSet Ω := MeasurableSet.univ.prod measurableSet_Ioi
  have hGH : G =ᵐ[volume.restrict Ω] H := by
    filter_upwards [ae_restrict_mem hΩ] with y hy
    exact (heq hy).symm
  constructor
  · refine ⟨hraw.1,hraw.2.1.congr hGH,?_⟩
    intro D hD hDc a c hac hDΩ
    have hC : PParabolic.spaceTimeCylinder D a c ⊆ Ω := by
      intro y hy
      exact hDΩ ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict Ω := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact Measure.restrict_mono hC le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hraw.2.2 D hD hDc a c hac hDΩ)) EventuallyEq.rfl
      (hGH.filter_mono (ae_mono hm)))
  · intro a c hba φ
    have hC : PParabolic.spaceTimeCylinder (Set.univ : Set (PParabolic.Space n)) a c ⊆ Ω := fun _ hy => ⟨trivial,hba.trans_lt hy.2.1⟩
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a c ≤ volume.restrict Ω := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact Measure.restrict_mono hC le_rfl
    have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ a c]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val := by
      filter_upwards [hGH.filter_mono (ae_mono hm)] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
    exact (integral_congr_ae hpair).trans (hforced a c hba φ)

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_extended_future_equations {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext⟩ :=
    remainder_finite_penalty_master_zero_extended_gradient hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,?_⟩
  intro j
  obtain ⟨G,H,δ,hδ,hraw,heq,hHm,hHG,hzero⟩ := hext j
  obtain ⟨hrawH,heqH⟩ := remainder_future_gradient_replacement p.val b (u j)
    (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G H hraw hHG heq
  exact ⟨H,δ,hδ,hHm,hrawH,heqH,hzero⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_initial_zero_data {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater⟩ :=
    remainder_finite_penalty_master_extended_future_equations hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,?_⟩
  intro j
  obtain ⟨H,δ₁,hδ₁,hHm,hraw,heq,hzero⟩ := hlater j
  obtain ⟨δ₂,hδ₂,_hδ₂T,hfzero,_hsections⟩ := hinitial j
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hd₁ : δ ≤ δ₁ := min_le_left _ _
  have hd₂ : δ ≤ δ₂ := min_le_right _ _
  have hsub : (univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ) ⊆
      (univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ₁) := by
    intro y hy
    have hyt : y.2 < b+2*δ := hy.2
    exact ⟨trivial,lt_of_lt_of_le hyt (by linarith [hd₁])⟩
  refine ⟨H,δ,hδ,hHm,hraw,heq,hzero.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),?_⟩
  intro y htime
  by_cases hyb : y.2 ≤ b
  · have hnot : y ∉ tsupport ψ := by
      intro hy
      have hy' := hs hy
      linarith [hy'.2.1]
    have hψ := image_eq_zero_of_notMem_tsupport hnot
    change ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0
    rw [hψ,max_eq_right (sub_nonpos.mpr (hubounds j y).1),mul_zero]
  · have hIcc : y.2 ∈ Icc b (b+2*δ₂) := ⟨(lt_of_not_ge hyb).le,by linarith⟩
    exact hfzero y.1 y.2 hIcc

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement
open scoped Topology ENNReal

/-- Zero almost everywhere gives the literal raw energy on an open set. -/
private theorem remainder_raw_energy_of_ae_zero {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hz : ∀ᵐ y ∂volume.restrict Ω, u y = 0 ∧ G y = 0) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω u G := by
  have hu : u =ᵐ[volume.restrict Ω] (fun _ => 0) := hz.mono fun _ h => h.1
  have hG : G =ᵐ[volume.restrict Ω] (fun _ => 0) := hz.mono fun _ h => h.2
  refine ⟨(aestronglyMeasurable_const.congr hu.symm),
    (aestronglyMeasurable_const.congr hG.symm), ?_⟩
  intro D hD hDc a c hac hsub
  have hc : PParabolic.spaceTimeCylinder D a c ⊆ Ω := by
    intro y hy
    exact hsub ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict Ω := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hc le_rfl
  have hzu : (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c] u :=
    (hu.filter_mono (ae_mono hm)).symm
  have hzG : (fun _ : PParabolic.Space n × ℝ => (0 : PParabolic.HilbertVec n)) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c] G :=
    (hG.filter_mono (ae_mono hm)).symm
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c (fun _ => 0) (fun _ => 0) := by
    refine ⟨MemLp.zero, MemLp.zero, ?_⟩
    filter_upwards with t
    intro i φ hφ hcompact hsupport
    simp [PiLp.zero_apply]
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) hzu hzG)

/-- The literal equation is valid on every cylinder on which all data vanish. -/
private theorem remainder_forced_equation_of_ae_zero {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a c : ℝ) (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hz : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, u y = 0 ∧ G y = 0 ∧ f y = 0) :
    PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D a c u f G := by
  intro φ
  have hleft : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c]
      (fun _ => 0) := by
    filter_upwards [hz] with y hy
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy.1, hy.2.1]
  have hright : (fun y => f y * φ.val y) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c]
      (fun _ => 0) := by
    filter_upwards [hz] with y hy
    simp [hy.2.2]
  rw [integral_congr_ae hleft, integral_congr_ae hright]


/-- The zero prehistory supplies both raw energy and every earlier-window equation. -/
private theorem remainder_initial_zero_raw_data {n : ℕ} (p : PParabolic.Exponent)
    (t₀ : ℝ) (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hz : ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio t₀),
      u y = 0 ∧ G y = 0)
    (hf : ∀ y, y.2 < t₀ → f y = 0) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((univ : Set (PParabolic.Space n)) ×ˢ Iio t₀) u G ∧
    ∀ a c : ℝ, c ≤ t₀ → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a c u f G := by
  refine ⟨remainder_raw_energy_of_ae_zero p _ _ _ hz, ?_⟩
  intro a c hc
  apply remainder_forced_equation_of_ae_zero
  have hsub : PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c ⊆
      (univ : Set (PParabolic.Space n)) ×ˢ Iio t₀ := by
    intro y hy
    exact ⟨trivial,hy.2.2.trans_le hc⟩
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (univ : Set (PParabolic.Space n)) a c ≤
      volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio t₀) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hsub le_rfl
  have hy : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (univ : Set (PParabolic.Space n)) a c,
      y ∈ PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a c := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)
  filter_upwards [hz.filter_mono (ae_mono hm),hy] with y hzy hmem
  exact ⟨hzy.1,hzy.2,hf y (hmem.2.2.trans_le hc)⟩


/-- For the actual coherent penalties, the past raw equation and future raw
energy are witnessed by the same zero-extended gradient. -/
private theorem remainder_finite_penalty_initial_past_and_future {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
      ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
        (∀ T : ℝ, ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
            (PParabolic.euclideanBall (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val
              (3*R₀) (if I.Nonempty then h else 0) b (max T t₂ + 1) + 3)).indicator
              (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder
                (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val
                  (3*R₀) (if I.Nonempty then h else 0) b (max T t₂ + 1) + 3) b)
                ψ (x,z.2)).toReal) z.1) ∧
        (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)) (u j) G ∧
          ∀ a c : ℝ, c ≤ b+2*δ → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,_hubounds,_huzero,_hmeas,_hsource,
    hpaths,hpin,_hconv,_hall,_hfuture,_hinitial,_hcompactzero,_hstrip,_hext,_hlater,hfinal⟩ :=
    remainder_finite_penalty_master_initial_zero_data hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hpaths,hpin,?_⟩
  intro j
  obtain ⟨G,δ,hδ,_hGm,hfuture,heq,hzero,hf⟩ := hfinal j
  obtain ⟨hpast,heqpast⟩ := remainder_initial_zero_raw_data p.val (b+2*δ)
    (u j) (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G hzero
    (fun y hy => hf y hy.le)
  exact ⟨G,δ,hδ,hfuture,heq,hpast,heqpast⟩


end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- The source-mass and order estimates for any of the original coherent
penalty sequences, identified with the complete-source construction. -/
private theorem remainder_coherent_sequence_complete_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (hbt : b < t₁) (htt : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hzero : ∀ j z, z.2 ≤ b → u j z = 0)
    (hpaths : ∀ T : ℝ,
      let H := max T t₂ + 1
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
      ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
          (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        ∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) :
    (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
    (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ tsupport ψ) ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0)) ≤ C) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
          ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal)) := by
  obtain ⟨_U,_hUz,_hpin,_hE9,_hpen,_hlocal,_henergy,_hconvH,v,hvz,hvp,_hconv,_hballs,
    _hpos,horder,_hle,_hreact,_hs,hts,C,hC,_hsum,hmass,hG,_hballEnergy⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_potential_complete_source hn p R a b t₁ t₂ hR hbt htt ψ hψ hψb hψs
  let L : ℝ → ℝ := fun T => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
  have huv : u = v := by
    apply remainder_coherent_penalty_sequences_agree hn p.val b a ha ψ hψ hψb L u v hzero hvz
    intro w hw T
    rcases hw with rfl | rfl
    · exact hpaths T
    · obtain ⟨hpE,paths,q,hsol,_hcompat,hrep,hident⟩ := hvp T
      exact ⟨hpE,paths,q,hsol,hrep,hident⟩
  subst v
  refine ⟨horder,hts,C,hC,hmass,?_⟩
  intro j
  obtain ⟨G,hcoh,hbound,_hsum⟩ := hG j
  exact ⟨G,hcoh,hbound⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Replacement
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_complete_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ tsupport ψ) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal)) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨hc,_hcompact,hb,_hdom,hempty,_b,_t₁,_t₂,_hbt,_ht,_hend,_hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψi F hdata
  have hba : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z
    by_cases hi : I.Nonempty
    · have hae : a = h := by simp only [a,if_pos hi]
      rw [hae]
      exact hb z
    · have hz : ψ = 0 := hempty (Finset.not_nonempty_iff_eq_empty.mp hi)
      simp [a,hi,hz]
  have ha : 0 ≤ a := by dsimp [a]; split <;> positivity
  have hR : 0 < 3*R₀ := by positivity
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal⟩ :=
    remainder_finite_penalty_master_initial_zero_data hn p R₀ h hR₀ hh I s ψi F hdata
  have hp : ∀ T : ℝ,
      let H := max T t₂ + 1
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
      ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
          (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        ∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1 := by
    intro T
    obtain ⟨hpE,paths,v,hsol,_hcompat,hrep,hident,_hfull⟩ := hpaths T
    exact ⟨hpE,paths,v,hsol,hrep,hident⟩
  obtain ⟨horder,hts,C,hC,hmass,hG⟩ :=
    remainder_coherent_sequence_complete_source hn p (3*R₀) a b t₁ t₂ hR ha hbt ht ψ hc hba hs u huzero hp
  exact ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG⟩

end Wiener.Necessity

open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Extending both fields by zero below the left end preserves raw spatial
energy on a larger time interval. -/
private theorem time_indicator_raw_energy {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b c : ℝ) (hab : a < b)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u G) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c (((univ : Set (PParabolic.Space n)) ×ˢ Ioi b).indicator u)
      (((univ : Set (PParabolic.Space n)) ×ˢ Ioi b).indicator G) := by
  let S : Set (PParabolic.Space n × ℝ) := (univ : Set (PParabolic.Space n)) ×ˢ Ioi b
  have hSm : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hmeasure : (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c).restrict S = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,Measure.prod_restrict,
      Measure.restrict_restrict hSm]
    congr 1
    ext y
    simp only [S,mem_inter_iff,mem_prod,mem_univ,mem_Ioo,mem_Ioi,true_and]
    constructor
    · rintro ⟨hb,hD,ha,hc⟩
      exact ⟨hD,hb,hc⟩
    · rintro ⟨hD,hb,hc⟩
      exact ⟨hb,hD,hab.trans hb,hc⟩
  refine ⟨?_,?_,?_⟩
  · apply (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2
    rw [hmeasure]
    exact hE.value_memLp
  · apply (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2
    rw [hmeasure]
    exact hE.gradient_memLp
  · have hgrad := (ae_restrict_iff' measurableSet_Ioo).mp hE.weakGradient
    filter_upwards [ae_restrict_of_ae hgrad,ae_restrict_mem measurableSet_Ioo] with t ht htc
    by_cases hbt : b < t
    · have h := ht ⟨hbt,htc.2⟩
      have hu : (fun x => S.indicator u (x,t)) = fun x => u (x,t) := by
        funext x
        exact indicator_of_mem (show (x,t) ∈ S from ⟨trivial,hbt⟩) _
      have hg : (fun x i => S.indicator G (x,t) i) = fun x i => G (x,t) i := by
        funext x i
        rw [indicator_of_mem (show (x,t) ∈ S from ⟨trivial,hbt⟩)]
      rw [hu,hg]
      exact h
    · have hz : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
        intro i φ hφ hcompact hsupport
        simp only [zero_mul, integral_zero, neg_zero]
      have hu : (fun x => S.indicator u (x,t)) = fun _ => 0 := by
        funext x
        exact indicator_of_notMem (show (x,t) ∉ S from fun h => hbt h.2) _
      have hg : (fun x i => S.indicator G (x,t) i) = fun _ _ => 0 := by
        funext x i
        rw [indicator_of_notMem (show (x,t) ∉ S from fun h => hbt h.2)]
        rfl
      rw [hu,hg]
      exact hz

/-- A jointly a.e.-zero pair has raw energy on any open set. -/
private theorem raw_energy_on_ae_zero {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hz : ∀ᵐ y ∂volume.restrict Ω, u y = 0 ∧ G y = 0) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω u G := by
  have hu : u =ᵐ[volume.restrict Ω] (fun _ => 0) := hz.mono fun _ h => h.1
  have hG : G =ᵐ[volume.restrict Ω] (fun _ => 0) := hz.mono fun _ h => h.2
  refine ⟨aestronglyMeasurable_const.congr hu.symm,
    aestronglyMeasurable_const.congr hG.symm, ?_⟩
  intro D hD hDc a c hac hsub
  have hc : PParabolic.spaceTimeCylinder D a c ⊆ Ω := by
    intro y hy
    exact hsub ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict Ω := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hc le_rfl
  have hzu : (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c] u :=
    (hu.filter_mono (ae_mono hm)).symm
  have hzG : (fun _ : PParabolic.Space n × ℝ => (0 : PParabolic.HilbertVec n)) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c] G :=
    (hG.filter_mono (ae_mono hm)).symm
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c (fun _ => 0) (fun _ => 0) := by
    refine ⟨MemLp.zero, MemLp.zero, ?_⟩
    filter_upwards with t
    intro i φ hφ hcompact hsupport
    simp [PiLp.zero_apply]
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) hzu hzG)

/-- Raw energy extends across an initial zero strip. The pair is the actual
zero extension; no temporal trace is used. -/
private theorem raw_energy_time_glue_of_zero_strip {n : ℕ} (p : PParabolic.Exponent)
    (b c : ℝ) (hbc : b < c) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : AEStronglyMeasurable u volume)
    (hG : AEStronglyMeasurable G volume)
    (hfuture : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) u G)
    (hzero : ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio c),
      u y = 0 ∧ G y = 0) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ u G := by
  have hzeroGlobal := (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Iio)).mp hzero
  refine ⟨by simpa using hu,by simpa using hG,?_⟩
  intro D hD hDc a d had _hsub
  by_cases hdc : d ≤ c
  · have hsub : PParabolic.spaceTimeCylinder D a d ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Iio c := by
      intro y hy
      exact ⟨trivial,hy.2.2.trans_le hdc⟩
    have hzeroD : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d, u y = 0 ∧ G y = 0 := by
      have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d ≤ volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio c) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
        exact Measure.restrict_mono hsub le_rfl
      exact hzero.filter_mono (ae_mono hm)
    have hE0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d (fun _ => 0) (fun _ => 0) := by
      refine ⟨MemLp.zero,MemLp.zero,?_⟩
      filter_upwards with t
      intro i φ hφ hcompact hsupport
      simp [PiLp.zero_apply]
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE0) (hzeroD.mono fun _ h => h.1.symm)
      (hzeroD.mono fun _ h => h.2.symm))
  · have hcd : c < d := lt_of_not_ge hdc
    by_cases hba : b < a
    · exact hfuture.2.2 D hD hDc a d had (by intro y hy; exact ⟨trivial,hba.trans_le hy.2.1⟩)
    · let m := (b+c)/2
      have hbm : b < m := by dsimp [m]; linarith
      have hmc : m < c := by dsimp [m]; linarith
      have ham : a < m := by linarith [le_of_not_gt hba]
      have hmd : m < d := hmc.trans hcd
      have hraw := hfuture.2.2 D hD hDc m (d+1) (by linarith) (by
        intro y hy
        exact ⟨trivial,hbm.trans_le hy.2.1⟩)
      have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D m d u G := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hraw) Subset.rfl
        (fun _ ht => ⟨ht.1,by linarith [ht.2]⟩))
      let S : Set (PParabolic.Space n × ℝ) := (univ : Set (PParabolic.Space n)) ×ˢ Ioi m
      have htest := time_indicator_raw_energy p D a m d ham u G hE
      have hzeroC : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d,
          y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Iio c → u y = 0 ∧ G y = 0 := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
        exact ae_restrict_of_ae hzeroGlobal
      have huEq : S.indicator u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d] u := by
        filter_upwards [hzeroC] with y hy
        by_cases hym : m < y.2
        · exact indicator_of_mem (show y ∈ S from ⟨trivial,hym⟩) _
        · have hzero' := hy ⟨trivial,lt_of_le_of_lt (le_of_not_gt hym) hmc⟩
          rw [indicator_of_notMem (show y ∉ S from fun h => hym h.2),hzero'.1]
      have hGEq : S.indicator G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d] G := by
        filter_upwards [hzeroC] with y hy
        by_cases hym : m < y.2
        · exact indicator_of_mem (show y ∈ S from ⟨trivial,hym⟩) _
        · have hzero' := hy ⟨trivial,lt_of_le_of_lt (le_of_not_gt hym) hmc⟩
          rw [indicator_of_notMem (show y ∉ S from fun h => hym h.2),hzero'.2]
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := htest) huEq hGEq)


end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Replacement
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_global_energy {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ tsupport ψ) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal)) ∧
      ∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG⟩ :=
    remainder_finite_penalty_master_complete_source hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG,?_⟩
  intro j
  obtain ⟨H,δ,hδ,hHm,hraw,heq,hzero,hfzero⟩ := hfinal j
  have hbc : b < b+2*δ := by linarith
  exact ⟨H,δ,hδ,raw_energy_time_glue_of_zero_strip p.val b (b+2*δ) hbc (u j) H
    (hmeas j) hHm hraw hzero,heq,hzero,hfzero⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- An initial zero strip pastes the whole-space forced equation across its
starting time, using compact smooth test partitions. -/
private theorem forced_equation_time_glue_of_zero_strip {n : ℕ} (p : PParabolic.Exponent)
    (b c : ℝ) (hbc : b < c) (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hzero : ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio c),
      u y = 0 ∧ G y = 0 ∧ f y = 0)
    (hfuture : ∀ d : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b d u f G) :
    ∀ a d : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a d u f G := by
  classical
  intro a d φ
  obtain ⟨R,_hR,hRφ⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let Q := PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) a d
  let S : Set (PParabolic.Space n × ℝ) := (univ : Set (PParabolic.Space n)) ×ˢ Iio c
  let V : Fin 2 → Set (PParabolic.Space n × ℝ) := fun i =>
    (Q ∩ (if i = 0 then S else (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ∩ Metric.ball 0 R
  have ho (i : Fin 2) : IsOpen (V i) := by
    dsimp [V,Q,S,PParabolic.spaceTimeCylinder]
    split <;> exact ((isOpen_univ.prod isOpen_Ioo).inter (isOpen_univ.prod (by first | exact isOpen_Iio | exact isOpen_Ioi))).inter Metric.isOpen_ball
  have hbounded (i : Fin 2) : Bornology.IsBounded (V i) := Metric.isBounded_ball.subset inter_subset_right
  have hcover : tsupport φ.val ⊆ ⋃ i, V i := by
    intro y hy
    have hQ := φ.property.2.2 hy
    have hball : y ∈ Metric.ball (0 : PParabolic.Space n × ℝ) R := by
      rw [Metric.mem_ball,dist_zero_right]
      exact hRφ y hy
    by_cases htime : y.2 < c
    · apply mem_iUnion.mpr
      refine ⟨0,?_,hball⟩
      exact ⟨hQ,by simp [S,htime]⟩
    · apply mem_iUnion.mpr
      refine ⟨1,?_,hball⟩
      have hb : b < y.2 := lt_of_lt_of_le hbc (le_of_not_gt htime)
      exact ⟨hQ,by simp [hb]⟩
  obtain ⟨χ,hχ,hcχ,hsχ,_hχ0,hχ1⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1 V ho hbounded hcover
  let ψ : Fin 2 → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y * φ.val y
  have hψ (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := (hχ i).mul φ.property.1
  have hcψ (i : Fin 2) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : Fin 2) : tsupport (ψ i) ⊆ V i := tsupport_mul_subset_left.trans (hsχ i)
  have hsum : (∑ i, ψ i) = φ.val := by
    funext y
    simp only [Finset.sum_apply,ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport φ.val
    · rw [hχ1 y hy,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  have hs0 : tsupport (ψ 0) ⊆ S := by
    intro y hy
    have h := hsψ 0 hy
    simpa [V] using h.1.2
  have hs1 : tsupport (ψ 1) ⊆ PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) b d := by
    intro y hy
    have h := hsψ 1 hy
    have hQ := h.1.1
    have hbt : b < y.2 := by simpa [V] using h.1.2
    exact ⟨trivial,hbt,hQ.2.2⟩
  let Ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) b d) :=
    ⟨ψ 1,hψ 1,hcψ 1,hs1⟩
  have heq := hfuture d Ψ
  have heqGlobal : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (ψ 1) y ∂(volume.prod volume)) =
      ∫ y, f y * ψ 1 y ∂(volume.prod volume) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G hs1] at heq
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict] at heq
    have hf : (∫ y in PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) b d, f y * ψ 1 y ∂(volume.prod volume)) =
        ∫ y, f y * ψ 1 y ∂(volume.prod volume) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hnot : y ∉ tsupport (ψ 1) := fun h => hy (hs1 h)
      rw [image_eq_zero_of_notMem_tsupport hnot,mul_zero]
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (ψ 1) y ∂(volume.prod volume)) =
      ∫ y in PParabolic.spaceTimeCylinder (univ : Set (PParabolic.Space n)) b d, f y * ψ 1 y ∂(volume.prod volume) at heq
    rw [hf] at heq
    exact heq
  have hzeroGlobal := (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Iio)).mp hzero
  have hpart0 : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (ψ 0) y) =ᵐ[volume.prod volume] (fun _ => 0) := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [hzeroGlobal] with y hy
    by_cases hys : y ∈ S
    · have h := hy hys
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,h.1,h.2.1]
    · exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G (ψ 0) (fun h => hys (hs0 h))
  have hfpart0 : (fun y => f y * ψ 0 y) =ᵐ[volume.prod volume] (fun _ => 0) := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [hzeroGlobal] with y hy
    by_cases hys : y ∈ S
    · simp [(hy hys).2.2]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hys (hs0 h)),mul_zero]
  have hleft : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =ᵐ[volume.prod volume]
      (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (ψ 1) y) := by
    rw [← hsum,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test p u G ψ (fun i => (hψ i).of_le (by simp))]
    filter_upwards [hpart0] with y hy
    simp [Fin.sum_univ_two,hy]
  have hright : (fun y => f y * φ.val y) =ᵐ[volume.prod volume] (fun y => f y * ψ 1 y) := by
    filter_upwards [hfpart0] with y hy
    have hs := congrFun hsum y
    simp only [Finset.sum_apply,Fin.sum_univ_two] at hs
    rw [← hs,mul_add,hy,zero_add]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G φ.property.2.2]
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have hn : y ∉ tsupport φ.val := fun h => hy (φ.property.2.2 h)
      rw [image_eq_zero_of_notMem_tsupport hn,mul_zero])]
  rw [integral_congr_ae hleft,integral_congr_ae hright]
  exact heqGlobal



end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Replacement
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_global_equation {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ tsupport ψ) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal)) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      ∀ j, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        ∀ a c : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG,hglob⟩ :=
    remainder_finite_penalty_master_global_energy hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG,hglob,?_⟩
  intro j
  obtain ⟨H,δ,hδ,hraw,heq,hzero,hfzero⟩ := hglob j
  have hbc : b < b+2*δ := by linarith
  have hzero' : ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)),
      u j y = 0 ∧ H y = 0 ∧ ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0 := by
    filter_upwards [hzero,ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Iio)] with y hy ht
    exact ⟨hy.1,hy.2,hfzero y ht.2.le⟩
  exact ⟨H,hraw,forced_equation_time_glue_of_zero_strip p.val b (b+2*δ) hbc (u j)
    (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H hzero'
    (fun d => heq b d le_rfl)⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

open Wiener.Evolution

private theorem continuous_horizon_paths_glue
    {n : ℕ} (D : Set (PParabolic.Space n)) (b : ℝ)
    (u : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hcompat : ∀ T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂)
      (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
      u T₁ hT₁ t = u T₂ hT₂ ⟨t.val, t.property.1, le_trans t.property.2 hT⟩) :
    ∃ U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D,
      Continuous U ∧
      ∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        U ⟨t.val, t.property.1⟩ = u T hT t := by
  let U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D := fun s =>
    u (s.val + 1) (lt_of_le_of_lt s.property (by linarith))
      ⟨s.val, s.property, by linarith⟩
  have hvalue (T : ℝ) (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      U ⟨t.val, t.property.1⟩ = u T hT t := by
    by_cases hTS : T ≤ t.val + 1
    · have h := hcompat T (t.val + 1) hT
        (lt_of_le_of_lt t.property.1 (by linarith)) hTS t
      simpa only [U] using h.symm
    · have hST : t.val + 1 ≤ T := le_of_not_ge hTS
      let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (t.val + 1) := ⟨t.val, t.property.1, by linarith⟩
      have h := hcompat (t.val + 1) T
        (lt_of_le_of_lt t.property.1 (by linarith)) hT hST s
      simpa only [U] using h
  have hcontAt (s₀ : Set.Ici b) : ContinuousAt U s₀ := by
    let T₀ := s₀.val + 1
    have hT₀ : b < T₀ := lt_of_le_of_lt s₀.property (by dsimp [T₀]; linarith)
    let V : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D := fun s =>
      u T₀ hT₀ (projIcc b T₀ hT₀.le s.val)
    have hV : Continuous V := by
      exact (u T₀ hT₀).continuous.comp
        ((continuous_projIcc (h := hT₀.le)).comp continuous_subtype_val)
    have hopen : IsOpen {s : Set.Ici b | s.val < T₀} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hmem : s₀ ∈ {s : Set.Ici b | s.val < T₀} := by
      dsimp [T₀]
      linarith
    have hlocal : ∀ᶠ s : Set.Ici b in 𝓝 s₀, U s = V s := by
      filter_upwards [hopen.mem_nhds hmem] with s hs
      let t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₀ := ⟨s.val, s.property, le_of_lt hs⟩
      have hproj : projIcc b T₀ hT₀.le s.val = t :=
        projIcc_of_mem hT₀.le ⟨s.property, le_of_lt hs⟩
      have hsEq : (⟨t.val, t.property.1⟩ : Set.Ici b) = s := by
        apply Subtype.ext
        rfl
      change U s = u T₀ hT₀ (projIcc b T₀ hT₀.le s.val)
      rw [hproj]
      rw [← hsEq]
      exact hvalue T₀ hT₀ t
    exact hV.continuousAt.congr_of_eventuallyEq hlocal
  refine ⟨U, continuous_iff_continuousAt.mpr hcontAt, ?_⟩
  intro T hT t
  exact hvalue T hT t


/-- Compatible zero-extended finite-ball paths form a continuous whole-space
path, with zero prehistory and the exact finite-horizon values. -/
private theorem whole_space_path_from_compatible_ball_paths {n : ℕ}
    (b : ℝ) (L : ℝ → ℝ)
    (P : ∀ T : ℝ, b < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (L T)) b T)
    (hcompat : ∀ T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂)
      (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
      (P T₁ hT₁).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T₁)) (subset_univ _) t =
      (P T₂ hT₂).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T₂)) (subset_univ _)
        ⟨t.val,t.property.1,t.property.2.trans hT⟩)
    (hzero : ∀ T (hT : b < T),
      (P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)
        ⟨b,le_rfl,hT.le⟩ = 0) :
    ∃ Q : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))),
      (∀ t, t ≤ b → Q t = 0) ∧
      ∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), Q t.val =
        (P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _) t := by
  let u : ∀ T : ℝ, b < T → PParabolic.FunctionSpaces.Evolution.HPath (Set.univ : Set (PParabolic.Space n)) b T := fun T hT =>
    (P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)
  obtain ⟨U,hU,hvalues⟩ := continuous_horizon_paths_glue Set.univ b u hcompat
  let θ : ℝ → Set.Ici b := fun t => ⟨max t b,show b ≤ max t b from le_max_right t b⟩
  have hθ : Continuous θ := (continuous_id.max continuous_const).subtype_mk _
  let Q : C(ℝ,PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))) := ⟨U ∘ θ,hU.comp hθ⟩
  refine ⟨Q,?_,?_⟩
  · intro t ht
    have hmax : max t b = b := max_eq_right ht
    change U ⟨max t b,show b ≤ max t b from le_max_right t b⟩ = 0
    have hsub : (⟨max t b,le_max_right t b⟩ : Set.Ici b) = ⟨b,show b ≤ b from le_rfl⟩ := Subtype.ext hmax
    rw [hsub]
    let T := b+1
    have hT : b < T := by dsimp [T]; linarith
    have hval := hvalues T hT ⟨b,le_rfl,hT.le⟩
    exact hval.trans (hzero T hT)
  · intro T hT t
    have hmax : max t.val b = t.val := max_eq_left t.property.1
    change U ⟨max t.val b,show b ≤ max t.val b from le_max_right t.val b⟩ = _
    have hsub : (⟨max t.val b,le_max_right t.val b⟩ : Set.Ici b) =
        ⟨t.val,t.property.1⟩ := Subtype.ext hmax
    rw [hsub]
    exact hvalues T hT t


/-- The glued path has the original spatial representative almost everywhere,
provided every finite-ball zero extension represents it on its horizon. -/
private theorem whole_space_path_from_ball_representatives {n : ℕ}
    (b : ℝ) (L : ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (P : ∀ T : ℝ, b < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (L T)) b T)
    (hcompat : ∀ T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂)
      (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
      (P T₁ hT₁).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T₁)) (subset_univ _) t =
      (P T₂ hT₂).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T₂)) (subset_univ _)
        ⟨t.val,t.property.1,t.property.2.trans hT⟩)
    (hzero : ∀ T (hT : b < T),
      (P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)
        ⟨b,le_rfl,hT.le⟩ = 0)
    (hpre : ∀ t, t ≤ b → ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n)), u (x,t) = 0)
    (hrep : ∀ T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (((P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val)) :
    ∃ Q : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))),
      (∀ t, t ≤ b → Q t = 0) ∧
      (∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), Q t.val =
        (P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _) t) ∧
      ∀ᵐ t ∂volume, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t) := by
  obtain ⟨Q,hQzero,hQvalues⟩ := whole_space_path_from_compatible_ball_paths b L P hcompat hzero
  refine ⟨Q,hQzero,hQvalues,?_⟩
  let I : ℕ → Set ℝ := fun k => Ioo b (b+(k : ℝ)+1)
  have hcover : (⋃ k, I k) = Ioi b := by
    ext t
    simp only [mem_iUnion, I, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨k,ht,_⟩
      exact ht
    · intro ht
      obtain ⟨k,hk⟩ := exists_nat_gt (t-b)
      refine ⟨k,ht,?_⟩
      linarith
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi b),
      (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t) := by
    rw [← hcover,ae_restrict_iUnion_iff]
    intro k
    let T := b+(k : ℝ)+1
    have hT : b < T := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      dsimp [T]
      linarith
    have hrSub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (Q t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val) := by
      filter_upwards [hrep T hT] with t ht
      have hv := hQvalues T hT ⟨t.val,t.property.1.le,t.property.2.le⟩
      rw [hv]
      exact ht
    have hr := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T)
      (P := fun t => (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t))).mp hrSub
    exact hr
  have hposGlobal := (ae_restrict_iff' measurableSet_Ioi).mp hpos
  filter_upwards [hposGlobal] with t ht
  by_cases hb : b < t
  · exact ht hb
  · have htb : t ≤ b := le_of_not_gt hb
    rw [hQzero t htb]
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))),hpre t htb] with x hx hu
    calc
      _ = 0 := by simpa only [Pi.zero_apply] using hx
      _ = u (x,t) := hu.symm


/-- The actual zero-extended finite-ball path represents the same literal
whole-space field as its finite-cylinder continuous representative. -/
private theorem ball_path_zero_extension_representative {n : ℕ}
    (R b T : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P.interior t : PParabolic.Space n → ℝ))
    (hu : ∀ z, z.2 ∈ Ioo b T → u z =
      (PParabolic.euclideanBall R).indicator (fun x => v (x,z.2)) z.1) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall R) (subset_univ _)).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val) := by
  filter_upwards [hrep] with t ht
  have he := PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae (D := (Set.univ : Set (PParabolic.Space n)))
    (PParabolic.Analysis.isOpen_euclideanBall R) (subset_univ _) (P.interior t)
  have hi := PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := (Set.univ : Set (PParabolic.Space n)))
    (hoU := PParabolic.Analysis.isOpen_euclideanBall R) ht.symm
  filter_upwards [he,hi] with x hx hv
  change (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall R) (subset_univ _) (P.interior t) : PParabolic.Space n → ℝ) x = u (x,t.val)
  rw [hx,hv,hu (x,t.val) t.property]


/-- Finite-ball zero-extended paths representing the same field are compatible
at every time, including endpoints. -/
private theorem ball_paths_compatible_of_representatives {n : ℕ}
    (b : ℝ) (L : ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (P : ∀ T : ℝ, b < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (L T)) b T)
    (hrep : ∀ T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (((P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val)) :
    ∀ T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂)
      (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
      (P T₁ hT₁).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T₁)) (subset_univ _) t =
      (P T₂ hT₂).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T₂)) (subset_univ _)
        ⟨t.val,t.property.1,t.property.2.trans hT⟩ := by
  intro T₁ T₂ hT₁ hT₂ hT t
  let Q₁ : PParabolic.FunctionSpaces.Evolution.HPath (Set.univ : Set (PParabolic.Space n)) b T₁ :=
    (P T₁ hT₁).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T₁)) (subset_univ _)
  let Q₂ : PParabolic.FunctionSpaces.Evolution.HPath (Set.univ : Set (PParabolic.Space n)) b T₂ :=
    (P T₂ hT₂).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T₂)) (subset_univ _)
  have hr₂sub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂,
      (Q₂ (projIcc b T₂ hT₂.le t.val) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val) := by
    filter_upwards [hrep T₂ hT₂] with t ht
    have hp : projIcc b T₂ hT₂.le t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t :=
      projIcc_of_mem hT₂.le ⟨t.property.1.le,t.property.2.le⟩
    rw [hp]
    exact ht
  have hr₂ : ∀ᵐ t ∂volume.restrict (Ioo b T₂),
      (Q₂ (projIcc b T₂ hT₂.le t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T₂) (P := fun t =>
      (Q₂ (projIcc b T₂ hT₂.le t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t))).mp hr₂sub
  have hr₂short : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁,
      (Q₂ (projIcc b T₂ hT₂.le t.val) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T₁) (P := fun t =>
      (Q₂ (projIcc b T₂ hT₂.le t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t))).mpr
    have hs : Ioo b T₁ ⊆ Ioo b T₂ := fun _ ht => ⟨ht.1,ht.2.trans_le hT⟩
    exact hr₂.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  have hAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T₁ => Q₁ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁]
      (fun t => (Q₂.restrictHorizon hT) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [hrep T₁ hT₁,hr₂short] with t h₁ h₂
    apply Lp.ext
    have hp : projIcc b T₂ hT₂.le t.val =
        PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      apply Subtype.ext
      exact (projIcc_of_mem hT₂.le ⟨t.property.1.le,t.property.2.le.trans hT⟩ ▸ rfl)
    change (Q₁ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))]
      (Q₂ (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) : PParabolic.Space n → ℝ)
    rw [← hp]
    exact h₁.trans h₂.symm
  have hpath := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT₁ Q₁ (Q₂.restrictHorizon hT) hAE
  exact congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (Set.univ : Set (PParabolic.Space n)) b T₁ => q t) hpath


/-- A zero strip forces the initial value of every finite-ball extension to be
zero, using continuity of the H path. -/
private theorem ball_path_initial_zero_of_strip {n : ℕ}
    (b c : ℝ) (hbc : b < c) (L : ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (P : ∀ T : ℝ, b < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (L T)) b T)
    (hrep : ∀ T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (((P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val))
    (hstrip : ∀ᵐ t ∂volume.restrict (Ioo b c),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n)), u (x,t) = 0) :
    ∀ T (hT : b < T), (P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)
      ⟨b,le_rfl,hT.le⟩ = 0 := by
  intro T hT
  let d := min T c
  have hbd : b < d := lt_min hT hbc
  have hdT : d ≤ T := min_le_left _ _
  have hdc : d ≤ c := min_le_right _ _
  let Q : PParabolic.FunctionSpaces.Evolution.HPath (Set.univ : Set (PParabolic.Space n)) b T :=
    (P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)
  let Qd : PParabolic.FunctionSpaces.Evolution.HPath (Set.univ : Set (PParabolic.Space n)) b d := Q.restrictHorizon hdT
  have hrSub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q (projIcc b T hT.le t.val) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val) := by
    filter_upwards [hrep T hT] with t ht
    have hp : projIcc b T hT.le t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t :=
      projIcc_of_mem hT.le ⟨t.property.1.le,t.property.2.le⟩
    rw [hp]
    exact ht
  have hr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (Q (projIcc b T hT.le t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T) (P := fun t =>
      (Q (projIcc b T hT.le t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t))).mp hrSub
  have hsT : Ioo b d ⊆ Ioo b T := fun _ ht => ⟨ht.1,ht.2.trans_le hdT⟩
  have hsc : Ioo b d ⊆ Ioo b c := fun _ ht => ⟨ht.1,ht.2.trans_le hdc⟩
  have hrD := hr.filter_mono (ae_mono (Measure.restrict_mono hsT le_rfl))
  have hzD := hstrip.filter_mono (ae_mono (Measure.restrict_mono hsc le_rfl))
  have hAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time b d => Qd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b d]
      (fun _ => (0 : PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n)))) := by
    have htEq : ∀ᵐ t ∂volume.restrict (Ioo b d), Q (projIcc b T hT.le t) = 0 := by
      filter_upwards [hrD,hzD] with t ht hz
      apply Lp.ext
      filter_upwards [ht,hz,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n)))] with x hx hz' h0
      simpa only [Pi.zero_apply] using hx.trans (hz'.trans h0.symm)
    have htSub := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := d) (P := fun t =>
      Q (projIcc b T hT.le t) = 0)).mpr htEq
    filter_upwards [htSub] with t ht
    have hp : projIcc b T hT.le t.val = PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hdT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      apply Subtype.ext
      exact (projIcc_of_mem hT.le ⟨t.property.1.le,t.property.2.le.trans hdT⟩ ▸ rfl)
    change Q (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hdT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) = 0
    simpa only [hp] using ht
  have hEq := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbd Qd 0 hAE
  have hAt := congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (Set.univ : Set (PParabolic.Space n)) b d => q ⟨b,le_rfl,hbd.le⟩) hEq
  exact hAt


/-- Finite-ball paths representing one field, with a zero initial strip,
produce its actual continuous whole-space L² path. -/
private theorem whole_space_path_of_ball_representatives {n : ℕ}
    (b c : ℝ) (hbc : b < c) (L : ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (P : ∀ T : ℝ, b < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (L T)) b T)
    (hpre : ∀ t, t ≤ b → ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n)), u (x,t) = 0)
    (hstrip : ∀ᵐ t ∂volume.restrict (Ioo b c),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n)), u (x,t) = 0)
    (hrep : ∀ T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (((P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t.val)) :
    ∃ Q : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))),
      (∀ t, t ≤ b → Q t = 0) ∧
      (∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), Q t.val =
        (P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _) t) ∧
      ∀ᵐ t ∂volume, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u (x,t) := by
  exact whole_space_path_from_ball_representatives b L u P
    (ball_paths_compatible_of_representatives b L u P hrep)
    (ball_path_initial_zero_of_strip b c hbc L u P hrep hstrip) hpre hrep



end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Replacement
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_global_path {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ tsupport ψ) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal)) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        ∀ a c : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
      ∀ j, ∃ Q : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))),
        (∀ t, t ≤ b → Q t = 0) ∧
        ∀ᵐ t ∂volume, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u j (x,t) := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG,hglob,heqglobal⟩ :=
    remainder_finite_penalty_master_global_equation hn p R₀ h hR₀ hh I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG,hglob,heqglobal,?_⟩
  intro j
  let L : ℝ → ℝ := fun T => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂+1)+3
  choose hpE paths v hsol hcompat hrep hident hfull using hpaths
  let P : ∀ T : ℝ, b < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (L T)) b T :=
    fun T hT => paths T j T hT
  have hrepWhole : ∀ T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (((P T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall (L T)) (subset_univ _)).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u j (x,t.val) := by
    intro T hT
    exact ball_path_zero_extension_representative (L T) b T (P T hT) (v T j) (u j)
      (hrep T j T hT).2 (hident T j)
  obtain ⟨H,δ,hδ,_hraw,_heq,hzero,_hf⟩ := hglob j
  have hbc : b < b+2*δ := by linarith
  have hstripMeasure : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))).prod
      (volume.restrict (Ioo b (b+2*δ))), u j y = 0 := by
    rw [PParabolic.FunctionSpaces.spatialMeasure, Measure.prod_restrict,← Measure.volume_eq_prod]
    have hs : (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) ⊆
        (univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ) := fun _ hy => ⟨trivial,hy.2.2⟩
    exact (hzero.mono fun _ h => h.1).filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  have hstripSection := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hstripMeasure
  have hpre : ∀ t, t ≤ b → ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n)), u j (x,t) = 0 := by
    intro t ht
    exact ae_of_all _ (fun x => huzero j (x,t) ht)
  obtain ⟨Q,hQzero,_hQvalues,hQrep⟩ := whole_space_path_of_ball_representatives b (b+2*δ) hbc L (u j) P hpre hstripSection hrepWhole
  exact ⟨Q,hQzero,hQrep⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Replacement
open scoped Topology ENNReal

private theorem remainder_finite_penalty_master_source_restriction {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 < h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ tsupport ψ) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal)) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        ∀ a c : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
      (∀ j, ∃ Q : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))),
        (∀ t, t ≤ b → Q t = 0) ∧
        ∀ᵐ t ∂volume, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u j (x,t)) ∧
      ∀ j (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
        (∫ y in K, ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
          (PParabolic.wholeSpaceCapacity hn p K h hK hh).toReal := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG,hglob,heqglobal,hpath⟩ :=
    remainder_finite_penalty_master_global_path hn p R₀ h hR₀ hh.le I s ψi F hdata
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,C,hC,hmass,hG,hglob,heqglobal,hpath,?_⟩
  intro j K hK
  obtain ⟨G,hraw,heq⟩ := heqglobal j
  obtain ⟨Q,hQzero,hQrep⟩ := hpath j
  obtain ⟨hfm,hfc,hbound⟩ := hsource j
  have ha : a ≤ h := by dsimp [a]; split <;> linarith [hh]
  have hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ u j y ∧ u j y ≤ h :=
    ae_of_all _ (fun y => ⟨(hubounds j y).1,(hubounds j y).2.trans ha⟩)
  have hf : ∀ᵐ y ∂(volume.prod volume),
      0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ∧
      ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ≤ ((j+1 : ℕ) : ℝ)*h :=
    ae_of_all _ hbound
  obtain ⟨_L,_b,_c,_hL,_hbc,_hKQ,_hb,_hzero,_hfS,_hcK,_hres,_hIn,_hF,
    _hνloc,_hνreg,_hsupp,_hsupp2,_hw,_hmass,_hmass2,_hcap1,_hcap2,hwhole,_hstab⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_source_restriction_actual_paragraph hn p.val p.property K hK (u j)
      (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G hraw heq hfm hfc
      (((j+1 : ℕ) : ℝ)*h) (mul_nonneg (Nat.cast_nonneg _) hh.le) hf Q hQrep h hh hU b
      (fun t ht => hQzero t ht.le)
  exact hwhole

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- A supported nonnegative density is bounded by the capacities of the three
clipped source bands, with absent indices interpreted as empty sets. -/
private theorem source_restriction_three_band_cover {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (h : ℝ) (hh : 0 < h)
    (I : Finset ℕ) (F : ℕ → Set (PParabolic.Space n × ℝ)) (hF : ∀ j ∈ I, IsCompact (F j))
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Integrable f volume)
    (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hcap : ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
      (∫ y in K, f y ∂volume) ≤ (PParabolic.wholeSpaceCapacity hn p K h hK hh).toReal)
    (R : ℝ) (A : Set (PParabolic.Space n × ℝ)) (hA : MeasurableSet A)
    (hspace : A ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)
    (i : ℤ)
    (hband : ∀ y ∈ A, f y ≠ 0 → ∃ j ∈ I, y ∈ F j ∧
      i-1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ i+1) :
    let K : ℤ → Set (PParabolic.Space n × ℝ) := fun j =>
      if 0 ≤ j ∧ j.toNat ∈ I then F j.toNat ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅
    ∃ hKm : IsCompact (K (i-1)), ∃ hK0 : IsCompact (K i), ∃ hKp : IsCompact (K (i+1)),
      (∫ y in A, f y ∂volume) ≤
        (PParabolic.wholeSpaceCapacity hn p (K (i-1)) h hKm hh).toReal +
        (PParabolic.wholeSpaceCapacity hn p (K i) h hK0 hh).toReal +
        (PParabolic.wholeSpaceCapacity hn p (K (i+1)) h hKp hh).toReal := by
  classical
  dsimp only
  let K : ℤ → Set (PParabolic.Space n × ℝ) := fun j =>
    if 0 ≤ j ∧ j.toNat ∈ I then F j.toNat ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hc : IsClosed ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (univ : Set ℝ)) :=
    (isClosed_le hlen continuous_const).prod isClosed_univ
  have hk (j : ℤ) : IsCompact (K j) := by
    by_cases hj : 0 ≤ j ∧ j.toNat ∈ I
    · simpa [K,hj] using (hF j.toNat hj.2).inter_right hc
    · simp [K,hj]
  let J : Finset ℤ := {i-1,i,i+1}
  have hcover : ∀ y ∈ A, f y ≠ 0 → ∃ j ∈ J, y ∈ K j := by
    intro y hy hfne
    obtain ⟨j,hj,hyF,hlo,hhi⟩ := hband y hy hfne
    have hcast : 0 ≤ (j : ℤ) ∧ (j : ℤ).toNat ∈ I := by exact ⟨Int.natCast_nonneg _,by simpa using hj⟩
    have hin : (j : ℤ) ∈ J := by
      dsimp [J]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    refine ⟨(j : ℤ),hin,?_⟩
    simp only [K,if_pos hcast,Int.toNat_natCast]
    exact ⟨hyF,hspace hy⟩
  have hmass := remainder_source_integral_le_cover volume f A J K hA
    (fun j _ => (hk j).isClosed.measurableSet) hf hf0 hcover
  have hsum : (∑ j ∈ J, ∫ y in K j, f y ∂volume) ≤
      ∑ j ∈ J, (PParabolic.wholeSpaceCapacity hn p (K j) h (hk j) hh).toReal := by
    apply Finset.sum_le_sum
    intro j hj
    exact hcap (K j) (hk j)
  refine ⟨hk (i-1),hk i,hk (i+1),?_⟩
  apply hmass.trans
  apply hsum.trans_eq
  simp only [J,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
    Finset.mem_singleton,show i-1 ≠ i by omega,show i-1 ≠ i+1 by omega,
    show i ≠ i+1 by omega,or_self,not_false_eq_true,add_assoc]
  rfl


end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- The height estimate bounds the three clipped bands for a
finite natural-indexed family. -/
private theorem source_three_band_height_upper {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})

    (Cg : ℝ) (hCg : 0 < Cg) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a h B₀ : ℝ) (ha : 0 < a) (hh : 0 < h)
      (_hha : h ≤ a) (_hB : 0 < B₀)
      (I : Finset ℕ) (F : ℕ → Set (PParabolic.Space n × ℝ)) (_hF : ∀ j ∈ I, IsCompact (F j))
      (_hGj : ∀ j ∈ I, ∀ R : ℝ, 0 < R →
        ∀ hK : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
          (PParabolic.wholeSpaceCapacity hn p
            (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) a hK ha).toReal ≤
            Cg * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)),
      let K : ℤ → ℝ → Set (PParabolic.Space n × ℝ) := fun j R =>
        if 0 ≤ j ∧ j.toNat ∈ I then F j.toNat ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅
      ∀ (i : ℤ) (R : ℝ), 0 < R →
        ∃ hm : IsCompact (K (i-1) R), ∃ h0 : IsCompact (K i R), ∃ hp : IsCompact (K (i+1) R),
          (PParabolic.wholeSpaceCapacity hn p (K (i-1) R) h hm hh).toReal +
          (PParabolic.wholeSpaceCapacity hn p (K i R) h h0 hh).toReal +
          (PParabolic.wholeSpaceCapacity hn p (K (i+1) R) h hp hh).toReal ≤
          C * B₀ * (h/a) ^ (1/(p.val.val-1)) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val *
            PParabolic.Capacity.Necessity.dyadicTime i ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
  classical
  obtain ⟨C,hC,hupper⟩ := remainder_three_band_height_capacity_staged hn p Cg hCg
  refine ⟨C,hC,?_⟩
  intro a h B₀ ha hh hha hB I F hF hGj
  dsimp only
  let IZ : Finset ℤ := I.image (fun j : ℕ => (j : ℤ))
  let FZ : ℤ → Set (PParabolic.Space n × ℝ) := fun j => F j.toNat
  have hmem (j : ℤ) : j ∈ IZ ↔ 0 ≤ j ∧ j.toNat ∈ I := by
    constructor
    · intro hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨Int.natCast_nonneg _,by simpa using hk⟩
    · rintro ⟨hj,hjI⟩
      exact Finset.mem_image.mpr ⟨j.toNat,hjI,Int.toNat_of_nonneg hj⟩
  have hFZ : ∀ j ∈ IZ, IsCompact (FZ j) := by
    intro j hj
    exact hF j.toNat ((hmem j).mp hj).2
  have hGjZ : ∀ j ∈ IZ, ∀ R : ℝ, 0 < R →
      ∀ hK : IsCompact (FZ j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
        (PParabolic.wholeSpaceCapacity hn p
          (FZ j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) a hK ha).toReal ≤
          Cg * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime j ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
    intro j hj R hR hK
    have hj' := (hmem j).mp hj
    have heq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj'.1
    simpa only [FZ,heq] using hGj j.toNat hj'.2 R hR hK
  intro i R hR
  obtain ⟨hm,h0,hp,hcap⟩ := hupper a h B₀ ha hh hha hB IZ FZ hFZ hGjZ i R hR
  have hK (j : ℤ) : (if j ∈ IZ then FZ j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅) =
      (if 0 ≤ j ∧ j.toNat ∈ I then F j.toNat ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅) := by
    by_cases hj : j ∈ IZ
    · have hj' := (hmem j).mp hj
      simp [hj,hj',FZ]
    · have hj' : ¬ (0 ≤ j ∧ j.toNat ∈ I) := fun h => hj ((hmem j).mpr h)
      simp [hj,hj']
  refine ⟨by simpa only [hK] using hm,by simpa only [hK] using h0,by simpa only [hK] using hp,?_⟩
  simpa only [hK] using hcap

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Replacement
open scoped Topology ENNReal

private theorem remainder_waiting_penalty_source_growth {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})

    (Cg : ℝ) (hCg : 0 < Cg) :
    ∃ Cstruct : ℝ, 0 < Cstruct ∧
    ∀ (A₀ h B₀ R₀ : ℝ) (hA₀ : 0 < A₀) (hh : 0 < h) (_hhA : h ≤ A₀)
      (_hB₀ : 0 < B₀) (_hR₀ : 0 < R₀)
      (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F : ℕ → Set (PParabolic.Space n × ℝ))
      (_hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
        F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
        ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h)
      (_hdyadic : ∀ i ∈ I, s i = PParabolic.Capacity.Necessity.dyadicTime (i : ℤ))
      (_hGj : ∀ j ∈ I, ∀ R : ℝ, 0 < R →
        ∀ hK : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
          (PParabolic.wholeSpaceCapacity hn p
            (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) A₀ hK hA₀).toReal ≤
            Cg * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)),
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ tsupport ψ) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal)) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        ∀ a c : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
      (∀ j, ∃ Q : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))),
        (∀ t, t ≤ b → Q t = 0) ∧
        ∀ᵐ t ∂volume, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u j (x,t)) ∧
      (∀ j (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
        (∫ y in K, ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
          (PParabolic.wholeSpaceCapacity hn p K h hK hh).toReal) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ h) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ ⋃ i ∈ I, F i) ∧
      ∀ (j : ℕ) (i : ℤ) (R : ℝ), 0 < R →
        let K : ℤ → Set (PParabolic.Space n × ℝ) := fun k =>
          if 0 ≤ k ∧ k.toNat ∈ I then F k.toNat ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅
        ∃ hm : IsCompact (K (i-1)), ∃ h0 : IsCompact (K i), ∃ hp : IsCompact (K (i+1)),
          (∫ y in (PParabolic.euclideanBall R ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime i) (-2 * PParabolic.Capacity.Necessity.dyadicTime i)),
            ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
            (PParabolic.wholeSpaceCapacity hn p (K (i-1)) h hm hh).toReal +
            (PParabolic.wholeSpaceCapacity hn p (K i) h h0 hh).toReal +
            (PParabolic.wholeSpaceCapacity hn p (K (i+1)) h hp hh).toReal ∧
          (PParabolic.wholeSpaceCapacity hn p (K (i-1)) h hm hh).toReal +
            (PParabolic.wholeSpaceCapacity hn p (K i) h h0 hh).toReal +
            (PParabolic.wholeSpaceCapacity hn p (K (i+1)) h hp hh).toReal ≤
            Cstruct * B₀ * (h/A₀) ^ (1/(p.val.val-1)) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val *
              PParabolic.Capacity.Necessity.dyadicTime i ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
  classical
  obtain ⟨Cstruct,hC,hupper⟩ := source_three_band_height_upper hn p Cg hCg
  refine ⟨Cstruct,hC,?_⟩
  intro A₀ h B₀ R₀ hA₀ hh hhA hB₀ hR₀ I s ψi F hdata hdyadic hGj
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,Cmass,hCmass,hmass,hG,hglob,heqglobal,hpath,hrestriction⟩ :=
    remainder_finite_penalty_master_source_restriction hn p R₀ h hR₀ hh I s ψi F hdata
  have hF : ∀ i ∈ I, IsCompact (F i) := fun i hi => (hdata i hi).2.1
  have hψsupport : tsupport ψ ⊆ ⋃ i ∈ I, F i := by
    let K : Set (PParabolic.Space n × ℝ) := ⋃ i ∈ I, F i
    have hK : IsCompact K := I.isCompact_biUnion hF
    by_cases hI : I.Nonempty
    · have hsupp : Function.support ψ ⊆ K := by
        dsimp [ψ]
        simp only [dif_pos hI]
        refine Finset.sup'_induction hI ψi
          (p := fun f : PParabolic.Space n × ℝ → ℝ => Function.support f ⊆ K) ?_ ?_
        · intro f hf g hg
          exact (Function.support_sup f g).trans (union_subset hf hg)
        · intro i hi z hz
          exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,(hdata i hi).2.2.2.2.1 (subset_closure hz)⟩⟩
      exact closure_minimal hsupp hK.isClosed
    · have hempty : ψ = 0 := by simp [ψ,hI]
      simp [hempty]
  refine ⟨b,t₁,t₂,hbt,ht,ht0,hs,U,u,hubounds,huzero,hmeas,hsource,
    hpaths,hpin,hconv,hall,hfuture,hinitial,hcompactzero,hstrip,hext,hlater,hfinal,horder,hts,Cmass,hCmass,hmass,hG,hglob,heqglobal,hpath,hrestriction,?_,?_,?_⟩
  · intro j z
    have ha : a ≤ h := by dsimp [a]; split <;> linarith [hh]
    exact ⟨(hubounds j z).1,(hubounds j z).2.trans ha⟩
  · intro j
    exact (hts j).trans hψsupport
  · have hbands : ∀ k ∈ I, IsCompact (F k) ∧ tsupport (ψi k) ⊆ F k ∧
        F k ⊆ (univ : Set (PParabolic.Space n)) ×ˢ
          Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (k : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (k : ℤ) / 2) := by
      intro k hk
      obtain ⟨_,hFk,hbox,_,hψk,_⟩ := hdata k hk
      refine ⟨hFk,hψk,?_⟩
      intro z hz
      have htime := (hbox hz).2
      rw [hdyadic k hk] at htime
      exact ⟨trivial,by constructor <;> linarith [htime.1,htime.2]⟩
    intro j i R hR
    let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0
    let A : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime i) (-2 * PParabolic.Capacity.Necessity.dyadicTime i)
    obtain ⟨hfm,_hfc,hfb⟩ := hsource j
    have hmeasF : AEStronglyMeasurable f volume := by
      simpa only [Measure.volume_eq_prod] using hfm
    have hf0 : ∀ᵐ y ∂volume, 0 ≤ f y := ae_of_all _ (fun y => (hfb y).1)
    have hfint : Integrable f volume := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hmeasF hf0
      ((lt_of_le_of_lt (hmass j) hCmass).ne)
    have hA : MeasurableSet A := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Icc
    have hspace : A ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (univ : Set ℝ) := by
      intro y hy
      exact ⟨(show PParabolic.spatialLength y.1 < R from hy.1).le,trivial⟩
    have hband : ∀ y ∈ A, f y ≠ 0 → ∃ k ∈ I, y ∈ F k ∧
        i-1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ i+1 := by
      intro y hy hfn
      have hψnz : ψ y ≠ 0 := by
        intro hz
        have hu := (hubounds j y).1
        have hz' : max (ψ y-u j y) 0 = 0 := max_eq_right (by linarith)
        exact hfn (by dsimp [f]; rw [hz',mul_zero])
      exact remainder_obstacle_support_three_bands I ψi F hbands i y hy.2 hψnz
    obtain ⟨hm,h0,hp,hlow⟩ := source_restriction_three_band_cover hn p h hh I F hF f hfint hf0
      (hrestriction j) R A hA hspace i hband
    obtain ⟨hm',h0',hp',hhigh⟩ := hupper A₀ h B₀ hA₀ hh hhA hB₀ I F hF hGj i R hR
    exact ⟨hm,h0,hp,hlow,by simpa only using hhigh⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Replacement
open scoped Topology ENNReal

private theorem remainder_waiting_penalty_source_growth_complete {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})

    (Cg : ℝ) (hCg : 0 < Cg) :
    ∃ Cstruct : ℝ, 0 < Cstruct ∧
    (∀ (B₀ ε₀ : ℝ), 0 < B₀ → 0 < ε₀ → ∃ A : ℝ,
      1 < A ∧
      0 < Cstruct * B₀ * (1 / A) ^ (1 / (p.val.val-1)) ∧
      Cstruct * B₀ * (1 / A) ^ (1 / (p.val.val-1)) ≤ ε₀ ∧
      ∀ a : ℝ, 0 < a → 0 < a / A ∧ a / A ≤ a ∧ (a / A) / a = 1 / A ∧
        Cstruct * B₀ * ((a / A) / a) ^ (1 / (p.val.val-1)) ≤ ε₀) ∧
    (∀ (i j : ℤ) (t : ℝ),
      t ∈ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime i) (-2 * PParabolic.Capacity.Necessity.dyadicTime i) →
      t ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime j / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime j / 2) →
      i - 1 ≤ j ∧ j ≤ i + 1) ∧
    ∀ (A₀ h B₀ R₀ : ℝ) (hA₀ : 0 < A₀) (hh : 0 < h) (_hhA : h ≤ A₀)
      (_hB₀ : 0 < B₀) (_hR₀ : 0 < R₀)
      (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F : ℕ → Set (PParabolic.Space n × ℝ))
      (_hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
        F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
        ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h)
      (_hdyadic : ∀ i ∈ I, s i = PParabolic.Capacity.Necessity.dyadicTime (i : ℤ))
      (_hGj : ∀ j ∈ I, ∀ R : ℝ, 0 < R →
        ∀ hK : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
          (PParabolic.wholeSpaceCapacity hn p
            (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) A₀ hK hA₀).toReal ≤
            Cg * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)),
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let a : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ j, AEStronglyMeasurable (u j) volume) ∧
      (∀ j, AEStronglyMeasurable (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) (volume.prod volume) ∧
        HasCompactSupport (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) ∧
        ∀ z, 0 ≤ ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ∧
          ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0 ≤ ((j+1 : ℕ) : ℝ)*h) ∧
      (∀ T : ℝ, let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ j S (hS : b < S), S ≤ T →
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L))
              (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                hpE (paths j S hS) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∃ (L : ℝ) (hT : b < T),
        L = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3 ∧
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val
            (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
            (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → paths j T hT t = 0) ∧
          (∀ j (L' : ℝ) (hLL' : L ≤ L'),
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
              PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b T + 1 ≤ PParabolic.spatialLength x →
                paths j T hT t x = 0) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (removal_euclideanBall_subset hLL')) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val (PParabolic.Analysis.isOpen_euclideanBall L'))
              (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                ((paths j T hT).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                  (removal_euclideanBall_subset hLL')) z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p.val (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE
                (fun y => ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0) z d ∧
              ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) (u j) G ∧
                PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
                  (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ T : ℝ, t₂ < T → ∃ L : ℝ, ∀ L' : ℝ, L ≤ L' →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val (PParabolic.euclideanBall L') b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ T : ℝ, t₂ < T →
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ b T (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
            (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G)) ∧
      (∀ j, ∃ δ : ℝ, 0 < δ ∧ b+2*δ < t₂+1 ∧
        (∀ x t, t ∈ Icc b (b+2*δ) →
          ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (t₂+1), t.val ≤ b+2*δ →
          ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), u j (x,t.val) = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
          K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ) →
          ∀ᵐ y ∂volume.restrict K, u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b+2*δ)), u j y = 0 ∧ G y = 0) ∧
      (∀ j, ∃ (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) G) ∧
        AEStronglyMeasurable H volume ∧
        EqOn H G ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        AEStronglyMeasurable H volume ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ tsupport ψ) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal)) ∧
      (∀ j, ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (δ : ℝ), 0 < δ ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        (∀ a c : ℝ, b ≤ a → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
        (∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Iio (b+2*δ)), u j y = 0 ∧ H y = 0) ∧
        (∀ y, y.2 ≤ b+2*δ → ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 = 0)) ∧
      (∀ j, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) H ∧
        ∀ a c : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a c (u j)
          (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) H) ∧
      (∀ j, ∃ Q : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))),
        (∀ t, t ≤ b → Q t = 0) ∧
        ∀ᵐ t ∂volume, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Set.univ : Set (PParabolic.Space n))] fun x => u j (x,t)) ∧
      (∀ j (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
        (∫ y in K, ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
          (PParabolic.wholeSpaceCapacity hn p K h hK hh).toReal) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ h) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0) ⊆ ⋃ i ∈ I, F i) ∧
      ∀ (j : ℕ) (i : ℤ) (R : ℝ), 0 < R →
        let K : ℤ → Set (PParabolic.Space n × ℝ) := fun k =>
          if 0 ≤ k ∧ k.toNat ∈ I then F k.toNat ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ) else ∅
        ∃ hm : IsCompact (K (i-1)), ∃ h0 : IsCompact (K i), ∃ hp : IsCompact (K (i+1)),
          (∫ y in (PParabolic.euclideanBall R ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime i) (-2 * PParabolic.Capacity.Necessity.dyadicTime i)),
            ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
            (PParabolic.wholeSpaceCapacity hn p (K (i-1)) h hm hh).toReal +
            (PParabolic.wholeSpaceCapacity hn p (K i) h h0 hh).toReal +
            (PParabolic.wholeSpaceCapacity hn p (K (i+1)) h hp hh).toReal ∧
          (PParabolic.wholeSpaceCapacity hn p (K (i-1)) h hm hh).toReal +
            (PParabolic.wholeSpaceCapacity hn p (K i) h h0 hh).toReal +
            (PParabolic.wholeSpaceCapacity hn p (K (i+1)) h hp hh).toReal ≤
            Cstruct * B₀ * (h/A₀) ^ (1/(p.val.val-1)) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val *
              PParabolic.Capacity.Necessity.dyadicTime i ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
  obtain ⟨Cstruct,hC,hdata⟩ := remainder_waiting_penalty_source_growth hn p Cg hCg
  refine ⟨Cstruct,hC,?_,?_,hdata⟩
  · intro B₀ ε₀ hB₀ hε₀
    obtain ⟨A,hA,hpos,hsmall,hratio⟩ :=
      remainder_waiting_choose_height_factor p.val.val Cstruct B₀ ε₀ p.property hC hB₀ hε₀
    refine ⟨A,hA,hpos,hsmall,?_⟩
    intro a ha
    have hr := hratio a ha
    have hApos : 0 < A := by linarith
    exact ⟨div_pos ha hApos,div_le_self ha.le hA.le,hr,by rw [hr]; exact hsmall⟩
  · intro i j t ht hs
    exact remainder_closed_dyadic_band_neighbors j i t ht hs
end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak

private theorem whole_space_raw_energy_local_energy {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ u g) (a b : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b u g := by
  refine ⟨?_, ?_, ?_⟩
  · exact h.1.mono_measure (by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    rw [Measure.prod_restrict]
    simp only [Measure.restrict_univ]
    exact Measure.restrict_le_self)
  · exact h.2.1.mono_measure (by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    rw [Measure.prod_restrict]
    simp only [Measure.restrict_univ]
    exact Measure.restrict_le_self)
  · intro D hD hDcompact _ c d _ hcd _
    exact h.2.2 D hD hDcompact c d hcd (Set.subset_univ _)
end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem bounded_source_memLp_top_on_whole_space_cylinder {n : ℕ}
    (f : PParabolic.Space n × ℝ → ℝ) (M : ℝ)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ z, ‖f z‖ ≤ M)
    (a b : ℝ) : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b) := by
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b ≤ volume := by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    rw [Measure.prod_restrict]
    exact Measure.restrict_le_self
  exact memLp_top_of_bound (hf.mono_measure hmeasure) M (Eventually.of_forall hb)

private theorem continuous_from_zero_past_and_continuous_future {n : ℕ}
    (u : PParabolic.Space n × ℝ → ℝ) (b c : ℝ) (hbc : b < c)
    (hfuture : ∀ z, b < z.2 → ContinuousAt u z)
    (hzero : ∀ z, z.2 < c → u z = 0) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : b < z.2
  · exact hfuture z hz
  · have hzc : z.2 < c := (le_of_not_gt hz).trans_lt hbc
    have hev : ∀ᶠ y in 𝓝 z, u y = 0 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hzc] with y hy
      exact hzero y hy
    apply continuousAt_const.congr
    filter_upwards [hev] with y hy
    exact hy.symm
end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak

private theorem whole_space_time_band_integral_product {n : ℕ}
    (f : PParabolic.Space n × ℝ → ℝ) (D : Set (PParabolic.Space n)) (a b : ℝ) :
    (∫ y in (D ×ˢ Icc a b), f y ∂volume) =
      ∫ y, f y ∂((volume.restrict D).prod (volume.restrict (Icc a b))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter Wiener
open scoped Topology

private theorem continuous_on_indicator_with_open_zero_collar {n : ℕ}
    (D E : Set (PParabolic.Space n)) (J : Set ℝ) (hD : IsOpen D) (hE : IsOpen E)
    (hJ : IsOpen J) (hcover : Dᶜ ⊆ E)
    (v u : PParabolic.Space n × ℝ → ℝ) (hv : ContinuousOn v (D ×ˢ J))
    (hzero : ∀ z ∈ (D ∩ E) ×ˢ J, v z = 0)
    (hu : ∀ z, z.2 ∈ J → u z = D.indicator (fun x => v (x,z.2)) z.1) :
    ContinuousOn u ((Set.univ : Set (PParabolic.Space n)) ×ˢ J) := by
  intro z hz
  have ht : z.2 ∈ J := hz.2
  apply ContinuousAt.continuousWithinAt
  by_cases hd : z.1 ∈ D
  · have hz' : z ∈ D ×ˢ J := ⟨hd,ht⟩
    have hvz : ContinuousAt v z := hv.continuousAt ((hD.prod hJ).mem_nhds hz')
    apply hvz.congr
    filter_upwards [(hD.prod hJ).mem_nhds hz'] with y hy
    rw [hu y hy.2, indicator_of_mem hy.1]
  · have he : z.1 ∈ E := hcover hd
    have hz' : z ∈ E ×ˢ J := ⟨he,ht⟩
    apply continuousAt_const.congr
    filter_upwards [(hE.prod hJ).mem_nhds hz'] with y hy
    rw [hu y hy.2]
    by_cases hyD : y.1 ∈ D
    · rw [indicator_of_mem hyD, hzero y ⟨⟨hyD,hy.1⟩,hy.2⟩]
    · rw [indicator_of_notMem hyD]
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology

private theorem continuous_on_indicator_with_ae_zero_collar {n : ℕ}
    (D E : Set (PParabolic.Space n)) (J : Set ℝ) (hD : IsOpen D) (hE : IsOpen E)
    (hJ : IsOpen J) (hcover : Dᶜ ⊆ E)
    (v u : PParabolic.Space n × ℝ → ℝ) (hv : ContinuousOn v (D ×ˢ J))
    (hzero : v =ᵐ[volume.restrict ((D ∩ E) ×ˢ J)] (fun _ => 0))
    (hu : ∀ z, z.2 ∈ J → u z = D.indicator (fun x => v (x,z.2)) z.1) :
    ContinuousOn u ((Set.univ : Set (PParabolic.Space n)) ×ˢ J) := by
  have ho : IsOpen ((D ∩ E) ×ˢ J) := (hD.inter hE).prod hJ
  have hv' : ContinuousOn v ((D ∩ E) ×ˢ J) := hv.mono (by
    intro z hz
    exact ⟨hz.1.1,hz.2⟩)
  have hz : EqOn v (fun _ => 0) ((D ∩ E) ×ˢ J) :=
    Measure.eqOn_open_of_ae_eq hzero ho hv' continuousOn_const
  exact continuous_on_indicator_with_open_zero_collar D E J hD hE hJ hcover v u hv hz hu
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology

private theorem indicator_zero_of_continuous_ae_zero {n : ℕ}
    (D : Set (PParabolic.Space n)) (J : Set ℝ) (hD : IsOpen D) (hJ : IsOpen J)
    (v u : PParabolic.Space n × ℝ → ℝ) (hv : ContinuousOn v (D ×ˢ J))
    (hzero : v =ᵐ[volume.restrict (D ×ˢ J)] (fun _ => 0))
    (hu : ∀ z, z.2 ∈ J → u z = D.indicator (fun x => v (x,z.2)) z.1) :
    ∀ z, z.2 ∈ J → u z = 0 := by
  have hz : EqOn v (fun _ => 0) (D ×ˢ J) :=
    Measure.eqOn_open_of_ae_eq hzero (hD.prod hJ) hv continuousOn_const
  intro z ht
  rw [hu z ht]
  by_cases hd : z.1 ∈ D
  · rw [indicator_of_mem hd, hz ⟨hd,ht⟩]
  · rw [indicator_of_notMem hd]
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology

private theorem indicator_zero_from_ae_initial_strip {n : ℕ}
    (D : Set (PParabolic.Space n)) (J : Set ℝ) (hD : IsOpen D) (hJ : IsOpen J)
    (v u : PParabolic.Space n × ℝ → ℝ) (hv : ContinuousOn v (D ×ˢ J))
    (hzero : ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ J), u y = 0)
    (hu : ∀ z, z.2 ∈ J → u z = D.indicator (fun x => v (x,z.2)) z.1) :
    ∀ z, z.2 ∈ J → u z = 0 := by
  have hsub : D ×ˢ J ⊆ (univ : Set (PParabolic.Space n)) ×ˢ J := by
    intro y hy
    exact ⟨trivial,hy.2⟩
  have hzero' := hzero.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hvzero : v =ᵐ[volume.restrict (D ×ˢ J)] (fun _ => 0) := by
    filter_upwards [hzero',ae_restrict_mem (hD.prod hJ).measurableSet] with y hy hyD
    rw [hu y hyD.2, indicator_of_mem hyD.1] at hy
    exact hy
  exact indicator_zero_of_continuous_ae_zero D J hD hJ v u hv hvzero hu
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology

private theorem continuous_on_indicator_from_ae_source_collar {n : ℕ}
    (D E : Set (PParabolic.Space n)) (J : Set ℝ) (hD : IsOpen D) (hE : IsOpen E)
    (hJ : IsOpen J) (hcover : Dᶜ ⊆ E)
    (v u : PParabolic.Space n × ℝ → ℝ) (hv : ContinuousOn v (D ×ˢ J))
    (hzero : ∀ᵐ y ∂volume.restrict ((D ∩ E) ×ˢ J), u y = 0)
    (hu : ∀ z, z.2 ∈ J → u z = D.indicator (fun x => v (x,z.2)) z.1) :
    ContinuousOn u ((Set.univ : Set (PParabolic.Space n)) ×ˢ J) := by
  have hz : v =ᵐ[volume.restrict ((D ∩ E) ×ˢ J)] (fun _ => 0) := by
    filter_upwards [hzero,ae_restrict_mem ((hD.inter hE).prod hJ).measurableSet] with y hy hym
    rw [hu y hym.2,indicator_of_mem hym.1.1] at hy
    exact hy
  exact continuous_on_indicator_with_ae_zero_collar D E J hD hE hJ hcover v u hv hz hu
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology

private theorem spacetime_ae_zero_of_ae_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (J : Set ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u volume)
    (hsec : ∀ᵐ t ∂volume.restrict J, ∀ᵐ x ∂volume.restrict D, u (x,t) = 0) :
    ∀ᵐ y ∂volume.restrict (D ×ˢ J), u y = 0 := by
  have hμ : (volume.restrict D).prod (volume.restrict J) = volume.restrict (D ×ˢ J) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hm : AEStronglyMeasurable u ((volume.restrict D).prod (volume.restrict J)) := by
    rw [hμ]
    exact hu.mono_measure Measure.restrict_le_self
  have hz : u =ᵐ[(volume.restrict D).prod (volume.restrict J)] (fun _ => 0) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hm aestronglyMeasurable_const hsec
  rw [hμ] at hz
  exact hz
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology

private theorem spacetime_ae_zero_of_path_collar {n : ℕ}
    (D E : Set (PParabolic.Space n)) (J : Set ℝ) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (u : PParabolic.Space n × ℝ → ℝ) (P : ℝ → PParabolic.Space n → ℝ)
    (hu : AEStronglyMeasurable u volume)
    (hrep : ∀ᵐ t ∂volume.restrict J, ∀ᵐ x ∂volume.restrict D, u (x,t) = P t x)
    (hcollar : ∀ᵐ t ∂volume.restrict J,
      ∀ᵐ x ∂volume.restrict D, x ∈ E → P t x = 0) :
    ∀ᵐ y ∂volume.restrict ((D ∩ E) ×ˢ J), u y = 0 := by
  apply spacetime_ae_zero_of_ae_sections (D ∩ E) J u hu
  filter_upwards [hrep,hcollar] with t ht hc
  have hsub : volume.restrict (D ∩ E) ≤ volume.restrict D :=
    Measure.restrict_mono inter_subset_left le_rfl
  filter_upwards [ht.filter_mono (ae_mono hsub),hc.filter_mono (ae_mono hsub),
    ae_restrict_mem (hD.inter hE)] with x hx hcx hxE
  exact hx.trans (hcx hxE.2)
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology

private theorem continuous_indicator_of_path_collar {n : ℕ}
    (D E : Set (PParabolic.Space n)) (J : Set ℝ) (hD : IsOpen D) (hE : IsOpen E)
    (hJ : IsOpen J) (hcover : Dᶜ ⊆ E)
    (v u : PParabolic.Space n × ℝ → ℝ) (P : ℝ → PParabolic.Space n → ℝ)
    (hv : ContinuousOn v (D ×ˢ J)) (huMeas : AEStronglyMeasurable u volume)
    (hrep : ∀ᵐ t ∂volume.restrict J, ∀ᵐ x ∂volume.restrict D, u (x,t) = P t x)
    (hcollar : ∀ᵐ t ∂volume.restrict J,
      ∀ᵐ x ∂volume.restrict D, x ∈ E → P t x = 0)
    (hu : ∀ z, z.2 ∈ J → u z = D.indicator (fun x => v (x,z.2)) z.1) :
    ContinuousOn u ((univ : Set (PParabolic.Space n)) ×ˢ J) := by
  have hz := spacetime_ae_zero_of_path_collar D E J hD.measurableSet hE.measurableSet u P huMeas hrep hcollar
  exact continuous_on_indicator_from_ae_source_collar D E J hD hE hJ hcover v u hv hz hu
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology

private theorem spacetime_collar_of_subtype_path {n : ℕ}
    (D E : Set (PParabolic.Space n)) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (b T : ℝ) (v u : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Space n → ℝ)
    (huMeas : AEStronglyMeasurable u volume)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂volume.restrict D, v (x,t.val) = P t x)
    (hcollar : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ᵐ x ∂volume.restrict D, x ∈ E → P t x = 0)
    (hu : ∀ z, z.2 ∈ Ioo b T → u z = D.indicator (fun x => v (x,z.2)) z.1) :
    ∀ᵐ y ∂volume.restrict ((D ∩ E) ×ˢ Ioo b T), u y = 0 := by
  apply spacetime_ae_zero_of_ae_sections (D ∩ E) (Ioo b T) u huMeas
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hrep] with t ht
  have hsub : volume.restrict (D ∩ E) ≤ volume.restrict D :=
    Measure.restrict_mono inter_subset_left le_rfl
  filter_upwards [ht.filter_mono (ae_mono hsub), (hcollar t).filter_mono (ae_mono hsub),
    ae_restrict_mem (hD.inter hE)] with x hx hzero hxDE
  rw [hu (x,t.val) t.property,indicator_of_mem hxDE.1,hx]
  exact hzero hxDE.2
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology

private theorem continuous_indicator_of_subtype_path_collar {n : ℕ}
    (D E : Set (PParabolic.Space n)) (hD : IsOpen D) (hE : IsOpen E) (hcover : Dᶜ ⊆ E)
    (b T : ℝ) (v u : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Space n → ℝ)
    (hv : ContinuousOn v (D ×ˢ Ioo b T)) (huMeas : AEStronglyMeasurable u volume)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂volume.restrict D, v (x,t.val) = P t x)
    (hcollar : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ᵐ x ∂volume.restrict D, x ∈ E → P t x = 0)
    (hu : ∀ z, z.2 ∈ Ioo b T → u z = D.indicator (fun x => v (x,z.2)) z.1) :
    ContinuousOn u ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T) := by
  have hz := spacetime_collar_of_subtype_path D E hD.measurableSet hE.measurableSet b T v u P huMeas hrep hcollar hu
  exact continuous_on_indicator_from_ae_source_collar D E (Ioo b T) hD hE isOpen_Ioo hcover v u hv hz hu
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

private theorem remainder_waiting_choose_a_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})

    (Cg B₀ : ℝ) (hCg : 0 < Cg) (hB₀ : 0 < B₀) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ (∃ εwait : ℝ, ε₀ = εwait ∧ ∃ Q : ℝ, 0 < Q ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ εwait →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p.val Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) →
    (∃ τ : ℝ, ∀ (x : PParabolic.Space n) (t : ℝ), t < τ → U (x,t) = 0) →
    (∀ t : ℝ, t < 0 →
      let A := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t))
      BddAbove A ∧ sSup A ≤ Q * ε * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ∧
    (∀ t : ℝ, t < 0 → U (0,t) = 0) ∧
    (∀ τ : ℝ, τ < 0 → (∀ x t, τ ≤ t → f (x,t) = 0) → U (0,0) = 0)) ∧ ∃ A : ℝ, 1 < A ∧
      C * B₀ * (1 / A) ^ (1 / (p.val.val - 1)) ≤ ε₀ ∧
      (∀ a : ℝ, 0 < a → (a / A) / a = 1 / A) ∧
    ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀)
      (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F : ℕ → Set (PParabolic.Space n × ℝ)),
    let h := a / A
    (∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) →
    (∀ i ∈ I, s i = PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) →
    (∀ j ∈ I, ∀ R : ℝ, 0 < R →
      ∀ hK : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
        (PParabolic.wholeSpaceCapacity hn p
          (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) a hK ha).toReal ≤
          Cg * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) →
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let m : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, Continuous (u j)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) G ∧
        ∀ x y : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ x y (u j)
          (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) G) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∃ τ : ℝ, τ < 0 ∧ ∀ j (x : PParabolic.Space n) (t : ℝ), τ ≤ t →
        ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ h) ∧
      (∃ Csource : ℝ, C = Csource ∧ ∀ (j : ℕ) (k : ℤ) (R : ℝ), 0 < R →
        (∫ y in (PParabolic.euclideanBall R ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k)),
          ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
          Csource * B₀ * (h/a) ^ (1/(p.val.val-1)) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val *
            PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ∧
      (∀ j t, t ≤ 0 → u j (0,t) = 0) ∧
      (∃ lo hi : ℝ, lo < 0 ∧ 0 < hi ∧
        ∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p.val Set.univ lo hi (u j) G) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      U (0,0) = 0 ∧ Continuous U ∧ (∀ z, 0 ≤ U z ∧ U z ≤ h ∧ ψ z ≤ U z) ∧
      (∀ i ∈ I, ∀ z, ψi i z = h → U z = h) := by
  classical
  obtain ⟨Q,ε₀,hQ,hε₀,hwait⟩ := PParabolic.Boundary.Internal.Necessity.forced_waiting_source_lemma hn p.val p.property
  obtain ⟨C,hC,hsmall,hband,hsource⟩ := remainder_waiting_penalty_source_growth_complete hn p Cg hCg
  obtain ⟨A,hA,hpos,hε,hscale⟩ := hsmall B₀ ε₀ hB₀ hε₀
  refine ⟨ε₀,C,hε₀,hC,⟨ε₀,rfl,Q,hQ,hwait⟩,A,hA,hε,?_,?_⟩
  · intro a ha
    exact (hscale a ha).2.2.1
  ·
    intro a R₀ ha hR₀ I s ψi F
    dsimp only
    intro hdata hdyadic hGj
    have hh : 0 < a / A := div_pos ha (by linarith)
    have hha : a / A ≤ a := div_le_self ha.le hA.le
    obtain ⟨b,t₁,t₂,hbt,ht12,ht20,hstrip,U,u,huB,huzero,huMeas,hsrc,hpaths,hpin,hconv,hdetail,hfuture,hinit,hcompactzero,hAEzero,hzeroext,hzerofuture,hzeroextdata,hmono,hsupport,Cmass,hCmass,hmass,henergy,hfull,hglobal,hpath,hrestriction,huBound,hsourceSupport,hsandwich⟩ :=
      hsource a (a/A) B₀ R₀ ha hh hha hB₀ hR₀ I s ψi F hdata hdyadic hGj
    have hcontinuous_future : ∀ j (z : PParabolic.Space n × ℝ), b < z.2 → ContinuousAt (u j) z := by
      intro j z hzb
      let T := max t₂ z.2 + 1
      have htT : t₂ < T := by dsimp [T]; linarith [le_max_left t₂ z.2]
      have hzT : z.2 < T := by dsimp [T]; linarith [le_max_right t₂ z.2]
      obtain ⟨L,hT,hLeq,hpE,paths,v,hsol,hrep,huid,hinit,hcollar⟩ := hdetail T htT
      let m : ℝ := if I.Nonempty then a/A else 0
      let c := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b T + 1
      have hm : 0 ≤ m := by dsimp [m]; split <;> positivity
      have hTL : T ≤ max T t₂ + 1 := by linarith [le_max_left T t₂]
      have hcL : c < L := by
        have hpmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property (3*R₀) m b hm hTL
        dsimp [c] at *
        rw [hLeq]
        linarith
      let D := PParabolic.euclideanBall (n := n) L
      let E : Set (PParabolic.Space n) := {x | c < PParabolic.spatialLength x}
      have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall L
      have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
      have hE : IsOpen E := isOpen_lt continuous_const hlen
      have hcover : Dᶜ ⊆ E := by
        intro x hx
        have hxL : L ≤ PParabolic.spatialLength x := le_of_not_gt hx
        exact hcL.trans_le hxL
      have hv : ContinuousOn (v j) (D ×ˢ Ioo b T) :=
        (hrep j T hT).1.mono (by intro y hy; exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩)
      have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂volume.restrict D, v j (x,t.val) = ((paths j T hT).interior t : PParabolic.Space n → ℝ) x := (hrep j T hT).2
      have hcollar' : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ᵐ x ∂volume.restrict D,
          x ∈ E → ((paths j T hT).interior t : PParabolic.Space n → ℝ) x = 0 := by
        intro t
        have hhcol := (hcollar j L le_rfl).1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
        filter_upwards [hhcol] with x hx hxE
        apply hx
        exact (le_of_lt hxE)
      have hc := continuous_indicator_of_subtype_path_collar D E hD hE hcover b T
        (v j) (u j) (fun t => (paths j T hT).interior t) hv (huMeas j) hrep' hcollar' (huid j)
      exact hc.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,hzb,hzT⟩)
    have huContinuous : ∀ j, Continuous (u j) := by
      intro j
      obtain ⟨G,δ,hδ,hraw,hforced,hzero⟩ := hAEzero j
      let T := max t₂ (b+2*δ) + 1
      have htT : t₂ < T := by dsimp [T]; linarith [le_max_left t₂ (b+2*δ)]
      have hδT : b+2*δ < T := by dsimp [T]; linarith [le_max_right t₂ (b+2*δ)]
      obtain ⟨L,hT,hLeq,hpE,paths,v,hsol,hrep,huid,hinit,hcollar⟩ := hdetail T htT
      let D := PParabolic.euclideanBall (n := n) L
      let J := Ioo b (b+2*δ)
      have hv : ContinuousOn (v j) (D ×ˢ J) :=
        (hrep j T hT).1.mono (by
          intro y hy
          exact ⟨subset_closure hy.1,hy.2.1.le,(hy.2.2.trans hδT).le⟩)
      have hzeroU : ∀ᵐ y ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ J), u j y = 0 := by
        filter_upwards [hzero] with y hy
        exact hy.1
      have huid' : ∀ z, z.2 ∈ J → u j z = D.indicator (fun x => v j (x,z.2)) z.1 := by
        intro y hy
        exact huid j y ⟨hy.1,hy.2.trans hδT⟩
      have hstripZero := indicator_zero_from_ae_initial_strip D J (PParabolic.Analysis.isOpen_euclideanBall L) isOpen_Ioo
        (v j) (u j) hv hzeroU huid'
      apply continuous_from_zero_past_and_continuous_future (u j) b (b+2*δ) (by linarith) (hcontinuous_future j)
      intro y hy
      by_cases hyb : y.2 ≤ b
      · exact huzero j y hyb
      · exact hstripZero y ⟨lt_of_not_ge hyb,hy⟩
    have huWaiting : ∀ j, (∀ t : ℝ, t < 0 → u j (0,t) = 0) ∧ u j (0,0) = 0 := by
      intro j
      let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
      let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0
      let ε := C * B₀ * (1 / A) ^ (1 / (p.val.val - 1))
      obtain ⟨G,hraw,hforced⟩ := hglobal j
      have hlocal : ∀ x y : ℝ, x < y → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p.val Set.univ x y (u j) G := by
        intro x y _hxy
        exact whole_space_raw_energy_local_energy p.val (u j) G hraw x y
      have hfmeas : AEStronglyMeasurable f volume := by
        simpa only [f,ψ,← Measure.volume_eq_prod] using (hsrc j).1
      have hfbound : ∀ y, ‖f y‖ ≤ ((j+1 : ℕ) : ℝ) * (a/A) := by
        intro y
        rw [Real.norm_eq_abs, abs_of_nonneg ((hsrc j).2.2 y).1]
        exact ((hsrc j).2.2 y).2
      have hfLp : ∀ x y : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) x y) := by
        intro x y
        exact bounded_source_memLp_top_on_whole_space_cylinder f _ hfmeas hfbound x y
      have hfcompact : ∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0 := by
        refine ⟨tsupport f, ?_, ?_⟩
        · exact (hsrc j).2.1
        · intro z hz
          exact image_eq_zero_of_notMem_tsupport hz
      have hfnonneg : ∀ y, 0 ≤ f y := fun y => ((hsrc j).2.2 y).1
      have hub : ∃ M : ℝ, ∀ y, |u j y| ≤ M := by
        refine ⟨a/A,?_⟩
        intro y
        rw [abs_of_nonneg ((huBound j y).1)]
        exact (huBound j y).2
      have hratio : (a/A)/a = 1/A := (hscale a ha).2.2.1
      have hgrowth : ∀ R : ℝ, 0 < R → ∀ k : ℤ,
          (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
            (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
            ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
        intro R hR k
        rw [← whole_space_time_band_integral_product f (PParabolic.euclideanBall R)]
        obtain ⟨hm,h0,hp,hfirst,hsecond⟩ := hsandwich j k R hR
        exact hfirst.trans (by simpa only [hratio,ε,f,ψ] using hsecond)
      have hpre : ∃ τ : ℝ, ∀ (x : PParabolic.Space n) (t : ℝ), t < τ → u j (x,t) = 0 := by
        refine ⟨b,?_⟩
        intro x t ht
        exact huzero j (x,t) ht.le
      have hended : ∀ (x : PParabolic.Space n) (t : ℝ), t₂ / 2 ≤ t → f (x,t) = 0 := by
        intro x t ht
        have hψ : ψ (x,t) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hx
          have hmem := hstrip hx
          linarith [hmem.2.2]
        dsimp [f]
        rw [hψ,max_eq_right (sub_nonpos.mpr (huBound j (x,t)).1),mul_zero]
      have hw := hwait ε hpos.le hε (u j) f G hlocal (fun x y _ => hforced x y)
        hfLp hfcompact hfnonneg (huContinuous j) hub (fun z => (huBound j z).1) hgrowth hpre
      exact ⟨hw.2.1,hw.2.2 (t₂/2) (by linarith) hended⟩
    have hsourceEnd : ∃ τ : ℝ, τ < 0 ∧ ∀ j (x : PParabolic.Space n) (t : ℝ), τ ≤ t →
        ((j+1 : ℕ) : ℝ) * max ((if hI : I.Nonempty then I.sup' hI ψi else 0) (x,t)-u j (x,t)) 0 = 0 := by
      refine ⟨t₂/2,by linarith,?_⟩
      intro j x t ht
      have hψ : (if hI : I.Nonempty then I.sup' hI ψi else 0) (x,t) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hx
        have hmem := hstrip hx
        linarith [hmem.2.2]
      rw [hψ,max_eq_right (sub_nonpos.mpr (huBound j (x,t)).1),mul_zero]
    have hhom : ∃ lo hi : ℝ, lo < 0 ∧ 0 < hi ∧
        ∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p.val Set.univ lo hi (u j) G := by
      refine ⟨t₂/2,1,by linarith,by norm_num,?_⟩
      intro j
      obtain ⟨G,hraw,heq⟩ := hglobal j
      refine ⟨G,whole_space_raw_energy_local_energy p.val (u j) G hraw _ _,?_⟩
      let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
      let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0
      have hfzero : ∀ (x : PParabolic.Space n) (t : ℝ), t₂/2 ≤ t → f (x,t) = 0 := by
        intro x t ht
        have hψ : ψ (x,t) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hx
          have hmem := hstrip hx
          linarith [hmem.2.2]
        dsimp [f]
        rw [hψ,max_eq_right (sub_nonpos.mpr (huBound j (x,t)).1),mul_zero]
      have heq0 := PParabolic.Boundary.Internal.Necessity.forced_waiting_source_free_window p.val (u j) f G (t₂/2) 1 (t₂/2)
        (heq (t₂/2) 1) le_rfl hfzero
      intro φ
      simpa using heq0 φ
    have hUzero : U ((0 : PParabolic.Space n),0) = 0 := by
      have hb0 : b < 0 := hbt.trans (ht12.trans_lt ht20)
      have ht := (hconv {((0 : PParabolic.Space n),0)} isCompact_singleton
        (singleton_subset_iff.mpr ⟨trivial,hb0⟩)).tendsto_at (mem_singleton _)
      have hzero : (fun j => u j ((0 : PParabolic.Space n),0)) = (fun _ : ℕ => 0) := by
        funext j
        exact (huWaiting j).2
      rw [hzero] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let m : ℝ := if I.Nonempty then a/A else 0
    have hm : 0 ≤ m := by dsimp [m]; split <;> positivity
    have hmh : m ≤ a/A := by
      by_cases hi : I.Nonempty
      · simp only [m,if_pos hi]
        exact le_rfl
      · simp only [m,if_neg hi]
        exact hh.le
    obtain ⟨hψc,hψcompact,hψb,hψdom,hempty,hcylinder⟩ :=
      PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ (a/A) hR₀ hh.le I s ψi F hdata
    have hψm : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ m := by
      intro z
      by_cases hi : I.Nonempty
      · simpa only [m,if_pos hi] using hψb z
      · have hψzero : ψ = 0 := hempty (Finset.not_nonempty_iff_eq_empty.mp hi)
        simp [m,hi,hψzero]
    have hUbounds : ∀ z, 0 ≤ U z ∧ U z ≤ m ∧ ψ z ≤ U z := by
      intro z
      by_cases hz : z.2 ≤ b
      · have hψzero : ψ z = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hz'
          have hs := hstrip hz'
          linarith [hs.2.1]
        have hUzero' : U z = 0 := by
          have hpz := hpin z.2 z le_rfl
          simpa only [if_pos hz] using hpz
        rw [hUzero',hψzero]
        exact ⟨le_rfl,hm,le_rfl⟩
      · have hzb : b < z.2 := lt_of_not_ge hz
        let T := z.2
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b H + 3
        have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
        have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
        have hbH : b < H := hbt.trans (ht12.trans_lt htH)
        have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b H + 2 < L := by dsimp [L]; linarith
        have hR : 0 < 3*R₀ := by positivity
        have hRL : 3*R₀ < L := by
          have hhR := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) m b H hm hbH.le
          dsimp [L]
          linarith
        obtain ⟨_hpE,_P,_Q,_u,_v,V,_W,_hP,_hQ,_hu,_hv,_hV,_hW,_huq,_hvq,_hUq,_hVq,hVred,_⟩ :=
          PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p (3*R₀) L L m b t₁ t₂ H
            hR hbt ht12 htH hL le_rfl ψ hψc hψm hstrip
        have hpz := hpin T z le_rfl
        change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at hpz
        rw [if_neg hz] at hpz
        by_cases hx : z.1 ∈ PParabolic.euclideanBall L
        · rw [indicator_of_mem hx] at hpz
          have hV := hVred z ⟨hx,hzb,hTH.le⟩
          rw [hV.1] at hpz
          rw [hpz]
          exact hV.2.2
        · rw [indicator_of_notMem hx] at hpz
          have hψz : ψ z = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            intro hzs
            have hs := hstrip hzs
            exact hx (lt_trans hs.1 hRL)
          rw [hpz,hψz]
          exact ⟨le_rfl,hm,le_rfl⟩
    have hR : 0 < 3*R₀ := by positivity
    have hUzeroPast : ∀ z, z.2 ≤ b → U z = 0 := by
      intro z hz
      have hpz := hpin z.2 z le_rfl
      simpa only [if_pos hz] using hpz
    have hcontFuture : ∀ z, b < z.2 → ContinuousAt U z := by
      intro z hz
      let T := z.2 + 1
      let H := max T t₂ + 1
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b H + 3
      let L' := max L (PParabolic.spatialLength z.1 + 1)
      have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
      have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
      have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b H + 2 < L := by dsimp [L]; linarith
      have hLL : L ≤ L' := le_max_left _ _
      obtain ⟨_hpE,_P,_Q,_u,_v,V,W,_hP,_hQ,_hu,_hv,_hV,hWcont,_huq,_hvq,_hUq,_hVq,hVred,_hWred,_hVzero,_hWzero,_hveq,hext⟩ :=
        PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p (3*R₀) L L' m b t₁ t₂ H
          hR hbt ht12 htH hL hLL ψ hψc hψm hstrip
      let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T
      have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
      have hzQ : z ∈ Q := by
        refine ⟨?_,hz,?_⟩
        · change PParabolic.spatialLength z.1 < L'
          dsimp [L']
          linarith [le_max_right L (PParabolic.spatialLength z.1 + 1)]
        · dsimp [T]; linarith
      have hUV : EqOn U W Q := by
        intro y hy
        have h := (hpin T) y hy.2.2.le
        change U y = if y.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) y.1 at h
        rw [if_neg (not_le.mpr hy.2.1)] at h
        have hid : (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) =
            (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) := by
          apply indicator_congr
          intro x hx
          have hv := hVred (x,y.2) ⟨hx,hy.2.1,hy.2.2.le.trans hTH.le⟩
          change (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal = V (x,y.2)
          rw [hv.1]
          exact EReal.toReal_coe _
        rw [hid] at h
        have he := congrFun (hext y.2 ⟨hy.2.1.le,hy.2.2.le.trans hTH.le⟩) y.1
        rw [indicator_of_mem hy.1] at he
        exact h.trans he
      have hWc : ContinuousOn W Q := hWcont.mono (fun y hy =>
        ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le.trans hTH.le⟩)
      have hUc : ContinuousOn U Q := hWc.congr (fun y hy => hUV hy)
      exact hUc.continuousAt (hQopen.mem_nhds hzQ)
    have hinitial : ∃ δ : ℝ, 0 < δ ∧ ∀ z, z.2 < b + δ → U z = 0 := by
      let T : ℝ := 0
      let H := max T t₂ + 1
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b H + 3
      have htH : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
      have hbH : b < H := hbt.trans (ht12.trans_lt htH)
      have hRL : 3*R₀ < L := by
        have hhR := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (3*R₀) m b H hm hbH.le
        dsimp [L]
        linarith
      have hLpos : 0 < L := hR.trans hRL
      have hsΩ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b := by
        intro z hz
        have hz' := hstrip hz
        exact ⟨lt_trans hz'.1 hRL,hbt.trans_le hz'.2.1⟩
      obtain ⟨V,_hVc,_hVw,_hVb,_hVbot,_hVlat,_hVtrace,_hVoff,_hVoff',_hVsp,_hVmin,hVred,hstrip,_⟩ :=
        PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p.val (Or.inr p.property) L b m hLpos hm ψ hψc hψcompact hsΩ hψm
      obtain ⟨ε,hε,hVzero⟩ := hstrip
      have hb0 : b < 0 := hbt.trans_le (ht12.trans ht20.le)
      let δ := min ε (-b) / 2
      have hδ : 0 < δ := by
        have hm : 0 < min ε (-b) := lt_min hε (neg_pos.mpr hb0)
        dsimp [δ]
        linarith
      have hδeps : δ < ε := by dsimp [δ]; have hm := min_le_left ε (-b); linarith
      have hδb : b + δ < 0 := by dsimp [δ]; have hm := min_le_right ε (-b); linarith
      refine ⟨δ,hδ,?_⟩
      intro z hz
      by_cases hzb : z.2 ≤ b
      · exact hUzeroPast z hzb
      · have hbtz : b < z.2 := lt_of_not_ge hzb
        have hzT : z.2 ≤ T := by dsimp [T]; linarith
        have hpz := (hpin T) z hzT
        change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at hpz
        rw [if_neg hzb] at hpz
        by_cases hx : z.1 ∈ PParabolic.euclideanBall L
        · rw [indicator_of_mem hx] at hpz
          have hred := (hVred z ⟨hx,hbtz⟩).1
          rw [hred] at hpz
          have hV0 := hVzero z.1 hx z.2 ⟨hbtz,by linarith⟩
          rw [hpz,hV0]
          exact EReal.toReal_coe 0
        · rw [indicator_of_notMem hx] at hpz
          exact hpz
    have hUcontinuous : Continuous U := by
      apply continuous_iff_continuousAt.mpr
      intro z
      by_cases hz : b < z.2
      · exact hcontFuture z hz
      · obtain ⟨δ,hδ,hstrip⟩ := hinitial
        let O : Set (PParabolic.Space n × ℝ) := {z | z.2 < b + δ}
        have hO : IsOpen O := isOpen_lt continuous_snd continuous_const
        have hzO : z ∈ O := by change z.2 < b+δ; linarith [le_of_not_gt hz]
        have hcon : ContinuousOn U O :=
          continuousOn_const.congr (fun y hy => hstrip y hy)
        exact hcon.continuousAt (hO.mem_nhds hzO)
    have hgrowth_all : ∀ (j : ℕ) (k : ℤ) (R : ℝ), 0 < R →
        (∫ y in (PParabolic.euclideanBall R ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k)),
          ((j+1 : ℕ) : ℝ) * max ((if hI : I.Nonempty then I.sup' hI ψi else 0) y-u j y) 0 ∂volume) ≤
          C * B₀ * ((a/A)/a) ^ (1/(p.val.val-1)) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val *
            PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
      intro j k R hR
      obtain ⟨hm,h0,hp,hfirst,hsecond⟩ := hsandwich j k R hR
      exact hfirst.trans hsecond
    refine ⟨b,t₁,t₂,hbt,ht12,ht20,hstrip,U,u,huContinuous,hglobal,huzero,hsourceEnd,huBound,⟨C,rfl,hgrowth_all⟩,?_,hhom,hconv,hpin,hUzero,hUcontinuous,?_⟩
    · intro j t ht
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact (huWaiting j).1 t hlt
      · exact (huWaiting j).2
    · constructor
      · intro z
        exact ⟨(hUbounds z).1,(hUbounds z).2.1.trans hmh,(hUbounds z).2.2⟩
      · intro i hi z hψi
        have hlower : a/A ≤ U z := hψi ▸ (hψdom i hi z).trans (hUbounds z).2.2
        exact le_antisymm ((hUbounds z).2.1.trans hmh) hlower
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

private theorem remainder_waiting_parent {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})

    (Cg B₀ : ℝ) (hCg : 0 < Cg) (hB₀ : 0 < B₀) :
    ∃ A : ℝ, 1 < A ∧
    ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀)
      (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F Fminus : ℕ → Set (PParabolic.Space n × ℝ)),
    let h := a / A
    (∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) →
    (∀ i ∈ I, s i = PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) →
    (∀ j ∈ I, ∀ R : ℝ, 0 < R →
      ∀ hK : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
        (PParabolic.wholeSpaceCapacity hn p
          (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) a hK ha).toReal ≤
          Cg * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) →
    (∀ i ∈ I, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ Fminus i ⊆ V ∧
      ∀ z ∈ V, ψi i z = h) →
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let m : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧ ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      Continuous U ∧ U (0,0) = 0 ∧ (∀ z, 0 ≤ U z ∧ U z ≤ h) ∧
      (∀ i ∈ I, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ Fminus i ⊆ V ∧
        ∀ z ∈ V, U z = h) := by
  classical
  obtain ⟨ε₀,C,hε,hC,hwaitCert,A,hA,hsmall,hratio,hstep⟩ :=
    remainder_waiting_choose_a_paragraph hn p Cg B₀ hCg hB₀
  refine ⟨A,hA,?_⟩
  intro a R₀ ha hR₀ I s ψi F Fminus
  dsimp only
  intro hdata hdyadic hGj hnear
  obtain ⟨b,t₁,t₂,hbt,ht12,ht20,hstrip,U,u,hucont,hforced,hpre,hsourceEnd,hubound,hgrowth,huzero,hhom,hconv,hpin,hzero,hcont,hbounds,heq⟩ :=
    hstep a R₀ ha hR₀ I s ψi F hdata hdyadic hGj
  refine ⟨b,t₁,t₂,hbt,ht12,ht20,hstrip,U,hpin,hcont,hzero,?_,?_⟩
  · intro z
    exact ⟨(hbounds z).1,(hbounds z).2.1⟩
  · intro i hi
    obtain ⟨V,hV,hFV,hψV⟩ := hnear i hi
    exact ⟨V,hV,hFV,fun z hz => heq i hi z (hψV z hz)⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

theorem _root_.PParabolic.Boundary.Internal.Necessity.remainder_waiting_choose_a_structural {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})

 :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = (2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val + 1) ∧ 0 < C ∧
      (∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j q hq
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          F ⊆ interior G ∧
          G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
          (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
          (∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
          (∀ R : ℝ, 0 < R →
            (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
    ∃ ε₀ Cwait : ℝ, 0 < ε₀ ∧ 0 < Cwait ∧ (∃ εwait : ℝ, ε₀ = εwait ∧ ∃ Q : ℝ, 0 < Q ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ εwait →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p.val Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) →
    (∃ τ : ℝ, ∀ (x : PParabolic.Space n) (t : ℝ), t < τ → U (x,t) = 0) →
    (∀ t : ℝ, t < 0 →
      let A := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t))
      BddAbove A ∧ sSup A ≤ Q * ε * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ∧
    (∀ t : ℝ, t < 0 → U (0,t) = 0) ∧
    (∀ τ : ℝ, τ < 0 → (∀ x t, τ ≤ t → f (x,t) = 0) → U (0,0) = 0)) ∧ ∃ A : ℝ, 1 < A ∧
      Cwait * B₀ * (1 / A) ^ (1 / (p.val.val - 1)) ≤ ε₀ ∧
      (∀ a : ℝ, 0 < a → (a / A) / a = 1 / A) ∧
    ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀)
      (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F : ℕ → Set (PParabolic.Space n × ℝ)),
    let h := a / A
    (∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) →
    (∀ i ∈ I, s i = PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) →
    (∀ j ∈ I, ∀ R : ℝ, 0 < R →
      ∀ hK : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
        (PParabolic.wholeSpaceCapacity hn p
          (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) a hK ha).toReal ≤
          C * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) →
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let m : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, Continuous (u j)) ∧
      (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val Set.univ (u j) G ∧
        ∀ x y : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p.val Set.univ x y (u j)
          (fun z => ((j+1 : ℕ) : ℝ) * max (ψ z-u j z) 0) G) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∃ τ : ℝ, τ < 0 ∧ ∀ j (x : PParabolic.Space n) (t : ℝ), τ ≤ t →
        ((j+1 : ℕ) : ℝ) * max (ψ (x,t)-u j (x,t)) 0 = 0) ∧
      (∀ j z, 0 ≤ u j z ∧ u j z ≤ h) ∧
      (∃ Csource : ℝ, Cwait = Csource ∧ ∀ (j : ℕ) (k : ℤ) (R : ℝ), 0 < R →
        (∫ y in (PParabolic.euclideanBall R ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k)),
          ((j+1 : ℕ) : ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
          Csource * B₀ * (h/a) ^ (1/(p.val.val-1)) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val *
            PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ∧
      (∀ j t, t ≤ 0 → u j (0,t) = 0) ∧
      (∃ lo hi : ℝ, lo < 0 ∧ 0 < hi ∧
        ∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p.val Set.univ lo hi (u j) G) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      U (0,0) = 0 ∧ Continuous U ∧ (∀ z, 0 ≤ U z ∧ U z ≤ h ∧ ψ z ≤ U z) ∧
      (∀ i ∈ I, ∀ z, ψi i z = h → U z = h) := by
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hstruct⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_growth_capacity_display hn p
  obtain ⟨ε₀,Cwait,hε,hCwait,hwaitCert,A,hA,hcoeff,hratio,hdata⟩ :=
    Wiener.Necessity.remainder_waiting_choose_a_paragraph hn p C B₀ hCpos hB
  exact ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hstruct,
    ε₀,Cwait,hε,hCwait,hwaitCert,A,hA,hcoeff,hratio,hdata⟩

/-- For `0 ≤ ν`, `2 ^ (ν + 1) ≤ 2 * 4 ^ ν`. It turns the constant `2 ^ (ν + 1)` of `lem:growth-neighborhood` into
the constant `2 * 4 ^ ν` of the packaged waiting-time statement. -/
private theorem two_rpow_succ_le_two_mul_four_rpow (ν : ℝ) (hν : 0 ≤ ν) :
    (2 : ℝ)^(ν+1) ≤ 2*(4:ℝ)^ν := by
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by norm_num) hν) (by norm_num)

private theorem remainder_waiting_parent_structural {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})

 :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) ∧ 0 < C ∧
      (∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j q hq
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          F ⊆ interior G ∧
          G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
          (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
          (∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
          (∀ R : ℝ, 0 < R →
            (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
    ∃ A : ℝ, 1 < A ∧
    ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀)
      (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F Fminus : ℕ → Set (PParabolic.Space n × ℝ)),
    let h := a / A
    (∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) →
    (∀ i ∈ I, s i = PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) →
    (∀ j ∈ I, ∀ R : ℝ, 0 < R →
      ∀ hK : IsCompact (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
        (PParabolic.wholeSpaceCapacity hn p
          (F j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) a hK ha).toReal ≤
          C * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) →
    (∀ i ∈ I, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ Fminus i ⊆ V ∧
      ∀ z ∈ V, ψi i z = h) →
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    let m : ℝ := if I.Nonempty then h else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧ ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) m b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      Continuous U ∧ U (0,0) = 0 ∧ (∀ z, 0 ≤ U z ∧ U z ≤ h) ∧
      (∀ i ∈ I, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ Fminus i ⊆ V ∧
        ∀ z ∈ V, U z = h) := by
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hstruct⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_growth_capacity_display hn p
  have hp : 2 < p.val.val := p.property
  have hν : 0 ≤ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val := by
    unfold PParabolic.Capacity.Internal.Necessity.growthNu PParabolic.Capacity.Internal.Necessity.growthLambda
    apply div_nonneg _ (by linarith)
    have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith
  have hCle : C ≤ 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) := by
    rw [hC]; exact two_rpow_succ_le_two_mul_four_rpow _ hν
  obtain ⟨A,hA,hdata⟩ := remainder_waiting_parent hn p (2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val)) B₀ (by positivity) hB
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,_,rfl,by positivity,?_,A,hA,hdata⟩
  intro T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω
  obtain ⟨G,hG,hFG,hGbox,hGrad,hρ,hcap,hcapR⟩ := hstruct T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω
  have hs := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hq).1
  have key : ∀ R : ℝ, 0 < R →
      C * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.intrinsicTime j ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) ≤
        2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.intrinsicTime j ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := fun R hR =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hB.le)
      (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hs.le _)
  exact ⟨G,hG,hFG,hGbox,hGrad,hρ,fun R hR => (hcap R hR).trans (ENNReal.ofReal_le_ofReal (key R hR)),
    fun R hR => (hcapR R hR).trans (key R hR)⟩

end Wiener.Necessity


open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal
namespace Wiener.Necessity
theorem _root_.PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})

 : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p := by
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hstruct,A,hA,hparent⟩ :=
    Wiener.Necessity.remainder_waiting_parent_structural hn p
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hstruct,A,hA,?_⟩
  intro Θ hΘ hbΘ hzero hCstar hLs
  dsimp only
  intro a R₀ ha hR₀ I hI q hq hqrange G hG hFint hbox hfar hcap ψi hsmooth hbound hnear hsupp
  let F : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    PParabolic.Capacity.Internal.Necessity.outerRemainder (Θᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
      Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)))
      (PParabolic.intrinsicRadius p.val j (q j) (hq j))
  have htime (j : ℕ) : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by
    simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
  have hdata : ∀ i ∈ I, 0 < PParabolic.intrinsicTime i ∧ IsCompact (G i) ∧
      G i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime i) (-(3/2:ℝ)*PParabolic.intrinsicTime i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ G i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a/A := by
    intro i hi
    exact ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val i (q i) (hq i)).1,hG i,hbox i hi,
      hsmooth i hi,hsupp i hi,hbound i hi⟩
  have hdyadic : ∀ i ∈ I, PParabolic.intrinsicTime i = PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) := by
    intro i _hi
    exact htime i
  have hGj : ∀ j ∈ I, ∀ R : ℝ, 0 < R →
      ∀ hK : IsCompact (G j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)),
        (PParabolic.wholeSpaceCapacity hn p
          (G j ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)) a hK ha).toReal ≤
          C * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
    intro j hj R hR hK
    have hnonneg : 0 ≤ C * B₀ * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val *
        (PParabolic.intrinsicTime j) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
      have hspos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1
      exact mul_nonneg (mul_nonneg (mul_nonneg hCpos.le hB.le)
        (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hspos.le _)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcap j hj R hR)
    rw [ENNReal.toReal_ofReal hnonneg] at hh
    simpa only [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR,htime] using hh
  have hnear' : ∀ i ∈ I, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ F i ⊆ V ∧
      ∀ z ∈ V, ψi i z = a/A := by
    intro i hi
    obtain ⟨V,hV,hFV,hψ⟩ := hnear i hi
    exact ⟨V,hV,hFV,hψ⟩
  obtain ⟨b,t₁,t₂,hbt,ht12,ht20,hstrip,U,hpin,hcont,hvalue,hUb,hnearU⟩ :=
    hparent a R₀ ha hR₀ I PParabolic.intrinsicTime ψi G F hdata hdyadic hGj hnear'
  refine ⟨b,t₁,t₂,hbt,ht12,ht20,hstrip,U,hpin,hvalue,?_,?_⟩
  · intro z
    exact (hUb z).2
  · intro j hj
    obtain ⟨V,hV,hFV,hU⟩ := hnearU j hj
    exact ⟨V,hV,hFV,hU⟩
end Wiener.Necessity
