/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceCompactHorizon
public import PParabolic.Capacity.WholeSpace.WholeSpacePenaltyLimit
import PParabolic.Obstacle.Penalty.ContinuationObstacle
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison
open scoped Topology

/-- A finite family of the source obstacles, including the empty family,
fits in a single cylinder whose top is strictly before zero. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder
    {n : ℕ} (R₀ h : ℝ) (_hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → Set (PParabolic.Space n × ℝ))
    (hdata : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ tsupport (ψi i) ⊆ F i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ h) :
    let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
    Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ h) ∧
    (∀ i ∈ I, ∀ z, ψi i z ≤ ψ z) ∧
    (I = ∅ → ψ = 0) ∧
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ := by
  classical
  dsimp only
  let K : Set (PParabolic.Space n × ℝ) := ⋃ i ∈ I, F i
  have hK : IsCompact K := I.isCompact_biUnion fun i hi => (hdata i hi).2.1
  have hKloc : K ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Iio (0:ℝ) := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hi, hz⟩
    have ht := (hdata i hi).2.2.1 hz
    exact ⟨ht.1, lt_of_le_of_lt ht.2.2
      (mul_neg_of_neg_of_pos (by norm_num) (hdata i hi).1)⟩
  have hband : ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      K ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ := by
    by_cases hne : K.Nonempty
    · obtain ⟨z₁,hz₁,hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
      obtain ⟨z₂,hz₂,hmax⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
      refine ⟨z₁.2-1,z₁.2,z₂.2,by linarith, hmin hz₂, (hKloc hz₂).2, ?_⟩
      intro z hz
      exact ⟨(hKloc hz).1,hmin hz,hmax hz⟩
    · refine ⟨-2,-1,-1,by norm_num,le_rfl,by norm_num,?_⟩
      intro z hz
      exact False.elim (hne ⟨z,hz⟩)
  by_cases hI : I.Nonempty
  · simp only [dif_pos hI]
    let ψ : PParabolic.Space n × ℝ → ℝ := I.sup' hI ψi
    have hc : Continuous ψ := by
      refine Finset.sup'_induction hI ψi (p := fun f : PParabolic.Space n × ℝ → ℝ => Continuous f) ?_ ?_
      · intro f hf g hg
        exact hf.max hg
      · intro i hi
        exact (hdata i hi).2.2.2.1.continuous
    have hs : Function.support ψ ⊆ K := by
      refine Finset.sup'_induction hI ψi
        (p := fun f : PParabolic.Space n × ℝ → ℝ => Function.support f ⊆ K) ?_ ?_
      · intro f hf g hg
        exact (Function.support_sup f g).trans (union_subset hf hg)
      · intro i hi z hz
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi,
          (hdata i hi).2.2.2.2.1 (subset_closure hz)⟩⟩
    have hts : tsupport ψ ⊆ K := closure_minimal hs hK.isClosed
    have hcompact : HasCompactSupport ψ := hK.of_isClosed_subset isClosed_closure hts
    have hb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h := by
      intro z
      have he : ψ z = I.sup' hI (fun i => ψi i z) := Finset.sup'_apply hI ψi z
      rw [he]
      exact ⟨((hdata hI.choose hI.choose_spec).2.2.2.2.2 z).1.trans
        (Finset.le_sup' (fun i => ψi i z) hI.choose_spec),
        (Finset.sup'_le_iff hI (fun i => ψi i z)).2 fun i hi =>
          ((hdata i hi).2.2.2.2.2 z).2⟩
    refine ⟨hc,hcompact,hb,?_,?_,?_⟩
    · intro i hi z
      change ψi i z ≤ ψ z
      rw [show ψ z = I.sup' hI (fun i => ψi i z) from Finset.sup'_apply hI ψi z]
      exact Finset.le_sup' (fun i => ψi i z) hi
    · intro he
      exact False.elim (hI.ne_empty he)
    · obtain ⟨b,t₁,t₂,hb₁,h₁₂,h₂,hsub⟩ := hband
      exact ⟨b,t₁,t₂,hb₁,h₁₂,h₂,hts.trans hsub⟩
  · simp only [dif_neg hI]
    have hiempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    refine ⟨continuous_const,by simp [HasCompactSupport],?_,?_,?_,?_⟩
    · intro z
      exact ⟨le_rfl,hh⟩
    · intro i hi
      simp only [hiempty,Finset.notMem_empty] at hi
    · intro _
      trivial
    · refine ⟨-2,-1,-1,by norm_num,le_rfl,by norm_num,?_⟩
      simp only [tsupport_zero,empty_subset]

/-- The finite maximum of the source obstacles admits a whole-space potential,
and its zero-data penalty solutions converge locally uniformly on each horizon. -/
private theorem remainder_finite_potentials_use_source
    {n : ℕ} (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val})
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
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ z, U z ≤ h) ∧
      Continuous U ∧
      ContinuousAt U ((0 : PParabolic.Space n), 0) ∧
      (∀ z, b < z.2 → ContinuousAt U z) ∧
      (I = ∅ → ∀ z, U z = 0) ∧
      (∀ i ∈ I, ∀ z, ψi i z = h → U z = h) ∧
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      ∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) a b H + 3
        ∃ hbH : b < H,
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE hbH 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              U atTop K := by
  classical
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
  let a : ℝ := if I.Nonempty then h else 0
  obtain ⟨hc,hcompact,hb,hdom,hempty,b,t₁,t₂,hbt,ht,hend,hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψi F hdata
  have ha : 0 ≤ a := by dsimp [a]; split <;> positivity
  have hba : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z
    by_cases hi : I.Nonempty
    · have hae : a = h := by simp only [a,if_pos hi]
      rw [hae]
      exact hb z
    · have hz : ψ = 0 := hempty (Finset.not_nonempty_iff_eq_empty.mp hi)
      simp [a,hi,hz]
  have hR : 0 < 3*R₀ := by positivity
  obtain ⟨U,hzero,hpin,hconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn p (3*R₀) a b t₁ t₂
      hR hbt ht ψ hc hba hs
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
  have hcont0 : ContinuousAt U ((0 : PParabolic.Space n), 0) := by
    let T : ℝ := 1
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
    have hLpos : 0 < L := hR.trans hRL
    obtain ⟨_hpE,_P,_Q,_u,_v,V,_W,_hP,_hQ,_hu,_hv,hVcont,_hW,_huq,_hvq,_hUq,_hVq,hVred,_⟩ :=
      PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p (3*R₀) L L a b t₁ t₂ H
        hR hbt ht htH hL le_rfl ψ hc hba hs
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T
    have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
    have hzQ : ((0 : PParabolic.Space n),0) ∈ Q := by
      refine ⟨?_,?_,?_⟩
      · simpa [PParabolic.euclideanBall, PParabolic.spatialLength] using hLpos
      · linarith
      · dsimp [T]; norm_num
    have hUV : EqOn U V Q := by
      intro z hz
      have h := (hpin T).2 z hz.2.2.le
      change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at h
      rw [if_neg (not_le.mpr hz.2.1),indicator_of_mem hz.1] at h
      have hred := hVred z ⟨hz.1,hz.2.1,hz.2.2.le.trans hTH.le⟩
      rw [hred.1] at h
      exact h
    have hVc : ContinuousOn V Q := hVcont.mono (fun z hz =>
      ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le.trans hTH.le⟩)
    have hUc : ContinuousOn U Q := hVc.congr (fun z hz => hUV hz)
    exact hUc.continuousAt (hQopen.mem_nhds hzQ)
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
  refine ⟨b,t₁,t₂,hbt,ht,hend,U,hbounds,hUpper,hglobal,hcont0,hcontFuture,?_,?_,hzero,hpin,?_⟩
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
  · intro T
    have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
    obtain ⟨hpE,P,v,hP,hv,hc⟩ := hconv T
    exact ⟨hbt.trans (ht.trans_lt hm),hpE,P,v,hP,hv,hc⟩
end Wiener.Necessity
