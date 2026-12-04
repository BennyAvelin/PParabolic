/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenalization
public import PParabolic.Capacity.Evolution.Penalty.ContinuationPenalizationLimit
import PParabolic.Capacity.ReductionAndPenaltyConvergence
import PParabolic.Boundary.Necessity.SingularTailApplication
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison
open scoped Topology ENNReal NNReal

private theorem compact_obstacle_support_before_top {n : ℕ} (R b c : ℝ)
    (hbc : b < c) (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) :
    ∃ c0 : ℝ, b < c0 ∧ c0 < c ∧
      tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c0 := by
  let K : Set (PParabolic.Space n × ℝ) := tsupport ψ ∪ {((0 : PParabolic.Space n), b)}
  have hK : IsCompact K := hcψ.union isCompact_singleton
  have hne : K.Nonempty := ⟨((0 : PParabolic.Space n), b), by simp [K]⟩
  obtain ⟨zmax, hzmax, hmax⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
  have hbmax : b ≤ zmax.2 := by
    have hbmem : ((0 : PParabolic.Space n), b) ∈ K := by simp [K]
    exact hmax hbmem
  have hmaxc : zmax.2 < c := by
    rcases hzmax with hz | hz
    · exact (hsψ hz).2.2
    · have hzEq : zmax = ((0 : PParabolic.Space n), b) := by simpa using hz
      rw [hzEq]
      exact hbc
  let c0 : ℝ := (zmax.2 + c) / 2
  have hbc0 : b < c0 := by dsimp [c0]; linarith
  have hc0c : c0 < c := by dsimp [c0]; linarith
  refine ⟨c0, hbc0, hc0c, ?_⟩
  intro z hz
  have hzmax' : z.2 ≤ zmax.2 := hmax (Or.inl hz)
  refine ⟨(hsψ hz).1, (hsψ hz).2.1, ?_⟩
  dsimp [c0]
  linarith

/-- At each singular-tail finite maximum, the actual zero-data penalties
converge locally uniformly to that finite-cylinder source potential. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_potentials_convergence_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (R b c a : ℝ) (hR : 0 < R) (hbc : b < c)
    (ha : 0 < a) (N m : ℕ) (hm : N ≤ m)
    (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψfamily : ∀ i, N ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧
      tsupport (ψi i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
        {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a) :
    let I := Finset.Icc N m
    let hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    let ψ := I.sup' hI ψi
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) w →
        w = paths j T hT) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (x : PParabolic.Space n), x ∈ PParabolic.euclideanBall R → ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ x t (u j (x,t.val)) =
          ((j+1:ℕ):ℝ) * max (ψ (x,t.val) - u j (x,t.val)) 0) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q →
        TendstoUniformlyOn (fun j z => u j z)
          (fun z => (PParabolic.boundedBalayage p Q ψ a z).toReal) atTop K) ∧
      (∃ Usrc : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn Usrc (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
        (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b c,
          0 ≤ Usrc z ∧ Usrc z ≤ a ∧ ψ z ≤ Usrc z) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall R), Usrc (x,b) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b c, Usrc (x,t) = 0) ∧
        PParabolic.IsWeakSolution p (Q \ tsupport ψ) Usrc ∧
        PParabolic.IsSuperparabolic p Q (fun z => (Usrc z : EReal)) ∧
        (∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ Q, (Usrc z : EReal) ≤ w z) ∧
        (∀ z ∈ Q, PParabolic.boundedBalayage p Q ψ a z = (Usrc z : EReal)) ∧
        (∀ z ∈ Q, (PParabolic.boundedBalayage p Q ψ a z).toReal = Usrc z)) := by
  classical
  let I : Finset ℕ := Finset.Icc N m
  have hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have hψi : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧
      tsupport (ψi i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a := by
    intro i hi
    have h := hψfamily i (Finset.mem_Icc.mp hi).1
    exact ⟨h.1, h.2.1, h.2.2.1.trans inter_subset_left, h.2.2.2⟩
  let ψ : PParabolic.Space n × ℝ → ℝ := I.sup' hI ψi
  have hψ : Continuous ψ := by
    refine Finset.sup'_induction hI ψi
      (p := fun f : PParabolic.Space n × ℝ → ℝ => Continuous f) ?_ ?_
    · intro f hf g hg
      exact hf.max hg
    · intro i hi
      exact (hψi i hi).1.continuous
  have hcψ : HasCompactSupport ψ := by
    refine Finset.sup'_induction hI ψi
      (p := fun f : PParabolic.Space n × ℝ → ℝ => HasCompactSupport f) ?_ ?_
    · intro f hf g hg
      exact hf.sup hg
    · intro i hi
      exact (hψi i hi).2.1
  let K : Set (PParabolic.Space n × ℝ) := ⋃ i ∈ I, tsupport (ψi i)
  have hK : IsCompact K := I.isCompact_biUnion fun i hi => (hψi i hi).2.1
  have hsupport : Function.support ψ ⊆ K := by
    refine Finset.sup'_induction hI ψi
      (p := fun f : PParabolic.Space n × ℝ → ℝ => Function.support f ⊆ K) ?_ ?_
    · intro f hf g hg
      exact (Function.support_sup f g).trans (union_subset hf hg)
    · intro i hi z hz
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, subset_closure hz⟩⟩
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hiI, hzi⟩
    exact (hψi i hiI).2.2.1 hzi
  have hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    change closure (Function.support ψ) ⊆ _
    exact (closure_minimal hsupport hK.isClosed).trans hKQ
  have hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z
    have hEval : ψ z = I.sup' hI (fun i => ψi i z) :=
      Finset.sup'_apply hI ψi z
    rw [hEval]
    constructor
    · exact ((hψi hI.choose hI.choose_spec).2.2.2 z).1.trans
        (Finset.le_sup' (fun i => ψi i z) hI.choose_spec)
    · exact (Finset.sup'_le_iff hI (fun i => ψi i z)).2 fun i hi =>
        ((hψi i hi).2.2.2 z).2
  have hLip : ∃ K : NNReal, LipschitzWith K ψ := by
    refine Finset.sup'_induction hI ψi
      (p := fun f : PParabolic.Space n × ℝ → ℝ => ∃ K : NNReal, LipschitzWith K f) ?_ ?_
    · intro f ⟨K, hf⟩ g ⟨L, hg⟩
      exact ⟨max K L, hf.max hg⟩
    · intro i hi
      have h1 : ContDiff ℝ 1 (ψi i) := (hψi i hi).1.of_le (by simp)
      exact ContDiff.lipschitzWith_of_hasCompactSupport (n := 1)
        (hψi i hi).2.1 h1 one_ne_zero
  have hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)) := by
    intro _
    obtain ⟨K, hK⟩ := hLip
    refine ⟨K, ?_⟩
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
      hK.dist_le_mul (x,t) (y,t)
  have hpRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      2 < p.val := Or.inl ⟨hpc, hp2⟩
  obtain ⟨hpE, paths, u, f, U, _G, _H, _μ, _ν, _B, _C, hAll⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete hn p hpRange R hR b c a
      hbc ha.le ψ hψ hcψ hsψ hψbounds hKψ
  rcases hAll with ⟨hsol, huniq, _hcont, hrep, hbounds, _hmono, _hf,
    huniform, _hUcont, hUident, hUbal, _hrest⟩
  obtain ⟨c0, hbc0, hc0c, hsψ0⟩ :=
    Wiener.Necessity.compact_obstacle_support_before_top R b c hbc ψ hcψ hsψ
  obtain ⟨_hpSmall, _pathsE8, _hsolE8, hE8⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.suff_penalization_continuation_e8_use_application hn p hpRange R b c0 a
      hR hbc0 ha.le ψ hψ hcψ hsψ0 hψbounds
  obtain ⟨V, _v, _G, _H, _ν, _μ, hred, hbal, _hrestE8⟩ := hE8 c hc0c
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQ1 : Q ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) := by
    intro z hz
    exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 (by linarith)⟩
  have hEnv := PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source p Q hQopen a
    ha.le ψ (fun z _ => hψbounds z)
  have hfPin (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      f z = (PParabolic.boundedBalayage p Q ψ a z).toReal := by
    have hUV : U z = V z := by
      apply EReal.coe_injective
      exact (hUbal z (hQ1 hz)).symm.trans (hbal z hz)
    have hto : (PParabolic.boundedBalayage p Q ψ a z).toReal = V z := by
      have he := (hEnv z hz).trans (hred z hz).2
      simpa only [EReal.toReal_coe] using congrArg EReal.toReal he
    exact (hUident z (hQΩ hz)).1.trans (hUV.trans hto.symm)
  refine ⟨hpE, paths, u, hsol, huniq, hrep, hbounds, ?_, ?_, ?_⟩
  · intro j T x hx t
    have hnonneg : 0 ≤ u j (x,t.val) := (hbounds j (x,t.val) ⟨hx,t.property.1⟩).1
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, max_eq_left hnonneg]
  · intro K hKcompact hKQ
    exact (huniform K hKcompact (hKQ.trans hQΩ)).congr_right
      (fun z hz => hfPin z (hKQ hz))
  · have hSource := PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity
      hn p hpc hp2 R b c a hR hbc ha N ψi hψfamily
    obtain ⟨Usrc, hCont, _hWeak, hBounds, hBottom, hLateral, _hTrace,
      _hContact, hOff, _hMinimum, hSuper, hMajor, _hReduction, hBal, hEq⟩ :=
      hSource ⟨m, hm⟩
    have hψeq : ψ = (fun z => (Finset.Icc N m).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ (fun i => ψi i z)) := by
      funext z
      exact Finset.sup'_apply hI ψi z
    refine ⟨Usrc, hCont, ?_, hBottom, hLateral, ?_, hSuper, ?_, ?_, ?_⟩
    · change ∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b c,
        0 ≤ Usrc z ∧ Usrc z ≤ a ∧ ψ z ≤ Usrc z
      rw [hψeq]
      exact hBounds
    · change PParabolic.IsWeakSolution p (Q \ tsupport ψ) Usrc
      rw [hψeq]
      exact hOff
    · change ∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ Q, (Usrc z : EReal) ≤ w z
      rw [hψeq]
      exact hMajor
    · change ∀ z ∈ Q, PParabolic.boundedBalayage p Q ψ a z = (Usrc z : EReal)
      rw [hψeq]
      exact hBal
    · change ∀ z ∈ Q, (PParabolic.boundedBalayage p Q ψ a z).toReal = Usrc z
      rw [hψeq]
      exact hEq

end Wiener.Necessity
