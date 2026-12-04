/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
public import PParabolic.Capacity.Infrastructure.Necessity.SequenceRegularization
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

namespace Wiener.Necessity

private theorem compactLowerRegularization_congr_on {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (f g : PParabolic.Space n × ℝ → EReal)
    (hfg : ∀ z ∈ U, f z = g z) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U f z =
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z := by
  unfold PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
  apply iSup_congr
  intro ρ
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply iInf_congr
  intro y
  exact hfg y.val (ρ.property.2 (subset_closure y.property))

/-- Finite maxima in the singular-tail corollary are the actual zero-data
continuous-obstacle potentials on its fixed ball reference. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (R b c a : ℝ) (hR : 0 < R) (hbc : b < c)
    (ha : 0 < a) (N : ℕ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i, N ≤ i →
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
            {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
    let ψmax : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ := fun m z =>
      (Finset.Icc N m.1).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩
        (fun i => ψ i z)
    let U_m : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ := fun m z =>
      (PParabolic.boundedBalayage p Q (ψmax m) a z).toReal
    ∀ m : {m : ℕ // N ≤ m},
      ∃ Usrc : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn Usrc (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
        PParabolic.IsWeakSupersolution p Q Usrc ∧
        (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b c,
          0 ≤ Usrc z ∧ Usrc z ≤ a ∧ ψmax m z ≤ Usrc z) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall R), Usrc (x,b) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b c, Usrc (x,t) = 0) ∧
        (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          MemLp w p.q (volume.restrict (Ioo b c)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b c),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
              fun x => Usrc (x,t)) ∧
        PParabolic.IsWeakSolution p (Q ∩ {z | ψmax m z < Usrc z}) Usrc ∧
        PParabolic.IsWeakSolution p (Q \ tsupport (ψmax m)) Usrc ∧
        (∀ v : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsWeakSupersolution p Q v →
          (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψmax m z ≤ v z) →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b c v G) →
          ∀ᵐ z ∂volume.restrict Q, Usrc z ≤ v z) ∧
        PParabolic.IsSuperparabolic p Q (fun z => (Usrc z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (ψmax m),
          ∀ z ∈ Q, (Usrc z : EReal) ≤ v z) ∧
        (∀ z ∈ Q,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψmax m) z = (Usrc z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization Q
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψmax m)) z = (Usrc z : EReal)) ∧
        (∀ z ∈ Q,
          PParabolic.boundedBalayage p Q (ψmax m) a z =
            (Usrc z : EReal)) ∧
        ∀ z ∈ Q, U_m m z = Usrc z := by
  classical
  dsimp only
  intro m
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  let I : Finset ℕ := Finset.Icc N m.1
  have hI : I.Nonempty := by
    refine ⟨N, ?_⟩
    simp [I, m.property]
  let ψm : PParabolic.Space n × ℝ → ℝ := I.sup' hI (fun i => ψ i)
  have hψmCont : Continuous ψm := by
    refine Finset.sup'_induction hI (fun i => ψ i)
      (p := fun f : PParabolic.Space n × ℝ → ℝ => Continuous f) ?_ ?_
    · intro f hf g hg
      exact hf.max hg
    · intro i hi
      exact (hψ i (Finset.mem_Icc.mp hi).1).1.continuous
  have hψmCompact : HasCompactSupport ψm := by
    refine Finset.sup'_induction hI (fun i => ψ i)
      (p := fun f : PParabolic.Space n × ℝ → ℝ => HasCompactSupport f) ?_ ?_
    · intro f hf g hg
      exact hf.sup hg
    · intro i hi
      exact (hψ i (Finset.mem_Icc.mp hi).1).2.1
  let K : Set (PParabolic.Space n × ℝ) := ⋃ i ∈ I, tsupport (ψ i)
  have hK : IsCompact K := by
    exact I.isCompact_biUnion fun i hi =>
      (hψ i (Finset.mem_Icc.mp hi).1).2.1
  have hsupport : Function.support ψm ⊆ K := by
    refine Finset.sup'_induction hI (fun i => ψ i)
      (p := fun f : PParabolic.Space n × ℝ → ℝ => Function.support f ⊆ K) ?_ ?_
    · intro f hf g hg
      exact (Function.support_sup f g).trans (union_subset hf hg)
    · intro i hi z hz
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
      exact subset_closure hz
  have hKQ : K ⊆ Q := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hI_i, hz_i⟩
    exact (hψ i (Finset.mem_Icc.mp hI_i).1).2.2.1 hz_i |>.1
  have hψmSupport : tsupport ψm ⊆ Q := by
    change closure (Function.support ψm) ⊆ Q
    exact (closure_minimal hsupport hK.isClosed).trans hKQ
  have hψmBounds : ∀ z, 0 ≤ ψm z ∧ ψm z ≤ a := by
    intro z
    have hNmem : N ∈ I := by
      simp [I, m.property]
    have hEval : ψm z = I.sup' hI (fun i => ψ i z) :=
      Finset.sup'_apply hI (fun i => ψ i) z
    rw [hEval]
    constructor
    · exact (hψ N (Nat.le_refl N)).2.2.2 z |>.1 |>.trans
        (Finset.le_sup' (fun i => ψ i z) hNmem)
    · exact (Finset.sup'_le_iff hI (fun i => ψ i z)).2 fun i hi =>
        (hψ i (Finset.mem_Icc.mp hi).1).2.2.2 z |>.2
  have hQopen : IsOpen Q := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioo b c)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨Usrc, hUcont, hWeak, hBounds, hBottom, hLateral,
      hTrace, hContact, hOffSource, hMinimality, hSuper, hMajorants,
      hReduction⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p
      (Or.inl ⟨hpc, hp2⟩) R b c a hR hbc ha.le ψm hψmCont
      hψmCompact (by
        intro z hz
        exact hψmSupport hz) hψmBounds
  have hBoundedReduction :=
    PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p Q hQopen a ha.le ψm
      (fun z _hz => hψmBounds z)
  have hBalayage (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.boundedBalayage p Q ψm a z = (Usrc z : EReal) := by
    change PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Q
      (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Q ψm a) z = _
    calc
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Q
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Q ψm a) z =
        PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Q
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψm) z :=
        Wiener.Necessity.compactLowerRegularization_congr_on Q _ _
          hBoundedReduction.2.2.1 z
      _ = PParabolic.Analysis.Comparison.lowerRegularization Q
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψm) z :=
        hBoundedReduction.2.2.2.1 _ z hz
      _ = (Usrc z : EReal) := (hReduction z hz).2
  have hsame : ψm = (fun z => (Finset.Icc N m.1).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩ (fun i => ψ i z)) := by
    funext z
    change (I.sup' hI (fun i => ψ i)) z =
      (Finset.Icc N m.1).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩
        (fun i => ψ i z)
    rw [Finset.sup'_apply]
  refine ⟨Usrc, hUcont, hWeak, ?_, hBottom, hLateral, hTrace,
    ?_, ?_, ?_, hSuper, ?_, ?_, ?_⟩
  · simpa only [hsame] using hBounds
  · simpa only [hsame] using hContact
  · simpa only [hsame] using hOffSource
  · simpa only [hsame] using hMinimality
  · simpa only [hsame] using hMajorants
  · simpa only [hsame] using hReduction
  · refine ⟨?_, ?_⟩
    · intro z hz
      simpa only [hsame] using hBalayage z hz
    · intro z hz
      have hreal := congrArg EReal.toReal (hBalayage z hz)
      simpa only [hsame, EReal.toReal_coe] using hreal

/-- The p<2 proof step applies the source singular-tail corollary at epsilon
1/4 and retains its ball reference and its actual zero-data potentials. -/
private theorem necessity_step1_p_lt_two_apply_singular_tail_at_quarter
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a R0 : ℝ)
    (ha : 0 < a) (hR0 : 0 < R0)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j)) :
    let Cor : ℝ → Prop := fun ε =>
      ∃ N : ℕ, ∃ R b c : ℝ,
        0 < R ∧ b < c ∧
        IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
        (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
        ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ i, N ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
            HasCompactSupport (ψ i) ∧
            tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
              {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
            ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∀ i, N ≤ i →
            let E_i := T.thetaᶜ ∩
              ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
                Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
            ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E_i ⊆ V ∧
              ∀ z ∈ V, ψ i z = a) ∧
          let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
          let ψmax : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ := fun m z =>
            (Finset.Icc N m.1).sup'
              ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩
              (fun i => ψ i z)
          let U_m : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ := fun m z =>
            (PParabolic.boundedBalayage p Q (ψmax m) a z).toReal
          let U : PParabolic.Space n × ℝ → ℝ := fun z =>
            sSup (Set.range (fun m : {m : ℕ // N ≤ m} => U_m m z))
          ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Antitone r ∧
            Tendsto r atTop (𝓝 0) ∧
          ∃ cseq : ℕ → ℝ,
            (∀ j, N - 1 ≤ j → 0 ≤ cseq j) ∧
            (∀ j, N - 1 ≤ j → cseq j ≤ cseq (j + 1)) ∧
            (∀ m : {m : ℕ // N ≤ m}, ∀ j, N - 1 ≤ j →
              let t_j := -2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
              IsCompact (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ {t_j}) ∧
              closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ {t_j} ⊆ Q ∧
              cseq j < ε * a / 2 ∧
              (((∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
                max (U_m m (x, t_j) - cseq j) 0 ∂(volume : Measure (PParabolic.Space n))) /
                  (volume (PParabolic.euclideanBall (n := n) (r (j + 1)))).toReal) <
                ε * a / 2)) ∧
          (∃ M : ℝ, ∀ z ∈ Q, |U z| ≤ M) ∧
          PParabolic.IsSuperparabolic p Q (fun z => (U z : EReal)) ∧
          ∃ zseq : ℕ → PParabolic.Space n × ℝ,
            Tendsto zseq atTop (𝓝 (0 : PParabolic.Space n × ℝ)) ∧
            ∀ ℓ, zseq ℓ ∈ T.theta ∧ (zseq ℓ).2 < 0 ∧
              U (zseq ℓ) < ε * a
    let SourceIdentity := fun (N : ℕ) (R b c : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) =>
      0 < R → b < c →
      (∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          tsupport (ψ i) ⊆
            PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
              {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
          ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) →
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
      let ψmax : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ := fun m z =>
        (Finset.Icc N m.1).sup'
          ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩ (fun i => ψ i z)
      let U_m : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ := fun m z =>
        (PParabolic.boundedBalayage p Q (ψmax m) a z).toReal
      ∀ m : {m : ℕ // N ≤ m},
        ∃ Usrc : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Usrc (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
          PParabolic.IsWeakSupersolution p Q Usrc ∧
          (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b c,
            0 ≤ Usrc z ∧ Usrc z ≤ a ∧ ψmax m z ≤ Usrc z) ∧
          (∀ x ∈ closure (PParabolic.euclideanBall R), Usrc (x,b) = 0) ∧
          (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b c, Usrc (x,t) = 0) ∧
          (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
            MemLp w p.q (volume.restrict (Ioo b c)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo b c),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
                fun x => Usrc (x,t)) ∧
          PParabolic.IsWeakSolution p (Q ∩ {z | ψmax m z < Usrc z}) Usrc ∧
          PParabolic.IsWeakSolution p (Q \ tsupport (ψmax m)) Usrc ∧
          (∀ v : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSupersolution p Q v →
            (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψmax m z ≤ v z) →
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b c v G) →
            ∀ᵐ z ∂volume.restrict Q, Usrc z ≤ v z) ∧
          PParabolic.IsSuperparabolic p Q (fun z => (Usrc z : EReal)) ∧
          (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (ψmax m),
            ∀ z ∈ Q, (Usrc z : EReal) ≤ v z) ∧
          (∀ z ∈ Q,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψmax m) z = (Usrc z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization Q
              (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψmax m)) z = (Usrc z : EReal)) ∧
          (∀ z ∈ Q,
            PParabolic.boundedBalayage p Q (ψmax m) a z =
              (Usrc z : EReal)) ∧
          ∀ z ∈ Q, U_m m z = Usrc z
    (∀ (_hcor : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 < a → 0 < R0 →
      Summable (fun j : ℕ =>
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j) → Cor ε),
      Cor (1 / 4)) ∧
    ∀ N R b c ψ, SourceIdentity N R b c ψ := by
  dsimp only
  constructor
  · intro hcor
    exact hcor (1 / 4) (by norm_num) (by norm_num) ha hR0 hω
  · intro N R b c ψ hR hbc hψ
    exact PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity
      hn p hpc hp2 R b c a hR hbc ha N ψ hψ

end Wiener.Necessity
end
