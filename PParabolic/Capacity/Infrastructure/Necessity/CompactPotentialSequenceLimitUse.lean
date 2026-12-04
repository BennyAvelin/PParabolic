/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
public import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
public import PParabolic.Capacity.CompactReductionWeak
public import PParabolic.Obstacle.Capacity.SuperToWeak
public import PParabolic.Perron.Capacity.BoundedCanonicalBridge
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Supersolutions.Properties
public import PParabolic.Analysis.TestFunctions.SmoothTest
import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

namespace Wiener.Necessity

private theorem pointwiseBalayage_mono_of_obstacle {n : ℕ} (p : PParabolic.Exponent)
    (R b : ℝ) (ψ₁ ψ₂ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z, ψ₁ z ≤ ψ₂ z) (z : PParabolic.Space n × ℝ) :
    PParabolic.balayage p R b ψ₁ z ≤
      PParabolic.balayage p R b ψ₂ z := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hred (y : PParabolic.Space n × ℝ) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₁ y ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₂ y := by
    change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ₁, v.val y) ≤ _
    apply le_iInf
    intro v
    apply iInf_le_of_le
      (⟨v.val, v.property.1, fun q hq =>
        ⟨(v.property.2 q hq).1,
          (EReal.coe_le_coe_iff.mpr (hψ q)).trans (v.property.2 q hq).2⟩⟩ :
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ₁)
    exact le_rfl
  change PParabolic.Analysis.Comparison.lowerRegularization U
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₁) z ≤ _
  apply iSup_le
  intro r
  apply le_iSup_of_le r
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply le_iInf
  intro y
  exact (iInf_le _ y).trans (hred y.val)

private theorem compact_sequence_eventually_subset_open {n : ℕ}
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hdec : Antitone Kj) (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hsub : ∀ j, Kj j ⊆ S) (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (hKO : (⋂ j, Kj j) ⊆ O) :
    ∃ N : ℕ, ∀ j, N ≤ j → Kj j ⊆ O := by
  classical
  let T : Set (PParabolic.Space n × ℝ) := S \ O
  have hTclosed : IsClosed T := by
    dsimp [T]
    exact hS.isClosed.inter hO.isClosed_compl
  have hTcompact : IsCompact T := hS.of_isClosed_subset hTclosed Set.sdiff_subset
  have hcover : T ⊆ ⋃ i, (Kj i)ᶜ := by
    intro z hz
    have hznot : z ∉ ⋂ j, Kj j := by
      intro hzK
      exact hz.2 (hKO hzK)
    obtain ⟨i, hi⟩ := not_forall.mp (by simpa only [Set.mem_iInter] using hznot)
    exact Set.mem_iUnion.mpr ⟨i, by simpa using hi⟩
  obtain ⟨I, hI⟩ := hTcompact.elim_finite_subcover
    (fun i => (Kj i)ᶜ) (fun i => (hKj i).isClosed.isOpen_compl) hcover
  refine ⟨I.sup id, ?_⟩
  intro j hNj z hzj
  by_cases hzO : z ∈ O
  · exact hzO
  · have hzT : z ∈ T := ⟨hsub j hzj, hzO⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI hzT)
    obtain ⟨hiI, hiz⟩ := Set.mem_iUnion.mp hi
    have hnoti : z ∉ Kj i := by simpa using hiz
    have hij : i ≤ j := (Finset.le_sup (f := id) hiI).trans hNj
    exact False.elim (hnoti (hdec hij hzj))

private theorem bounded_superparabolic_to_real {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v)
    (he : ∀ z ∈ U, v z = ((v z).toReal : EReal)) :
    PParabolic.IsSuperparabolic p U (fun z => ((v z).toReal : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he y hy
  · intro z hz
    change ((v z).toReal : EReal) ≠ ⊥
    intro hbot
    apply hv.2.1 z hz
    calc
      v z = ((v z).toReal : EReal) := he z hz
      _ = ⊥ := hbot
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, htop⟩
    refine ⟨hz, ?_⟩
    change ((v z).toReal : EReal) ≠ ⊤
    intro htopCast
    apply htop
    calc
      v z = ((v z).toReal : EReal) := he z hz
      _ = ⊤ := htopCast
  · intro lo hi s t hlohi hst hclosure h hcont hpar hbd z hz
    have hbdV : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
        (h y : EReal) ≤ v y := by
      intro y hy
      have hyU := hclosure
        (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hy)
      calc
        (h y : EReal) ≤ ((v y).toReal : EReal) := hbd y hy
        _ = v y := (he y hyU).symm
    calc
      (h z : EReal) ≤ v z :=
        hv.2.2.2 lo hi s t hlohi hst hclosure h hcont hpar hbdV z hz
      _ = ((v z).toReal : EReal) := he z (hclosure (subset_closure hz))

private theorem real_coe_inf_range {ι : Type*} [Nonempty ι]
    (f : ι → ℝ) (hb : BddBelow (Set.range f)) :
    ((sInf (Set.range f) : ℝ) : EReal) = ⨅ i, (f i : EReal) := by
  apply le_antisymm
  · exact le_iInf fun i => EReal.coe_le_coe_iff.mpr (csInf_le hb ⟨i, rfl⟩)
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : c ≤ sInf (Set.range f) := by
      apply le_csInf (Set.range_nonempty f)
      rintro y ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hc'.le.trans (iInf_le _ i))
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc)

private theorem compact_time_le_sSup {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) :
    ∀ z ∈ K, z.2 ≤ sSup (Prod.snd '' K) := by
  have htime : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hupper := htime.bddAbove
  intro z hz
  exact le_csSup hupper ⟨z, hz, rfl⟩

/-- Assuming positive obstacle height `ha` and antitonicity `hdec` of the
compact sets, the source balayages preserve the obstacle order. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotentialSequence_source_order {n : ℕ} (p : PParabolic.Exponent)
    (R b a : ℝ) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hdec : Antitone Kj) :
    (∀ j z,
      PParabolic.balayage p R b ((Kj (j + 1)).indicator (fun _ => a)) z ≤
        PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z) ∧
    (∀ j z,
      PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z ≤
        PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z) := by
  classical
  refine ⟨?_, ?_⟩
  · intro j z
    apply Wiener.Necessity.pointwiseBalayage_mono_of_obstacle p R b _ _ ?_ z
    intro y
    by_cases hyNext : y ∈ Kj (j + 1)
    · have hyNow : y ∈ Kj j := hdec (Nat.le_succ j) hyNext
      simp [hyNext, hyNow]
    · by_cases hyNow : y ∈ Kj j
      · simp [hyNext, hyNow, ha.le]
      · simp [hyNext, hyNow]
  · intro j z
    apply Wiener.Necessity.pointwiseBalayage_mono_of_obstacle p R b _ _ ?_ z
    intro y
    by_cases hyK : y ∈ ⋂ j, Kj j
    · have hyj : y ∈ Kj j := Set.mem_iInter.mp hyK j
      simp [hyK, hyj]
    · by_cases hyj : y ∈ Kj j
      · simp [hyK, hyj, ha.le]
      · simp [hyK, hyj]

/-- Assuming compactness `hKj`, monotonicity `hdec`, and containment `hKjΩ` for
the obstacle sequence, bounded-supersolution convergence identifies the limit
balayage and yields its weak supersolution, gradient, and Riesz measure data. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotentialSequence_bounded_limit_use {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hdec : Antitone Kj)
    (hKjΩ : ∀ j, Kj j ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
      (⨅ j, PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z) =
        PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z) ∧
    (∀ j,
      PParabolic.IsWeakSupersolution p
        (PParabolic.Analysis.Comparison.continuationCylinder R b)
        (fun z =>
          (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal) ∧
      ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        0 ≤ (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal ∧
          (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal ≤ a) ∧
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b))
      (ν : ℕ → Measure (PParabolic.Analysis.Comparison.continuationCylinder R b)),
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Analysis.Comparison.continuationCylinder R b)
        ((fun z => (PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z).toReal)) H ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.Analysis.Comparison.continuationCylinder R b)
        ((fun z => (PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z).toReal)) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
          0 ≤ (fun z => (PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z).toReal) z ∧
          (fun z => (PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z).toReal) z ≤ a) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Analysis.Comparison.continuationCylinder R b)
          ((fun z => (PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z).toReal)) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            ((fun z => (PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z).toReal)) G φ.val)
            (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => φ.val z.val) μ ∧
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              ((fun z => (PParabolic.balayage p R b ((⋂ j, Kj j).indicator (fun _ => a)) z).toReal)) G φ.val z) =
            ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ) ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.Analysis.Comparison.continuationCylinder R b)
            ((fun z => (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal)) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              ((fun z => (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal)) G φ.val)
              (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => φ.val z.val) (ν j) ∧
            (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                ((fun z => (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal)) G φ.val z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂(ν j)) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
        Tendsto (fun j => ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b,
          φ.val z.val ∂(ν j)) atTop
          (𝓝 (∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ)) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let K : Set (PParabolic.Space n × ℝ) := ⋂ j, Kj j
  let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  let ψj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => (Kj j).indicator (fun _ => a)
  let PjE : ℕ → PParabolic.Space n × ℝ → EReal :=
    fun j => PParabolic.balayage p R b ((Kj j).indicator (fun _ => a))
  let PE : PParabolic.Space n × ℝ → EReal := PParabolic.balayage p R b (K.indicator (fun _ => a))
  let Pj : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j => (fun z => (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal)
  let P : PParabolic.Space n × ℝ → ℝ := (fun z => (PParabolic.balayage p R b (K.indicator (fun _ => a)) z).toReal)
  let W : PParabolic.Space n × ℝ → EReal := fun z => ⨅ j, PjE j z
  have hΩ : IsOpen Ω := by
    dsimp [Ω, PParabolic.Analysis.Comparison.continuationCylinder]
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hKjInK0 : ∀ j, Kj j ⊆ Kj 0 := fun j => hdec (Nat.zero_le j)
  have hKclosed : IsClosed K := by
    dsimp [K]
    exact isClosed_iInter fun j => (hKj j).isClosed
  have hKsubset : K ⊆ Kj 0 := by
    intro z hz
    exact Set.mem_iInter.mp hz 0
  have hKcompact : IsCompact K := (hKj 0).of_isClosed_subset hKclosed hKsubset
  have hKΩ : K ⊆ Ω := hKsubset.trans (hKjΩ 0)
  let dSeq : ℕ → PParabolic.CapacityDatum n := fun j =>
    { radius := R
      bottom := b
      top := max (b + 1) (sSup (Prod.snd '' Kj j) + 1)
      height := a
      compactSet := Kj j
      radius_pos := hR
      bottom_lt_top := lt_of_lt_of_le (by linarith)
        (le_max_left _ _)
      height_pos := ha
      isCompact := hKj j
      subset := by
        intro z hz
        change z.1 ∈ PParabolic.euclideanBall R ∧
          z.2 ∈ Ioo b (max (b + 1) (sSup (Prod.snd '' Kj j) + 1))
        have hzΩ := hKjΩ j hz
        change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 at hzΩ
        refine ⟨hzΩ.1, hzΩ.2, ?_⟩
        exact lt_of_le_of_lt
          (Wiener.Necessity.compact_time_le_sSup (Kj j) (hKj j) z hz)
          (lt_of_lt_of_le (by linarith) (le_max_right _ _)) }
  let dLimit : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := b
      top := max (b + 1) (sSup (Prod.snd '' K) + 1)
      height := a
      compactSet := K
      radius_pos := hR
      bottom_lt_top := lt_of_lt_of_le (by linarith)
        (le_max_left _ _)
      height_pos := ha
      isCompact := hKcompact
      subset := by
        intro z hz
        change z.1 ∈ PParabolic.euclideanBall R ∧
          z.2 ∈ Ioo b (max (b + 1) (sSup (Prod.snd '' K) + 1))
        have hzΩ := hKΩ hz
        change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 at hzΩ
        refine ⟨hzΩ.1, hzΩ.2, ?_⟩
        exact lt_of_le_of_lt
          (Wiener.Necessity.compact_time_le_sSup K hKcompact z hz)
          (lt_of_lt_of_le (by linarith) (le_max_right _ _)) }
  have hψbounds : ∀ z ∈ Ω, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z hz
    by_cases hzK : z ∈ K <;> simp [ψ, hzK, ha.le]
  have hBoundedReduction := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p Ω hΩ a ha.le ψ hψbounds
  have hredEq : ∀ z ∈ Ω,
      PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω ψ a z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z := hBoundedReduction.2.2.1
  have hregEq : ∀ g z, z ∈ Ω →
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Ω g z =
        PParabolic.Analysis.Comparison.lowerRegularization Ω g z := hBoundedReduction.2.2.2.1
  have hbalEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.boundedBalayage p Ω ψ a z =
        PParabolic.balayage p R b ψ z := by
    calc
      PParabolic.boundedBalayage p Ω ψ a z =
          PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Ω
            (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω ψ a) z := rfl
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
            (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω ψ a) z :=
        hregEq (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω ψ a) z hz
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z := by
        unfold PParabolic.Analysis.Comparison.lowerRegularization PParabolic.Analysis.Internal.Comparison.ballInfimum
        apply iSup_congr
        intro r
        apply iInf_congr
        intro y
        exact hredEq y.val (r.property.2 y.property)
      _ = PParabolic.balayage p R b ψ z := rfl
  have hEnvelope := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
    hn p hp Ω hΩ a ha.le ψ hψbounds
  have hRawEqAE : ∀ᵐ z ∂volume.restrict Ω,
      PE z = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z := by
    filter_upwards [hEnvelope.2.1, ae_restrict_mem hΩ.measurableSet] with z henv hz
    calc
      PE z = PParabolic.boundedBalayage p Ω ψ a z := by
        change PParabolic.balayage p R b ψ z = _
        exact (hbalEq z hz).symm
      _ = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω ψ a z := henv
      _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z := hredEq z hz
  have hObstacleOrder (i j : ℕ) (hij : i ≤ j) (z : PParabolic.Space n × ℝ) :
      ψj j z ≤ ψj i z := by
    by_cases hzj : z ∈ Kj j
    · have hzi : z ∈ Kj i := hdec hij hzj
      simp [ψj, hzj, hzi]
    · by_cases hzi : z ∈ Kj i
      · simp [ψj, hzj, hzi]
        linarith [ha]
      · simp [ψj, hzj, hzi]
  have hPjEanti (z : PParabolic.Space n × ℝ) : Antitone (fun j => PjE j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact Wiener.Necessity.pointwiseBalayage_mono_of_obstacle p R b (ψj (j + 1)) (ψj j)
      (fun y => hObstacleOrder j (j + 1) (Nat.le_succ j) y) z
  have hKOrder (z : PParabolic.Space n × ℝ) (hz : z ∈ K) (j : ℕ) : ψ z ≤ ψj j z := by
    have hzj : z ∈ Kj j := Set.mem_iInter.mp hz j
    simp [ψ, ψj, hz, hzj]
  have hPlePj (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) (j : ℕ) : PE z ≤ PjE j z := by
    exact Wiener.Necessity.pointwiseBalayage_mono_of_obstacle p R b ψ (ψj j)
      (fun y => by
        by_cases hyK : y ∈ K
        · exact hKOrder y hyK j
        · by_cases hyj : y ∈ Kj j
          · have hzero : 0 ≤ a := le_of_lt ha
            simp [ψ, ψj, hyK, hyj, hzero]
          · simp [ψ, ψj, hyK, hyj]) z
  have hWleRaw (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      W z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z := by
    have hWleBound (v : PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p Ω ψ a) :
        W z ≤ v.val z := by
      have hvNonneg := v.property.1.2 z hz |>.1
      have hvUpper := v.property.2 z hz
      have hvTop : v.val z ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hvUpper (EReal.coe_lt_top a))
      have hvBot : v.val z ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hvNonneg)
      have hvcast : ((v.val z).toReal : EReal) = v.val z := EReal.coe_toReal hvTop hvBot
      let vr : PParabolic.Space n × ℝ → ℝ := fun y => (v.val y).toReal
      have hvcastOn : ∀ y ∈ Ω, ((vr y : ℝ) : EReal) = v.val y := by
        intro y hy
        have hyNonneg := v.property.1.2 y hy |>.1
        have hyUpper := v.property.2 y hy
        exact EReal.coe_toReal
          (ne_of_lt (lt_of_le_of_lt hyUpper (EReal.coe_lt_top a)))
          (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hyNonneg))
      have hvSuper : PParabolic.IsSuperparabolic p Ω
          (fun y => ((vr y : ℝ) : EReal)) :=
        Wiener.Necessity.bounded_superparabolic_to_real v.property.1.1
          (fun y hy => (hvcastOn y hy).symm)
      have hεstep (ε : ℝ) (hε : 0 < ε) :
          W z ≤ v.val z + (ε : EReal) := by
        let O : Set (PParabolic.Space n × ℝ) :=
          {y | y ∈ Ω ∧ ((a - ε : ℝ) : EReal) < v.val y}
        have hO : IsOpen O := by
          apply isOpen_iff_mem_nhds.mpr
          intro y hy
          have hstrict : {q | ((a - ε : ℝ) : EReal) < v.val q} ∈ 𝓝[Ω] y :=
            (lowerSemicontinuousWithinAt_iff.mp
              (v.property.1.1.1 y hy.1)) ((a - ε : ℝ) : EReal) hy.2
          have hstrictN : {q | ((a - ε : ℝ) : EReal) < v.val q} ∈ 𝓝 y := by
            simpa only [hΩ.nhdsWithin_eq hy.1] using hstrict
          filter_upwards [hΩ.mem_nhds hy.1, hstrictN] with q hqΩ hqv
          exact ⟨hqΩ, hqv⟩
        have hKO : K ⊆ O := by
          intro y hyK
          have hyΩ := hKΩ hyK
          have hmajor := (v.property.1.2 y hyΩ).2
          have hψy : ψ y = a := by simp [ψ, hyK]
          rw [hψy] at hmajor
          exact ⟨hyΩ,
            lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hmajor⟩
        obtain ⟨N, hN⟩ := Wiener.Necessity.compact_sequence_eventually_subset_open
          Kj hKj hdec (Kj 0) (hKj 0) hKjInK0 O hO hKO
        have hshiftSuper := PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
          p Ω vr hvSuper ε
        let vshift : PParabolic.Space n × ℝ → EReal := fun y => ((vr y + ε : ℝ) : EReal)
        have hvshift : vshift ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψj N) := by
          refine ⟨hshiftSuper, ?_⟩
          intro y hy
          have hyNonneg := v.property.1.2 y hy |>.1
          have hyUpper := v.property.2 y hy
          have hycast := hvcastOn y hy
          have hlowReal : 0 ≤ vr y := by
            apply EReal.coe_le_coe_iff.mp
            rw [hycast]
            exact hyNonneg
          have hupperReal : vr y ≤ a := by
            apply EReal.coe_le_coe_iff.mp
            rw [hycast]
            exact hyUpper
          constructor
          · exact EReal.coe_le_coe_iff.mpr (by linarith)
          · by_cases hyK : y ∈ Kj N
            · have hyO := hN N le_rfl hyK
              have hthreshold := hyO.2
              rw [← hycast] at hthreshold
              have hthresholdReal : a - ε < vr y :=
                EReal.coe_lt_coe_iff.mp hthreshold
              have hψy : ψj N y = a := by simp [ψj, hyK]
              rw [hψy]
              exact EReal.coe_le_coe_iff.mpr (by linarith)
            · have hψy : ψj N y = 0 := by simp [ψj, hyK]
              rw [hψy]
              exact EReal.coe_le_coe_iff.mpr (by linarith)
        have hredle : PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψj N) z ≤ vshift z := by
          change (⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψj N), w.val z) ≤ _
          exact iInf_le_of_le ⟨vshift, hvshift⟩ le_rfl
        have hPjle : PjE N z ≤ vshift z := by
          change PParabolic.Analysis.Comparison.lowerRegularization Ω
              (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψj N)) z ≤ _
          exact ((PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω hΩ
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψj N))).2.1 z hz).trans hredle
        have hsum : v.val z + (ε : EReal) = ((vr z + ε : ℝ) : EReal) := by
          rw [EReal.coe_add, hvcast]
        exact (iInf_le (fun j => PjE j z) N).trans (hPjle.trans_eq hsum.symm)
      by_contra hnot
      have hgt : v.val z < W z := lt_of_not_ge hnot
      obtain ⟨c, hvc, hcW⟩ := EReal.exists_between_coe_real hgt
      have hvcReal : vr z < c := by
        apply EReal.coe_lt_coe_iff.mp
        rw [hvcast]
        exact hvc
      let ε : ℝ := (c - vr z) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hstep := hεstep ε hε
      have hsum : v.val z + (ε : EReal) = ((vr z + ε : ℝ) : EReal) := by
        rw [EReal.coe_add, hvcast]
      have hsmall : v.val z + (ε : EReal) < (c : EReal) := by
        rw [hsum]
        apply EReal.coe_lt_coe_iff.mpr
        dsimp [ε]
        linarith
      exact (not_lt_of_ge (hstep.trans hsmall.le)) hcW
    have hWleBounded :
        W z ≤ PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω ψ a z := by
      change W z ≤ (⨅ v : PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p Ω ψ a, v.val z)
      apply le_iInf
      intro v
      exact hWleBound v
    exact hWleBounded.trans_eq (hredEq z hz)
  have hWae : ∀ᵐ z ∂volume.restrict Ω, W z = PE z := by
    filter_upwards [hRawEqAE, ae_restrict_mem hΩ.measurableSet] with z hraw hz
    apply le_antisymm
    · exact (hWleRaw z hz).trans_eq hraw.symm
    · apply le_iInf
      intro j
      exact hPlePj z hz j
  have hPotSeq (j : ℕ) := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp (dSeq j)
  have hPotLimit := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp dLimit
  have hSeqWeak (j : ℕ) :
      PParabolic.IsWeakSupersolution p Ω (Pj j) := by
    simpa [Pj, dSeq, PParabolic.Capacity.obstacle, PParabolic.Capacity.continuation] using
      (hPotSeq j).2.1
  have hPbounds (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ Pj j z ∧ Pj j z ≤ a := by
    simpa [Pj, dSeq, PParabolic.Capacity.obstacle] using
      (hPotSeq j).2.2.1 ⟨z, hz⟩
  have hPjCast (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((Pj j z : ℝ) : EReal) = PjE j z := by
    have hbound : 0 ≤ PjE j z ∧ PjE j z ≤ (a : EReal) := by
      simpa [PjE, dSeq, PParabolic.Capacity.reducedContinuation, PParabolic.Capacity.obstacle] using
        (hPotSeq j).2.2.2.1 ⟨z, hz⟩
    have htop : PjE j z ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hbound.2 (EReal.coe_lt_top a))
    have hbot : PjE j z ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hbound.1)
    simpa [Pj, PjE] using EReal.coe_toReal htop hbot
  have hPCast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((P z : ℝ) : EReal) = PE z := by
    have hbound : 0 ≤ PE z ∧ PE z ≤ (a : EReal) := by
      simpa [PE, dLimit, PParabolic.Capacity.reducedContinuation, PParabolic.Capacity.obstacle] using
        hPotLimit.2.2.2.1 ⟨z, hz⟩
    have htop : PE z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hbound.2 (EReal.coe_lt_top a))
    have hbot : PE z ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hbound.1)
    simpa [P, PE] using EReal.coe_toReal htop hbot
  have hPjAnti (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => Pj j z) := by
    apply antitone_nat_of_succ_le
    intro j
    apply EReal.coe_le_coe_iff.mp
    rw [hPjCast (j + 1) z hz, hPjCast j z hz]
    exact hPjEanti z (Nat.le_succ j)
  have hPjBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      BddBelow (Set.range fun j => Pj j z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hPbounds j z hz).1
  have hWrealEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((sInf (Set.range fun j => Pj j z) : ℝ) : EReal) = W z := by
    change ((sInf (Set.range fun j => Pj j z) : ℝ) : EReal) =
      ⨅ j, PjE j z
    rw [Wiener.Necessity.real_coe_inf_range (fun j => Pj j z) (hPjBdd z hz)]
    apply iInf_congr
    intro j
    exact hPjCast j z hz
  have hLimitAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun j => Pj j z) atTop (𝓝 (P z)) := by
    filter_upwards [hWae, ae_restrict_mem hΩ.measurableSet] with z hW hz
    have hseq := tendsto_atTop_ciInf (hPjAnti z hz) (hPjBdd z hz)
    have hcast : ((sInf (Set.range fun j => Pj j z) : ℝ) : EReal) =
        ((P z : ℝ) : EReal) :=
      (hWrealEq z hz).trans (hW.trans (hPCast z hz).symm)
    have hreal : sInf (Set.range fun j => Pj j z) = P z := by
      exact_mod_cast hcast
    have hrealIInf : (⨅ j, Pj j z) = P z := by
      change sInf (Set.range fun j => Pj j z) = P z
      exact hreal
    simpa only [hrealIInf] using hseq
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (Pj j)).mp
        (hSeqWeak j))
  have hRaw (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (Pj j) (G j) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (Pj j)).mp
        (hSeqWeak j))
  have hBoundsAE : ∀ j, ∀ᵐ z ∂volume.restrict Ω, 0 ≤ Pj j z ∧ Pj j z ≤ a := by
    intro j
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact hPbounds j z hz
  obtain ⟨H, hRawLimit, hLimitData⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ a Pj G P
      hRaw hBoundsAE hLimitAE
  have hWeakLimit : PParabolic.IsWeakSupersolution p Ω P :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ P).mpr
      ⟨H, hRawLimit⟩
  rcases hLimitData with ⟨_hLimitEstimates, hMeasureData⟩
  obtain ⟨μ, ν, hμlf, hμreg, hνLocalRegular, hμrep, hνrep, hTestLimit, _hMass⟩ :=
    hMeasureData
-- Uniqueness identifies each source Riesz measure with the corresponding measure
-- from the bounded-supersolution limit.
  have hνSource (j : ℕ) :
      IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ∃ G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G' ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G' φ.val)
              (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G' φ.val z) =
              ∫ z : Ω, φ.val z.val ∂(ν j) := by
    refine ⟨(hνLocalRegular j).1, (hνLocalRegular j).2,
      G j, (hRaw j).1.coherent, ?_⟩
    intro φ
    exact ⟨(hνrep j φ).1, (hνrep j φ).2.2⟩
  have hμSource :
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        ∃ G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G' ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G' φ.val)
              (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G' φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μ := by
    refine ⟨hμlf, hμreg, H, hRawLimit.1.coherent, ?_⟩
    intro φ
    exact ⟨(hμrep φ).1, (hμrep φ).2.2⟩
  let μsource := Classical.choose hPotLimit.2.2.2.2
  let νsource : ℕ → Measure Ω := fun j => Classical.choose (hPotSeq j).2.2.2.2
  have hμsourceData := Classical.choose_spec hPotLimit.2.2.2.2
  have hμsourceSpec := hμsourceData.1
  have hμsourceUnique := hμsourceData.2
  have hμeq : μ = μsource :=
    hμsourceUnique μ hμSource
  have hνeq (j : ℕ) : ν j = νsource j :=
    (Classical.choose_spec (hPotSeq j).2.2.2.2).2 (ν j) (hνSource j)
  have hμchosenRep : IsLocallyFiniteMeasure μsource ∧ Measure.Regular μsource ∧
      ∃ G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G' ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G' φ.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => φ.val z.val) μsource ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G' φ.val z) =
            ∫ z : Ω, φ.val z.val ∂μsource := by
    refine ⟨hμsourceSpec.1, hμsourceSpec.2.1, H, hRawLimit.1.coherent, ?_⟩
    intro φ
    rcases hμrep φ with ⟨hWeakInt, hTestInt, hRep⟩
    refine ⟨hWeakInt, ?_, ?_⟩
    · exact hμeq ▸ hTestInt
    · exact hμeq ▸ hRep
  have hνchosenRep (j : ℕ) : IsLocallyFiniteMeasure (νsource j) ∧
      Measure.Regular (νsource j) ∧
      ∃ G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G' ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G' φ.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => φ.val z.val) (νsource j) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G' φ.val z) =
            ∫ z : Ω, φ.val z.val ∂(νsource j) := by
    have hνsourceSpec := (Classical.choose_spec (hPotSeq j).2.2.2.2).1
    refine ⟨hνsourceSpec.1, hνsourceSpec.2.1, G j, (hRaw j).1.coherent, ?_⟩
    intro φ
    rcases hνrep j φ with ⟨hWeakInt, hTestInt, hRep⟩
    refine ⟨hWeakInt, ?_, ?_⟩
    · exact (hνeq j) ▸ hTestInt
    · exact (hνeq j) ▸ hRep
  have hTestSource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂(νsource j)) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μsource)) := by
    intro φ
    have hseq : (fun j => ∫ z : Ω, φ.val z.val ∂(νsource j)) =
        (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) := by
      funext j
      rw [hνeq j]
    have hlimit : (∫ z : Ω, φ.val z.val ∂μsource) =
        (∫ z : Ω, φ.val z.val ∂μ) := by
      rw [hμeq]
      rfl
    rw [hseq, hlimit]
    exact hTestLimit φ
  refine ⟨?_, ?_, H, μsource, νsource, hRawLimit, hWeakLimit,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ω, K, W, PE] using hWae
  · intro j
    exact ⟨hSeqWeak j, hPbounds j⟩
  · intro z hz
    simpa [P, dLimit, PParabolic.Capacity.obstacle] using
      (hPotLimit.2.2.1 ⟨z, hz⟩)
  · exact hμchosenRep.1
  · exact hμchosenRep.2.1
  · exact hμchosenRep.2.2
  · intro j
    exact hνchosenRep j
  · exact hTestSource

end Wiener.Necessity
