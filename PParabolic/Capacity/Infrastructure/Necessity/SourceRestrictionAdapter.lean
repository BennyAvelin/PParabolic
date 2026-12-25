/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Existence.Reaction.HorizonCompatibilityProvider
public import PParabolic.Obstacle.Penalty.ZeroObstacle
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Wiener.Evolution

/-- The source restricted to the compact set, extended by zero exactly as in
the source argument. -/
@[expose] public def _root_.PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  K.indicator f

/-- Compact containment in an open time interval supplies a strict lower
margin that works for every point of the compact source. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_time_margin {n : ℕ} {b c : ℝ} (hbc : b < c)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKtime : K ⊆ {y | b < y.2 ∧ y.2 < c}) :
    ∃ bK : ℝ, b < bK ∧ bK < c ∧ ∀ y ∈ K, bK < y.2 := by
  by_cases hne : K.Nonempty
  · let S := Prod.snd '' K
    have hScompact : IsCompact S := hK.image continuous_snd
    have hSnonempty : S.Nonempty := hne.image Prod.snd
    obtain ⟨t0, ht0, hmin⟩ := hScompact.exists_isMinOn hSnonempty continuousOn_id
    have ht0b : b < t0 := by
      obtain ⟨y, hyK, hyt⟩ := ht0
      have hy := hKtime hyK
      simpa [S, hyt] using hy.1
    have ht0c : t0 < c := by
      obtain ⟨y, hyK, hyt⟩ := ht0
      have hy := hKtime hyK
      simpa [S, hyt] using hy.2
    refine ⟨(b + t0) / 2, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · intro y hyK
      have hminy : t0 ≤ y.2 := by
        apply hmin
        exact ⟨y, hyK, rfl⟩
      linarith
  · refine ⟨(b + c) / 2, by linarith, by linarith, ?_⟩
    intro y hyK
    exact (hne ⟨y, hyK⟩).elim

/-- On each finite horizon beyond the source cylinder, the literal restricted
source has a unique zero-data energy solution. -/
private theorem exists_finite_source_evolution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R₀ R b₀ b c T₀ M : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall (n := n) R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hKcompact : IsCompact K)
    (hK : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Measurable f)
    (hfouter : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M) :
    ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
    ∀ (S : ℝ) (hS : c < S),
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
        PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b S M
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp
          (lt_trans hbc hS) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) v ∧
        (∃ z d U G,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp
            (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) v z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) v z U G ∧
          PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) v U G) ∧
        (∀ w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp
            (lt_trans hbc hS) 0
            (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) w → w = v) := by
  have hKtime : K ⊆ {y | b < y.2 ∧ y.2 < c} := by
    intro y hy
    exact ⟨(hK hy).2.1, (hK hy).2.2⟩
  obtain ⟨bK, hbbK, hbKc, hmargin⟩ := PParabolic.Capacity.Internal.Necessity.compact_time_margin hbc K hKcompact hKtime
  have hmargin2 : ∀ y ∈ K, bK < y.2 ∧ y.2 < c := by
    intro y hy
    exact ⟨hmargin y hy, (hK hy).2.2⟩
  refine ⟨bK, hbbK, hbKc, hmargin2, ?_⟩
  intro S hS
  have hbS : b < S := hbc.trans hS
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b S → ℝ → ℝ :=
    fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)
  have hKmeas : MeasurableSet K := hKcompact.isClosed.measurableSet
  have hFmeas : Measurable (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f) :=
    Measurable.indicator hf hKmeas
  have hRsub : PParabolic.euclideanBall R ⊆ PParabolic.euclideanBall R₀ := subset_closure.trans hRclosure
  have hKouter : K ⊆ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ := by
    intro y hy
    have hxy := hK hy
    exact ⟨hRsub hxy.1, hb₀b.trans hxy.2.1, hxy.2.2.trans hcT₀⟩
  have hQMP : QuasiMeasurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := b) (T := S))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S) (volume.prod volume) := by
    refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b S).measurable.aemeasurable, ?_⟩
    apply Measure.absolutelyContinuous_of_le
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    have hraw : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S =
        (volume.prod volume).restrict (D ×ˢ Ioo b S) := by
      change (volume.restrict D).prod (volume.restrict (Ioo b S)) = _
      exact Measure.prod_restrict _ _
    rw [hraw]
    exact Measure.restrict_le_self
  have hFbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S,
      0 ≤ PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1, y.2.val) ∧
        PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1, y.2.val) ≤ M := by
    filter_upwards [hQMP.ae hfouter] with y hy
    by_cases hmem : (y.1, y.2.val) ∈ K
    · have houter := hKouter hmem
      have hbound := hy houter
      simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime, hmem] using hbound
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hmem, hM]
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b S M g := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro s
        change NullMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S =>
          PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1, y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b S)
        have hmap : Measurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => (y.1, y.2.val)) := by
          fun_prop
        exact (hFmeas.comp hmap).nullMeasurable
      · exact Filter.Eventually.of_forall fun _ => continuous_const
    · filter_upwards [hFbound] with y hy
      refine ⟨?_, ?_⟩
      · intro s
        have habs : |PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1, y.2.val)| ≤ M :=
          abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        exact habs
      · intro s t _
        exact le_rfl
  obtain ⟨v, hv, hdata, huniq⟩ :=
    PParabolic.existsUnique_reaction_solution n hn p hp D
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b S hbS M g hreaction 0
  rcases hdata with ⟨z, d, U, G, hw, hrep, henergy, _hclip⟩
  exact ⟨v, hreaction, by simpa [D, g] using hv, ⟨z, d, U, G,
    by simpa [D, g] using hw, by simpa [D, g] using hrep,
    by simpa [D, g] using henergy⟩, by simpa [D, g] using huniq⟩

/-- The finite-horizon restricted-source solutions form one common path, and
the strict source-time margin forces that path to vanish before the source. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.exists_common_source_path
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R₀ R b₀ b c T₀ M : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall (n := n) R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hKcompact : IsCompact K)
    (hK : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Measurable f)
    (hfouter : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M) :
    ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
    ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
      (∀ S hS, PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
        (PParabolic.euclideanBall R) b S M
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) ∧
       PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp (lt_trans hbc hS) 0
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) (vS S hS)) ∧
      (∀ S hS, ∃ z d U G,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) (vS S hS) z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (vS S hS) z U G ∧
        PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val))
          (vS S hS) U G) ∧
      (∀ S₁ hS₁ S₂ hS₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂),
        vS S₁ hS₁ ⟨t, htb, ht₁⟩ = vS S₂ hS₂ ⟨t, htb, ht₂⟩) ∧
      ∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (∀ S hS, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S => v t.val t.property.1) = vS S hS) ∧
        (∀ t hbt, t < bK → v t hbt = 0) := by
  obtain ⟨bK, hbbK, hbKc, hmargin, hfinite⟩ :=
    Wiener.Necessity.exists_finite_source_evolution n hn p hp R₀ R b₀ b c T₀ M hR hRclosure
      hb₀b hbc hcT₀ hM K hKcompact hK f hf hfouter
  let vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S := fun S hS =>
    Classical.choose (hfinite S hS)
  have hchoice (S : ℝ) (hS : c < S) := Classical.choose_spec (hfinite S hS)
  have hreactionS (S : ℝ) (hS : c < S) :
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b S M
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) := (hchoice S hS).1
  have hsolutionS (S : ℝ) (hS : c < S) :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp (lt_trans hbc hS) 0
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) (vS S hS) :=
    (hchoice S hS).2.1
  have henergyS (S : ℝ) (hS : c < S) :
      ∃ z d U G,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) (vS S hS) z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (vS S hS) z U G ∧
        PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val))
          (vS S hS) U G := (hchoice S hS).2.2.1
  have hcompatible (S₁ : ℝ) (hS₁ : c < S₁) (S₂ : ℝ) (hS₂ : c < S₂)
      (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂) :
      vS S₁ hS₁ ⟨t, htb, ht₁⟩ = vS S₂ hS₂ ⟨t, htb, ht₂⟩ := by
    rcases le_total S₁ S₂ with h₁₂ | h₂₁
    · have hcomp := PParabolic.Existence.Internal.reaction_evolution_horizon_compatible n hn p hp
        (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
        b S₁ S₂ (lt_trans hbc hS₁) h₁₂ M
        (fun x τ s => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, τ.val)) (hreactionS S₂ hS₂)
        (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) (vS S₁ hS₁) (vS S₂ hS₂)
        (by simpa [PParabolic.Existence.Evolution.horizonTimeInclusion] using hsolutionS S₁ hS₁)
        (hsolutionS S₂ hS₂)
      exact hcomp ⟨t, htb, ht₁⟩
    · have hcomp := PParabolic.Existence.Internal.reaction_evolution_horizon_compatible n hn p hp
        (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
        b S₂ S₁ (lt_trans hbc hS₂) h₂₁ M
        (fun x τ s => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, τ.val)) (hreactionS S₁ hS₁)
        (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) (vS S₂ hS₂) (vS S₁ hS₁)
        (by simpa [PParabolic.Existence.Evolution.horizonTimeInclusion] using hsolutionS S₂ hS₂)
        (hsolutionS S₁ hS₁)
      exact (hcomp ⟨t, htb, ht₂⟩).symm
  let horizon (t : ℝ) : ℝ := max c t + 1
  have hc_horizon (t : ℝ) : c < horizon t := by
    dsimp [horizon]
    linarith [le_max_left c t]
  have ht_horizon (t : ℝ) : t < horizon t := by
    dsimp [horizon]
    linarith [le_max_right c t]
  let v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) := fun t hbt =>
    vS (horizon t) (hc_horizon t) ⟨t, hbt, (ht_horizon t).le⟩
  have hglobal (S : ℝ) (hS : c < S) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S) :
      v t.val t.property.1 = vS S hS t := by
    have hbt : b ≤ t.val := t.property.1
    have htS : t.val ≤ S := t.property.2
    dsimp [v]
    exact hcompatible (horizon t.val) (hc_horizon t.val) S hS t.val hbt
      (ht_horizon t.val).le htS
  have hpreS (S : ℝ) (hS : c < S) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b bK) :
      vS S hS ⟨t.val, t.property.1,
        le_trans t.property.2 (le_of_lt (hbKc.trans hS))⟩ = 0 := by
    have hTS : bK ≤ S := le_of_lt (hbKc.trans hS)
    have hshort := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.restrictHorizon hbbK hTS (hsolutionS S hS)
    have hreactionShort := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.restrictHorizon (hg := (hreactionS S hS))
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hTS)
    have hFzero (x : PParabolic.Space n) (τ : PParabolic.FunctionSpaces.Evolution.Time b bK) :
        PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, τ.val) = 0 := by
      by_cases hmem : (x, τ.val) ∈ K
      · have hm := hmargin (x, τ.val) hmem
        exact (lt_asymm hm.1 τ.property.2).elim
      · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hmem]
    have hgreaction :
        (fun (x : PParabolic.Space n) (τ : PParabolic.FunctionSpaces.Evolution.Time b bK) (_s : ℝ) => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f
          (x, (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) (T₁ := bK) (T₂ := S) hTS τ).val)) =
          (fun _ _ _ => 0) := by
      funext x τ s
      simpa [PParabolic.Existence.Evolution.horizonTimeInclusion] using hFzero x τ
    have hshortZero : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp hbbK 0
        (fun _ _ _ => 0) ((vS S hS).restrictHorizon hTS) := by
      simpa only [hgreaction] using hshort
    have hreactionZero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (n := n)
        (PParabolic.euclideanBall (n := n) R) b bK M
        (fun (_ : PParabolic.Space n) (_ : PParabolic.FunctionSpaces.Evolution.Time b bK) (_ : ℝ) => 0) := by
      simpa only [hgreaction] using hreactionShort
    obtain ⟨w, hw, hweq⟩ := PParabolic.Obstacle.Internal.Evolution.zero_obstacle_penalty_solution n hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) b bK hbbK hp 0
    have hwsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp hbbK 0
        (fun _ _ _ => 0) w := by simpa using hweq
    have heq := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hbbK hreactionZero hshortZero hwsol
    have heqAt := congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b bK => q t) heq
    change vS S hS ⟨t.val, t.property.1,
      le_trans t.property.2 (le_of_lt (hbKc.trans hS))⟩ = w t at heqAt
    rw [hw t] at heqAt
    exact heqAt
  refine ⟨bK, hbbK, hbKc, hmargin, vS, ?_⟩
  refine ⟨?_, henergyS, hcompatible, ?_⟩
  · intro S hS
    exact ⟨hreactionS S hS, hsolutionS S hS⟩
  · refine ⟨v, ?_, ?_⟩
    · intro S hS
      funext t
      exact hglobal S hS t
    · intro t hbt htK
      have hS : c < horizon t := hc_horizon t
      have htS : t ≤ horizon t := (ht_horizon t).le
      let htKclosed : PParabolic.FunctionSpaces.Evolution.ClosedTime b bK :=
        ⟨t, hbt, le_of_lt htK⟩
      let htHclosed : PParabolic.FunctionSpaces.Evolution.ClosedTime b (horizon t) := ⟨t, hbt, htS⟩
      have hglobal' : v t hbt = vS (horizon t) hS htHclosed := by
        simpa [htHclosed] using hglobal (horizon t) hS htHclosed
      have hpre' : vS (horizon t) hS htHclosed = 0 := by
        simpa [htHclosed, htKclosed] using hpreS (horizon t) hS htKclosed
      calc
        v t hbt = vS (horizon t) hS htHclosed := hglobal'
        _ = 0 := hpre'

/-- The original bounded-source data give a common continuation path. The
essential bound is chosen from the source's nonnegative L-infinity condition;
it is then used to invoke the finite-horizon evolution theorem. -/
private theorem exists_common_source_path_of_source_boundedness
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R₀ R b₀ b c T₀ : ℝ) (hR : 0 < R)
    (hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall (n := n) R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀)
    (K : Set (PParabolic.Space n × ℝ)) (hKcompact : IsCompact K)
    (hK : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Measurable f)
    (hfouter : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
      (∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
        (∀ S hS, PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
          (PParabolic.euclideanBall R) b S M
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp (lt_trans hbc hS) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) (vS S hS)) ∧
        (∀ S hS, ∃ z d U G,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hp
            (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val)) (vS S hS) z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (vS S hS) z U G ∧
          PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x, t.val))
            (vS S hS) U G) ∧
        (∀ S₁ hS₁ S₂ hS₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂),
          vS S₁ hS₁ ⟨t, htb, ht₁⟩ = vS S₂ hS₂ ⟨t, htb, ht₂⟩) ∧
        ∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
          (∀ S hS, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S => v t.val t.property.1) = vS S hS) ∧
          (∀ t hbt, t < bK → v t hbt = 0)) := by
  rcases hfouter with ⟨M, hM, hbound⟩
  exact ⟨M, hM, PParabolic.Capacity.Internal.Necessity.exists_common_source_path n hn p hp R₀ R b₀ b c T₀ M
    hR hRclosure hb₀b hbc hcT₀ hM K hKcompact hK f hf hbound⟩

end Wiener.Necessity
end
