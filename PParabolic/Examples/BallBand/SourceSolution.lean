/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Equation.Weak.ForcedEnergyEquation
public import PParabolic.Regularity.Singular.Lower.BallBoundary
import PParabolic.Existence.Reaction.HorizonCompatibilityProvider
import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionAdapter
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand


/-! Finite-horizon source solutions for the ball-band construction. -/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace Wiener.Examples.BallBand

/-- The literal bounded density used for the ball-band source. -/
@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.BallBand.ballBandSource {n : ℕ} (p a g r sigma : ℝ) (y : PParabolic.Space n)
    (J : Set ℝ) (z : PParabolic.Space n × ℝ) : ℝ := by
  classical
  exact if PParabolic.spatialLength (z.1 - y) < sigma * r ∧ z.2 ∈ J then
      a ^ (p - 1) * g * r ^ (-p)
    else 0

private theorem translated_euclideanBall_measurableSet {n : ℕ} (rho : ℝ) (y : PParabolic.Space n) :
    MeasurableSet {x : PParabolic.Space n | PParabolic.spatialLength (x - y) < rho} := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x - y)) := by
    have hshift : Continuous (fun x : PParabolic.Space n => PParabolic.HilbertVec.ofVecL n (x - y)) :=
      (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_sub_right y)
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      hshift.norm
  exact (isOpen_Iio.preimage hc).measurableSet

private theorem ballBandSource_measurable_bound
    {n : ℕ} (p a g r sigma : ℝ) (y : PParabolic.Space n) (J : Set ℝ)
    (hr : 0 < r) (ha : 0 < a) (hg : 0 < g) (hJ : MeasurableSet J) :
    Measurable (PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y J) ∧
      ∀ z, 0 ≤ PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y J z ∧
        PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y J z ≤ a ^ (p - 1) * g * r ^ (-p) := by
  classical
  let M : ℝ := a ^ (p - 1) * g * r ^ (-p)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  let A : Set (PParabolic.Space n × ℝ) :=
    {z | PParabolic.spatialLength (z.1 - y) < sigma * r ∧ z.2 ∈ J}
  have hA : MeasurableSet A := by
    exact (translated_euclideanBall_measurableSet (sigma * r) y).prod hJ
  have hformula : PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y J =
      fun z => if z ∈ A then M else 0 := by
    funext z
    simp [PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, A, M]
  have hf : Measurable (PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y J) := by
    rw [hformula]
    exact Measurable.ite hA measurable_const measurable_const
  have hval (z : PParabolic.Space n × ℝ) :
      0 ≤ PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y J z ∧
      PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y J z ≤ M := by
    by_cases hz : z ∈ A
    · rw [hformula]
      simp only [if_pos hz]
      exact ⟨hM.le, le_rfl⟩
    · rw [hformula]
      simp only [if_neg hz]
      exact ⟨le_rfl, hM.le⟩
  exact ⟨hf, hval⟩

private theorem ball_band_reaction
    {n : ℕ} (p : PParabolic.Exponent)
    (L r s sigma a g : ℝ) (y : PParabolic.Space n) (J : Set ℝ)
    (_hL : 4 < L) (hr : 0 < r) (_hs : 0 < s) (_hsigma : 0 < sigma)
    (ha : 0 < a) (hg : 0 < g) (hJ : MeasurableSet J)
    (T : ℝ) (_hT : -5 * s < T) :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (8 * L * r)) (-5 * s) T
      (a ^ (p.val - 1) * g * r ^ (-p.val))
    (fun x t _ => PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y J (x, t.val)) := by
  classical
  let M : ℝ := a ^ (p.val - 1) * g * r ^ (-p.val)
  have ⟨hf, hval⟩ := ballBandSource_measurable_bound p.val a g r sigma y J hr ha hg hJ
  have hM : 0 < M := by positivity
  have hpull : Measurable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5 * s) T => (z.1, z.2.val)) := by
    fun_prop
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro c
      exact (hf.comp hpull).nullMeasurable
    · exact Filter.Eventually.of_forall (fun z => continuous_const)
  · filter_upwards with z
    refine ⟨?_, ?_⟩
    · intro q
      have hq := hval (z.1, z.2.val)
      have habs : |PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y J (z.1, z.2.val)| ≤ M :=
        abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
      exact habs
    · intro q₁ q₂ hq
      exact le_rfl

/-- The ball-band forcing has a unique zero-data energy evolution on every
finite horizon. The resulting family is coherent under restriction of horizons,
and includes the actual full-energy/source-equation fields needed by the
restricted-density capacity interface. -/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.exists_ball_band_source_solution
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (_hpupper : p.val < n)
    (_hneq2 : p.val ≠ 2) (L r s sigma a g : ℝ) (y : PParabolic.Space n)
    (t₀ t₁ : ℝ) (hL : 4 < L) (hr : 0 < r) (hs : 0 < s)
    (hsigma : 0 < sigma) (_hsigma1 : sigma < 1) (ha : 0 < a) (hg : 0 < g)
    (ht₀t₁ : t₀ < t₁)
    (hJ : Set.Icc t₀ t₁ ⊆ Set.Ioo (-5 * s) s)
    (hball : {x : PParabolic.Space n | PParabolic.spatialLength (x - y) ≤ sigma * r} ⊆
      PParabolic.euclideanBall (n := n) (8 * L * r)) :
    let D := PParabolic.euclideanBall (n := n) (8 * L * r)
    let b := -5 * s
    let f : PParabolic.Space n × ℝ → ℝ := PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Set.Icc t₀ t₁)
    ∃ u : ∀ (T : ℝ), b < T → PParabolic.FunctionSpaces.Evolution.HPath D b T,
    (∀ (T : ℝ) (_hT : b < T), PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T
        (a ^ (p.val - 1) * g * r ^ (-p.val))
        (fun x t _ => f (x, t.val))) ∧
      (∀ (T : ℝ) (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * L * r))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * L * r)) hp hT 0
        (fun x t _ => f (x, t.val)) (u T hT)) ∧
      (∀ (T : ℝ) (hT : b < T), ∃ z d U G,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * L * r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * L * r)) hp
          (fun x t _ => f (x, t.val)) (u T hT) z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * L * r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * L * r)) (u T hT) z U G ∧
        PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (fun x t _ => f (x, t.val)) (u T hT) U G ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * L * r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * L * r)) hp (u T hT)
          (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
          (PParabolic.Analysis.isOpen_euclideanBall (8 * L * r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * L * r)) hp
          (fun q => f (q.1, q.2.val))
          (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d) ∧
      (∀ (T : ℝ) (hT : b < T) (v : PParabolic.FunctionSpaces.Evolution.HPath D b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8 * L * r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * L * r)) hp hT 0
          (fun x t _ => f (x, t.val)) v → v = u T hT) ∧
      (∀ (T₁ : ℝ) (hT₁ : b < T₁) (T₂ : ℝ) (hT₂ : b < T₂)
        (h₁₂ : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
        u T₁ hT₁ t = u T₂ hT₂ ⟨t.val, t.property.1, le_trans t.property.2 h₁₂⟩) ∧
      (∀ x, PParabolic.spatialLength (x - y) ≤ sigma * r → x ∈ D) ∧
      (t₀ < t₁ ∧ Set.Icc t₀ t₁ ⊆ Set.Ioo (-5 * s) s) ∧
      (Measurable f ∧ ∀ z, 0 ≤ f z ∧
        f z ≤ a ^ (p.val - 1) * g * r ^ (-p.val)) ∧
      (∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8 * (2 * L) * r))
          (-5 * (6 * s / 5)) (2 * s),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          (PParabolic.Analysis.isOpen_euclideanBall (8 * (2 * L) * r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * (2 * L) * r)) hp
          (by nlinarith [hs]) 0 (fun x t _ => f (x, t.val)) P ∧
        ∃ z d,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
            (PParabolic.Analysis.isOpen_euclideanBall (8 * (2 * L) * r))
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * (2 * L) * r)) hp
            (fun x t _ => f (x, t.val)) P z d ∧
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
            (PParabolic.Analysis.isOpen_euclideanBall (8 * (2 * L) * r))
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * (2 * L) * r)) hp P
            (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
            (PParabolic.Analysis.isOpen_euclideanBall (8 * (2 * L) * r))
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * (2 * L) * r)) hp
            (fun q => f (q.1, q.2.val))
            (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d) ∧
      (∃ bK : ℝ, b < bK ∧ bK < s ∧
        ∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp D,
          (∀ S (hS : s < S) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S),
            v t.val t.property.1 = u S (lt_trans (by nlinarith [hs]) hS) t) ∧
          (∀ t hbt, t < bK → v t hbt = 0)) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) (8 * L * r)
  let b := -5 * s
  let M := a ^ (p.val - 1) * g * r ^ (-p.val)
  let J : Set ℝ := Set.Icc t₀ t₁
  let f : PParabolic.Space n × ℝ → ℝ := PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y J
  have hR : 0 < 8 * L * r := by positivity
  have hDopen : IsOpen D := by simpa only [D] using PParabolic.Analysis.isOpen_euclideanBall (8 * L * r)
  have hDbounded : Bornology.IsBounded D := by
    simpa only [D] using PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * L * r)
  have hDboundary : PParabolic.Analysis.HasLipschitzBoundary D := by
    simpa only [D] using PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hJmeas : MeasurableSet J := by
    dsimp [J]
    exact measurableSet_Icc
  have hsourceData : Measurable f ∧ ∀ z, 0 ≤ f z ∧ f z ≤ M := by
    simpa only [f, J, M] using
      Wiener.Examples.BallBand.ballBandSource_measurable_bound p.val a g r sigma y (Set.Icc t₀ t₁) hr ha hg
        measurableSet_Icc
  let X : Set (PParabolic.Space n) := {x | PParabolic.spatialLength (x - y) ≤ sigma * r}
  let K : Set (PParabolic.Space n × ℝ) := X ×ˢ J
  have hlength : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x - y)) := by
    have hshift : Continuous (fun x : PParabolic.Space n => PParabolic.HilbertVec.ofVecL n (x - y)) :=
      (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_sub_right y)
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hshift.norm
  have hXclosed : IsClosed X := by
    exact isClosed_le hlength continuous_const
  have hXbounded : Bornology.IsBounded X := hDbounded.subset (by
    simpa only [X, D] using hball)
  have hXcompact : IsCompact X :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hXclosed, hXbounded⟩
  have hKcompact : IsCompact K := by
    simpa only [K, J] using hXcompact.prod isCompact_Icc
  have hK : K ⊆ {z | z.1 ∈ D ∧ b < z.2 ∧ z.2 < s} := by
    rintro z ⟨hzX, hzJ⟩
    have htime := hJ hzJ
    exact ⟨hball hzX, by simpa only [b] using htime.1, htime.2⟩
  have hrestr : PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f = f := by
    funext z
    classical
    change K.indicator f z = f z
    by_cases hzK : z ∈ K
    · simp [hzK]
    · have hnot : ¬ (PParabolic.spatialLength (z.1 - y) ≤ sigma * r ∧ z.2 ∈ J) := by
        intro hz
        apply hzK
        change z.1 ∈ X ∧ z.2 ∈ J
        exact ⟨by simpa only [X, Set.mem_ofPred_eq] using hz.1, hz.2⟩
      rcases not_and_or.mp hnot with hzX | hzJ
      · have hspace : ¬ PParabolic.spatialLength (z.1 - y) < sigma * r :=
          not_lt_of_ge (le_of_lt (not_le.mp hzX))
        rw [Set.indicator_of_notMem hzK]
        simp [f, PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, hspace]
      · rw [Set.indicator_of_notMem hzK]
        simp [f, PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, hzJ]
  have hRclosure : closure (PParabolic.euclideanBall (n := n) (8 * L * r)) ⊆
      PParabolic.euclideanBall (n := n) (8 * (2 * L) * r) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.closure_euclideanBall_subset
    nlinarith [hR]
  have hb0b : -5 * (6 * s / 5) < b := by dsimp [b]; nlinarith [hs]
  have hbc : b < s := by dsimp [b]; linarith
  have hcT0 : s < 2 * s := by linarith
  have hMnonneg : 0 ≤ M := hM.le
  have hfouter : ∀ᵐ z ∂(volume.prod volume),
      z ∈ PParabolic.euclideanBall (n := n) (8 * (2 * L) * r) ×ˢ
        Set.Ioo (-5 * (6 * s / 5)) (2 * s) →
        0 ≤ f z ∧ f z ≤ M := by
    filter_upwards with z hz
    exact hsourceData.2 z
  have hcommon := PParabolic.Capacity.Internal.Necessity.exists_common_source_path n hn p hp
    (8 * (2 * L) * r) (8 * L * r) (-5 * (6 * s / 5)) b s (2 * s) M hR
    hRclosure hb0b hbc hcT0
    hMnonneg K hKcompact (by simpa only [D] using hK) f hsourceData.1 hfouter
  let Douter : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) (8 * (2 * L) * r)
  let bouter : ℝ := -5 * (6 * s / 5)
  let Touter : ℝ := 2 * s
  have hRouter : 0 < 8 * (2 * L) * r := by positivity
  have hDouterOpen : IsOpen Douter := by
    simpa only [Douter] using PParabolic.Analysis.isOpen_euclideanBall (8 * (2 * L) * r)
  have hDouterBounded : Bornology.IsBounded Douter := by
    simpa only [Douter] using PParabolic.Analysis.isBounded_euclideanBall (n := n) (8 * (2 * L) * r)
  have hDouterBoundary : PParabolic.Analysis.HasLipschitzBoundary Douter := by
    simpa only [Douter] using
      PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hRouter
  have hLouter : 4 < 2 * L := by linarith
  have hsouter : 0 < 6 * s / 5 := by positivity
  have hTouter : bouter < Touter := by dsimp [bouter, Touter]; nlinarith [hs]
  have hsourceOuter : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction Douter bouter Touter M
      (fun x t _ => f (x, t.val)) := by
    simpa only [Douter, bouter, Touter, M, f] using
      Wiener.Examples.BallBand.ball_band_reaction p (2 * L) r (6 * s / 5) sigma a g y J
        hLouter hr hsouter hsigma ha hg hJmeas Touter hTouter
  obtain ⟨Pouter, hPouter, hDataOuter, _huniqOuter⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp Douter
      hDouterOpen hDouterBounded hDouterBoundary bouter Touter hTouter M
      (fun x t _ => f (x, t.val)) hsourceOuter 0
  rcases hDataOuter with ⟨zouter, douter, Uouter, Gouter, hwouter, _hrepOuter,
    _henergyOuter, _hclipOuter⟩
  have hFullOuter := hwouter.toFullEnergyWitness hp
  have hEquationOuter : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
      hDouterOpen hDouterBounded hp (fun q => f (q.1, q.2.val))
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zouter t)) douter := by
    filter_upwards [hwouter.2.2.2.2] with t ht
    intro φ
    have h := ht φ
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using h
  have hsource T (hT : b < T) :
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M
        (fun x t _ => f (x, t.val)) := by
    simpa only [D, b, M, f, J] using
      Wiener.Examples.BallBand.ball_band_reaction p L r s sigma a g y J
        hL hr hs hsigma ha hg hJmeas T hT
  let hExist : ∀ (T : ℝ) (hT : b < T),
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hT 0
          (fun x t _ => f (x, t.val)) v ∧
        (∃ z d U G,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hDopen hDbounded hp
            (fun x t _ => f (x, t.val)) v z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p hDopen hDbounded v z U G ∧
          PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (fun x t _ => f (x, t.val)) v U G) ∧
        (∀ w : PParabolic.FunctionSpaces.Evolution.HPath D b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hT 0
            (fun x t _ => f (x, t.val)) w → w = v) := by
    intro T hT
    have hreaction := hsource T hT
    obtain ⟨v, hv, hdata, huniq⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
      n hn p hp D hDopen hDbounded hDboundary b T hT M
      (fun x t _ => f (x, t.val)) hreaction 0
    refine ⟨v, hv, ?_, huniq⟩
    rcases hdata with ⟨z, d, U, G, hw, hrep, henergy, _⟩
    exact ⟨z, d, U, G, hw, hrep, henergy⟩
  let u : ∀ (T : ℝ) (hT : b < T), PParabolic.FunctionSpaces.Evolution.HPath D b T := fun T hT =>
    Classical.choose (hExist T hT)
  have hspec (T : ℝ) (hT : b < T) := Classical.choose_spec (hExist T hT)
  have hSol (T : ℝ) (hT : b < T) := (hspec T hT).1
  have hData (T : ℝ) (hT : b < T) := (hspec T hT).2.1
  have hUniq (T : ℝ) (hT : b < T) := (hspec T hT).2.2
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    exact hsource T hT
  · intro T hT
    exact hSol T hT
  · intro T hT
    obtain ⟨z, d, U, G, hw, hrep, henergy⟩ := hData T hT
    refine ⟨z, d, U, G, hw, hrep, henergy, ?_, ?_⟩
    · exact hw.toFullEnergyWitness hp
    · filter_upwards [hw.2.2.2.2] with t ht
      intro φ
      have h := ht φ
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using h
  · intro T hT v hv
    exact hUniq T hT v hv
  · intro T₁ hT₁ T₂ hT₂ h₁₂ t
    have hsol₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp hT₁ 0
        (fun x τ q => f (x, τ.val)) (u T₁ hT₁) := hSol T₁ hT₁
    have hsol₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp
        (lt_of_lt_of_le hT₁ h₁₂) 0 (fun x τ q => f (x, τ.val))
        (u T₂ hT₂) := hSol T₂ hT₂
    exact PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
      n hn p hp D hDopen hDbounded hDboundary b T₁ T₂ hT₁ h₁₂ M
      (fun x τ q => f (x, τ.val)) (hsource T₂ hT₂) 0 (u T₁ hT₁) (u T₂ hT₂)
      (by simpa only using hsol₁) hsol₂ t
  · intro x hx
    exact hball hx
  · exact ⟨ht₀t₁, hJ⟩
  · exact hsourceData
  · exact ⟨Pouter, hPouter, zouter, douter, hwouter, hFullOuter, hEquationOuter⟩
  · obtain ⟨bK, hbbK, hbKs, hmargin, htail⟩ := hcommon
    rcases htail with ⟨vS, hsolS, _henergyS, _hcompatible, hglobal⟩
    rcases hglobal with ⟨v, hvpath, hvzero⟩
    refine ⟨bK, hbbK, hbKs, v, ?_, ?_⟩
    · intro S hS t
      have hSolS : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hDopen hDbounded hp
          (lt_trans hbc hS) 0 (fun x τ _ => f (x, τ.val)) (vS S hS) := by
        simpa only [hrestr] using (hsolS S hS).2
      have hEq := hUniq S (lt_trans hbc hS) (vS S hS) hSolS
      have hVeq := congrFun (hvpath S hS) t
      exact hVeq.trans (congrArg (fun w : PParabolic.FunctionSpaces.Evolution.HPath D b S => w t) hEq)
    · exact hvzero

end Wiener.Examples.BallBand
end
