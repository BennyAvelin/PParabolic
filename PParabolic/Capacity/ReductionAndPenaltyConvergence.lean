/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.WeakMajorant
public import PParabolic.Capacity.Limits.ContinuousPotentialConvergence
public import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
public import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyStabilization
import PParabolic.Obstacle.Penalty.WeakMajorantPositivePart
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Obstacle.Reduction.SemicontinuousEnvelope
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Evolution.Penalty
open Wiener.Comparison
open Wiener.LocalEnergy.Weak
open Wiener.Necessity

/-- The bounded envelope used by the source construction is the regularized
raw reduction on the same open carrier. -/
theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∀ z ∈ U, PParabolic.boundedBalayage p U ψ a z =
      PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z := by
  have h := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψ hψ
  intro z hz
  calc
    PParabolic.boundedBalayage p U ψ a z = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U
        (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z := rfl
    _ = PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z :=
      h.2.2.2.1 (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z hz
    _ = PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z := by
      dsimp only [PParabolic.Analysis.Comparison.lowerRegularization, PParabolic.Analysis.Internal.Comparison.ballInfimum]
      apply iSup_congr
      intro r
      apply iInf_congr
      intro y
      exact h.2.2.1 y.val (r.property.2 y.property)

/-- The original energy penalty path is below every weak supersolution above
its obstacle, for the supplied physical representative. -/
private theorem penalty_le_weak_majorant_continuous_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T a : ℝ)
    (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ))
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v)
    (hvb : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
      0 ≤ v z ∧ ψ z ≤ v z)
    (hve : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
      w z ≤ v z := by
  have _ := hR
  have _ := hcψ
  have _ := hsψ
  have _ := hN
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  have ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  rcases hu with ⟨hu0, zu, du, huw⟩
  rcases hve with ⟨G, hve⟩
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N : ℝ) * a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ hbψ
  obtain ⟨zvRaw, hzvRaw, hzvRawSections⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hve) ho hb)
  let zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => zvRaw t.val
  have hzv : MemLp zv p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
    simpa only [zv] using hzvRaw
  have hzvs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => v (x,t.val)) ∧
      ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val)) := by
    have hraw : ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((zvRaw t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => v (x,t)) ∧
        ((zvRaw t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => G (x,t)) := hzvRawSections
    have htime := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hraw
    simpa only [zv] using htime
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) :=
    Measure.prod_restrict D (Ioo b T)
  have hvbC : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ v z ∧ ψ z ≤ v z := by
    rw [hmeasure]
    exact hvb
  have hv0 : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z :=
    hvb.mono fun z hz => hz.1
  have hvbSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ v (x,t.val) ∧ ψ (x,t.val) ≤ v (x,t.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hvbC)
  have h0Sections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (zv t).val.fst x := by
    filter_upwards [hzvs,hvbSections] with t hvs hbs
    filter_upwards [hvs.1,hbs] with x hvx hbx
    rw [hvx]
    exact hbx.1
  have hpos :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.weakMajorant_cappedSteklov_positivePart_test hn p D ho hb hp b T hbT
      ((N : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) hg u hu0 zu du huw
      v G hv hve hv0 zv hzv hzvs
  have hterminal := hpos.2.2
  let test : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    PParabolic.Existence.Internal.Replacement.Order.lowerTest (zv t) (-zu t)
  let dissipation : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t =>
    ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
      ((test t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let load : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t =>
    ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) *
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hDissNonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ dissipation t := by
    filter_upwards [h0Sections] with t h0
    have htest := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (zu t) (zv t) h0
    have hgrad := htest.2.2.1
    apply integral_nonneg_of_ae
    filter_upwards [hgrad] with x hx
    change 0 ≤ inner ℝ _ ((test t).gradientLp x)
    rw [hx]
    exact PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_flux_pairing_nonneg p
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp x)) ((zv t).val.fst x)
      ((zu t).gradientLp x) ((zv t).val.snd x)
  have hLoadZero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, load t = 0 := by
    filter_upwards [h0Sections,hzvs,hvbSections,huw.2.2.1] with t h0 hvs hbs hus
    have htest := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (zu t) (zv t) h0
    have hval := htest.2.1
    have huAE : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) := by
      exact Filter.Eventually.of_forall fun x => congrFun (congrArg
        (fun z : PParabolic.FunctionSpaces.ValueLp D => (z : PParabolic.Space n → ℝ)) hus) x
    have hzero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp x) = 0 := by
      filter_upwards [hval,hvs.1,hbs,huAE] with x htv hvx hbx hux
      have hψv : ψ (x,t.val) ≤ (zv t).val.fst x := by
        rw [hvx]
        exact hbx.2
      have hpaired := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_penalty_pairing_zero N
        (ψ (x,t.val)) (u.interior t x) ((zv t).val.fst x) hψv
      rw [htv, hux]
      simpa [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty] using hpaired
    change (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) *
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0
    exact integral_eq_zero_of_ae hzero
  have hnormZero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp)‖ = 0 := by
    filter_upwards [hterminal,hDissNonneg,hLoadZero] with t ht _hAgood _hL
    have hA' : 0 ≤ ∫ τ, dissipation τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbT) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) :=
      integral_nonneg_of_ae
        (hDissNonneg.filter_mono (ae_mono Measure.restrict_le_self))
    have hL' : ∫ τ, load τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbT) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0 := by
      calc
        ∫ τ, load τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbT) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
            ∫ τ, (0 : ℝ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbT) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) :=
          integral_congr_ae
            (hLoadZero.filter_mono (ae_mono Measure.restrict_le_self))
        _ = 0 := by simp
    have hq : (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp)‖ ^ 2 ≤ 0 := by
      rw [hL'] at ht
      linarith
    have hsq : ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp)‖ ^ 2 = 0 := by nlinarith
    have hnorm : ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp)‖ = 0 := by
      nlinarith [norm_nonneg ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp))]
    exact hnorm
  have hrepSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      w (x,t.val) = u.interior t x := by
    filter_upwards [hrep] with t ht
    exact ht
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      w (x,t.val) ≤ v (x,t.val) := by
    filter_upwards [hnormZero,h0Sections,hzvs,huw.2.2.1,hrepSections]
      with t ht h0 hvs hus hrepS
    have htest := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (zu t) (zv t) h0
    have hval := htest.2.1
    have hzero : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp) = 0 := norm_eq_zero.mp ht
    have hzeroFun : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun _ : PParabolic.Space n => (0 : ℝ)) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      rw [hzero]
      change ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x = 0 at hx
      exact hx
    have huAE : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) := by
      exact Filter.Eventually.of_forall fun x => congrFun (congrArg
        (fun z : PParabolic.FunctionSpaces.ValueLp D => (z : PParabolic.Space n → ℝ)) hus) x
    filter_upwards [hval,hzeroFun,hvs.1,huAE,hrepS] with x htv hzf hvx hux hrepX
    have hmax : max ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp x) - (zv t).val.fst x) 0 = 0 := by
      calc
        max ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp x) - (zv t).val.fst x) 0 =
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (test t)) hp x) := htv.symm
        _ = 0 := hzf
    have hle : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp x) ≤ (zv t).val.fst x := by
      by_contra hnot
      have hpos : 0 < (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp x) - (zv t).val.fst x := by linarith
      rw [max_eq_left hpos.le] at hmax
      exact (ne_of_gt hpos) hmax
    calc
      w (x,t.val) = u.interior t x := hrepX
      _ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zu t)) hp x) := hux.symm
      _ ≤ (zv t).val.fst x := hle
      _ = v (x,t.val) := hvx
  have hwC : AEStronglyMeasurable w (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hmeasure]
    exact hw
  have hwST : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hm : AEStronglyMeasurable w
        (Measure.map (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := b) (T := T))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
      exact hwC
    have hem := PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T
    exact hem.aestronglyMeasurable_map_iff.mp hm
  have hvST : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hm := hve.value_memLp.aestronglyMeasurable
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T] at hm
    have hem := PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T
    exact hem.aestronglyMeasurable_map_iff.mp hm
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
    (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
    (fun y => v (y.1,y.2.val)) hwST hvST hsections
  rw [← hmeasure]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

/- The raw source pairing is unchanged when its scalar representative is
replaced by an almost-everywhere equal function. -/
theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)}
    {v w : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hvw : v =ᵐ[volume.restrict U] w)
    (hv : PParabolic.IsWeakSupersolutionWith p U v G) :
    PParabolic.IsWeakSupersolutionWith p U w G := by
  constructor
  · refine ⟨hv.1.1.congr hvw, hv.1.2.1, ?_⟩
    intro D hD hcD a b hab hclosure
    have hsub : PParabolic.spaceTimeCylinder D a b ⊆ U := by
      intro z hz
      exact hclosure ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        volume.restrict (PParabolic.spaceTimeCylinder D a b) :=
      Measure.prod_restrict D (Ioo a b)
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
      rw [hmeasure]
      exact Measure.restrict_mono hsub le_rfl
    have hlocal : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] w := by
      apply ae_iff.mpr
      apply le_antisymm
      · calc
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b {z | v z ≠ w z} ≤
              (volume.restrict U) {z | v z ≠ w z} := hμ _
          _ = 0 := hvw
      · exact bot_le
    have henergy := hv.1.2.2 D hD hcD a b hab hclosure
    refine ⟨(memLp_congr_ae hlocal).mp henergy.value_memLp,
      henergy.gradient_memLp, ?_⟩
    filter_upwards [henergy.weakGradient,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hlocal] with t hgrad hsection
    intro i
    exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.congr_ae hsection
      (Filter.Eventually.of_forall fun x => rfl) (hgrad i)
  · intro φ hφ
    have hIntegrand :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ =ᵐ[volume.restrict U]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ := by
      filter_upwards [hvw] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    rw [← integral_congr_ae hIntegrand]
    exact hv.2 φ hφ

theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.e8_penalty_uniform_residual_budget_source {n : ℕ} {p : PParabolic.Exponent}
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (a : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Q)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : ∀ j, PParabolic.IsWeakSupersolutionWith p Q (v j) (G j))
    (hvb : ∀ j, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v j z ∧ v j z ≤ a)
    (ν : ℕ → Measure Q)
    (hνreg : ∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j))
    (hνrep : ∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ)
          (volume.restrict Q) ∧
      Integrable (fun z : Q => φ.val z.val) (ν j) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z
        ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂ν j)
    (hsource : ∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
      (∫ z, ((j+1:ℕ):ℝ) *
        max (ψ z - max (v j z) 0) 0 * φ.val z ∂volume.restrict Q) =
        ∫ z : Q, φ.val z.val ∂ν j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      ((j+1:ℕ):ℝ) *
        (∫ z, max (ψ z-v j z) 0 ∂volume.restrict Q) ≤ B := by
  classical
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcψ hQ hsψ
  let φ : PParabolic.Analysis.smoothTestSubmodule Q := ⟨χ,hχ,hcχ,hsχ⟩
  obtain ⟨B,hB,hMass⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
      (p := p) hQ a hcχ hsχ
  have hsourceBound (j : ℕ) : ((j+1:ℕ):ℝ) *
      (∫ z, max (ψ z-v j z) 0 ∂volume.restrict Q) ≤ B := by
    obtain ⟨μ,hμloc,hμreg,hμrep,hmass⟩ := hMass (hraw j)
      ((hvb j).mono fun _ hz => hz.1) ((hvb j).mono fun _ hz => hz.2)
    have hEq : μ = ν j :=
      (PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq (hu := (hraw j)) hQ μ (ν j) hμloc hμreg
        (hνreg j).1 (hνreg j).2 hμrep (fun θ => (hνrep j θ).2.2))
    have hmassν : (ν j) (Subtype.val ⁻¹' tsupport χ) ≤ ENNReal.ofReal B := by
      rw [← hEq]
      exact hmass
    let : IsLocallyFiniteMeasure (ν j) := (hνreg j).1
    let : Measure.Regular (ν j) := (hνreg j).2
    let E : Set Q := Subtype.val ⁻¹' tsupport χ
    have hEF : (ν j) E ≠ (∞ : ℝ≥0∞) :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmassν
    let : IsFiniteMeasure ((ν j).restrict E) := isFiniteMeasure_restrict.mpr hEF
    have hiχ : Integrable (fun z : Q => χ z.val) (ν j) :=
      PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest (ν j) φ
    have hχν : (∫ z : Q, χ z.val ∂ν j) ≤ B := by
      calc
        _ = ∫ z in E, χ z.val ∂ν j :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun (z : Q) (hz : z ∉ E) => by
              exact image_eq_zero_of_notMem_tsupport hz)).symm
        _ ≤ ∫ _z in E, (1 : ℝ) ∂ν j :=
          integral_mono_ae hiχ.integrableOn (integrable_const 1)
            (Eventually.of_forall fun z => (hχ01 z.val).2)
        _ = ((ν j) E).toReal := by simp [Measure.real]
        _ ≤ B := by
          have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmassν
          simpa only [ENNReal.toReal_ofReal hB] using hh
    have hpoint : (fun z => max (ψ z-v j z) 0) =ᵐ[volume.restrict Q]
        (fun z => max (ψ z-max (v j z) 0) 0 * χ z) := by
      filter_upwards [hvb j] with z hz
      rw [max_eq_left hz.1]
      by_cases hzs : z ∈ tsupport ψ
      · rw [hχ1.self_of_nhdsSet z hzs, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hzs]
        have hzv : max (0-v j z) 0 = 0 :=
          max_eq_right (show 0-v j z ≤ 0 by linarith [hz.1])
        rw [hzv]
        simp
    calc
      _ = ∫ z, ((j+1:ℕ):ℝ) * max (ψ z-v j z) 0 ∂volume.restrict Q :=
        (integral_const_mul _ _).symm
      _ = ∫ z, ((j+1:ℕ):ℝ) *
          max (ψ z-max (v j z) 0) 0 * χ z ∂volume.restrict Q := by
        apply integral_congr_ae
        filter_upwards [hpoint] with z hz
        rw [hz]
        ring
      _ = ∫ z : Q, χ z.val ∂ν j := by simpa [φ] using hsource j φ
      _ ≤ B := hχν
  exact ⟨B,hB,hsourceBound⟩

private theorem max_sub_aestronglyMeasurable_source {α : Type*}
    [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEStronglyMeasurable (fun x => max (f x-g x) 0) μ := by
  exact ((hf.sub hg).max aemeasurable_const).aestronglyMeasurable

/-- Assuming `hψ`, `hcψ`, `hsψ`, and `hbψ` give a continuous compactly
supported obstacle between zero and `a`, its bounded balayage, pointwise
reduction, and lower regularization agree with a continuous potential; the
representing measures of its penalized solutions converge to that potential's
Riesz measure. -/
theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a T : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (hT : b < T) (hcT : c < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      (∀ z ∈ Q, PParabolic.boundedBalayage p Q ψ a z = (U z : EReal)) ∧
      (∀ᵐ z ∂volume.restrict Q,
        PParabolic.boundedBalayage p Q ψ a z = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Q ψ a z) ∧
      (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = (U z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z = (U z : EReal)) ∧
      ∃ hpSmall : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ (paths : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
        (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Q) (μ : Measure Q),
        (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpSmall hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Q (v j) (G j)) ∧
        (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            ((paths j).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ y, ((j+1:ℕ):ℝ) *
            max (ψ y-max (v j y) 0) 0 * φ.val y ∂volume.restrict Q) =
            ∫ z : Q, φ.val z.val ∂ν j) ∧
        PParabolic.IsWeakSupersolutionWith p Q
          (fun z => sSup (range (fun j => v j z))) H ∧
        (∀ᵐ z ∂volume.restrict Q,
          sSup (range (fun j => v j z)) = U z) ∧
        PParabolic.IsWeakSupersolutionWith p Q U H ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ) (volume.restrict Q) ∧
          Integrable (fun z : Q => φ.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ z ∂volume.restrict Q) =
            ∫ z : Q, φ.val z.val ∂μ) ∧
        (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ)
            (volume.restrict Q) ∧
          Integrable (fun z : Q => φ.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z
            ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂ν j) ∧
        (∀ j, (ν j).support ⊆ {z : Q | z.val ∈ tsupport ψ}) ∧
        μ.support ⊆ {z : Q | z.val ∈ tsupport ψ} ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
        Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with ⟨hpc,_⟩ | hp2
    · exact hpc
    · have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hd : 0 < (n:ℝ)+1 := by positivity
      have hf : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        apply (div_lt_iff₀ hd).2
        nlinarith
      exact hf.trans hp2
  have hsψT : tsupport ψ ⊆ Q := by
    intro z hz
    have hz' := hsψ hz
    exact ⟨hz'.1,hz'.2.1,hz'.2.2.trans hcT⟩
  have hEnvelopeProvider :=
    PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp Q hQ a ha ψ
      (fun z hz => hbψ z)
  obtain ⟨U,hUcont,hUweak,hUrange,_hBottom,_hLateral,hTrace,
      _hContact,_hOff,hWeakMin,_hSuper,hMin,hRed⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p hp R b T a hR hT ha
      ψ hψ hcψ hsψT hbψ
  have hEnvelope : ∀ z ∈ Q, PParabolic.boundedBalayage p Q ψ a z = (U z : EReal) := by
    have hEnv := PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source p Q hQ a ha ψ
      (fun z hz => hbψ z)
    intro z hz
    calc
      PParabolic.boundedBalayage p Q ψ a z = PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z :=
        hEnv z hz
      _ = (U z : EReal) := (hRed z hz).2
  obtain ⟨hpSmall,paths,v,G,H,μE8,ν,
      hpaths,hraw,hshare,hbounds,_hmono,hlim,hRawLimit,
      hμloc,hμreg,hνreg,hμrep,hνrep,hνlim,hνsupp,hμsupp,hsource⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_supported_horizon
      n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hbψ T hT hcT
  have hμCylinder : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Q :=
    Measure.prod_restrict D (Ioo b T)
  have hUmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hμCylinder]
    exact hUweak.1.1
  obtain ⟨w,hw,hshareU⟩ := hTrace
  let zprof : ℝ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R) :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p (PParabolic.Analysis.isOpen_euclideanBall R)).toContinuousLinearMap ∘ w
  have hzprof : MemLp zprof p.q (volume.restrict (Ioo b T)) :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p (PParabolic.Analysis.isOpen_euclideanBall R)).toContinuousLinearMap.comp_memLp' hw
  have hzshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((zprof t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => U (x,t) := by
    filter_upwards [hshareU] with t ht
    exact ht
  have hEnergy : ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U J :=
    (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) b T U hUmeas).mp ⟨zprof,hzprof,hzshare⟩
  have hUmajor : ∀ᵐ y ∂volume.restrict Q, 0 ≤ U y ∧ ψ y ≤ U y := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
    have hyC : y ∈ closure D ×ˢ Icc b T :=
      ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    exact ⟨(hUrange y hyC).1,(hUrange y hyC).2.2⟩
  have hvleU (j : ℕ) : ∀ᵐ y ∂volume.restrict Q, v j y ≤ U y :=
    Wiener.Evolution.Penalty.penalty_le_weak_majorant_continuous_source hn p hpSmall R b T a hR hT ha
      ψ hψ hcψ hsψT hbψ (j+1) (by omega) (paths j) (hpaths j)
      (v j) (hraw j).1.1 (hshare j) U hUweak hUmajor hEnergy
  let L : PParabolic.Space n × ℝ → ℝ := fun y => sSup (range (fun j => v j y))
  have hLleU : L ≤ᵐ[volume.restrict Q] U := by
    filter_upwards [ae_all_iff.mpr hvleU] with y hy
    exact csSup_le (range_nonempty _) (by
      rintro q ⟨j,rfl⟩
      exact hy j)
  have hLbounds : ∀ᵐ y ∂volume.restrict Q, 0 ≤ L y ∧ L y ≤ a := by
    filter_upwards [ae_all_iff.mpr hbounds] with y hy
    have hbdd : BddAbove (range fun j => v j y) :=
      ⟨a,by rintro q ⟨j,rfl⟩; exact (hy j).2⟩
    refine ⟨(hy 0).1.trans (le_csSup hbdd ⟨0,rfl⟩),?_⟩
    exact csSup_le (range_nonempty _) (by
      rintro q ⟨j,rfl⟩
      exact (hy j).2)
  obtain ⟨B,hB,hBudget⟩ := PParabolic.Capacity.Internal.Evolution.Penalty.e8_penalty_uniform_residual_budget_source
    Q hQ a ψ hcψ hsψT v G hraw hbounds ν hνreg hνrep hsource
  let rj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j y => max (ψ y-v j y) 0
  let rlim : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y-L y) 0
  have hQbounded : Bornology.IsBounded Q := by
    change Bornology.IsBounded (D ×ˢ Ioo b T)
    exact (PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hrjMeas (j : ℕ) : AEStronglyMeasurable (rj j) (volume.restrict Q) := by
    exact Wiener.Evolution.Penalty.max_sub_aestronglyMeasurable_source (volume.restrict Q)
      hψ.aemeasurable (hraw j).1.1.aemeasurable
  have hrjInt (j : ℕ) : Integrable (rj j) (volume.restrict Q) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hrjMeas j) a
    filter_upwards [hbounds j] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    change max (ψ y-v j y) 0 ≤ a
    exact max_le (by linarith [(hbψ y).2,hy.1]) ha
  have hrlimMeas : AEStronglyMeasurable rlim (volume.restrict Q) := by
    exact Wiener.Evolution.Penalty.max_sub_aestronglyMeasurable_source (volume.restrict Q)
      hψ.aemeasurable hRawLimit.1.1.aemeasurable
  have hrlimFatouPoint : ∀ᵐ y ∂volume.restrict Q,
      liminf (fun j => ENNReal.ofReal (rj j y)) atTop = ENNReal.ofReal (rlim y) := by
    filter_upwards [hlim] with y hy
    have hcont : ContinuousAt (fun x : ℝ => max (ψ y - x) 0)
        (sSup (range fun j => v j y)) := by fun_prop
    have hreal := hcont.tendsto.comp hy
    have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact henn.liminf_eq
  have hlinBound (j : ℕ) :
      (∫⁻ y, ENNReal.ofReal (rj j y) ∂volume.restrict Q) ≤
        ENNReal.ofReal (B/((j+1:ℕ):ℝ)) := by
    have hden : 0 < ((j+1:ℕ):ℝ) := by positivity
    have hreal : (∫ y, rj j y ∂volume.restrict Q) ≤ B/((j+1:ℕ):ℝ) := by
      apply (le_div_iff₀ hden).2
      nlinarith [hBudget j]
    calc
      _ = ENNReal.ofReal (∫ y, rj j y ∂volume.restrict Q) :=
        (ofReal_integral_eq_lintegral_ofReal (hrjInt j)
          (Eventually.of_forall fun _ => le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (B/((j+1:ℕ):ℝ)) := ENNReal.ofReal_le_ofReal hreal
  have hrealZero : Tendsto (fun j : ℕ => B/((j+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => (((j:ℝ)+1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).atTop_add
          tendsto_const_nhds)
    simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_zero] using
      tendsto_const_nhds.mul hinv
  have hlinZero : Tendsto
      (fun j => ∫⁻ y, ENNReal.ofReal (rj j y) ∂volume.restrict Q) atTop (𝓝 0) := by
    have hupper : Tendsto (fun j => ENNReal.ofReal (B/((j+1:ℕ):ℝ))) atTop (𝓝 0) := by
      have hupper' : Tendsto
          (ENNReal.ofReal ∘ fun j : ℕ => B/((j+1:ℕ):ℝ)) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrealZero
      have hfun : (fun j : ℕ => ENNReal.ofReal (B/((j+1:ℕ):ℝ))) =
          ENNReal.ofReal ∘ fun j : ℕ => B/((j+1:ℕ):ℝ) := by
        funext j
        rfl
      rw [hfun]
      simpa only [ENNReal.ofReal_zero] using hupper'
    have hlow : (fun _ : ℕ => (0:ℝ≥0∞)) ≤
        (fun j => ∫⁻ y, ENNReal.ofReal (rj j y) ∂volume.restrict Q) :=
      fun _ => bot_le
    have hhi : (fun j => ∫⁻ y, ENNReal.ofReal (rj j y) ∂volume.restrict Q) ≤
        (fun j => ENNReal.ofReal (B/((j+1:ℕ):ℝ))) := hlinBound
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hhi
  have hFatou : (∫⁻ y, ENNReal.ofReal (rlim y) ∂volume.restrict Q) ≤
      liminf (fun j => ∫⁻ y, ENNReal.ofReal (rj j y) ∂volume.restrict Q) atTop := by
    calc
      _ = ∫⁻ y, liminf (fun j => ENNReal.ofReal (rj j y)) atTop ∂volume.restrict Q := by
        apply lintegral_congr_ae
        filter_upwards [hrlimFatouPoint] with y hy
        exact hy.symm
      _ ≤ _ := lintegral_liminf_le'
        (fun j => (hrjMeas j).aemeasurable.ennreal_ofReal)
  have hrlimLIntegral :
      (∫⁻ y, ENNReal.ofReal (rlim y) ∂volume.restrict Q) = 0 := by
    exact le_antisymm (hFatou.trans_eq hlinZero.liminf_eq)
      (show (0:ENNReal) ≤ ∫⁻ y, ENNReal.ofReal (rlim y) ∂volume.restrict Q from bot_le)
  have hrlimZero : rlim =ᵐ[volume.restrict Q] 0 := by
    have hnorm : (∫⁻ y, ‖rlim y‖ₑ ∂volume.restrict Q) = 0 := by
      calc
        _ = ∫⁻ y, ENNReal.ofReal |rlim y| ∂volume.restrict Q := by
          apply lintegral_congr_ae
          exact ae_of_all _ (fun y => Real.enorm_eq_ofReal_abs (rlim y))
        _ = ∫⁻ y, ENNReal.ofReal (rlim y) ∂volume.restrict Q := by
          apply lintegral_congr_ae
          filter_upwards [] with y
          rw [abs_of_nonneg (le_max_right _ _)]
        _ = 0 := hrlimLIntegral
    have hnormAE := (lintegral_eq_zero_iff' hrlimMeas.enorm).mp hnorm
    filter_upwards [hnormAE] with y hy
    simpa [Real.enorm_eq_ofReal_abs] using hy
  have hcontactAE : ∀ᵐ y ∂volume.restrict Q, ψ y ≤ L y := by
    filter_upwards [hrlimZero,hLbounds] with y hy hz
    have hzero : max (ψ y-L y) 0 = 0 := by
      have hy' : rlim y = 0 := by simpa using hy
      simpa only [rlim,max_eq_left hz.1] using hy'
    have hle : ψ y-L y ≤ 0 := by
      have hh := le_max_left (ψ y-L y) 0
      rw [hzero] at hh
      exact hh
    linarith
  have hWeakLimit : PParabolic.IsWeakSupersolution p Q L :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Q hQ L).mpr ⟨H,hRawLimit⟩
  have hLower : ∀ y ∈ Q, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ m : ℝ, ∀ᵐ z ∂(volume.restrict Q).restrict V, m ≤ L z := by
    intro y hy
    refine ⟨Q,hQ.mem_nhds hy,0,?_⟩
    rw [Measure.restrict_restrict_of_subset subset_rfl]
    filter_upwards [hLbounds] with z hz
    exact hz.1
  have hCanonical := PParabolic.Supersolutions.Internal.LocalEnergy.Weak.canonical_representative_source hn p Q hQ L hWeakLimit hLower
  obtain ⟨W,hWrep,hWsuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p Q hQ L hWeakLimit hLower
  have hContactPoint (y : Q) : (ψ y.val : EReal) ≤ W y.val := by
    rw [hWrep y]
    have hae : ∀ᵐ z ∂(volume.restrict Q).restrict Set.univ, ψ z ≤ L z := by
      simpa using hcontactAE
    exact PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
      Q L ψ y Set.univ Filter.univ_mem hψ.continuousAt hae
  have hWmajor : W ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ := by
    constructor
    · exact hWsuper
    · intro y hy
      have hh := hContactPoint ⟨y,hy⟩
      exact ⟨(EReal.coe_le_coe_iff.mpr (hbψ y).1).trans hh,hh⟩
  have hQC : Q ⊆ closure D ×ˢ Icc b T := by
    intro y hy
    exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
  have hWleU : ∀ y ∈ Q, W y ≤ (U y : EReal) := by
    intro y hy
    have hUAt : ContinuousAt U y := hUcont.continuousAt
      (Filter.mem_of_superset (hQ.mem_nhds hy) hQC)
    calc
      W y = PParabolic.essLiminf Q L ⟨y,hy⟩ := hWrep ⟨y,hy⟩
      _ ≤ PParabolic.essLiminf Q U ⟨y,hy⟩ :=
        PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae Q hLleU ⟨y,hy⟩
      _ = (U y : EReal) :=
        PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Q hQ U ⟨y,hy⟩ hUAt
  have hUleW : ∀ y ∈ Q, (U y : EReal) ≤ W y := by
    intro y hy
    exact hMin W hWmajor y hy
  have hWpoint : ∀ y ∈ Q, W y = (U y : EReal) := by
    intro y hy
    exact le_antisymm (hWleU y hy) (hUleW y hy)
  have hLU : (fun y => L y) =ᵐ[volume.restrict Q] U := by
    filter_upwards [hCanonical.2.2,ae_restrict_mem hQ.measurableSet] with y hcan hy
    have hWL : W y = (L y : EReal) := (hWrep ⟨y,hy⟩).trans (hcan hy)
    have hWU := hWpoint y hy
    have hEqE : (L y : EReal) = (U y : EReal) := hWL.symm.trans hWU
    exact EReal.coe_injective hEqE
  have hRawU : PParabolic.IsWeakSupersolutionWith p Q U H :=
    PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source hLU hRawLimit
  obtain ⟨μsource,hμsourceLoc,hμsourceReg,hμsourceRep⟩ :=
    (PParabolic.IsWeakSupersolutionWith.Internal.exists_riesz_measure (hu := hRawU) hQ)
  have hSourceRepLimit : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p L H φ y ∂volume.restrict Q) =
        ∫ z : Q, φ.val z.val ∂μsource := by
    intro φ
    have hIntegrand :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p L H φ =ᵐ[volume.restrict Q]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ := by
      filter_upwards [hLU] with y hy
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ y ∂volume.restrict Q :=
        integral_congr_ae hIntegrand
      _ = ∫ z : Q, φ.val z.val ∂μsource := (hμsourceRep φ).2.2
  have hMeasureEq : μE8 = μsource :=
    (PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq (hu := hRawLimit) hQ μE8 μsource hμloc hμreg
      hμsourceLoc hμsourceReg (fun φ => (hμrep φ).2.2) hSourceRepLimit)
  let S : Set Q := {y | y.val ∈ tsupport ψ}
  let f : tsupport ψ → Q := fun y => ⟨y.val,hsψT y.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let : CompactSpace (tsupport ψ) := isCompact_iff_compactSpace.mp hcψ
  have hfS : f '' Set.univ = S := by
    ext y
    constructor
    · rintro ⟨z,_hz,rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y.val,hy⟩,Set.mem_univ _,Subtype.ext rfl⟩
  have hS : IsCompact S := by
    rw [← hfS]
    exact isCompact_univ.image hf
  let : IsLocallyFiniteMeasure μE8 := hμloc
  let : Measure.Regular μE8 := hμreg
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := fun j => (hνreg j).1
  let : ∀ j, Measure.Regular (ν j) := fun j => (hνreg j).2
  obtain ⟨hμsuppE8,_hzero,_hνfinite,_hμfinite,hMassE8,_χ⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Q hQ ν μE8 S hS hνsupp hνlim
  have hνlimSource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
      Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Q, φ.val z.val ∂μsource)) := by
    intro φ
    rw [← hMeasureEq]
    exact hνlim φ
  have hMassSource : Tendsto (fun j => (ν j) Set.univ) atTop
      (𝓝 (μsource Set.univ)) := by
    rw [← hMeasureEq]
    exact hMassE8
  have hμsourceSupp : μsource.support ⊆ S := by
    rw [← hMeasureEq]
    exact hμsuppE8
  refine ⟨U,hUcont,hEnvelope,hEnvelopeProvider.2.1,?_,hpSmall,paths,v,G,H,ν,μsource,?_,hraw,hshare,
    ?_,hRawLimit,hLU,hRawU,hμsourceLoc,hμsourceReg,hμsourceRep,hνreg,hνrep,
    ?_,hμsourceSupp,hνlimSource,hMassSource⟩
  · intro y hy
    exact hRed y hy
  · exact hpaths
  · exact hsource
  · exact hνsupp

/-- Assuming `hψ`, `hcψ`, `hsψ`, and `hbψ` give a continuous compactly
supported obstacle between zero and `a`, there is a continuous potential equal
to its bounded balayage and pointwise reduction, with a representing measure
that is the weak limit of the penalized solution measures. -/
private theorem suff_penalization_convergence_use_site_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a T : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (hT : b < T) (hcT : c < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (μ : Measure Q) (ν : ℕ → Measure Q)
      (v : ℕ → PParabolic.Space n × ℝ → ℝ),
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      (∀ z ∈ Q, PParabolic.boundedBalayage p Q ψ a z = (U z : EReal)) ∧
      (∀ᵐ z ∂volume.restrict Q,
        PParabolic.boundedBalayage p Q ψ a z = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Q ψ a z) ∧
      (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = (U z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z = (U z : EReal)) ∧
      (fun z => sSup (range (fun j => v j z))) =ᵐ[volume.restrict Q] U ∧
      PParabolic.IsWeakSupersolutionWith p Q U H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ) (volume.restrict Q) ∧
        Integrable (fun z : Q => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ z ∂volume.restrict Q) =
          ∫ z : Q, φ.val z.val ∂μ) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ y, ((j+1:ℕ):ℝ) * max (ψ y-max (v j y) 0) 0 * φ.val y
          ∂volume.restrict Q) =
          ∫ z : Q, φ.val z.val ∂ν j) ∧
      (∀ j, (ν j).support ⊆ {z : Q | z.val ∈ tsupport ψ}) ∧
      μ.support ⊆ {z : Q | z.val ∈ tsupport ψ} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
          (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) := by
  obtain ⟨U,hUcont,hEnvelope,hEnvelopeReduction,hReduction,hRest⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hp R b c a T hR hbc ha
      hT hcT ψ hψ hcψ hsψ hbψ
  rcases hRest with ⟨_hpSmall,_paths,v,_G,H,ν,μ,_hpaths,_hraw,_hshare,hsource,
      _hRawLimit,hLU,hRawU,hμloc,hμreg,hμrep,_hνreg,_hνrep,hνsupp,hμsupp,
      hνlim,hMass⟩
  refine ⟨U,H,μ,ν,v,hUcont,hEnvelope,hEnvelopeReduction,hReduction,hLU,hRawU,
    hμloc,hμreg,hμrep,?_,hνsupp,hμsupp,hνlim,hMass⟩
  intro j φ
  exact hsource j φ

/-- Assuming `hKℓcompact`, `hKℓneighborhood`, `hKℓdecreasing`, `hKℓlimit`, and
`hKℓQ₀` describe shrinking compact neighborhoods, while `hψℓsmooth`,
`hψℓsupport`, `hψℓbounds`, and `hψℓequals` describe their smooth obstacles,
each obstacle has a continuous potential whose representing measure is the
weak limit of the measures for its penalized solutions. -/
theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.nproof_capacity_domain_convergence_use_site_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ)
    (_hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (_hb₀c₀ : b₀ < c₀) (hb₁c₁ : b₁ < c₁) (ha : 0 ≤ a)
    (hQ₀₁ : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₀) b₀ c₀ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₁) b₁ c₁)
    (K : Set (PParabolic.Space n × ℝ)) (_hKcompact : IsCompact K)
    (Kℓ : ℕ → Set (PParabolic.Space n × ℝ))
    (hKℓcompact : ∀ ℓ, IsCompact (Kℓ ℓ))
    (_hKℓneighborhood : ∀ ℓ, K ⊆ interior (Kℓ ℓ))
    (_hKℓdecreasing : Antitone Kℓ)
    (_hKℓlimit : ⋂ ℓ, Kℓ ℓ = K)
    (hKℓQ₀ : ∀ ℓ, Kℓ ℓ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₀) b₀ c₀)
    (ψℓ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψℓsmooth : ∀ ℓ, ContDiff ℝ (⊤ : ℕ∞) (ψℓ ℓ))
    (hψℓsupport : ∀ ℓ, tsupport (ψℓ ℓ) ⊆ Kℓ ℓ)
    (hψℓbounds : ∀ ℓ z, 0 ≤ ψℓ ℓ z ∧ ψℓ ℓ z ≤ a)
    (_hψℓequals : ∀ ℓ, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, ψℓ ℓ z = a) :
    ∀ ℓ, let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ (c₁ + 1)
      ∃ (U : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μ : Measure Q) (ν : ℕ → Measure Q)
        (v : ℕ → PParabolic.Space n × ℝ → ℝ),
        ContinuousOn U (closure (PParabolic.euclideanBall R₁) ×ˢ Icc b₁ (c₁ + 1)) ∧
        (∀ z ∈ Q, PParabolic.boundedBalayage p Q (ψℓ ℓ) a z = (U z : EReal)) ∧
        (∀ᵐ z ∂volume.restrict Q,
          PParabolic.boundedBalayage p Q (ψℓ ℓ) a z = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Q (ψℓ ℓ) a z) ∧
        (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψℓ ℓ) z = (U z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψℓ ℓ)) z = (U z : EReal)) ∧
        (fun z => sSup (range (fun j => v j z))) =ᵐ[volume.restrict Q] U ∧
        PParabolic.IsWeakSupersolutionWith p Q U H ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ) (volume.restrict Q) ∧
          Integrable (fun z : Q => φ.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ z ∂volume.restrict Q) =
            ∫ z : Q, φ.val z.val ∂μ) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ y, ((j+1:ℕ):ℝ) * max ((ψℓ ℓ) y-max (v j y) 0) 0 * φ.val y
            ∂volume.restrict Q) =
            ∫ z : Q, φ.val z.val ∂ν j) ∧
        (∀ j, (ν j).support ⊆ {z : Q | z.val ∈ tsupport (ψℓ ℓ)}) ∧
        μ.support ⊆ {z : Q | z.val ∈ tsupport (ψℓ ℓ)} ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
        Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) := by
  intro ℓ
  have hcT : c₁ < c₁ + 1 := by linarith
  have hbT : b₁ < c₁ + 1 := hb₁c₁.trans hcT
  have hcψ : HasCompactSupport (ψℓ ℓ) :=
    (hKℓcompact ℓ).of_isClosed_subset (isClosed_tsupport (ψℓ ℓ))
      (hψℓsupport ℓ)
  have hsψ : tsupport (ψℓ ℓ) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ c₁ := by
    intro z hz
    exact hQ₀₁ (hKℓQ₀ ℓ (hψℓsupport ℓ hz))
  rcases PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hp R₁ b₁ c₁ a
      (c₁ + 1) hR₁ hb₁c₁ ha hbT hcT (ψℓ ℓ) (hψℓsmooth ℓ).continuous hcψ hsψ
      (hψℓbounds ℓ) with
    ⟨U,hUcont,hEnvelope,hEnvelopeReduction,hReduction,
      ⟨_hpSmall,_paths,v,_G,H,ν,μ,_hpaths,_hraw,_hshare,hsource,_hRawLimit,hLU,
        hRawU,hμloc,hμreg,hμrep,_hνreg,_hνrep,hνsupp,hμsupp,hνlim,hMass⟩⟩
  refine ⟨U,H,μ,ν,v,hUcont,hEnvelope,hEnvelopeReduction,hReduction,hLU,hRawU,
    hμloc,hμreg,hμrep,?_,hνsupp,hμsupp,hνlim,hMass⟩
  intro j φ
  exact hsource j φ

end Wiener.Evolution.Penalty

namespace Wiener.Capacity

open Wiener.Comparison

private theorem superparabolic_congr_on_source {n : ℕ} {p : PParabolic.Exponent}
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

theorem _root_.PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_potentials_identify_reduction_source {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a : ℝ) (ha : 0 ≤ a) (K : Set (PParabolic.Space n × ℝ)) (hK : K ⊆ U)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψK : ∀ j z, z ∈ K → a ≤ ψ j z)
    (hψevent : ∀ V, IsOpen V → K ⊆ V →
      ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ V)
    (hψtail : ∀ ε > 0, ∃ N, ∀ j, N ≤ j → ∀ z ∈ U, ψ j z ≤ a + ε)
    (Vseq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hVrange : ∀ j z, z ∈ U → 0 ≤ Vseq j z ∧ ψ j z ≤ Vseq j z)
    (hVsuper : ∀ j, PParabolic.IsSuperparabolic p U (fun z => (Vseq j z : EReal)))
    (hVminimal : ∀ j, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U (ψ j), ∀ z ∈ U,
      (Vseq j z : EReal) ≤ v z) :
    ∀ z ∈ U,
      ((sInf (Set.range fun j => Vseq j z) : ℝ) : EReal) =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U (K.indicator (fun _ => a)) z := by
  classical
  let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  have hψKbound (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : 0 ≤ ψK z ∧ ψK z ≤ a := by
    by_cases hzK : z ∈ K
    · simp [ψK, hzK, ha]
    · simp [ψK, hzK, ha]
  have hboundedReduction := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψK hψKbound
  have hredLower (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (0 : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    rw [← hboundedReduction.2.2.1 z hz]
    apply le_iInf
    intro v
    exact (v.property.1.2 z hz).1
  have hredUpper (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z ≤ (a : EReal) := by
    rw [← hboundedReduction.2.2.1 z hz]
    exact iInf_le_of_le ⟨fun _ => (a : EReal), hboundedReduction.1⟩ le_rfl
  have hredCast (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      ((PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z).toReal : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top a) (hredUpper z hz)
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hredLower z hz))
  have hredLeSeq (z : PParabolic.Space n × ℝ) (hz : z ∈ U) (j : ℕ) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z ≤ (Vseq j z : EReal) := by
    apply iInf_le_of_le (⟨fun x => (Vseq j x : EReal), hVsuper j, ?_⟩ :
      PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψK) le_rfl
    intro x hx
    refine ⟨EReal.coe_le_coe_iff.mpr (hVrange j x hx).1, ?_⟩
    by_cases hxK : x ∈ K
    · have hobs : ψK x = a := by simp [ψK, hxK]
      rw [hobs]
      exact (EReal.coe_le_coe_iff.mpr (hψK j x hxK)).trans
        (EReal.coe_le_coe_iff.mpr (hVrange j x hx).2)
    · have hobs : ψK x = 0 := by simp [ψK, hxK]
      rw [hobs]
      exact EReal.coe_le_coe_iff.mpr (hVrange j x hx).1
  have hseqLower (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z ≤
        ((sInf (Set.range fun j => Vseq j z) : ℝ) : EReal) := by
    rw [← hredCast z hz]
    apply EReal.coe_le_coe_iff.mpr
    apply le_csInf (Set.range_nonempty _)
    rintro y ⟨j, rfl⟩
    apply EReal.coe_le_coe_iff.mp (hredCast z hz ▸ hredLeSeq z hz j)
  have hseqBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      BddBelow (Set.range fun j => Vseq j z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hVrange j z hz).1
  intro z hz
  apply le_antisymm
  · rw [← hboundedReduction.2.2.1 z hz]
    apply le_iInf
    intro v
    have hv := v.property.1
    have hvLower (y : PParabolic.Space n × ℝ) (hy : y ∈ U) :
        (0 : EReal) ≤ v.val y ∧ v.val y ≤ (a : EReal) :=
      ⟨(v.property.1.2 y hy).1, v.property.2 y hy⟩
    let vReal : PParabolic.Space n × ℝ → ℝ := fun y => (v.val y).toReal
    have hvCast (y : PParabolic.Space n × ℝ) (hy : y ∈ U) :
        (vReal y : EReal) = v.val y := by
      apply EReal.coe_toReal
      · exact ne_top_of_le_ne_top (EReal.coe_ne_top a) (hvLower y hy).2
      · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hvLower y hy).1)
    have hvRealSuper : PParabolic.IsSuperparabolic p U (fun y => (vReal y : EReal)) := by
      apply Wiener.Capacity.superparabolic_congr_on_source hv.1
      intro y hy
      exact (hvCast y hy).symm
    have hvalueOnK (y : PParabolic.Space n × ℝ) (hy : y ∈ K) : v.val y = (a : EReal) := by
      apply le_antisymm (v.property.2 y (hK hy))
      have hKbelow : (a : EReal) ≤ ψK y := by simp [ψK, hy]
      exact hKbelow.trans (v.property.1.2 y (hK hy)).2
    have hWleEps (ε : ℝ) (hε : 0 < ε) :
        sInf (Set.range fun j => Vseq j z) ≤ vReal z + ε := by
      let Vopen : Set (PParabolic.Space n × ℝ) :=
        U ∩ {y | ((a - ε / 2 : ℝ) : EReal) < v.val y}
      have hVopen : IsOpen Vopen := by
        apply isOpen_iff_mem_nhds.mpr
        intro y hy
        have hsc : ∀ᶠ x in 𝓝[U] y,
            ((a - ε / 2 : ℝ) : EReal) < v.val x :=
          (hv.1.1) y hy.1 _ hy.2
        have hsc' : ∀ᶠ x in 𝓝 y,
            ((a - ε / 2 : ℝ) : EReal) < v.val x := by
          simpa only [hU.nhdsWithin_eq hy.1] using hsc
        filter_upwards [hU.mem_nhds hy.1, hsc'] with x hxU hxv
        exact ⟨hxU, hxv⟩
      have hKopen : K ⊆ Vopen := by
        intro y hy
        refine ⟨hK hy, ?_⟩
        change ((a - ε / 2 : ℝ) : EReal) < v.val y
        rw [hvalueOnK y hy]
        apply EReal.coe_lt_coe_iff.mpr
        linarith
      obtain ⟨N₁, hN₁⟩ := hψevent Vopen hVopen hKopen
      obtain ⟨N₂, hN₂⟩ := hψtail (ε / 2) (by linarith)
      let N := max N₁ N₂
      have hVeps : PParabolic.IsSuperparabolic p U
          (fun y => ((vReal y + ε : ℝ) : EReal)) :=
        PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source p U vReal hvRealSuper ε
      have hmajorant (j : ℕ) (hj : N ≤ j) :
          (fun y => ((vReal y + ε : ℝ) : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U (ψ j) := by
        have hrealNonneg (y : PParabolic.Space n × ℝ) (hy : y ∈ U) : 0 ≤ vReal y := by
          apply EReal.coe_le_coe_iff.mp
          rw [EReal.coe_zero, hvCast y hy]
          exact (hvLower y hy).1
        refine ⟨hVeps, ?_⟩
        intro y hy
        refine ⟨EReal.coe_le_coe_iff.mpr
          (add_nonneg (hrealNonneg y hy) hε.le), ?_⟩
        by_cases hys : y ∈ tsupport (ψ j)
        · have hyV := hN₁ j (le_trans (le_max_left _ _) hj) hys
          have hyV' : ((a - ε / 2 : ℝ) : EReal) < v.val y := hyV.2
          have hψy := hN₂ j (le_trans (le_max_right _ _) hj) y hy
          exact EReal.coe_le_coe_iff.mpr (by
            have hyVreal : ((a - ε / 2 : ℝ) : EReal) < (vReal y : EReal) := by
              calc
                ((a - ε / 2 : ℝ) : EReal) < v.val y := hyV'
                _ = (vReal y : EReal) := (hvCast y hy).symm
            have hreal : a - ε / 2 < vReal y := EReal.coe_lt_coe_iff.mp hyVreal
            linarith)
        · rw [image_eq_zero_of_notMem_tsupport hys]
          exact EReal.coe_le_coe_iff.mpr
            (add_nonneg (hrealNonneg y hy) hε.le)
      have hVle (j : ℕ) (hj : N ≤ j) : Vseq j z ≤ vReal z + ε := by
        have h := hVminimal j (fun y => ((vReal y + ε : ℝ) : EReal))
          (hmajorant j hj) z hz
        exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_add] using h)
      exact (csInf_le (hseqBdd z hz) ⟨N, rfl⟩).trans (hVle N le_rfl)
    have hWleV : sInf (Set.range fun j => Vseq j z) ≤ vReal z := by
      by_contra hnot
      have hpos : 0 < sInf (Set.range fun j => Vseq j z) - vReal z := by linarith
      let ε := (sInf (Set.range fun j => Vseq j z) - vReal z) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have h := hWleEps ε hε
      dsimp [ε] at h
      linarith
    rw [← hvCast z hz]
    exact EReal.coe_le_coe_iff.mpr hWleV
  · exact hseqLower z hz

/-- Assuming `hψK`, `hψevent`, and `hψtail` control the decreasing obstacles,
and `hVae`, `hVrange`, `hVsuper`, `hVminimal`, `hRawLimit`, and `hμE8rep` give
the stated approximations and measure representation, their limit agrees
almost everywhere with the bounded balayage of the limiting obstacle, and its
representing measure is `μE8`. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_e8_source_measure_identification {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a : ℝ) (ha : 0 ≤ a) (K : Set (PParabolic.Space n × ℝ)) (hK : K ⊆ U)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψK : ∀ j z, z ∈ K → a ≤ ψ j z)
    (hψevent : ∀ V, IsOpen V → K ⊆ V →
      ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ V)
    (hψtail : ∀ ε > 0, ∃ N, ∀ j, N ≤ j → ∀ z ∈ U, ψ j z ≤ a + ε)
    (Vseq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (E8seq : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hVae : ∀ j, Vseq j =ᵐ[volume.restrict U] E8seq j)
    (hVrange : ∀ j z, z ∈ U → 0 ≤ Vseq j z ∧ ψ j z ≤ Vseq j z)
    (hVsuper : ∀ j, PParabolic.IsSuperparabolic p U (fun z => (Vseq j z : EReal)))
    (hVminimal : ∀ j, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U (ψ j), ∀ z ∈ U,
      (Vseq j z : EReal) ≤ v z)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRawLimit : PParabolic.IsWeakSupersolutionWith p U
      (fun z => sInf (Set.range fun j => E8seq j z)) H)
    (μE8 : Measure U) (hμE8loc : IsLocallyFiniteMeasure μE8)
    (hμE8reg : Measure.Regular μE8)
    (hμE8rep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun z => sInf (Set.range fun j => E8seq j z)) H φ) (volume.restrict U) ∧
      Integrable (fun z : U => φ.val z.val) μE8 ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun z => sInf (Set.range fun j => E8seq j z)) H φ z ∂volume.restrict U) =
        ∫ z : U, φ.val z.val ∂μE8) :
    ∃ uSource : PParabolic.Space n × ℝ → ℝ, ∃ μSource : Measure U,
      PParabolic.IsWeakSupersolutionWith p U uSource H ∧
      (∀ᵐ z ∂volume.restrict U,
        (uSource z : EReal) = PParabolic.boundedBalayage p U
          (K.indicator (fun _ => a)) a z) ∧
      (∀ᵐ z ∂volume.restrict U,
        ((sInf (Set.range fun j => (E8seq j z : ℝ)) : ℝ) : EReal) =
          PParabolic.boundedBalayage p U (K.indicator (fun _ => a)) a z) ∧
      IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ)
          (volume.restrict U) ∧
        Integrable (fun z : U => φ.val z.val) μSource ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ z ∂volume.restrict U) =
          ∫ z : U, φ.val z.val ∂μSource) ∧ μE8 = μSource := by
  classical
  let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  let L : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => Vseq j z)
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => E8seq j z)
  have hψKbound (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : 0 ≤ ψK z ∧ ψK z ≤ a := by
    by_cases hzK : z ∈ K <;> simp [ψK, hzK, ha]
  have hLreduction (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (L z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    exact PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_potentials_identify_reduction_source
      p U hU a ha K hK ψ hψK hψevent hψtail Vseq hVrange
      hVsuper hVminimal z hz
  have hBoundedSource := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp U hU a ha ψK hψKbound
  rcases hBoundedSource with
    ⟨_, hBalAE, ⟨_vSource, uSource, _hSourceSeq, _hSourceBounds,
      _hSourceTendsto, hSourceWeak, _hSourceCanonical, hSourceAE⟩⟩
  have hReduction := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψK hψKbound
  have hLsourceAE : (fun z => (L z : EReal)) =ᵐ[volume.restrict U]
      PParabolic.boundedBalayage p U ψK a := by
    filter_upwards [hBalAE, ae_restrict_mem hU.measurableSet] with z hBae hz
    calc
      (L z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψK z := hLreduction z hz
      _ = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψK a z := (hReduction.2.2.1 z hz).symm
      _ = PParabolic.boundedBalayage p U ψK a z := hBae.symm
  have hAllVae : ∀ᵐ z ∂volume.restrict U, ∀ j, Vseq j z = E8seq j z :=
    ae_all_iff.mpr hVae
  have hLWae : L =ᵐ[volume.restrict U] W := by
    filter_upwards [hAllVae] with z hzseq
    have hrange : Set.range (fun j => Vseq j z) = Set.range (fun j => E8seq j z) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j, (hzseq j).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j, hzseq j⟩
    change sInf (Set.range fun j => Vseq j z) = sInf (Set.range fun j => E8seq j z)
    rw [hrange]
  have hWU : W =ᵐ[volume.restrict U] uSource := by
    filter_upwards [hLWae, hLsourceAE, hSourceAE] with z hLW hL hSource
    apply EReal.coe_injective
    calc
      (W z : EReal) = (L z : EReal) := congrArg (fun x : ℝ => (x : EReal)) hLW.symm
      _ = PParabolic.boundedBalayage p U ψK a z := hL
      _ = (uSource z : EReal) := hSource.symm
  have hWsourceAE : ∀ᵐ z ∂volume.restrict U,
      (W z : EReal) = PParabolic.boundedBalayage p U ψK a z := by
    filter_upwards [hLWae, hLsourceAE] with z hLW hLsource
    calc
      (W z : EReal) = (L z : EReal) :=
        congrArg (fun x : ℝ => (x : EReal)) hLW.symm
      _ = PParabolic.boundedBalayage p U ψK a z := hLsource
  have hRawSource : PParabolic.IsWeakSupersolutionWith p U uSource H :=
    PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source hWU hRawLimit
  obtain ⟨μSource, hμSLoc, hμSReg, hμSRep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_riesz_measure (hu := hRawSource) hU)
  have hSourceRepLimit : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ y ∂volume.restrict U) =
        ∫ z : U, φ.val z.val ∂μSource := by
    intro φ
    have hIntegrand : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ := by
      filter_upwards [hWU] with y hy
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ y ∂volume.restrict U :=
        integral_congr_ae hIntegrand
      _ = ∫ z : U, φ.val z.val ∂μSource := (hμSRep φ).2.2
  have hMeasureEq := (PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq (hu := hRawLimit) hU μE8 μSource
    hμE8loc hμE8reg hμSLoc hμSReg (fun φ => (hμE8rep φ).2.2) hSourceRepLimit)
  have hWsourceAE' : ∀ᵐ z ∂volume.restrict U,
      ((sInf (Set.range fun j => (E8seq j z : ℝ)) : ℝ) : EReal) =
        PParabolic.boundedBalayage p U (K.indicator (fun _ => a)) a z := by
    simpa [W, ψK] using hWsourceAE
  exact ⟨uSource, μSource, hRawSource, hSourceAE, hWsourceAE',
    hμSLoc, hμSReg, (fun φ => hμSRep φ), hMeasureEq⟩

private theorem continuation_obstacle_sequence_E8_hypotheses {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j))
    (hψcompact : ∀ j, HasCompactSupport (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ M)
    (hψanti : ∀ j z, ψ (j + 1) z ≤ ψ j z) :
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, ContinuousOn (U j)
        (closure (PParabolic.euclideanBall R) ×ˢ Ici b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        0 ≤ U j z ∧ ψ j z ≤ U j z) ∧
      (∀ j, PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b)
        (fun z => (U j z : EReal))) ∧
      (∀ j, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) (ψ j),
        ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, (U j z : EReal) ≤ v z) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) (ψ j) z = (U j z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) (ψ j)) z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p (PParabolic.Analysis.Comparison.continuationCylinder R b)
        (U j) (G j)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
        0 ≤ U j z ∧ U j z ≤ M) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
        Tendsto (fun j => U j z) atTop
          (𝓝 (sInf (Set.range fun j => U j z)))) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hResult (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
        PParabolic.IsWeakSupersolution p Ω V ∧
        (∀ z ∈ Ω, 0 ≤ V z ∧ V z ≤ M ∧ ψ j z ≤ V z) ∧
        PParabolic.IsSuperparabolic p Ω (fun z => (V z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω, (V z : EReal) ≤ v z) ∧
        (∀ z ∈ Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j) z = (V z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (V z : EReal)) := by
    obtain ⟨V, hcont, hweak, hrange, _hbottom, _hlateral, _htrace,
        _hcontact, _hoffsource, hsuper, hmin, hred, _hstrip, _hdecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b M hR hM
        (ψ j) (hψcont j) (hψcompact j) (hψsupport j) (hψbounds j)
    exact ⟨V, hcont, hweak, hrange, hsuper, hmin, hred⟩
  choose U hUcont hUweak hUrange hUsuper hUmin hUred using hResult
  have hUmono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U (j + 1) z ≤ U j z := by
    apply EReal.coe_le_coe_iff.mp
    have hmajor : (fun y => (U j y : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ (j + 1)) := by
      refine ⟨hUsuper j, ?_⟩
      intro y hy
      refine ⟨EReal.coe_le_coe_iff.mpr (hUrange j y hy).1, ?_⟩
      apply EReal.coe_le_coe_iff.mpr
      exact (hψanti j y).trans (hUrange j y hy).2.2
    exact hUmin (j + 1) _ hmajor z hz
  have hUantitone (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hUmono j z hz
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => U j z)
  have hSeqBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      BddBelow (Set.range fun j => U j z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hUrange j z hz).1
  have hPointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    change Tendsto (fun j => U j z) atTop (𝓝 (⨅ j, U j z))
    exact tendsto_atTop_ciInf (hUantitone z hz) (hSeqBdd z hz)
  have hUboundAE (j : ℕ) :
      ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ M := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨(hUrange j z hz).1, (hUrange j z hz).2.1⟩
  have hWlimitAE :
      ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact hPointLimit z hz
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hUweak j))
  have hUraw (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hUweak j))
  refine ⟨U, G, hUcont, (fun j z hz => ⟨(hUrange j z hz).1,
    (hUrange j z hz).2.2⟩), hUsuper, hUmin, ?_, hUraw, hUboundAE, hWlimitAE⟩
  intro j z hz
  exact hUred j z hz

private theorem finite_ball_obstacle_sequence_E8_hypotheses {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T M : ℝ) (hR : 0 < R) (hbT : b < T) (hM : 0 ≤ M)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j))
    (hψcompact : ∀ j, HasCompactSupport (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ M)
    (hψanti : ∀ j z, ψ (j + 1) z ≤ ψ j z) :
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, ContinuousOn (U j)
        (closure (PParabolic.euclideanBall R) ×ˢ Icc b T)) ∧
      (∀ j z, z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T →
        0 ≤ U j z ∧ ψ j z ≤ U j z) ∧
      (∀ j, PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
        (fun z => (U j z : EReal))) ∧
      (∀ j, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (ψ j),
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
          (U j z : EReal) ≤ v z) ∧
      (∀ j z, z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (ψ j) z =
          (U j z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (ψ j)) z =
            (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (U j) (G j)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
        0 ≤ U j z ∧ U j z ≤ M) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
        Tendsto (fun j => U j z) atTop
          (𝓝 (sInf (Set.range fun j => U j z)))) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hQ : IsOpen Q := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioo b T)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hResult (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        PParabolic.IsWeakSupersolution p Q V ∧
        (∀ z ∈ Q, 0 ≤ V z ∧ V z ≤ M ∧ ψ j z ≤ V z) ∧
        PParabolic.IsSuperparabolic p Q (fun z => (V z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (ψ j), ∀ z ∈ Q, (V z : EReal) ≤ v z) ∧
        (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j) z = (V z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j)) z = (V z : EReal)) := by
    obtain ⟨V, hcont, hweak, hrange, _hbottom, _hlateral, _htrace,
        _hcontact, _hoffsource, _hweakmin, hsuper, hmin, hred⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p hp R b T M hR hbT hM
        (ψ j) (hψcont j) (hψcompact j) (hψsupport j) (hψbounds j)
    have hrangeQ : ∀ z ∈ Q, 0 ≤ V z ∧ V z ≤ M ∧ ψ j z ≤ V z := by
      intro z hz
      exact hrange z ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    exact ⟨V, hcont, hweak, hrangeQ, hsuper, hmin, hred⟩
  choose U hUcont hUweak hUrange hUsuper hUmin hUred using hResult
  have hUmono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : U (j + 1) z ≤ U j z := by
    apply EReal.coe_le_coe_iff.mp
    have hmajor : (fun y => (U j y : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (ψ (j + 1)) := by
      refine ⟨hUsuper j, ?_⟩
      intro y hy
      refine ⟨EReal.coe_le_coe_iff.mpr (hUrange j y hy).1, ?_⟩
      apply EReal.coe_le_coe_iff.mpr
      exact (hψanti j y).trans (hUrange j y hy).2.2
    exact hUmin (j + 1) _ hmajor z hz
  have hUantitone (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hUmono j z hz
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => U j z)
  have hSeqBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      BddBelow (Set.range fun j => U j z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hUrange j z hz).1
  have hPointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    change Tendsto (fun j => U j z) atTop (𝓝 (⨅ j, U j z))
    exact tendsto_atTop_ciInf (hUantitone z hz) (hSeqBdd z hz)
  have hUboundAE (j : ℕ) :
      ∀ᵐ z ∂volume.restrict Q, 0 ≤ U j z ∧ U j z ≤ M := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact ⟨(hUrange j z hz).1, (hUrange j z hz).2.1⟩
  have hWlimitAE :
      ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact hPointLimit z hz
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Q hQ (U j)).mp (hUweak j))
  have hUraw (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p Q (U j) (G j) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Q hQ (U j)).mp (hUweak j))
  refine ⟨U, G, hUcont, (fun j z hz => ⟨(hUrange j z hz).1,
    (hUrange j z hz).2.2⟩), hUsuper, hUmin, ?_, hUraw, hUboundAE, hWlimitAE⟩
  intro j z hz
  exact hUred j z hz

private theorem lowerRegularization_monotone_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → EReal) (hfg : ∀ z ∈ U, f z ≤ g z) :
    ∀ z ∈ U, PParabolic.Analysis.Comparison.lowerRegularization U f z ≤ PParabolic.Analysis.Comparison.lowerRegularization U g z := by
  have hf := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU f
  have hg := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU g
  intro z hz
  exact hg.2.2 (PParabolic.Analysis.Comparison.lowerRegularization U f) hf.1
    (fun y hy => (hf.2.1 y hy).trans (hfg y hy)) z hz

private theorem lowerRegularization_congr_on_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → EReal) (hfg : ∀ z ∈ U, f z = g z) :
    ∀ z ∈ U, PParabolic.Analysis.Comparison.lowerRegularization U f z = PParabolic.Analysis.Comparison.lowerRegularization U g z := by
  have hf := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU f
  have hg := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU g
  intro z hz
  apply le_antisymm
  · exact hg.2.2 (PParabolic.Analysis.Comparison.lowerRegularization U f) hf.1
      (fun y hy => (hf.2.1 y hy).trans (le_of_eq (hfg y hy))) z hz
  · exact hf.2.2 (PParabolic.Analysis.Comparison.lowerRegularization U g) hg.1
      (fun y hy => (hg.2.1 y hy).trans (le_of_eq (hfg y hy).symm)) z hz

private theorem bounded_continuous_obstacle_source_properties {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψcont : Continuous ψ)
    (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    PParabolic.IsSuperparabolic p U (PParabolic.boundedBalayage p U ψ a) ∧
    (∀ z ∈ U, 0 ≤ PParabolic.boundedBalayage p U ψ a z ∧
      (ψ z : EReal) ≤ PParabolic.boundedBalayage p U ψ a z ∧
      PParabolic.boundedBalayage p U ψ a z ≤ (a : EReal)) ∧
    (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ, ∀ z ∈ U,
      PParabolic.boundedBalayage p U ψ a z ≤ v z) ∧
    (∀ z ∈ U, PParabolic.boundedBalayage p U ψ a z =
      PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z) := by
  classical
  have hEnvelope := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp U hU a ha ψ hψ
  have hReduction := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψ hψ
  have hRawLower (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (0 : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z := by
    rw [← hReduction.2.2.1 z hz]
    apply le_iInf
    intro v
    exact (v.property.1.2 z hz).1
  have hRawUpper (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z ≤ (a : EReal) := by
    rw [← hReduction.2.2.1 z hz]
    exact iInf_le_of_le ⟨fun _ => (a : EReal), hReduction.1⟩ le_rfl
  have hψRaw (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (ψ z : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z := by
    apply le_iInf
    intro v
    exact (v.property.2 z hz).2
  have hEnvelopeOrder :=
    PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ)
  have hBalEq (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      PParabolic.boundedBalayage p U ψ a z = PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z := by
    calc
      PParabolic.boundedBalayage p U ψ a z =
          PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z :=
        hReduction.2.2.2.1 _ z hz
      _ = PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z :=
        lowerRegularization_congr_on_source U hU
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ)
          (fun y hy => hReduction.2.2.1 y hy) z hz
  have hψLsc : LowerSemicontinuousOn (fun z => (ψ z : EReal)) U :=
    (continuous_coe_real_ereal.comp_continuousOn hψcont.continuousOn).lowerSemicontinuousOn
  refine ⟨hEnvelope.1, ?_, ?_, hBalEq⟩
  · intro z hz
    rw [hBalEq z hz]
    refine ⟨?_, ?_, ?_⟩
    · exact hEnvelopeOrder.2.2 (fun _ => (0 : EReal))
        lowerSemicontinuousOn_const (fun y hy => hRawLower y hy)
        z hz
    · exact hEnvelopeOrder.2.2 (fun y => (ψ y : EReal)) hψLsc
        (fun y hy => hψRaw y hy) z hz
    · exact (hEnvelopeOrder.2.1 z hz).trans (hRawUpper z hz)
  · intro v hv z hz
    rw [hBalEq z hz]
    have hRawLeV (y : PParabolic.Space n × ℝ) : PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ y ≤ v y :=
      iInf_le_of_le (⟨v, hv⟩ : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ) le_rfl
    exact (hEnvelopeOrder.2.1 z hz).trans (hRawLeV z)

theorem _root_.PParabolic.Capacity.Internal.Capacity.ext_outer_limit_E8_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (a : ℝ) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (_hKcompact : IsCompact K) (hKΩ : K ⊆ Ω)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j))
    (_hψcompact : ∀ j, HasCompactSupport (ψ j))
    (_hψsupport : ∀ j, tsupport (ψ j) ⊆ Ω)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψK : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ j z, ψ (j + 1) z ≤ ψ j z)
    (hψevent : ∀ V, IsOpen V → K ⊆ V →
      ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ V) :
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j z, z ∈ Ω →
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ a) ∧
      (∀ᵐ z ∂volume.restrict Ω,
        Tendsto (fun j => U j z) atTop (𝓝 (sInf (Set.range fun j => U j z)))) ∧
      ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => sInf (Set.range fun j => U j z)) H ∧
        ∃ (μ : Measure Ω) (ν : ℕ → Measure Ω),
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => sInf (Set.range fun j => U j z)) H φ.val)
              (volume.restrict Ω) ∧
            Integrable (fun z : Ω => φ.val z.val) μ ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => sInf (Set.range fun j => U j z)) H φ.val z ∂volume.restrict Ω) =
              ∫ z : Ω, φ.val z.val ∂μ) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
              (volume.restrict Ω) ∧
            Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z ∂volume.restrict Ω) =
              ∫ z : Ω, φ.val z.val ∂ν j) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
              (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) ∧
          (∃ uSource : PParabolic.Space n × ℝ → ℝ, ∃ μSource : Measure Ω,
            PParabolic.IsWeakSupersolutionWith p Ω uSource H ∧
            (∀ᵐ z ∂volume.restrict Ω,
              (uSource z : EReal) = PParabolic.boundedBalayage p Ω
                (K.indicator (fun _ => a)) a z) ∧
            (∀ᵐ z ∂volume.restrict Ω,
              ((sInf (Set.range fun j => (U j z : ℝ)) : ℝ) : EReal) = PParabolic.boundedBalayage p Ω
                (K.indicator (fun _ => a)) a z) ∧
            IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ)
                (volume.restrict Ω) ∧
              Integrable (fun z : Ω => φ.val z.val) μSource ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ z ∂volume.restrict Ω) =
                ∫ z : Ω, φ.val z.val ∂μSource) ∧ μ = μSource) := by
  classical
  let Bseq : ℕ → PParabolic.Space n × ℝ → EReal := fun j => PParabolic.boundedBalayage p Ω (ψ j) a
  let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (Bseq j z).toReal
  have hStage (j : ℕ) := Wiener.Capacity.bounded_continuous_obstacle_source_properties hn p hp Ω hΩ
    a ha.le (ψ j) (hψcont j) (fun z hz => hψbounds j z)
  have hBbounds (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (0 : EReal) ≤ Bseq j z ∧ (ψ j z : EReal) ≤ Bseq j z ∧ Bseq j z ≤ (a : EReal) :=
    (hStage j).2.1 z hz
  have hUcast (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (U j z : EReal) = Bseq j z := by
    dsimp [U]
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top a) (hBbounds j z hz).2.2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hBbounds j z hz).1)
  have hUrange (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ U j z ∧ ψ j z ≤ U j z ∧ U j z ≤ a := by
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_zero, hUcast j z hz]
      exact (hBbounds j z hz).1
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hUcast j z hz]
      exact (hBbounds j z hz).2.1
    · apply EReal.coe_le_coe_iff.mp
      rw [hUcast j z hz]
      exact (hBbounds j z hz).2.2
  have hUred (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (U j z : EReal) := by
    calc
      PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = Bseq j z :=
        ((hStage j).2.2.2 z hz).symm
      _ = (U j z : EReal) := (hUcast j z hz).symm
  have hUsuper (j : ℕ) : PParabolic.IsSuperparabolic p Ω (fun z => (U j z : EReal)) := by
    apply Wiener.Capacity.superparabolic_congr_on_source (hStage j).1
    intro z hz
    exact (hUcast j z hz).symm
  have hUminimal (j : ℕ) : ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω,
      (U j z : EReal) ≤ v z := by
    intro v hv z hz
    rw [hUcast j z hz]
    exact (hStage j).2.2.1 v hv z hz
  have hUmono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U (j + 1) z ≤ U j z := by
    have hψStep : ∀ y ∈ Ω, (ψ (j + 1) y : EReal) ≤ (ψ j y : EReal) := by
      intro y hy
      exact EReal.coe_le_coe_iff.mpr (hψanti j y)
    have hReductionOrder : ∀ y ∈ Ω,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ (j + 1)) y ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j) y := by
      intro y hy
      apply le_iInf
      intro v
      have hv' : v.val ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ (j + 1)) := by
        refine ⟨v.property.1, ?_⟩
        intro x hx
        exact ⟨(v.property.2 x hx).1,
          (hψStep x hx).trans (v.property.2 x hx).2⟩
      exact iInf_le_of_le ⟨v.val, hv'⟩ le_rfl
    have hRegOrder : ∀ y ∈ Ω,
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ (j + 1))) y ≤
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) y :=
      Wiener.Capacity.lowerRegularization_monotone_source Ω hΩ
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ (j + 1)))
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) (hReductionOrder)
    apply EReal.coe_le_coe_iff.mp
    rw [← hUred (j + 1) z hz, ← hUred j z hz]
    exact hRegOrder z hz
  have hUantitone (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hUmono j z hz
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => U j z)
  have hSeqBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : BddBelow (Set.range fun j => U j z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hUrange j z hz).1
  have hPointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    change Tendsto (fun j => U j z) atTop (𝓝 (⨅ j, U j z))
    exact tendsto_atTop_ciInf (hUantitone z hz) (hSeqBdd z hz)
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => Classical.choose
    ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp
      (PParabolic.IsSuperparabolic.isWeakSupersolution hn p hp Ω hΩ (U j) (hUsuper j) (by
        intro z hz
        refine ⟨Ω, hΩ.mem_nhds hz, a, ?_⟩
        intro y hy
        rw [abs_of_nonneg (hUrange j y hy.2).1]
        exact (hUrange j y hy.2).2.2)))
  have hUraw (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j) :=
    Classical.choose_spec ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp
      (PParabolic.IsSuperparabolic.isWeakSupersolution hn p hp Ω hΩ (U j) (hUsuper j) (by
        intro z hz
        refine ⟨Ω, hΩ.mem_nhds hz, a, ?_⟩
        intro y hy
        rw [abs_of_nonneg (hUrange j y hy.2).1]
        exact (hUrange j y hy.2).2.2)))
  have hUboundAE (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ a := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨(hUrange j z hz).1, (hUrange j z hz).2.2⟩
  have hWlimitAE : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact hPointLimit z hz
  obtain ⟨H, hHweak, _hLimitData, hMeasures⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ a U G W
      hUraw hUboundAE hWlimitAE
  obtain ⟨μ, ν, hμlf, hμreg, hνreg, hμrepr, hνrepr, hνtendsto, _hMass⟩ := hMeasures
  have hψKLower (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : a ≤ ψ j z :=
    le_of_eq (hψK j z hz).symm
  have hψtail : ∀ ε > 0, ∃ N, ∀ j, N ≤ j → ∀ z ∈ Ω, ψ j z ≤ a + ε := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro j _ z hz
    exact (hψbounds j z).2.trans (le_add_of_nonneg_right hε.le)
  have hSourceIdentified := PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_e8_source_measure_identification
    hn p hp Ω hΩ a ha.le K hKΩ ψ hψKLower hψevent hψtail U U
    (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    (fun j z hz => ⟨(hUrange j z hz).1, (hUrange j z hz).2.1⟩)
    hUsuper hUminimal H hHweak μ hμlf hμreg hμrepr
  exact ⟨U, G, hUred, hUraw, hUboundAE, hWlimitAE, H, hHweak, μ, ν,
    hμlf, hμreg, hνreg, hμrepr, hνrepr, hνtendsto, hSourceIdentified⟩

private theorem suff_reception_outer_E8_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (L a : ℝ) (hL : 4 < L) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (_hKcompact : IsCompact K)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
    (S : Set (PParabolic.Space n × ℝ)) (hScompact : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ S)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψK : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ j z, ψ (j + 1) z ≤ ψ j z)
    (hψevent : ∀ V, IsOpen V → K ⊆ V →
      ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ V) :
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5) →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)) (ψ j) z =
          (U j z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)) (ψ j)) z =
            (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p
          (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)) (U j) (G j)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
          0 ≤ U j z ∧ U j z ≤ a) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
          Tendsto (fun j => U j z) atTop
            (𝓝 (sInf (Set.range fun j => U j z)))) ∧
      ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
          (fun z => sInf (Set.range fun j => U j z)) H ∧
        ∃ (μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)))
            (ν : ℕ → Measure (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))),
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => sInf (Set.range fun j => U j z)) H φ.val)
                (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))) ∧
            Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5) => φ.val z.val) μ ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => sInf (Set.range fun j => U j z)) H φ.val z
              ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5), φ.val z.val ∂μ) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
                (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))) ∧
            Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5) => φ.val z.val) (ν j) ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z
              ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5), φ.val z.val ∂ν j) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
            Tendsto (fun j => ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5), φ.val z.val ∂ν j) atTop
              (𝓝 (∫ z : PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5), φ.val z.val ∂μ))) ∧
          (∃ uSource : PParabolic.Space n × ℝ → ℝ, ∃ μSource : Measure (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
            PParabolic.IsWeakSupersolutionWith p (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
              uSource H ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
              (uSource z : EReal) = PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
                (K.indicator (fun _ => a)) a z) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
              ((sInf (Set.range fun j => (U j z : ℝ)) : ℝ) : EReal) =
                PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
                  (K.indicator (fun _ => a)) a z) ∧
            IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5)),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ)
                (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))) ∧
              Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5) => φ.val z.val) μSource ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ z
                ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))) =
                ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5), φ.val z.val ∂μSource) ∧
            μ = μSource) := by
  have hR : 0 < 8 * L := by positivity
  have hA : 0 ≤ a := ha.le
  have hψcont : ∀ j, Continuous (ψ j) := fun j => (hψsmooth j).continuous
  have hψcompact : ∀ j, HasCompactSupport (ψ j) := by
    intro j
    apply HasCompactSupport.of_support_subset_isCompact hScompact
    intro z hz
    exact hψsupport j (subset_tsupport (f := ψ j) hz)
  have hψsupportΩ : ∀ j, tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5) :=
    fun j => (hψsupport j).trans hSΩ
  obtain ⟨U, G, hUcont, hUrange, hUsuper, hUmin, hred, hraw, hbound, hlim⟩ :=
    continuation_obstacle_sequence_E8_hypotheses hn p hp (8 * L) (-5) a
      hR hA ψ hψcont hψcompact hψsupportΩ hψbounds hψanti
  obtain ⟨H, hHweak, _hLimitData, hMeasures⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p
      (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
      ((PParabolic.Analysis.isOpen_euclideanBall (8 * L)).prod isOpen_Ioi)
      a U G (fun z => sInf (Set.range fun j => U j z)) hraw hbound hlim
  obtain ⟨μ, ν, hμlf, hμreg, hνreg, hμrepr, hνrepr, hνtendsto, _hMass⟩ := hMeasures
  have hψtail : ∀ ε > 0, ∃ N, ∀ j, N ≤ j →
      ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5), ψ j z ≤ a + ε := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro j _ z hz
    exact (hψbounds j z).2.trans (le_add_of_nonneg_right hε.le)
  have hSourceIdentified := PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_e8_source_measure_identification
    hn p hp (PParabolic.Analysis.Comparison.continuationCylinder (8 * L) (-5))
    ((PParabolic.Analysis.isOpen_euclideanBall (8 * L)).prod isOpen_Ioi) a ha.le K hKΩ ψ
    (fun j z hz => le_of_eq (hψK j z hz).symm)
    hψevent hψtail U U (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    (fun j z hz => hUrange j z hz)
    hUsuper hUmin H hHweak μ hμlf hμreg hμrepr
  exact ⟨U, G, hred, hraw, hbound, hlim, H, hHweak, μ, ν,
    hμlf, hμreg, hνreg, hμrepr, hνrepr, hνtendsto, hSourceIdentified⟩

theorem _root_.PParabolic.Capacity.Internal.Capacity.full_unit_capacity_cutoff_E8_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b : ℝ) (hR : 0 < R)
    (K : Set (PParabolic.Space n × ℝ)) (_hKcompact : IsCompact K)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (h : ℕ → PParabolic.Space n × ℝ → ℝ) (ε : ℕ → ℝ)
    (hεpos : ∀ j, 0 < ε j) (hεanti : Antitone ε)
    (hεlimit : Tendsto ε atTop (𝓝 0))
    (hhSmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j))
    (S : Set (PParabolic.Space n × ℝ)) (hScompact : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hhSupport : ∀ j, tsupport (h j) ⊆ S)
    (hhbounds : ∀ j z, 0 ≤ h j z ∧ h j z ≤ 1)
    (hhanti : ∀ j z, h (j + 1) z ≤ h j z)
    (hhnearK : ∀ j, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, h j z = 1)
    (hhSupportEvent : ∀ V, IsOpen V → K ⊆ V →
      ∃ N, ∀ j, N ≤ j → tsupport (h j) ⊆ V) :
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (1 + ε j) * h j z
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) (ψ j) z = (U j z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) (ψ j)) z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) (U j) (G j)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
        0 ≤ U j z ∧ U j z ≤ 1 + ε 0) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
        Tendsto (fun j => U j z) atTop
          (𝓝 (sInf (Set.range fun j => U j z)))) ∧
      ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (fun z => sInf (Set.range fun j => U j z)) H ∧
        ∃ (μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b)) (ν : ℕ → Measure (PParabolic.Analysis.Comparison.continuationCylinder R b)),
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => sInf (Set.range fun j => U j z)) H φ.val)
                (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => φ.val z.val) μ ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => sInf (Set.range fun j => U j z)) H φ.val z
              ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
                (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => φ.val z.val) (ν j) ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z
              ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂ν j) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Tendsto (fun j => ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂ν j) atTop
              (𝓝 (∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ))) ∧
          (∃ uSource : PParabolic.Space n × ℝ → ℝ, ∃ μSource : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b),
            PParabolic.IsWeakSupersolutionWith p (PParabolic.Analysis.Comparison.continuationCylinder R b)
              uSource H ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
              (uSource z : EReal) = PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder R b)
                (K.indicator (fun _ => 1)) 1 z) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
              ((sInf (Set.range fun j => (U j z : ℝ)) : ℝ) : EReal) =
                PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder R b)
                  (K.indicator (fun _ => 1)) 1 z) ∧
            IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ)
                (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
              Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => φ.val z.val) μSource ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ z
                ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) =
                ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μSource) ∧
            μ = μSource) := by
  classical
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (1 + ε j) * h j z
  have hA : 0 ≤ 1 + ε 0 := by linarith [hεpos 0]
  have hψcont : ∀ j, Continuous (ψ j) := by
    intro j
    exact continuous_const.mul (hhSmooth j).continuous
  have hψsupport : ∀ j, tsupport (ψ j) ⊆ S := by
    intro j z hz
    exact hhSupport j (tsupport_mul_subset_right hz)
  have hψcompact : ∀ j, HasCompactSupport (ψ j) := by
    intro j
    apply HasCompactSupport.of_support_subset_isCompact hScompact
    intro z hz
    exact hψsupport j (subset_tsupport (f := ψ j) hz)
  have hψsupportΩ : ∀ j, tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b :=
    fun j => (hψsupport j).trans hSΩ
  have hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ 1 + ε 0 := by
    intro j z
    constructor
    · exact mul_nonneg (by linarith [hεpos j]) (hhbounds j z).1
    · calc
        (1 + ε j) * h j z ≤ (1 + ε j) * 1 :=
          mul_le_mul_of_nonneg_left (hhbounds j z).2 (by linarith [hεpos j])
        _ = 1 + ε j := by ring
        _ ≤ 1 + ε 0 := by linarith [hεanti (Nat.zero_le j)]
  have hψanti : ∀ j z, ψ (j + 1) z ≤ ψ j z := by
    intro j z
    dsimp [ψ]
    calc
      (1 + ε (j + 1)) * h (j + 1) z ≤ (1 + ε j) * h (j + 1) z :=
        mul_le_mul_of_nonneg_right (by linarith [hεanti (Nat.le_succ j)])
          (hhbounds (j + 1) z).1
      _ ≤ (1 + ε j) * h j z :=
        mul_le_mul_of_nonneg_left (hhanti j z) (by linarith [hεpos j])
  have hψK : ∀ j z, z ∈ K → 1 ≤ ψ j z := by
    intro j z hz
    rcases hhnearK j with ⟨V, _hVopen, hKV, hhV⟩
    have hhz : h j z = 1 := hhV z (hKV hz)
    dsimp [ψ]
    rw [hhz]
    linarith [hεpos j]
  have hψevent : ∀ V, IsOpen V → K ⊆ V →
      ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ V := by
    intro V hV hKV
    obtain ⟨N, hN⟩ := hhSupportEvent V hV hKV
    refine ⟨N, ?_⟩
    intro j hj z hz
    exact hN j hj (tsupport_mul_subset_right hz)
  have hψtail : ∀ δ > 0, ∃ N, ∀ j, N ≤ j →
      ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, ψ j z ≤ 1 + δ := by
    intro δ hδ
    have hεevent : ∀ᶠ j in atTop, ε j < δ :=
      hεlimit.eventually (Iio_mem_nhds hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hεevent
    refine ⟨N, ?_⟩
    intro j hj z hz
    dsimp [ψ]
    calc
      (1 + ε j) * h j z ≤ (1 + ε j) * 1 :=
        mul_le_mul_of_nonneg_left (hhbounds j z).2 (by linarith [hεpos j])
      _ = 1 + ε j := by ring
      _ ≤ 1 + δ := by linarith [hN j hj]
  obtain ⟨U, G, hUcont, hUrange, hUsuper, hUmin, hred, hraw, hbound, hlim⟩ :=
    Wiener.Capacity.continuation_obstacle_sequence_E8_hypotheses hn p hp R b (1 + ε 0)
      hR hA ψ hψcont hψcompact hψsupportΩ hψbounds hψanti
  obtain ⟨H, hHweak, _hLimitData, hMeasures⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi)
      (1 + ε 0) U G (fun z => sInf (Set.range fun j => U j z)) hraw hbound hlim
  obtain ⟨μ, ν, hμlf, hμreg, hνreg, hμrepr, hνrepr, hνtendsto, _hMass⟩ := hMeasures
  have hSourceIdentified := PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_e8_source_measure_identification
    hn p hp (PParabolic.Analysis.Comparison.continuationCylinder R b) ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi)
    1 (by norm_num) K hKΩ ψ hψK hψevent hψtail U U
    (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    hUrange hUsuper hUmin
    H hHweak μ hμlf hμreg hμrepr
  exact ⟨U, G, hred, hraw, hbound, hlim, H, hHweak, μ, ν,
    hμlf, hμreg, hνreg, hμrepr, hνrepr, hνtendsto, hSourceIdentified⟩

theorem _root_.PParabolic.Capacity.Internal.Capacity.nproof_whole_space_penalty_stabilization_radius_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R a b τ₁ τ₂ T : ℝ) (hR : 0 < R) (hbτ₁ : b < τ₁)
    (hτ₁τ₂ : τ₁ ≤ τ₂) (hτ₂T : τ₂ < T) (_ha : 0 ≤ a)
    (S : Set (PParabolic.Space n × ℝ)) (_hScompact : IsCompact S)
    (hSsource : S ⊆ PParabolic.euclideanBall (R + 1) ×ˢ Ioo τ₁ τ₂)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ S)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a) :
    ∀ (j : ℕ) (N : ℝ) (_hN : 0 ≤ N) (L' : ℝ)
      (hLL' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3 ≤ L'),
      ∃ P : PParabolic.FunctionSpaces.Evolution.HPath
          (PParabolic.euclideanBall (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3)) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          (PParabolic.Analysis.isOpen_euclideanBall
            (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3))
          (PParabolic.Analysis.isBounded_euclideanBall
            (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3))
          (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp)
          (hbτ₁.trans (hτ₁τ₂.trans_lt hτ₂T)) 0
          (fun x t s => N * max (ψ j (x,t.val) - max s 0) 0) P ∧
        ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L')
            (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hp)
            (hbτ₁.trans (hτ₁τ₂.trans_lt hτ₂T)) 0
            (fun x t s => N * max (ψ j (x,t.val) - max s 0) 0) Q →
          P.spatialZeroExtension
            (PParabolic.Analysis.isOpen_euclideanBall
              (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3))
            (fun _ hx => lt_of_lt_of_le hx hLL') = Q := by
  classical
  let L : ℝ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p
    (R + 1) a b T + 3
  have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p
      (R + 1) a b T + 2 < L := by
    dsimp [L]
    linarith
  have hSourceBall : S ⊆ PParabolic.euclideanBall (R + 1) ×ˢ Icc τ₁ τ₂ := by
    intro z hz
    have hzS := hSsource hz
    exact ⟨hzS.1, hzS.2.1.le, hzS.2.2.le⟩
  have hψball (j : ℕ) :
      tsupport (ψ j) ⊆ PParabolic.euclideanBall (R + 1) ×ˢ Icc τ₁ τ₂ :=
    (hψsupport j).trans hSourceBall
  have hbT : b < T := hbτ₁.trans (hτ₁τ₂.trans_lt hτ₂T)
  let hpSubtype : {p : PParabolic.Exponent // 2 < p.val} := ⟨p, hp⟩
  have hLsub : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius hpSubtype.val
      (R + 1) a b T + 2 < L := by simpa only [hpSubtype] using hL
  intro j penaltyCoeff hPenaltyNonneg largerRadius hRadiusLE
  have hNcheck : (0 : ℝ) ≤ penaltyCoeff := hPenaltyNonneg
  obtain ⟨P, hP, _hReactionSupport, _hClipped, _hCollar, hStable⟩ :=
    PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.exists_stabilized_penalty_on_large_balls
      hn hpSubtype (R + 1) L a b τ₁ τ₂ T (by linarith [hR]) hbτ₁ hτ₁τ₂ hτ₂T
      hLsub penaltyCoeff hNcheck (ψ j) (hψcont j) (hψbounds j) (hψball j)
  exact ⟨P, hP, fun Q hQ => ((hStable largerRadius hRadiusLE).2 Q hQ).1⟩

private theorem nproof_whole_space_compact_E8_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R t₁ t₂ τ₁ τ₂ T a b : ℝ) (hR : 0 < R) (hbτ₁ : b < τ₁)
    (hτ₁t₁ : τ₁ < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂τ₂ : t₂ < τ₂)
    (hτ₂T : τ₂ < T) (hA : 0 ≤ a)
    (K : Set (PParabolic.Space n × ℝ)) (_hKcompact : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (S : Set (PParabolic.Space n × ℝ)) (hScompact : IsCompact S)
    (hSsource : S ⊆ PParabolic.euclideanBall (R + 1) ×ˢ Ioo τ₁ τ₂)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ S)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψnearK : ∀ j, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, ψ j z = a)
    (hψanti : ∀ j z, ψ (j + 1) z ≤ ψ j z)
    (hψevent : ∀ V, IsOpen V → K ⊆ V →
      ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ V) :
    let d := max (R + 2)
      (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3)
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j z, z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T) (ψ j) z =
          (U j z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T) (ψ j)) z =
            (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T) (U j) (G j)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
        0 ≤ U j z ∧ U j z ≤ a) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
        Tendsto (fun j => U j z) atTop
          (𝓝 (sInf (Set.range fun j => U j z)))) ∧
      ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)
          (fun z => sInf (Set.range fun j => U j z)) H ∧
        ∃ (μ : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T))
            (ν : ℕ → Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)),
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => sInf (Set.range fun j => U j z)) H φ.val)
              (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)) ∧
            Integrable (fun z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T => φ.val z.val) μ ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => sInf (Set.range fun j => U j z)) H φ.val z
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)) =
              ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T, φ.val z.val ∂μ) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
              (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)) ∧
            Integrable (fun z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T => φ.val z.val)
              (ν j) ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)) =
              ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T, φ.val z.val ∂ν j) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
            Tendsto (fun j => ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T,
              φ.val z.val ∂ν j) atTop
              (𝓝 (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T,
                φ.val z.val ∂μ))) ∧
          (∃ uSource : PParabolic.Space n × ℝ → ℝ,
            ∃ μSource : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
            PParabolic.IsWeakSupersolutionWith p
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T) uSource H ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
              (uSource z : EReal) = PParabolic.boundedBalayage p
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)
                (K.indicator (fun _ => a)) a z) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
              ((sInf (Set.range fun j => (U j z : ℝ)) : ℝ) : EReal) = PParabolic.boundedBalayage p
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)
                (K.indicator (fun _ => a)) a z) ∧
            IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ)
                (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)) ∧
              Integrable (fun z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T => φ.val z.val)
                μSource ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ z
                ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T)) =
                ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T,
                  φ.val z.val ∂μSource) ∧
            μ = μSource) ∧
          ((hpDegen : 2 < p.val) →
            d = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3 ∧
            ∀ (j : ℕ) (N : ℝ), 0 ≤ N →
            ∀ (L' : ℝ)
              (hLL' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p
                (R + 1) a b T + 3 ≤ L'),
              ∃ P : PParabolic.FunctionSpaces.Evolution.HPath
                  (PParabolic.euclideanBall
                    (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3)) b T,
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
                  (PParabolic.Analysis.isOpen_euclideanBall
                    (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3))
                  (PParabolic.Analysis.isBounded_euclideanBall
                    (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3))
                  (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hpDegen)
                  (hbτ₁.trans
                    ((le_of_lt (lt_trans hτ₁t₁
                      (lt_of_le_of_lt ht₁t₂ ht₂τ₂))).trans_lt hτ₂T)) 0
                  (fun x t s => N * max (ψ j (x,t.val) - max s 0) 0) P ∧
                ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
                  PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L')
                    (PParabolic.Analysis.isBounded_euclideanBall L')
                    (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hpDegen)
                    (hbτ₁.trans
                      ((le_of_lt (lt_trans hτ₁t₁
                        (lt_of_le_of_lt ht₁t₂ ht₂τ₂))).trans_lt hτ₂T)) 0
                    (fun x t s => N * max (ψ j (x,t.val) - max s 0) 0) Q →
                  P.spatialZeroExtension
                    (PParabolic.Analysis.isOpen_euclideanBall
                      (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p
                        (R + 1) a b T + 3))
                    (fun _ hx => lt_of_lt_of_le hx hLL') = Q) := by
  classical
  let d : ℝ := max (R + 2)
    (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3)
  have hbt : b < T := hbτ₁.trans (hτ₁t₁.trans (lt_of_le_of_lt ht₁t₂
    (ht₂τ₂.trans hτ₂T)))
  have hτ₁leτ₂ : τ₁ ≤ τ₂ := le_of_lt
    (lt_trans hτ₁t₁ (lt_of_le_of_lt ht₁t₂ ht₂τ₂))
  have hd : 0 < d := by
    dsimp [d]
    exact lt_of_lt_of_le (by linarith [hR]) (le_max_left _ _)
  have hdR : R + 1 < d := by
    dsimp [d]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hpSource :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := hp
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d) τ₁ T
  have hQopen : IsOpen Q := by
    change IsOpen (PParabolic.euclideanBall d ×ˢ Ioo τ₁ T)
    exact (PParabolic.Analysis.isOpen_euclideanBall d).prod isOpen_Ioo
  have hτ₁ltτ₂ : τ₁ < τ₂ := lt_trans hτ₁t₁ (lt_of_le_of_lt ht₁t₂ ht₂τ₂)
  have hτ₁T : τ₁ < T := hτ₁ltτ₂.trans hτ₂T
  have hSd : S ⊆ PParabolic.euclideanBall d ×ˢ Ioo τ₁ τ₂ := by
    intro z hz
    have hzS := hSsource hz
    change PParabolic.spatialLength z.1 < R + 1 ∧ z.2 ∈ Ioo τ₁ τ₂ at hzS
    change PParabolic.spatialLength z.1 < d ∧ z.2 ∈ Ioo τ₁ τ₂
    exact ⟨lt_trans hzS.1 hdR, hzS.2⟩
  have hψQ : ∀ j, tsupport (ψ j) ⊆ Q := by
    intro j z hz
    have hzS := hψsupport j hz
    have hzD := hSd hzS
    change z.1 ∈ PParabolic.euclideanBall d ∧ z.2 ∈ Ioo τ₁ τ₂ at hzD
    change z.1 ∈ PParabolic.euclideanBall d ∧ z.2 ∈ Ioo τ₁ T
    exact ⟨hzD.1, hzD.2.1, lt_trans hzD.2.2 hτ₂T⟩
  have hKQ : K ⊆ Q := by
    intro z hz
    have hzK := hKbox hz
    change z.1 ∈ PParabolic.euclideanBall d ∧ z.2 ∈ Ioo τ₁ T
    refine ⟨lt_trans (lt_trans hzK.1 (by linarith : R < R + 1)) hdR,
      ?_, ?_⟩
    · exact lt_of_lt_of_le hτ₁t₁ hzK.2.1
    · exact lt_trans (lt_of_le_of_lt hzK.2.2 ht₂τ₂) hτ₂T
  have hψcompact : ∀ j, HasCompactSupport (ψ j) := by
    intro j
    apply HasCompactSupport.of_support_subset_isCompact hScompact
    intro z hz
    exact hψsupport j (subset_tsupport (f := ψ j) hz)
  obtain ⟨U, G, hUcont, hUrange, hUsuper, hUmin, hred, hraw, hbound, hlim⟩ :=
    finite_ball_obstacle_sequence_E8_hypotheses hn p hpSource d τ₁ T a hd hτ₁T hA
      ψ hψcont hψcompact hψQ hψbounds hψanti
  obtain ⟨H, hHweak, _hLimitData, hMeasures⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Q hQopen a U G
      (fun z => sInf (Set.range fun j => U j z)) hraw hbound hlim
  obtain ⟨μ, ν, hμlf, hμreg, hνreg, hμrepr, hνrepr, hνtendsto, _hMass⟩ := hMeasures
  have hψK : ∀ j z, z ∈ K → a ≤ ψ j z := by
    intro j z hz
    rcases hψnearK j with ⟨V, _hV, hKV, hEq⟩
    exact le_of_eq (hEq z (hKV hz)).symm
  have hψtail : ∀ ε > 0, ∃ N, ∀ j, N ≤ j →
      ∀ z ∈ Q, ψ j z ≤ a + ε := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro j _ z hz
    exact (hψbounds j z).2.trans (le_add_of_nonneg_right hε.le)
  have hSourceIdentified := PParabolic.Capacity.Internal.Capacity.decreasing_compact_obstacle_e8_source_measure_identification
    hn p hpSource Q hQopen a hA K hKQ ψ
    hψK hψevent hψtail U U (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    (fun j z hz => ⟨(hUrange j z hz).1, (hUrange j z hz).2⟩)
    hUsuper hUmin H hHweak μ hμlf hμreg hμrepr
  have hPenaltyStable :
      (hpDegen : 2 < p.val) →
        d = PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3 ∧
        ∀ (j : ℕ) (N : ℝ), 0 ≤ N →
          ∀ (L' : ℝ)
            (hLL' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p
              (R + 1) a b T + 3 ≤ L'),
            ∃ P : PParabolic.FunctionSpaces.Evolution.HPath
                (PParabolic.euclideanBall
                  (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3)) b T,
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
                (PParabolic.Analysis.isOpen_euclideanBall
                  (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3))
                (PParabolic.Analysis.isBounded_euclideanBall
                  (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3))
                (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hpDegen)
                (hbτ₁.trans
                  ((le_of_lt (lt_trans hτ₁t₁
                    (lt_of_le_of_lt ht₁t₂ ht₂τ₂))).trans_lt hτ₂T)) 0
                (fun x t s => N * max (ψ j (x,t.val) - max s 0) 0) P ∧
              ∀ Q' : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L') b T,
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L')
                  (PParabolic.Analysis.isBounded_euclideanBall L')
                  (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p hpDegen)
                  (hbτ₁.trans
                    ((le_of_lt (lt_trans hτ₁t₁
                      (lt_of_le_of_lt ht₁t₂ ht₂τ₂))).trans_lt hτ₂T)) 0
                  (fun x t s => N * max (ψ j (x,t.val) - max s 0) 0) Q' →
                P.spatialZeroExtension
                  (PParabolic.Analysis.isOpen_euclideanBall
                    (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p
                      (R + 1) a b T + 3))
                  (fun _ hx => lt_of_lt_of_le hx hLL') = Q' := by
    intro hpDegen
    have hRadiusLower := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower
      p hpDegen (R + 1) a b T hA hbt.le
    have hRadiusOrder : R + 2 ≤
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3 := by
      linarith [hRadiusLower]
    have hdEq : d =
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (R + 1) a b T + 3 := by
      dsimp [d]
      exact max_eq_right hRadiusOrder
    have hStable := PParabolic.Capacity.Internal.Capacity.nproof_whole_space_penalty_stabilization_radius_source
      hn p hpDegen R a b τ₁ τ₂ T hR hbτ₁ hτ₁leτ₂ hτ₂T hA S hScompact hSsource ψ
      hψcont hψsupport hψbounds
    exact ⟨hdEq, hStable⟩
  exact ⟨U, G, hred, hraw, hbound, hlim, H, hHweak, μ, ν,
    hμlf, hμreg, hνreg, hμrepr, hνrepr, hνtendsto, hSourceIdentified,
    hPenaltyStable⟩

end Wiener.Capacity
