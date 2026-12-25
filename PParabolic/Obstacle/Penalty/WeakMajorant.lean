/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Obstacle.Penalty.Existence
import PParabolic.Obstacle.Penalty.WeakMajorantPositivePart
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
import Mathlib.Tactic
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff

namespace Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak
open Wiener.Necessity

/-- The original energy penalty path is below every weak supersolution above
its obstacle, for the supplied physical representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_weak_majorant_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T a : ℝ)
    (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)))
    (hrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      w (x,t.val) = u t x)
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
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ.continuous hbψ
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
      w (x,t.val) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x :=
    Filter.Eventually.of_forall fun t => hrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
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
      w (x,t.val) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := hrepX
      _ = u.interior t x := rfl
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

end Wiener.Evolution.Penalty
