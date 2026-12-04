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
import PParabolic.Obstacle.Penalty.ContinuousObstacleConstruction
import PParabolic.Obstacle.Reduction.ContinuousBallObstacleMinimality
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.ConstantFutureExtension
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

private theorem superparabolic_congr_on {n : ℕ} (p : PParabolic.Exponent)
    (Q : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (hEq : EqOn u v Q)
    (hv : PParabolic.IsSuperparabolic p Q (fun z => (v z : EReal))) :
    PParabolic.IsSuperparabolic p Q (fun z => (u z : EReal)) := by
  rcases hv with ⟨hls, hbot, hfinite, hcompare⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change LowerSemicontinuousOn (fun z => (v z : EReal)) Q at hls
    intro z hz
    change SemicontinuousWithinAt (fun x a => (u x : EReal) > a) Q z
    intro a ha
    have hvalz : (u z : EReal) = (v z : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hz)
    have ha' : (v z : EReal) > a := by simpa only [← hvalz] using ha
    filter_upwards [hls z hz a ha', self_mem_nhdsWithin] with y hy hzy
    have hvaly : (u y : EReal) = (v y : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hzy)
    simpa only [← hvaly] using hy
  · change ∀ z ∈ Q, (u z : EReal) ≠ ⊥
    change ∀ z ∈ Q, (v z : EReal) ≠ ⊥ at hbot
    intro z hz
    have hval : (u z : EReal) = (v z : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hz)
    rw [hval]
    exact hbot z hz
  · have hset : {z | z ∈ Q ∧ (u z : EReal) ≠ ⊤} =
        {z | z ∈ Q ∧ (v z : EReal) ≠ ⊤} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hnot⟩
        refine ⟨hz, ?_⟩
        have hval : (u z : EReal) = (v z : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hz)
        simpa only [hval] using hnot
      · rintro ⟨hz, hnot⟩
        refine ⟨hz, ?_⟩
        have hval : (u z : EReal) = (v z : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hz)
        simpa only [hval] using hnot
    simpa only [hset] using hfinite
  · intro a b s t hab hst hbox h hh hp hbd z hz
    have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, (h y : EReal) ≤ (v y : EReal) := by
      intro y hy
      have hyC := PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy
      have hyQ := hbox hyC
      have hval : (u y : EReal) = (v y : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hyQ)
      simpa only [hval] using hbd y hy
    have hresult := hcompare a b s t hab hst hbox h hh hp hbd' z hz
    have hzQ := hbox (subset_closure hz)
    have hval : (u z : EReal) = (v z : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hzQ)
    simpa only [← hval] using hresult

end Wiener.Comparison

namespace Wiener.Comparison

private theorem continuous_ball_obstacle_construction_exponent {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    2*(n:ℝ)/((n:ℝ)+2) < p.val := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have hd2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
  have hcmp : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) :=
    (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
  rcases hp with ⟨hlo, _⟩ | habove
  · exact hcmp.trans hlo
  · have hlt2 : 2*(n:ℝ)/((n:ℝ)+2) < 2 := by
      apply (div_lt_iff₀ hd2).2
      nlinarith
    exact hlt2.trans habove

end Wiener.Comparison

private theorem obstacle_profile_energy {n : ℕ} (p : PParabolic.Exponent)
    (R b T : ℝ) (U : PParabolic.Space n × ℝ → ℝ)
    (hU : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall R) b T))
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R))
    (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (hshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
        fun x => U (x,t)) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T U G := by
  let hD : IsOpen (PParabolic.euclideanBall R) := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb : Bornology.IsBounded (PParabolic.euclideanBall R) :=
    PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let z : ℝ → PParabolic.Sobolev p hD :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap ∘ w
  have hz : MemLp z p.q (volume.restrict (Ioo b T)) := by
    exact (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp' hw
  have hshare' : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
        fun x => U (x,t) := by
    filter_upwards [hshare] with t ht
    exact ht
  exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hD hb b T U hU).1
    ⟨z, hz, hshare'⟩

namespace Wiener.Comparison

private theorem continuous_ball_obstacle_result_of_inputs {n : ℕ} (p : PParabolic.Exponent)
    (R b T a : ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hConstruction :
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        PParabolic.IsWeakSupersolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) U ∧
        (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T,
          0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
        (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          MemLp w p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
              fun x => U (x,t)) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {z | ψ z < U z}) U ∧
        PParabolic.IsWeakSolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T \ tsupport ψ) U ∧
        (∀ v : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v →
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            0 ≤ v z ∧ ψ z ≤ v z) →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
          ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            U z ≤ v z))
    (hMinimality :
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        PParabolic.IsWeakSupersolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) U ∧
        (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T,
          0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
        (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          MemLp w p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
              fun x => U (x,t)) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {z | ψ z < U z}) U ∧
        PParabolic.IsWeakSolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T \ tsupport ψ) U ∧
        (∀ v : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v →
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            0 ≤ v z ∧ ψ z ≤ v z) →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
          ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            U z ≤ v z) ∧
        PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
          (fun z => (U z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ,
          ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
            (U z : EReal) ≤ v z) ∧
        (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z =
              (U z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ) z =
              (U z : EReal))) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) U ∧
      (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T,
        0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
            fun x => U (x,t)) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {z | ψ z < U z}) U ∧
      PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T \ tsupport ψ) U ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
          U z ≤ v z) ∧
      PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
        (fun z => (U z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
          (U z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z =
            (U z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ) z =
            (U z : EReal)) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let Q := PParabolic.spaceTimeCylinder D b T
  let K := closure D ×ˢ Icc b T
  let hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  rcases hConstruction with ⟨U₁, hCcont, hCweak, hCbounds, hCbottom, hClateral,
    hCprofile, hCcontact, hCoff, hCleast⟩
  rcases hMinimality with ⟨U₂, hMcont, hMweak, hMbounds, hMbottom, hMlateral,
    hMprofile, hMcontact, hMoff, hMleast, hMsuper, hMmajor, hMreduction⟩
  have hQopen : IsOpen Q := hD.prod isOpen_Ioo
  have hQK : Q ⊆ K := by
    intro z hz
    exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hU₁meas : AEStronglyMeasurable U₁
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    simpa only [Q, PParabolic.spaceTimeCylinder, D] using hCweak.1.1
  have hU₂meas : AEStronglyMeasurable U₂
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    simpa only [Q, PParabolic.spaceTimeCylinder, D] using hMweak.1.1
  rcases hCprofile with ⟨w₁, hw₁, hshare₁⟩
  rcases hMprofile with ⟨w₂, hw₂, hshare₂⟩
  have hE₁ := obstacle_profile_energy p R b T U₁ hU₁meas w₁ hw₁ hshare₁
  have hE₂ := obstacle_profile_energy p R b T U₂ hU₂meas w₂ hw₂ hshare₂
  have hboundsAE₁ : ∀ᵐ z ∂volume.restrict Q, 0 ≤ U₁ z ∧ ψ z ≤ U₁ z := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    rcases hCbounds z (hQK hz) with ⟨hpos, _, hobstacle⟩
    exact ⟨hpos, hobstacle⟩
  have hboundsAE₂ : ∀ᵐ z ∂volume.restrict Q, 0 ≤ U₂ z ∧ ψ z ≤ U₂ z := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    rcases hMbounds z (hQK hz) with ⟨hpos, _, hobstacle⟩
    exact ⟨hpos, hobstacle⟩
  have h₁₂ : ∀ᵐ z ∂volume.restrict Q, U₁ z ≤ U₂ z :=
    hCleast U₂ hMweak hboundsAE₂ hE₂
  have h₂₁ : ∀ᵐ z ∂volume.restrict Q, U₂ z ≤ U₁ z :=
    hMleast U₁ hCweak hboundsAE₁ hE₁
  have hae : ∀ᵐ z ∂volume.restrict Q, U₁ z = U₂ z := by
    filter_upwards [h₁₂, h₂₁] with z h₁₂ h₂₁
    exact le_antisymm h₁₂ h₂₁
  have hEq : EqOn U₁ U₂ Q :=
    Measure.eqOn_open_of_ae_eq hae hQopen (hCcont.mono hQK) (hMcont.mono hQK)
  refine ⟨U₁, hCcont, hCweak, hCbounds, hCbottom, hClateral,
    ⟨w₁, hw₁, hshare₁⟩,
    hCcontact, hCoff, hCleast, ?_, ?_, ?_⟩
  · exact superparabolic_congr_on p Q U₁ U₂ hEq hMsuper
  · intro v hv z hz
    have hval : (U₁ z : EReal) = (U₂ z : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hz)
    simpa only [hval] using hMmajor v hv z hz
  · intro z hz
    rcases hMreduction z hz with ⟨hred, hlower⟩
    have hval : (U₁ z : EReal) = (U₂ z : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hz)
    exact ⟨by simpa only [hval] using hred, by simpa only [hval] using hlower⟩

end Wiener.Comparison

namespace Wiener.Comparison

theorem _root_.PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source
 {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val) (R b T a : ℝ)
    (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      PParabolic.IsWeakSupersolution p Q U ∧
      (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
            fun x => U (x,t)) ∧
      PParabolic.IsWeakSolution p (Q ∩ {z | ψ z < U z}) U ∧
      PParabolic.IsWeakSolution p (Q \ tsupport ψ) U ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p Q v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
        ∀ᵐ z ∂volume.restrict Q, U z ≤ v z) ∧
      PParabolic.IsSuperparabolic p Q (fun z => (U z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ Q, (U z : EReal) ≤ v z) ∧
      (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = (U z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z = (U z : EReal)) := by
  have hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val :=
    Wiener.Comparison.continuous_ball_obstacle_construction_exponent hn p hp
  have hConstruction :=
    PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_construction_source hn p hpH R b T a hR hbT ha ψ hψ hcψ hsψ hbψ
  have hMinimality :=
    PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_superparabolic_minimality_source hn p hp R b T a hR hbT ha ψ hψ hcψ hsψ hbψ
  exact Wiener.Comparison.continuous_ball_obstacle_result_of_inputs p R b T a ψ hConstruction hMinimality

end Wiener.Comparison
