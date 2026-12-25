/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction

import PParabolic.Obstacle.Penalty.ClippedPaths
import PParabolic.Obstacle.Penalty.SmoothTranslations
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual

/-! Penalty representatives satisfy the raw forced weak equation with the unclipped residual on finite cylinders. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Obstacle.Penalty

/-- In dimension at least two and for p > 2, take a bounded nonnegative penalty family for a
measurable continuous nonnegative bounded obstacle with the prescribed finite-horizon paths and
raw gradients. Its value and gradient satisfy the raw forced equation with source `(j + 1) * (ψ
- u j)₊` on that horizon (forthcoming revision of arXiv:2610.26466, `eq:penalty`). -/
theorem isRawForcedWeakSolution_of_penalty {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψcont : Continuous ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioi b)
    (hpE : PParabolic.IsEnergyExponent n p)
    (paths : ∀ _j T, b < T → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hpathUnique : ∀ j T (hT : b < T) v,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpE hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) v →
      v = paths j T hT)
    (huBounds : ∀ j y, 0 ≤ u j y ∧ u j y ≤ a)
    (hsections : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t)
    (henergy : ∀ j T (_hT : b < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j))
    (j : ℕ) (T : ℝ) (hT : b < T) :
    PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
      D.carrier b T (u j) (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u j y) 0) (G j) := by
  classical
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ
  have hclip := PParabolic.Obstacle.Penalty.clipped_penalty_paths_bounds hn p
    (Or.inr hp2) D b a ha ψ hψm hψbounds hψcompact hψsupport
  obtain ⟨_, hclip⟩ := hclip
  obtain ⟨Q, hQdata, _hQunique⟩ := hclip j T hT
  rcases hQdata with ⟨hQsolution, ⟨z, d, U, J, hw, hrep, _hidentity, hQbounds, _hQjoint⟩⟩
  have hQorder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ (Q.interior t : PParabolic.Space n → ℝ) x := by
    filter_upwards with t
    have ht := hQbounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [ht] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,
      PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx.1
  have hwActual : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
      D.geometry.1 D.geometry.2.2.1 hpE (fun x t s => N * max (ψ (x, (t : ℝ)) - s) 0)
      Q z d := by
    rcases hw with ⟨hz, hd, hvalue, hderiv, heq⟩
    refine ⟨hz, hd, hvalue, hderiv, ?_⟩
    filter_upwards [heq, hQorder] with t ht htpos
    intro v
    change d t v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) = _
    calc
      _ = ∫ x, g x t (Q.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := ht v
      _ = ∫ x, N * max (ψ (x, (t : ℝ)) - (Q.interior t x : ℝ)) 0 *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
        apply integral_congr_ae
        filter_upwards [htpos] with x hx
        simp [g, N, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
          max_eq_left hx]
  have hQactual : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 hpE hT 0
      (fun x t s => N * max (ψ (x, (t : ℝ)) - s) 0) Q := by
    exact ⟨hQsolution.1, z, d, hwActual⟩
  have hQpath : Q = paths j T hT := hpathUnique j T hT Q hQactual
  have hreaction := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
    (D := D.carrier) (b := b) (T := T) (j + 1) a ha ψ hψcont hψbounds
  obtain ⟨A, Jraw, hrawEnergy, hshare, hreactionLp, _hpositive⟩ :=
    hw.exists_forced_raw_joint_equation (p := p) (D := D.carrier)
      (hp := hpE)
      hT hreaction
  let fA : PParabolic.Space n × ℝ → ℝ := fun y => N * max (ψ y - A y) 0
  let fU : PParabolic.Space n × ℝ → ℝ := fun y => N * max (ψ y - u j y) 0
  have hAUsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => u j (x, t.val)) := by
    filter_upwards [hshare, hsections j T hT] with t hA hU
    filter_upwards [hA.1, hU] with x hx hy
    rw [hQpath] at hx
    exact hx.trans hy.symm
  have hAUsectionsRaw : ∀ᵐ t ∂volume.restrict (Set.Ioo b T),
      (fun x => A (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => u j (x, t)) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).1 hAUsections
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν : Measure ℝ := volume.restrict (Set.Ioo b T)
  let hAmeas := hrawEnergy.value_memLp.aestronglyMeasurable
  let hUmeas := (henergy j T hT).value_memLp.aestronglyMeasurable
  have hmksections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      hAmeas.mk A (x, t) = hUmeas.mk (u j) (x, t) := by
    filter_upwards [hAUsectionsRaw,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hAmeas.ae_eq_mk,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUmeas.ae_eq_mk]
      with t hAU hAmk hUmk
    filter_upwards [hAU, hAmk, hUmk] with x hAUx hAmkx hUmkx
    exact hAmkx.symm.trans (hAUx.trans hUmkx)
  have hmk : hAmeas.mk A =ᵐ[μ.prod ν] hUmeas.mk (u j) := by
    have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
        hAmeas.mk A y = hUmeas.mk (u j) y} :=
      measurableSet_eq_fun hAmeas.stronglyMeasurable_mk.measurable
        hUmeas.stronglyMeasurable_mk.measurable
    exact (Measure.ae_prod_iff_ae_ae hset).2
      ((Measure.ae_ae_comm hset).mpr hmksections)
  have hAUraw : A =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
      u j := by
    change A =ᵐ[μ.prod ν] u j
    exact hAmeas.ae_eq_mk.trans (hmk.trans hUmeas.ae_eq_mk.symm)
  have hAUst : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      A (y.1, y.2.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T]
      (fun y => u j (y.1, y.2.val)) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := b) (T := T) (P := fun y => A y = u j y)).2 hAUraw
  have hAorder : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T,
      0 ≤ A (y.1, y.2.val) ∧ A (y.1, y.2.val) ≤ a := by
    filter_upwards [hAUst] with y hy
    rw [hy]
    exact huBounds j (y.1, y.2.val)
  have hclipEq : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      g y.1 y.2 (A (y.1, y.2.val))) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T]
      (fun y => fA (y.1, y.2.val)) := by
    filter_upwards [hAorder] with y hy
    simp [fA, g, N, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
      max_eq_left hy.1]
  have hfull := hwActual.toFullEnergyWitness
    hpE
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p D.geometry.1 :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
      D.geometry.1 D.geometry.2.2.1
      hpE
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        g y.1 y.2 (A (y.1, y.2.val))) Z d := by
    rcases hwActual with ⟨_, _, hvalue, hderiv, heq⟩
    filter_upwards [heq, hshare, hQorder] with t ht hs hQnonneg
    intro v
    change d t v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) = _
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hs.1, hQnonneg] with x hx hQx
    rw [hx]
    simp [g, N, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
      max_eq_left hQx]
  have hrawA (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b T)) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A Jraw φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) =
        ∫ y, fA y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
    have hsigned := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation
      hn p D.geometry.1 D.geometry.2.2.1
      hpE hT Q Z d hfull
      (fun y => g y.1 y.2 (A (y.1, y.2.val))) (hreactionLp ⊤)
      heq A Jraw hrawEnergy hshare φ
    calc
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A Jraw φ.val
            (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
          D.carrier b T _).symm
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          fA (y.1, y.2.val) * φ.val (y.1, y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
        calc
          _ = ∫ y, g y.1 y.2 (A (y.1, y.2.val)) * φ.val (y.1, y.2.val)
                ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := hsigned
          _ = _ := by
            apply integral_congr_ae
            filter_upwards [hclipEq] with y hy
            rw [hy]
      _ = _ := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
        D.carrier b T (fun y => fA y * φ.val y)
  have hGuniq := PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique
    p D.geometry.1 D.geometry.1 (u j) (G j) Jraw (henergy j T hT)
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      hrawEnergy hAUraw Filter.EventuallyEq.rfl)
  have hJrawG : Jraw =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
      G j := by
    simpa only [Set.inter_self, min_self, max_self] using hGuniq.1.symm
  have hrawAG (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b T)) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A (G j) φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) =
        ∫ y, fA y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
    have hweak : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A Jraw φ.val =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A (G j) φ.val := by
      filter_upwards [hJrawG] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    rw [← integral_congr_ae hweak]
    exact hrawA φ
  have henergyA : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T
      A (G j) := by
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      hrawEnergy Filter.EventuallyEq.rfl hJrawG
  have hlocalA := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy henergyA
  have hsourceEq : fA =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T] fU := by
    filter_upwards [(PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := b) (T := T)
      (P := fun y => A y = u j y)).1 hAUst] with y hy
    simp [fA, fU, hy]
  exact (PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation.congr_ae_value_source_and_energy D.geometry.1 hT
    hlocalA (fun φ => hrawAG φ) hAUraw hsourceEq).1

end PParabolic.Obstacle.Penalty
