/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.Equation.Weak.LocalSobolevCoherence
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.TerminalTruncation

import PParabolic.Obstacle.Reduction.EnergyTestRegularization

/-! # Truncated obstacle energy

This module bounds the terminal truncation energy by the height of the obstacle
and the mass of its Riesz measure.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.GeneralReference

/-- (arXiv:2610.26466v1, `subsec:capacity-foundations`) (manuscript, `subsec:penalization`): retain the fixed obstacle,
gradient, and regularizations from
`PParabolic.GeneralReference.obstacle_energy_test_regularization`, then pass their common source
bound to the terminal-energy limit. For each positive truncation level and almost every terminal
time after b, the terminal energy is bounded by the product of a and the Riesz mass of the
obstacle support. -/
theorem obstacle_truncated_energy
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    let U : Set (Space n × ℝ) := GeneralReference.continuation D b
    let K : Set (Space n × ℝ) := tsupport ψ.function
    let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
    ∃ a : ℝ, 0 ≤ a ∧ (∀ y, ψ.function y ≤ a) ∧
      ∃ u : Space n × ℝ → ℝ, ∃ G : Space n × ℝ → HilbertVec n,
        (∀ z : U, (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
        IsWeakSupersolution p U u ∧
        (∀ z : U, 0 ≤ u z.val ∧ u z.val ≤ a) ∧
        (∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ N : Set (Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
            (∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
              max (u (x, t) - ε) 0 = 0) ∧
            ∀ T : ℝ, b < T →
              ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
                MemLp w p.q (volume.restrict (Ioo b T)) ∧
                ∀ᵐ t ∂volume.restrict (Ioo b T),
                  ((w t).val.fst : Space n → ℝ) =ᵐ[
                    FunctionSpaces.spatialMeasure D.carrier]
                    fun x => max (u (x, t) - ε) 0) ∧
        Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        (∀ φ : Analysis.smoothTestSubmodule U,
          Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
            (volume.restrict U) ∧
          (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ) ∧
        μ.support ⊆ {z : U | z.val ∈ K} ∧
        μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
        μ (Subtype.val ⁻¹' K) < ⊤ ∧
        (∀ ε : ℝ, 0 < ε → ∀ᵐ T ∂volume.restrict (Ioi b),
          ∃ (C : Set (Space n × ℝ))
            (φ : ℕ → Analysis.smoothTestSubmodule U),
            IsCompact C ∧ C ⊆ U ∧
            (∀ j, tsupport (φ j).val ⊆ C) ∧
            (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ a) ∧
            (∀ j,
              0 ≤ ∫ z : U, (φ j).val z.val ∂μ ∧
              (∫ z : U, (φ j).val z.val ∂μ) ≤
                a * (μ (Subtype.val ⁻¹' K)).toReal) ∧
            (∀ᵐ t ∂volume.restrict (Ioo b T),
              FunctionSpaces.HasWeakGradientOn D.carrier
                (fun x => max (u (x, t) - ε) 0)
                (fun x i => if ε < u (x, t) then G (x, t) i else 0)) ∧
            Filter.Tendsto (fun j => ∫ z in U,
              Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
              Filter.atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G))) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᵐ T ∂volume.restrict (Ioi b),
          PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G ≤
            a * (μ (Subtype.val ⁻¹' K)).toReal) := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let K : Set (Space n × ℝ) := tsupport ψ.function
  let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
  obtain ⟨a, ha, hψa, u, G, hucoe, hweak, hbound, hinitial, htrunc,
      hgradient, hidentity, hsupport, hmass, hfinite, hregularization⟩ :=
    PParabolic.GeneralReference.obstacle_energy_test_regularization hn p hp D b ψ
  refine ⟨a, ha, hψa, u, G, hucoe, hweak, hbound, hinitial, htrunc,
    hgradient, hidentity, hsupport, hmass, hfinite, hregularization, ?_⟩
  intro ε hε
  filter_upwards [hregularization ε hε] with T hT
  obtain ⟨C, φ, _hCcompact, _hCU, _hsupport, _hcap, hpairBound,
    _hgradient, hlimit⟩ := hT
  let B : ℝ := a * (μ (Subtype.val ⁻¹' K)).toReal
  have hpair (j : ℕ) :
      (∫ z in U,
        Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z) ≤ B := by
    calc
      (∫ z in U,
          Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z) =
          ∫ z : U, (φ j).val z.val ∂μ := (hidentity (φ j)).2
      _ ≤ B := by
        dsimp [B]
        exact (hpairBound j).2
  have henergy : PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G ∈ Set.Iic B :=
    isClosed_Iic.mem_of_tendsto hlimit (Filter.Eventually.of_forall hpair)
  change PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G ≤
    a * (μ (Subtype.val ⁻¹' K)).toReal
  simpa [B] using henergy


end PParabolic.GeneralReference
