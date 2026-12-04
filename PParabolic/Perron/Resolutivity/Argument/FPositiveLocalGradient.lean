/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveConstruction
import PParabolic.Perron.Resolutivity.Argument.FPositiveEnergy
import PParabolic.Regularity.Continuity.Argument.LocalGradientConvergence
import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.LowSetIterationWithTrace
import PParabolic.Equation.Weak.Basic.Integrability
import Mathlib.Tactic
import PParabolic.Obstacle.Reduction.BoundedReduction
import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
import PParabolic.Supersolutions.LocalRestriction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Set Filter Topology
open Wiener.LocalEnergy.Weak
open scoped ENNReal

private theorem positive_raw_energy_mono {n : ℕ} {p : PParabolic.Exponent}
    {Q U : Set (PParabolic.Space n × ℝ)} (hUQ : U ⊆ Q)
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v g) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v g := by
  refine ⟨he.1.mono_measure (Measure.restrict_mono hUQ le_rfl),
    he.2.1.mono_measure (Measure.restrict_mono hUQ le_rfl), ?_⟩
  intro D hD hc a b hab hsub
  exact he.2.2 D hD hc a b hab (hsub.trans hUQ)

private theorem positive_local_and_equation_from_c30 {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H) :
    PParabolic.Perron.Internal.Resolutivity.Argument.positiveLocalGradientBody d Θ W c.minusH c.ψ D.gradient H ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitEquationBody d Θ D c H := by
  have hΘsub : Θ ⊆ d.Q := subset_closure.trans hΘQ
  have hμ : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d = volume.restrict d.Q :=
    (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm
  have transfer {E : Type} [NormedAddCommGroup E] {f : PParabolic.Space n × ℝ → E}
      {r : ℝ≥0∞} (hf : MemLp f r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
      MemLp f r (volume.restrict d.Q) :=
    Eq.mp (congrArg (fun ν : Measure (PParabolic.Space n × ℝ) => MemLp f r ν) hμ) hf
  have hbounds : PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds d W Cen := by
    rw [hW]
    exact (PParabolic.Perron.Internal.Resolutivity.Argument.b1_obstacle_source d Cen Cst F R h30).1
  have hfinite : ∀ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p d.Q
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j)
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j) := by
    intro j
    exact PParabolic.Perron.Internal.Resolutivity.Argument.source_energy_neg_hasEnergyOnOpen d _
      (hbounds c.minusH (c.ψ j) (-D.gradient)).1
  have henergy := positive_raw_energy_mono hΘsub
    (PParabolic.Perron.Internal.Resolutivity.Argument.source_bochner_hasEnergyOnOpen d H hH.1)
  have hp : 1 ≤ p.q := Fact.out
  have hpTop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have htTop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hv := transfer (hH.2.2.1 p.q hp hpTop).1
  have hv₂ := transfer (hH.2.2.1 2 htwo htTop).1
  have hvk (j : ℕ) := transfer ((hH.2.2.1 p.q hp hpTop).2 j)
  have hvk₂ (j : ℕ) := transfer ((hH.2.2.1 2 htwo htTop).2 j)
  have hg (j : ℕ) := transfer (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j))
  obtain ⟨B, hB, _, hbound⟩ := hH.2.2.2.2
  have hgbound (j : ℕ) : ‖(hg j).toLp _‖ ≤ B := by
    have he : ‖(hg j).toLp _‖ = ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg ENNReal.toReal (congrArg
        (fun ν : Measure (PParabolic.Space n × ℝ) =>
          eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j) p.q ν) hμ.symm)
    exact he.trans_le (hbound j)
  have hlim (r : ℝ≥0∞) (hr : 1 ≤ r) (hrTop : r ≠ ∞) :
      Tendsto (fun j => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)
          r (volume.restrict d.Q)) atTop (𝓝 0) :=
    Eq.mp (congrArg (fun ν : Measure (PParabolic.Space n × ℝ) => Tendsto
      (fun j => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z)
          r ν) atTop (𝓝 0)) hμ) (hH.2.2.2.1 r hr hrTop)
  have hplateau := (PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_plateau_from_c30 hn d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW).2.2
  have hweak : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ φ : PParabolic.Analysis.smoothTestSubmodule Θ, tsupport φ.val ⊆ K →
      Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
          (volume.restrict Θ) ∧
      Integrable (fun z => c.h * φ.val z) (volume.restrict Θ) ∧
      (∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z) -
          PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        ∫ z in Θ, c.h * φ.val z := by
    intro K hK hKΘ
    obtain ⟨N, hN⟩ := hplateau K hK hKΘ
    refine ⟨N, ?_⟩
    intro j hj φ hφ
    have hφint : Integrable (fun z => c.h * φ.val z) volume :=
      (φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1).const_mul c.h
    exact ⟨(hN j hj φ hφ).1, hφint.integrableOn, (hN j hj φ hφ).2⟩
  obtain ⟨G, hG, hlocal, heq⟩ := PParabolic.Regularity.Internal.Resolutivity.Argument.local_gradient_convergence_of_shifted_equations hn p
    hΘ hΘsub D.gradient (fun _ => c.h)
    (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j)
    (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j)
    (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H) hfinite (transfer (Lp.memLp D.gradient))
    (memLp_top_const c.h) hv hv₂ hvk hvk₂ hg B hB hgbound
    (hlim p.q hp hpTop) (hlim 2 htwo htTop) hweak
  have hident := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_source_gradient_unique hΘ hG henergy
  refine ⟨?_, henergy, ?_⟩
  · intro K hK hKΘ
    have heq := ae_mono (Measure.restrict_mono hKΘ le_rfl) hident
    have hnorm (j : ℕ) :
        eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z - G z)
            p.q (volume.restrict K) =
        eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient j z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z)
            p.q (volume.restrict K) := by
      apply eLpNorm_congr_ae
      filter_upwards [heq] with z hz
      rw [hz]
    exact (hlocal K hK hKΘ).2.congr hnorm

  · intro φ
    have hvθ := hv.mono_measure (Measure.restrict_mono hΘsub le_rfl)
    have haθ := (transfer (Lp.memLp D.gradient)).mono_measure
      (Measure.restrict_mono hΘsub le_rfl)
    have hgθ := (transfer (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H))).mono_measure
      (Measure.restrict_mono hΘsub le_rfl)
    let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hdt := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q volume).restrict Θ
    have hdx := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q volume).restrict Θ
    have htime := hvθ.neg.integrable_mul hdt
    have hflux := (PParabolic.Equation.Internal.integrable_pFlux_inner p (haθ.add hgθ) hdx).sub
      (PParabolic.Equation.Internal.integrable_pFlux_inner p haθ hdx)
    have hflux' : Integrable (fun z =>
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z) - PParabolic.Equation.pFlux p (D.gradient z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict Θ) := by
      apply hflux.congr
      exact ae_of_all _ fun z => (inner_sub_left _ _ _).symm
    refine ⟨htime.add hflux', ?_⟩
    calc
      (∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z) - PParabolic.Equation.pFlux p (D.gradient z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        ∫ z in Θ, -PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue H z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (D.gradient z + G z) - PParabolic.Equation.pFlux p (D.gradient z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
              apply integral_congr_ae
              filter_upwards [hident] with z hz
              rw [hz]
      _ = ∫ z in Θ, c.h * φ.val z := (heq φ).2.2

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_local_gradient_from_c30 {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H) :
    PParabolic.Perron.Internal.Resolutivity.Argument.positiveLocalGradientBody d Θ W c.minusH c.ψ D.gradient H :=
  (Wiener.Resolutivity.Argument.positive_local_and_equation_from_c30 hn d Θ hΘ hΘb hΘQ D hD c hc Cen Cst F R h30 W hW H hH).1

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_limit_equation_from_c30 {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H) :
    PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitEquationBody d Θ D c H :=
  (Wiener.Resolutivity.Argument.positive_local_and_equation_from_c30 hn d Θ hΘ hΘb hΘQ D hD c hc Cen Cst F R h30 W hW H hH).2

end Wiener.Resolutivity.Argument
end
