/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.PairInjective
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.BoundedDualJointPairing
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.DualDistribution
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem cData_rgu2_time_inclusion_ae_eq
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : Fin 2 → d.X) (U : Fin 2 → ℝ → d.H)
    (hRep : ∀ i : Fin 2, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) d.T, U 0 t = U 1 t) :
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 0) :
      ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 1) :
      ℝ → d.H) := by
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Icc (0 : ℝ) d.T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨le_of_lt ht.1, ht.2.le⟩
  have hU : U 0 =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] U 1 := by
    filter_upwards [htime] with t ht
    exact hPath t ht
  filter_upwards [hRep 0, hU, hRep 1] with t h0 h01 h1
  exact h0.symm.trans (h01.trans h1)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu2_du_equal
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : Fin 2 → ℝ → d.H)
    (hC14 : ∀ i : Fin 2,
      ContinuousOn (U i) (Set.Icc 0 d.T) ∧ U i 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du i t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u i) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu i y ∧ mu i y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ w : d.X,
        (∫ t, du i t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y)) (G w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (d.q y + mu i y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu i y * (P (u i) y - d.psiExtension y) = 0))
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) d.T, U 0 t = U 1 t) :
    du 0 = du 1 := by
  have _hP := hP
  have _hG := hG
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let hRep : ∀ i : Fin 2, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t :=
    fun i => (hC14 i).2.2.1
  have hInclusion := Wiener.Resolutivity.Obstacle.cData_rgu2_time_inclusion_ae_eq d u U hRep hPath
  have hIntegralTest : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t in Set.Ioo 0 d.T, φ t * (du 0).val t w) =
        ∫ t in Set.Ioo 0 d.T, φ t * (du 1).val t w := by
    intro w φ hφ hc hs
    have hWeak0 := (hC14 0).2.2.2.1 w φ hφ hc hs
    have hWeak1 := (hC14 1).2.2.2.1 w φ hφ hc hs
    have hRhs : (fun t => inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 0) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] fun t => inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 1) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t := by
      filter_upwards [hInclusion] with t ht
      exact congrArg (fun z : d.H =>
        inner ℝ z (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t) ht
    have hRhsIntegral :
        (∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 0) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 1) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := integral_congr_ae hRhs
    have hTimeIntegral :
        (∫ t, (du 0).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ t, (du 1).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
      calc
        _ = -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 0) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := hWeak0
        _ = -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 1) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := congrArg Neg.neg hRhsIntegral
        _ = _ := hWeak1.symm
    simpa only [PParabolic.FunctionSpaces.timeMeasure, mul_comm] using hTimeIntegral
  have hInt0 : IntegrableOn (fun t : ℝ => (du 0).val t)
      (Set.Ioo 0 d.T) volume := by
    have h := (Lp.memLp (du 0)).integrable p.dual.q_one_lt.le
    simpa only [IntegrableOn, PParabolic.FunctionSpaces.timeMeasure] using h
  have hInt1 : IntegrableOn (fun t : ℝ => (du 1).val t)
      (Set.Ioo 0 d.T) volume := by
    have h := (Lp.memLp (du 1)).integrable p.dual.q_one_lt.le
    simpa only [IntegrableOn, PParabolic.FunctionSpaces.timeMeasure] using h
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _rgu2GraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _rgu2GraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  have hDualAE := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dual_profiles_ae_eq_of_time_tests
    (fun t => (du 0).val t) (fun t => (du 1).val t) hInt0 hInt1 hIntegralTest
  exact Lp.ext hDualAE

private theorem rgu2_adjoint_profile_eq_of_source_section
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D)
    (g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (F : ℝ → PParabolic.FunctionSpaces.ValueLp d.D)
    (R : d.XStar)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T g R)
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] fun x => g (x,t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (F t) = R.val t := by
  let _rgu2GraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _rgu2GraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  filter_upwards [hpair, hsec] with t hpairt hsect
  apply ContinuousLinearMap.ext
  intro v
  calc
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (F t) v = inner ℝ (F t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) :=
      (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)).2.2.2.2 (F t) v
    _ = ∫ x, (F t : PParabolic.Space n → ℝ) x *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Real.inner_apply]
    _ = ∫ x, g (x,t) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure d.D :=
      integral_congr_ae (hsect.mono fun x hx =>
        congrArg (fun z : ℝ => z *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) hx)
    _ = R.val t v := (hpairt v).symm

private theorem rgu2_reaction_equal_of_source_pairings
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (g0 g1 : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hProductPair : ∀ w : d.X,
      (∫ y, g0 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, g1 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    g0 = g1 := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let hG0 := PParabolic.Existence.Internal.source_A6_dual_from_bounded d.dimension_pos p hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos g0
  let hG1 := PParabolic.Existence.Internal.source_A6_dual_from_bounded d.dimension_pos p hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos g1
  let R0 : d.XStar := Classical.choose hG0
  let R1 : d.XStar := Classical.choose hG1
  have hR0 : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T g0 R0 :=
    (Classical.choose_spec hG0).1
  have hR1 : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T g1 R1 :=
    (Classical.choose_spec hG1).1
  have hRpair : ∀ w : d.X,
      (∫ t, R0.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ t, R1.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    intro w
    calc
      _ = ∫ y, g0 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_a6_joint_pairing d P hP g0 R0 hR0 w
      _ = ∫ y, g1 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hProductPair w
      _ = _ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_a6_joint_pairing
        d P hP g1 R1 hR1 w).symm
  have hR : R0 = R1 :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeDual_pairing_injective d R0 R1 hRpair
  let hSections0 := PParabolic.Existence.Internal.source_A6_spatial_sections d.dimension_pos p hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos g0
  let hSections1 := PParabolic.Existence.Internal.source_A6_spatial_sections d.dimension_pos p hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos g1
  let F0 : ℝ → PParabolic.FunctionSpaces.ValueLp d.D := Classical.choose hSections0
  let F1 : ℝ → PParabolic.FunctionSpaces.ValueLp d.D := Classical.choose hSections1
  have hF0 := Classical.choose_spec hSections0
  have hF1 := Classical.choose_spec hSections1
  have hF0sec := hF0.2.1
  have hF1sec := hF1.2.1
  have hRae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, R0.val t = R1.val t :=
    Lp.ext_iff.mp hR
  have hAdj0 := rgu2_adjoint_profile_eq_of_source_section d hD g0 F0 R0 hR0 hF0sec
  have hAdj1 := rgu2_adjoint_profile_eq_of_source_section d hD g1 F1 R1 hR1 hF1sec
  have hAdjInjective : Function.Injective (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint_injective p hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)
  have hFae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, F0 t = F1 t := by
    filter_upwards [hRae, hAdj0, hAdj1] with t hRt h0 h1
    have hAdj : PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (F0 t) = PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (F1 t) := by
      calc
        _ = R0.val t := h0
        _ = R1.val t := hRt
        _ = _ := h1.symm
    exact hAdjInjective hAdj
  have hSectionAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, g0 (x,t) = g1 (x,t) := by
    filter_upwards [hFae, hF0sec, hF1sec] with t hFt hsec0 hsec1
    filter_upwards [hsec0, hsec1] with x hx0 hx1
    calc
      g0 (x,t) = (F0 t : PParabolic.Space n → ℝ) x := hx0.symm
      _ = (F1 t : PParabolic.Space n → ℝ) x := congrArg (fun f : PParabolic.FunctionSpaces.ValueLp d.D => f x) hFt
      _ = g1 (x,t) := hx1
  let _ : SFinite (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change SFinite (volume.restrict d.D)
    infer_instance
  let _ : SFinite (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change SFinite (volume.restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  let hEqMeas : MeasurableSet {y : PParabolic.Space n × ℝ | g0 y = g1 y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable g0).measurable
      (Lp.stronglyMeasurable g1).measurable
  exact Lp.ext ((Measure.ae_prod_iff_ae_ae hEqMeas).mpr
    ((Measure.ae_ae_comm hEqMeas).mpr hSectionAE))

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu2_mu_equal
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : Fin 2 → ℝ → d.H)
    (hC14 : ∀ i : Fin 2,
      ContinuousOn (U i) (Set.Icc 0 d.T) ∧ U i 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du i t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u i) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu i y ∧ mu i y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ w : d.X,
        (∫ t, du i t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y)) (G w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (d.q y + mu i y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu i y * (P (u i) y - d.psiExtension y) = 0))
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) d.T, U 0 t = U 1 t) :
    mu 0 = mu 1 := by
  have _hG := hG
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let hRep : ∀ i : Fin 2, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (u i) t :=
    fun i => (hC14 i).2.2.1
  have hInc := Wiener.Resolutivity.Obstacle.cData_rgu2_time_inclusion_ae_eq d u U hRep hPath
  have huLp : PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (u 0) =
      PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (u 1) := by
    apply Lp.ext
    exact hInc
  have hu : u 0 = u 1 := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_injective p hD d.T huLp
  have hdu : du 0 = du 1 :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu2_du_equal d P G hP hG u du mu U hC14 hPath
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q :=
    p.holder_conjugate.symm
  have hqtop : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hqmem : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hqtop.mono_exponent le_top
  have hmu0mem : MemLp (fun y => mu 0 y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (Lp.memLp (mu 0)).mono_exponent le_top
  have hmu1mem : MemLp (fun y => mu 1 y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (Lp.memLp (mu 1)).mono_exponent le_top
  have hqint (w : d.X) : Integrable (fun y => d.q y * P w y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hqmem.integrable_mul (Lp.memLp (P w))
  have hmu0int (w : d.X) : Integrable (fun y => mu 0 y * P w y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hmu0mem.integrable_mul (Lp.memLp (P w))
  have hmu1int (w : d.X) : Integrable (fun y => mu 1 y * P w y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hmu1mem.integrable_mul (Lp.memLp (P w))
  have hsplit0 (w : d.X) :
      (∫ y, (d.q y + mu 0 y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, mu 0 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    calc
      _ = ∫ y, (d.q y * P w y + mu 0 y * P w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := integral_add (hqint w) (hmu0int w)
  have hsplit1 (w : d.X) :
      (∫ y, (d.q y + mu 1 y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, mu 1 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    calc
      _ = ∫ y, (d.q y * P w y + mu 1 y * P w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := integral_add (hqint w) (hmu1int w)
  have hProductPair : ∀ w : d.X,
      (∫ y, mu 0 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, mu 1 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro w
    have hEq0 := (hC14 0).2.2.2.2.2.2.1 w
    have hEq1 := (hC14 1).2.2.2.2.2.2.1 w
    have hduAE : (fun t : ℝ => (du 0).val t) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        fun t => (du 1).val t := Lp.ext_iff.mp hdu
    have htime :
        (∫ t, du 0 t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ t, du 1 t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
      apply integral_congr_ae
      filter_upwards [hduAE] with t ht
      exact congrArg (fun f : d.V →L[ℝ] ℝ => f (w.val t)) ht
    have hGMap : G (u 0) = G (u 1) := congrArg G hu
    have hGAE : (G (u 0) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        G (u 1) := Lp.ext_iff.mp hGMap
    have hflux :
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y))
          (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 1) y))
          (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      apply integral_congr_ae
      filter_upwards [hGAE] with y hy
      exact congrArg (fun z : PParabolic.HilbertVec n =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) (G w y)) hy
    have hLhs :
        (∫ t, du 0 t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y))
            (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        (∫ t, du 1 t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 1) y))
            (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      calc
        _ = (∫ t, du 1 t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
            ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y))
              (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := congrArg
                (fun z : ℝ => z +
                  ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y))
                    (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) htime
        _ = _ := congrArg
          (fun z : ℝ => (∫ t, du 1 t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z) hflux
    have hRhs := ((hEq0.symm).trans (hLhs.trans hEq1))
    have hDifference0 :
        ∫ y, mu 0 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          (∫ y, (d.q y + mu 0 y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
            ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      calc
        _ = ((∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
            ∫ y, mu 0 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
              ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by ring
        _ = _ := congrArg (fun z : ℝ => z -
          ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) (hsplit0 w).symm
        _ = _ := by ring
    have hDifference1 :
        (∫ y, (d.q y + mu 1 y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
          ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
            ∫ y, mu 1 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      calc
        _ = ((∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
            ∫ y, mu 1 y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
              ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
          congrArg (fun z : ℝ => z -
            ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) (hsplit1 w)
        _ = _ := by ring
    calc
      _ = _ := hDifference0
      _ = _ := congrArg (fun z : ℝ => z -
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hRhs
      _ = _ := hDifference1
  exact Wiener.Resolutivity.Obstacle.rgu2_reaction_equal_of_source_pairings d P hP (mu 0) (mu 1) hProductPair

end Wiener.Resolutivity.Obstacle
end
