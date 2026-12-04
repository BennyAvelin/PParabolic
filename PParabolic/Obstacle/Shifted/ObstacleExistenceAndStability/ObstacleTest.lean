/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolSelected
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.PreContact
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.DirectVI
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.ObstacleCompetitor
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 100000

namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open PParabolic.Obstacle.Internal.Resolutivity.Obstacle
open PParabolic.Existence.Internal.Resolutivity.Obstacle
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology

private local instance (priority := 10000) obstacleTestXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid d
private local instance (priority := 10000) obstacleTestXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_contact_of_direct_vi
    {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    ∀ᵐ y ∂cDataProductMeasure d,
      lim.mu y * (maps.P lim.u y - d.psiExtension y) = 0 := by
  let μ := cDataProductMeasure d
  letI : NormedAddCommGroup d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d
  letI : NormedSpace ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace d
  letI : Module ℝ d.X := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d
  letI : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod
      (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  letI : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  obtain ⟨v, hpsi, _hzero⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_obstacle_competitor d maps sections
  have hfeasible : ∀ᵐ y ∂μ, d.psiExtension y ≤ maps.P v y := by
    filter_upwards [hpsi] with y hy
    rw [← hy]
  have hVI := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_direct_vi
    d maps sections lim ULimit selected v hfeasible
  have hObstacleReaction :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_facts
      d maps sections lim ULimit selected).2.2.2.2.1
  have hReactionBounds :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_facts
      d maps sections lim ULimit selected).2.2.2.2.2
  have hEquation :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_equation
      d maps sections lim ULimit selected).2
  let z : d.X := v - lim.u
  have hEquationAtTest := congrFun hEquation z
  have hMapLinear : maps.P z = maps.P v - maps.P lim.u :=
    @ContinuousLinearMap.map_sub ℝ (inferInstance : Ring ℝ)
      ℝ (inferInstance : Ring ℝ) d.X
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology d)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd d).toAddCommGroup
      (Lp ℝ p.q μ) inferInstance (inferInstance : AddCommGroup (Lp ℝ p.q μ))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule d)
      (inferInstance : Module ℝ (Lp ℝ p.q μ)) (RingHom.id ℝ) maps.P v lim.u
  have hMap :
      (maps.P z : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ]
        fun y => maps.P v y - maps.P lim.u y := by
    filter_upwards [Lp.coeFn_sub (maps.P v) (maps.P lim.u)] with y hy
    have h := congrArg (fun f : Lp ℝ p.q μ => f y) hMapLinear
    exact h.trans hy
  let qTop : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ⊤ μ := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ⊤
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hq : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    qTop.mono_exponent le_top
  have hmu : MemLp (lim.mu : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    (Lp.memLp lim.mu).mono_exponent le_top
  have hPz : MemLp (maps.P z : PParabolic.Space n × ℝ → ℝ) p.q μ :=
    Lp.memLp (maps.P z)
  have hqIntegrable : Integrable
      (fun y => d.q y * maps.P z y) μ := hq.integrable_mul hPz
  have hmuIntegrable : Integrable
      (fun y => lim.mu y * maps.P z y) μ := hmu.integrable_mul hPz
  have hSplit :
      (∫ y, (d.q y + lim.mu y) * maps.P z y ∂μ) =
        (∫ y, d.q y * maps.P z y ∂μ) + ∫ y, lim.mu y * maps.P z y ∂μ := by
    calc
      _ = ∫ y, d.q y * maps.P z y + lim.mu y * maps.P z y ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
      _ = _ := integral_add hqIntegrable hmuIntegrable
  have hResidual : c14RegSolVIResidual d maps.P maps.G lim.u lim.du v =
      ∫ y, lim.mu y * maps.P z y ∂μ := by
    change c14RegSolEquationLhs d maps.G lim.u lim.du z -
        ∫ y, d.q y * maps.P z y ∂μ = ∫ y, lim.mu y * maps.P z y ∂μ
    rw [hEquationAtTest]
    unfold c14RegSolEquationRhs
    rw [hSplit]
    ring
  have hNonpos : (fun y => lim.mu y * maps.P z y) ≤ᵐ[μ] 0 := by
    filter_upwards [hReactionBounds, hObstacleReaction, hpsi, hMap] with y hmuBounds hobs hψ hz
    have hvalue : maps.P z y = d.psiExtension y - maps.P lim.u y := by
      calc
        maps.P z y = maps.P v y - maps.P lim.u y := hz
        _ = d.psiExtension y - maps.P lim.u y :=
          congrArg (fun x : ℝ => x - maps.P lim.u y) hψ
    calc
      lim.mu y * maps.P z y =
          lim.mu y * (d.psiExtension y - maps.P lim.u y) := congrArg
            (fun x : ℝ => lim.mu y * x) hvalue
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmuBounds.1 (sub_nonpos.mpr hobs)
  have hIntegralLe : (∫ y, lim.mu y * maps.P z y ∂μ) ≤ 0 :=
    by
      simpa using integral_mono_ae hmuIntegrable
        (integrable_zero (PParabolic.Space n × ℝ) ℝ μ) hNonpos
  have hIntegralGe : 0 ≤ ∫ y, lim.mu y * maps.P z y ∂μ := by
    rw [← hResidual]
    exact hVI
  have hIntegralZero : (∫ y, lim.mu y * maps.P z y ∂μ) = 0 :=
    le_antisymm hIntegralLe hIntegralGe
  have hGapMap :
      (maps.P z : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ]
        fun y => d.psiExtension y - maps.P lim.u y := by
    filter_upwards [hMap, hpsi] with y hz hψ
    calc
      maps.P z y = maps.P v y - maps.P lim.u y := hz
      _ = d.psiExtension y - maps.P lim.u y :=
        congrArg (fun x : ℝ => x - maps.P lim.u y) hψ
  have hContactAE :
      (fun y => lim.mu y * (maps.P lim.u y - d.psiExtension y)) =ᵐ[μ]
        fun y => -(lim.mu y * maps.P z y) := by
    filter_upwards [hGapMap] with y hy
    have hgap : maps.P lim.u y - d.psiExtension y = -(maps.P z y) := by
      calc
        maps.P lim.u y - d.psiExtension y =
            -(d.psiExtension y - maps.P lim.u y) := by ring
        _ = -(maps.P z y) := congrArg (fun x : ℝ => -x) hy.symm
    calc
      lim.mu y * (maps.P lim.u y - d.psiExtension y) =
          lim.mu y * (-(maps.P z y)) := congrArg (fun x : ℝ => lim.mu y * x) hgap
      _ = -(lim.mu y * maps.P z y) := by ring
  have hContactIntegrable : Integrable
      (fun y => lim.mu y * (maps.P lim.u y - d.psiExtension y)) μ :=
    hmuIntegrable.neg.congr hContactAE.symm
  have hContactNonneg :
      0 ≤ᵐ[μ] fun y => lim.mu y * (maps.P lim.u y - d.psiExtension y) := by
    filter_upwards [hReactionBounds, hObstacleReaction] with y hmuBounds hobs
    exact mul_nonneg hmuBounds.1 (sub_nonneg.mpr hobs)
  have hContactIntegral :
      (∫ y, lim.mu y * (maps.P lim.u y - d.psiExtension y) ∂μ) = 0 := by
    calc
      _ = ∫ y, -(lim.mu y * maps.P z y) ∂μ := integral_congr_ae hContactAE
      _ = -(∫ y, lim.mu y * maps.P z y ∂μ) := integral_neg _
      _ = 0 := by rw [hIntegralZero]; simp
  exact (integral_eq_zero_iff_of_nonneg_ae hContactNonneg hContactIntegrable).mp hContactIntegral

end Wiener.Resolutivity.Obstacle
end
