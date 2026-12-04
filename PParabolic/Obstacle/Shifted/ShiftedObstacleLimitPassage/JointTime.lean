/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.JointTest
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.TimeIdentity
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.TimeProduct
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Equation.Weak.Basic.Integrability
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution Dirichlet
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29JointTimeDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29JointTimeDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29JointTimeDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29JointTimeXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29JointTimeDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29JointTimeXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29JointTimeDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29JointTimeDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

private def c29JTPathBody {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) : Prop :=
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b),
    ∃ Q : ℝ → PParabolic.FunctionSpaces.ValueLp D, ContDiff ℝ 1 Q ∧
      (∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) ∧
      ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)

private theorem c29JT_path_zero {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) (T : ℝ) : c29JTPathBody D 0 T :=
  Eq.mp (congrArg (c29JTPathBody D 0) (_root_.zero_add T))
    (show c29JTPathBody D 0 (0 + T) from
      @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 n D hDb 0 T)

private theorem c29JT_integral (T : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂PParabolic.FunctionSpaces.timeMeasure T) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  change (∫ t in Ioo (0 : ℝ) T, f t) = _
  exact (integral_subtype_comap measurableSet_Ioo f).symm

private theorem c29JT_zero_endpoints
    {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo 0 T)) (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hQ : ∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) :
    Q 0 = 0 ∧ Q T = 0 := by
  have hzero (t : ℝ) (ht : t = 0 ∨ t = T) (x : PParabolic.Space n) : φ.val (x,t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have htime := (φ.property.2.2 hm).2
    rcases ht with ht | ht
    · linarith only [ht,htime.1]
    · linarith only [ht,htime.2]
  constructor
  · apply Lp.ext
    filter_upwards [hQ 0,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    exact hx.trans ((hzero 0 (Or.inl rfl) x).trans hz.symm)
  · apply Lp.ext
    filter_upwards [hQ T,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    exact hx.trans ((hzero T (Or.inr rfl) x).trans hz.symm)

private theorem c29JT_real_time_pair {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (T : ℝ) (f : ℝ → StrongDual ℝ X) (v : ℝ → X)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time 0 T → X)
    (hv : (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => v τ.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] ψ) :
    (∫ t, f t (v t) ∂PParabolic.FunctionSpaces.timeMeasure T) =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T, f τ.val (ψ τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  calc
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T, f τ.val (v τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T :=
      c29JT_integral T (fun t => f t (v t))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hv] with τ hτ
      exact congrArg (f τ.val) hτ

/-- A single source-X test represents the arbitrary smooth spacetime test,
its gradient, and the canonical distributional time pairing. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_canonical_joint_test_time_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
    ∃ v : d.X,
      ((z.maps.P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] φ.val) ∧
      ((z.maps.G v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) ∧
      Integrable (fun y => z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ t, z.lim.du.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ y, z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have htest := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_canonical_test_in_source_X d z φ
  let v : d.X := Classical.choose htest
  have htestψ := Classical.choose_spec htest
  let ψ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V := Classical.choose htestψ
  have hs := Classical.choose_spec htestψ
  have hψ := hs.1
  have hv := hs.2.1
  have hψv := hs.2.2.1
  have hPv := hs.2.2.2.2.1
  have hGv := hs.2.2.2.2.2
  let φ0 : PParabolic.Analysis.smoothTestSubmodule (d.D ×ˢ Ioo 0 d.T) :=
    ⟨φ.val,φ.property.1,φ.property.2.1,by
      simpa only [PParabolic.ShiftedObstacleData.Q,PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder,PParabolic.ShiftedObstacleData.D] using φ.property.2.2⟩
  have hQexist := Wiener.Resolutivity.Obstacle.c29JT_path_zero (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T φ0
  let Q : ℝ → d.H := Classical.choose hQexist
  have hQs := Classical.choose_spec hQexist
  have hQc := hQs.1
  have hQv := hQs.2.1
  have hQd := hQs.2.2
  have he := Wiener.Resolutivity.Obstacle.c29JT_zero_endpoints φ0 Q hQv
  have hψQ (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (ψ t) = Q t.val := by
    apply Lp.ext
    exact (hψv t).trans (hQv t.val).symm
  have htime := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_C1_test_identity d z ψ hψ Q hQc hψQ he.1 he.2
  have hp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_time_product_identity d z φ Q hQd
  have hvint := @Wiener.Resolutivity.Obstacle.c29JT_real_time_pair d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) d.T
    (fun t => z.lim.du.1 t) (fun t => v.1 t) ψ hv
  exact ⟨v,hPv,hGv,hp.1,hvint.trans (htime.trans (congrArg Neg.neg hp.2.symm))⟩

end Wiener.Resolutivity.Obstacle
end
