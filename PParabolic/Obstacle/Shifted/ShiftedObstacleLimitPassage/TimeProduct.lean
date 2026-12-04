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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29TimeProductDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29TimeProductDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29TimeProductDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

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

private theorem c29JT_section_at {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) (U : PParabolic.FunctionSpaces.ValueLp D)
    (hv : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v = U) (f : PParabolic.Space n → ℝ)
    (hf : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v : PParabolic.Space n → ℝ)) :
    f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U : PParabolic.Space n → ℝ) := by
  filter_upwards [hf,PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD v] with x hx hxv
  exact hx.trans (hxv.symm.trans (congrArg (fun f : PParabolic.FunctionSpaces.ValueLp D => f x) hv))

/-- The canonical joint value and the canonical L2 path have identical
spatial sections for almost every source time. -/
private theorem c29_regsol_value_sections_with_path {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (fun x => z.maps.P z.lim.u (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        (z.ULimit t : PParabolic.Space n → ℝ) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_regsol_c14_witness d z
  filter_upwards [z.sections.value_sections.holds z.lim.u,
    PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T z.lim.u, hc.2.2.1] with t hp ht hu
  exact c29JT_section_at p hD (z.lim.u.1 t) (z.ULimit t)
    (ht.symm.trans hu.symm) (fun x => z.maps.P z.lim.u (x,t)) hp

private theorem c29JT_spatial_pair {n : ℕ} {D : Set (PParabolic.Space n)}
    (f h : PParabolic.Space n → ℝ) (U V : PParabolic.FunctionSpaces.ValueLp D)
    (hf : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U : PParabolic.Space n → ℝ))
    (hh : (V : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] h) :
    (∫ x, f x * h x ∂PParabolic.FunctionSpaces.spatialMeasure D) = inner ℝ V U := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hh] with x hx hd
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hx,hd]

/-- The canonical joint value has a genuine integrable time-test pairing. -/
private theorem c29_regsol_time_product_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
    Integrable (fun y => z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let _ := hm
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
    p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  have hi := (Lp.memLp (z.maps.P z.lim.u)).integrable_mul ht
  exact hi

/-- The joint source value and its actual continuous L2 path have the same
pairing with the time derivative of every original smooth test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_time_product_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q)
    (Q : ℝ → d.H)
    (hQd : ∀ t, ((deriv Q t : d.H) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)) :
    Integrable (fun y => z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ y, z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (deriv Q τ.val) ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d z).interior τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hi := Wiener.Resolutivity.Obstacle.c29_regsol_time_product_integrable d z φ
  have hsec := Wiener.Resolutivity.Obstacle.c29_regsol_value_sections_with_path d z
  have hsp : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, z.maps.P z.lim.u (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) = inner ℝ (deriv Q t) (z.ULimit t) := by
    exact hsec.mono (fun t ht => Wiener.Resolutivity.Obstacle.c29JT_spatial_pair
      (fun x => z.maps.P z.lim.u (x,t))
      (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t))
      (z.ULimit t) (deriv Q t) ht (hQd t))
  refine ⟨hi,?_⟩
  calc
    _ = ∫ t, ∫ x, z.maps.P z.lim.u (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := integral_prod_symm _ hi
    _ = ∫ t, inner ℝ (deriv Q t) (z.ULimit t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := integral_congr_ae hsp
    _ = _ := Wiener.Resolutivity.Obstacle.c29JT_integral d.T (fun t => inner ℝ (deriv Q t) (z.ULimit t))


end Wiener.Resolutivity.Obstacle
end
