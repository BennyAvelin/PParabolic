/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualLipschitzEstimate
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9A6JointModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem sameSections {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (a b c : A → B → C)
    (ha : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = c t x)
    (hb : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, b t x = c t x) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, a t x = b t x := by
  filter_upwards [ha,hb] with t hat hbt
  filter_upwards [hat,hbt] with x hx hy
  exact hx.trans hy.symm
private theorem pairingTransfer {X : Type*} (P : X → Prop) (K : X → ℝ)
    (a : ℝ) (y : X) (h : ∃ x, P x ∧ a = K x)
    (hu : ∀ x, P x → x = y) : a = K y := by
  obtain ⟨x,hx,he⟩ := h
  rw [hu x hx] at he
  exact he
private theorem jointValueUnique {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w : d.X) (f g : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      f (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x)
    (hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      g (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x) : f = g := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = g (x,t) :=
    @sameSections ℝ (PParabolic.Space n) ℝ _ _ ν μ
      (fun t x => f (x,t)) (fun t x => g (x,t))
      (fun t x => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x) hf hg
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | f y = g y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable
  exact Lp.ext ((Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsec))

private theorem mulAEIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a b c : α → ℝ) (h : a =ᵐ[μ] b) :
    (∫ y, a y * c y ∂μ) = ∫ y, b y * c y ∂μ := by
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- The time-dual pairing against the fixed joint value representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_a6_joint_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (G : d.XStar)
    (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T g G)
    (w : d.X) :
    (∫ t, G t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, g y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let hg : MemLp g p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (Lp.memLp g).mono_exponent le_top
  let dual : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hg.toLp g
  have hrep : (dual : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g := hg.coeFn_toLp
  have hex := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_pairing_eq_lp_integral p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T g G hpair dual hrep w
  have hsecond : (∫ t, G t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, dual y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
    @Wiener.Resolutivity.Obstacle.pairingTransfer (Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (fun f => ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
        f (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x)
      (fun f => ∫ y, dual y * f y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      (∫ t, G t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) (P w) hex
      (fun f hf => Wiener.Resolutivity.Obstacle.jointValueUnique d w f (P w) hf (hP w))
  have hthird := @Wiener.Resolutivity.Obstacle.mulAEIntegral (PParabolic.Space n × ℝ) _ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (fun y => dual y) (fun y => g y) (fun y => P w y) hrep
  exact hsecond.trans hthird
end Wiener.Resolutivity.Obstacle
end
