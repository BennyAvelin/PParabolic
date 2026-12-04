/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import PParabolic.Obstacle.Shifted.SingularObstacleStability.UniformWeight
import PParabolic.Obstacle.Shifted.SingularObstacleStability.SingularStabilityInputs
public import PParabolic.Regularity.Resolutivity.Flux.WeightedHolder
import Mathlib.Tactic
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

private def C22TerminalEnergyAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u : d.X) (Cp : ℝ) : Prop :=
  (∫ y, ‖G u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖d.aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (d.delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)

/-- The source joint gradient of the solution difference. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  fun y => G u1 y - G u2 y

/-- The singular weight used in the stability estimate. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X) : PParabolic.Space n × ℝ → ℝ :=
  fun y => (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ + ‖d.aExtension y + G u2 y‖

private theorem c22_joint_gradient_maps_agree {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)) :
    r1.maps.G r2.lim.u = r2.maps.G r2.lim.u := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let w := r2.lim.u
  have hs1 := r1.sections.gradient_sections.holds w
  have hs2 := r2.sections.gradient_sections.holds w
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      r1.maps.G w (x,t) = r2.maps.G w (x,t) := by
    filter_upwards [hs1, hs2] with t ht1 ht2
    filter_upwards [ht1, ht2] with x hx1 hx2
    calc
      r1.maps.G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x := hx1
      _ = (w.1 t).val.fst.val.snd x :=
        congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => g x)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (w.1 t))
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) (w.1 t) x :=
        (congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ).D) => g x)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) (w.1 t))).symm
      _ = r2.maps.G w (x,t) := hx2.symm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | r1.maps.G w y = r2.maps.G w y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (r1.maps.G w)).measurable
      (Lp.stronglyMeasurable (r2.maps.G w)).measurable
  have hp : ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
      r1.maps.G w y = r2.maps.G w y := by
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hs)
  change r1.maps.G w =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] r2.maps.G w at hp
  exact Lp.ext_iff.mpr hp


/-- The Borel-weight estimate for the two canonical solutions. -/
private theorem c22_borel_weight_regsol_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
    (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (r1.maps.G r1.lim.u) (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (r1.lim.u.1 t) x) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (r2.maps.G r2.lim.u) (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((show d.X from r2.lim.u).1 t) x) ∧
    let D := fun y => (r1.maps.G r1.lim.u) y - (r2.maps.G r2.lim.u) y
    let S := fun y => (d.delta : ℝ) + ‖d.aExtension y + (r1.maps.G r1.lim.u) y‖ + ‖d.aExtension y + (r2.maps.G r2.lim.u) y‖
    ∃ Sbar : PParabolic.Space n × ℝ → ℝ,
      Measurable Sbar ∧ S =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Sbar ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖D y‖ ≤ Sbar y) ∧
      MemLp S p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧ MemLp Sbar p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      eLpNorm S p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = eLpNorm Sbar p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => ‖D y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => ‖S y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => ‖Sbar y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (Sbar y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (S y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D y) (Sbar y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hG1 := r1.sections.gradient_sections.holds r1.lim.u
  have hCommon := c22_joint_gradient_maps_agree d N hN b hb hNc σ hσ r1 r2
  have hG2d : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      r2.maps.G r2.lim.u (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((show d.X from r2.lim.u).1 t) x := by
    have hG1w := r1.sections.gradient_sections.holds (show d.X from r2.lim.u)
    filter_upwards [hG1w] with t ht
    filter_upwards [ht] with x hx
    exact (congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      g (x,t)) hCommon).symm.trans hx
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  refine ⟨hG1, hG2d, ?_⟩
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_core p hp (d.delta : ℝ) d.delta.coe_nonneg (memLp_const _)
    d.aExtension (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d)
    (r1.maps.G r1.lim.u) (r2.maps.G r2.lim.u) (Lp.memLp _) (Lp.memLp _)

/-- All weight-bound assertions at the fixed source objects. -/
private def C22Step1At {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X) (Cp K : ℝ) : Prop :=
  C22TerminalEnergyAt d G u1 Cp ∧
  (∫ y, ‖G u2 y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖b y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (σ : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) ∧
  MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y‖ ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) ∧
  (eLpNorm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K ∧
  Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) =
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y‖ ^ (2 : ℝ) /
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) ^ (2 - p.val)) ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] G (u1 - u2)

private theorem c22_weight_assertions {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X) :
    MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y‖ ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) ∧
    Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) =
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference d G u1 u2 y‖ ^ (2 : ℝ) /
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y) ^ (2 - p.val)) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  obtain ⟨_, _, _, _, hS, _, _, _, _, _, hI, _, _⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_weight_core p hp
    (d.delta : ℝ) d.delta.coe_nonneg (memLp_const _) d.aExtension
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_aExtension_memLp d) (G u1) (G u2) (Lp.memLp _) (Lp.memLp _)
  have hδ : 0 < (d.delta : ℝ) := by
    have h := d.delta_range
    rw [if_pos hp] at h
    exact h.1
  refine ⟨hS, ?_, hI, ?_⟩
  · intro y
    have heq : G u1 y - G u2 y =
        (d.aExtension y + G u1 y) - (d.aExtension y + G u2 y) := by abel
    change ‖G u1 y - G u2 y‖ ≤ _
    rw [heq]
    exact (norm_sub_le _ _).trans (by
      change ‖d.aExtension y + G u1 y‖ + ‖d.aExtension y + G u2 y‖ ≤
        (d.delta : ℝ) + ‖d.aExtension y + G u1 y‖ + ‖d.aExtension y + G u2 y‖
      linarith only [d.delta.coe_nonneg])
  · intro y
    have hpos : 0 < PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2 y := by
      dsimp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight]
      positivity
    exact PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_pos p _ _ hpos

private theorem c22_step1_at_from_bounds {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2) (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (σ : NNReal)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u1 u2 : d.X) (Cp K : ℝ)
    (hE1 : C22TerminalEnergyAt d G u1 Cp)
    (hE2 : (∫ y, ‖G u2 y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      Cp * ((∫ y, ‖b y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        (σ : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
        d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ))
    (hWeight : (eLpNorm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight d G u1 u2) p.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ K) : C22Step1At d b σ G u1 u2 Cp K := by
  have h := c22_weight_assertions d hp G u1 u2
  exact ⟨hE1, hE2, h.1, h.2.1, hWeight, h.2.2.1, h.2.2.2,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_gradient_of_difference p G u1 u2⟩

/-- The statement that positive energy and weight constants can be chosen uniformly before the obstacle and regularization data. -/
private def C22Step1Statement {n : ℕ} (p : PParabolic.Exponent) (m T Q B : ℝ) : Prop :=
    ∃ Cp : ℝ, 0 < Cp ∧
      (∀ {k : ℕ} (d : PParabolic.ShiftedObstacleData k p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
        C22TerminalEnergyAt d s.maps.G s.lim.u Cp) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ = Q →
      ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
        (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
        (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
        (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
        (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
        (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)),
      (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
      r1.maps.G r2.lim.u = r2.maps.G r2.lim.u ∧
      C22Step1At d b σ r1.maps.G r1.lim.u r2.lim.u Cp K

attribute [local irreducible] C22Step1Statement C22Step1At

/-- The uniform source weight bound, with its constants fixed before the data. -/
private theorem c22_step1_source_folded {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T Q B : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T) (hB0 : 0 ≤ B) :
    C22Step1Statement (n := n) p m T Q B := by
  obtain ⟨Cp, hCp, hEnergy⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_terminal_energy_family p hp
  obtain ⟨K, hK, hWeightAll⟩ := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_uniform_weight_of_terminal_energy n p hp
    Cp m T Q B hCp.le hm hT hB0
  unfold C22Step1Statement
  refine ⟨Cp, hCp, @hEnergy, K, hK, ?_⟩
  intro d hMass hTime hQ N hN b hb hNc σ hσ r1 r2 hB
  have hG := c22_joint_gradient_maps_agree d N hN b hb hNc σ hσ r1 r2
  have hE1 := hEnergy d r1
  have hE2 := hEnergy (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ) r2
  change (∫ y, ‖r2.maps.G r2.lim.u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖b y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (σ : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) at hE2
  have hE2eq := congrArg (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
    (∫ y, ‖g y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      Cp * ((∫ y, ‖b y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        (σ : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
        d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)) hG
  have hE2common := Eq.mpr hE2eq hE2
  have hbcont : ContinuousOn b (closure d.Q) := hb.continuousOn.mono hNc
  have hbmem := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp d b hbcont
  have hσle : σ ≤ 1 := by
    have h := hσ
    rw [if_pos hp] at h
    exact h.2
  have hWeight := hWeightAll d hMass hTime hQ b hbmem σ hσle r1.maps.G
    r1.lim.u r2.lim.u hB hE1 hE2common
  refine ⟨hG, ?_⟩
  exact @c22_step1_at_from_bounds n p d hp b σ r1.maps.G r1.lim.u r2.lim.u
    Cp K hE1 hE2common hWeight

/-- Uniform energy and weight bounds for canonical regularized solutions, with constants fixed from the source size bounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_step1_source {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T Q B : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T) (hB0 : 0 ≤ B) :
    (
    ∃ Cp : ℝ, 0 < Cp ∧
      (∀ {k : ℕ} (d : PParabolic.ShiftedObstacleData k (p)) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
        (
        (∫ y, ‖(s.maps.G) (s.lim.u) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) ≤
          (Cp) * ((∫ y, ‖(d).aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) +
            ((d).delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)).real Set.univ +
            (d).T * ‖(d).q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)).real Set.univ)
      )) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (d : PParabolic.ShiftedObstacleData n (p)),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = (m) → d.T = (T) → ‖d.q‖ = (Q) →
      ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
        (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
        (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
        (σ : NNReal) (hσ : if (p).val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0)
        (r1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
        (r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc σ hσ)),
      (eLpNorm d.aExtension (p).q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b (p).q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ (B) →
      r1.maps.G r2.lim.u = r2.maps.G r2.lim.u ∧
      (
        (
            (∫ y, ‖((r1.maps.G)) (((show (d).X from r1.lim.u))) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))) ≤
              ((Cp)) * ((∫ y, ‖((d)).aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))) +
                (((d)).delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))).real Set.univ +
                ((d)).T * ‖((d)).q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure ((d))).real Set.univ)
          ) ∧
        (∫ y, ‖(r1.maps.G) ((show (d).X from r2.lim.u)) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) ≤
          (Cp) * ((∫ y, ‖(b) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) +
            ((σ) : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)).real Set.univ +
            (d).T * ‖(d).q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)).real Set.univ) ∧
        MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u))) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) ∧
        (∀ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) y‖ ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) y) ∧
        (eLpNorm (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u))) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d))).toReal ≤ (K) ∧
        Integrable (fun y => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) y))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) ∧
        (∀ y, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) y) =
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) y‖ ^ (2 : ℝ) /
              (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SingularWeight (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) y) ^ (2 - p.val)) ∧
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22GradientDifference (d) (r1.maps.G) ((show (d).X from r1.lim.u)) ((show (d).X from r2.lim.u)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)] (r1.maps.G) (((show (d).X from r1.lim.u)) - ((show (d).X from r2.lim.u)))
      )
  ) := by
  have h := @Wiener.Resolutivity.Obstacle.c22_step1_source_folded n p hp m T Q B hm hT hB0
  unfold Wiener.Resolutivity.Obstacle.C22Step1Statement Wiener.Resolutivity.Obstacle.C22Step1At Wiener.Resolutivity.Obstacle.C22TerminalEnergyAt at h
  exact h

end Wiener.Resolutivity.Obstacle
end
