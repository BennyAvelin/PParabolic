/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Nemytskii
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
open MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
private theorem dd12_uniform_Lp_bound_of_pointwise
    {T X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : T → X → E) (G : T → Lp E q μ) (M : ℝ) (_hM : 0 ≤ M)
    (hrep : ∀ t, (G t : X → E) =ᵐ[μ] g t)
    (hbound : ∀ t, ∀ᵐ x ∂μ, ‖g t x‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖G t‖ ≤ K := by
  let N : ℝ≥0∞ := (μ Set.univ) ^ (q.toReal)⁻¹ * ENNReal.ofReal M
  have hN : N ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg
        (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ Set.univ)
    · exact ENNReal.ofReal_ne_top
  refine ⟨N.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t
  rw [Lp.norm_def, eLpNorm_congr_ae (hrep t)]
  apply ENNReal.toReal_mono hN
  change eLpNorm (g t) q μ ≤ μ Set.univ ^ (q.toReal)⁻¹ * ENNReal.ofReal M
  exact eLpNorm_le_of_ae_bound (hbound t)

private theorem dd12_uniform_operator_bound_of_growth
    {T V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p C G : ℝ) (hp : 1 < p) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (M : V →L[ℝ] W) (g : T → W) (B : T → V → StrongDual ℝ V)
    (hg : ∀ t, ‖g t‖ ≤ G)
    (hgrowth : ∀ t v z,
      ‖B t v z‖ ≤ C * (‖g t‖ + ‖M v‖) ^ (p - 1) * ‖M z‖) :
    ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ t v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb := by
  intro R hR
  let Cb := C * (G + ‖M‖ * R) ^ (p - 1) * ‖M‖
  have hsum : 0 ≤ G + ‖M‖ * R := add_nonneg hG (mul_nonneg (norm_nonneg M) hR)
  have hpow : 0 ≤ (G + ‖M‖ * R) ^ (p - 1) := Real.rpow_nonneg hsum _
  have hCb : 0 ≤ Cb := mul_nonneg (mul_nonneg hC hpow) (norm_nonneg M)
  refine ⟨Cb, hCb, ?_⟩
  intro t v hv
  apply ContinuousLinearMap.opNorm_le_bound _ hCb
  intro z
  have hmv : ‖M v‖ ≤ ‖M‖ * R :=
    (M.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg M))
  have hsumle : ‖g t‖ + ‖M v‖ ≤ G + ‖M‖ * R := add_le_add (hg t) hmv
  have hpower := Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
    hsumle (by linarith : 0 ≤ p - 1)
  calc
    ‖B t v z‖ ≤ C * (‖g t‖ + ‖M v‖) ^ (p - 1) * ‖M z‖ := hgrowth t v z
    _ ≤ C * (G + ‖M‖ * R) ^ (p - 1) * ‖M z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hC) (norm_nonneg _)
    _ ≤ C * (G + ‖M‖ * R) ^ (p - 1) * (‖M‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (M.le_opNorm z) (mul_nonneg hC hpow)
    _ = Cb * ‖z‖ := by dsimp [Cb]; ring


section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12IntegGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12IntegGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12IntegDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12IntegDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12IntegFact : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩

private theorem dd12_lift_gradient_bound (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ≤ G := by
  obtain ⟨c,C,hc,hC,hs⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  have hs' := hs D hD hDb a b F
  obtain ⟨M,hM,hF⟩ := hs'.1
  have hg := hs'.2.2.1
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hrep (t : PParabolic.FunctionSpaces.Evolution.Time a b) : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[μ] PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t := (hg t).coeFn_toLp
  have hgb (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ∀ᵐ x ∂μ, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (hF t x hx).1
  exact dd12_uniform_Lp_bound_of_pointwise μ p.q
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F) M hM hrep hgb

private theorem dd12_source_growth (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t v z, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z‖ ≤ C *
      (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ + ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖ := by
  obtain ⟨c,C,hc,hC,hs⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  have hs' := hs D hD hDb a b F
  refine ⟨C,hC,?_⟩
  intro t v z
  change |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤ _
  exact hs'.2.2.2.2.2.2.2.2.1 t v z

private theorem dd12_source_time_continuous (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (v : PParabolic.MixedGraph p hD) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) := by
  obtain ⟨c,C,hc,hC,hs⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  have hdata := hs D hD hDb a b F
  exact hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v

private theorem dd12_operator_uniform_bound (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (v : PParabolic.MixedGraph p hD) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, @norm (StrongDual ℝ (PParabolic.MixedGraph p hD)) (@NormedAddCommGroup.toNorm _ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12IntegDualAdd p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) ≤ C := by
  obtain ⟨G,hG,hGbound⟩ := dd12_lift_gradient_bound p hD hn hDb F
  obtain ⟨C,hC,hgrowth⟩ := dd12_source_growth p hD hn hDb F
  have hbound := dd12_uniform_operator_bound_of_growth p.val C G p.one_lt hC.le hG
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F) hGbound hgrowth
  obtain ⟨Cb,hCb,hb⟩ := hbound ‖v‖ (norm_nonneg v)
  exact ⟨Cb,hCb,fun t => hb t v le_rfl⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_operator_integrable (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (v : PParabolic.MixedGraph p hD) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) := ⟨Or.inl inferInstance⟩
  have htime := Wiener.Resolutivity.Dirichlet.dd12_source_time_continuous p hD hn hDb F v
  obtain ⟨Cb,_hCb,hb⟩ := Wiener.Resolutivity.Dirichlet.dd12_operator_uniform_bound p hD hn hDb F v
  have hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, @norm (StrongDual ℝ (PParabolic.MixedGraph p hD)) (@NormedAddCommGroup.toNorm _ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12IntegDualAdd p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) ≤ Cb := Filter.Eventually.of_forall hb
  exact (MemLp.of_bound htime.aestronglyMeasurable Cb hv : MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).integrable le_rfl
end
end Wiener.Resolutivity.Dirichlet
end
