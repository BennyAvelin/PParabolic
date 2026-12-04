/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.InitialTraceLimit
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
public import PParabolic.Analysis.BochnerFoundations.WeakCompactness
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Analysis.BidualTransfer
import PParabolic.Analysis.LpSections
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Sequences
import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletEhrling
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTimeCompactness
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.FunctionSpaces.TimeDependent.AffineNormBounds
import PParabolic.FunctionSpaces.TimeDependent.AffinePrimitive
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import PParabolic.FunctionSpaces.TimeDependent.TimeTranslationIntegrals
namespace Wiener
end Wiener
namespace Wiener.BochnerFoundations
end Wiener.BochnerFoundations

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BochnerFoundations

/-- Normalize by a strictly positive measurable scalar, use the product isometry,
then undo normalization. This does not require time integrability of f. -/
private theorem exists_lp_joint {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E, StronglyMeasurable U ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (f t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t)) ∧
      (MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
        MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        eLpNorm U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
          eLpNorm f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let f₀ := hf.mk f
  have hf₀ : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  let c : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t => 1 + ‖f₀ t‖
  have hc : StronglyMeasurable c := stronglyMeasurable_const.add hf₀.norm
  have hcpos (t) : 0 < c t := by dsimp [c]; positivity
  let v := fun t => (c t)⁻¹ • f₀ t
  have hvsm : StronglyMeasurable v := hc.inv₀.smul hf₀
  have hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply MemLp.of_bound hvsm.aestronglyMeasurable 1
    apply Eventually.of_forall
    intro t
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hcpos t).le)]
    exact (inv_mul_le_iff₀ (hcpos t)).2 (by dsimp [c]; linarith only [norm_nonneg (f₀ t)])
  obtain ⟨e,_,hsec⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T (E := E) p.q p.q_lt_top.ne
  let V := e.symm (hv.toLp v)
  let U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E := fun z => c z.2 • V z
  have hU : StronglyMeasurable U :=
    (hc.comp_measurable measurable_snd).smul (Lp.stronglyMeasurable V)
  have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (f t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t) := by
    filter_upwards [hf.ae_eq_mk, hsec (hv.toLp v), hv.coeFn_toLp] with t ht he hvv
    rw [hvv] at he
    have hrecover : f₀ t = c t • v t := by
      rw [smul_smul, mul_inv_cancel₀ (hcpos t).ne', one_smul]
    rw [ht]
    change (f₀ t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    rw [hrecover]
    filter_upwards [Lp.coeFn_smul (c t) (v t), he] with x hsm hx
    change (c t • v t) x = c t • V (x,t)
    rw [hsm]
    exact congrArg (fun y : E => c t • y) hx
  refine ⟨U,hU,hsection,fun hfp => ?_⟩
  let W := e.symm (hfp.toLp f)
  have hWsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (f t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => W (x,t) := by
    filter_upwards [hsec (hfp.toLp f),hfp.coeFn_toLp] with t ht he
    rw [he] at ht
    exact ht
  have hmeas : MeasurableSet {z | U z = W z} :=
    measurableSet_eq_fun hU.measurable (Lp.stronglyMeasurable W).measurable
  have hprod : U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] W := by
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas).2
    apply (MeasureTheory.Measure.ae_ae_comm hmeas).2
    filter_upwards [hsection,hWsec] with t ht hw
    exact ht.symm.trans hw
  refine ⟨(Lp.memLp W).ae_eq hprod.symm,?_⟩
  calc
    eLpNorm U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        eLpNorm W p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := eLpNorm_congr_ae hprod
    _ = ‖W‖ₑ := (Lp.enorm_def W).symm
    _ = ‖hfp.toLp f‖ₑ := e.symm.enorm_map _
    _ = eLpNorm f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := Lp.enorm_toLp hfp

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hD)
    (hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
      ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
        StronglyMeasurable U ∧ StronglyMeasurable G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (u t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t)) ∧
          (u t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)) ∧
          PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i)) ∧
        ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ∞ →
          MemLp u q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
          MemLp (fun t => (u t).val.fst) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
          MemLp (fun t => (u t).val.snd) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
          (q = p.q → MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
            MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
            eLpNorm U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
              eLpNorm (fun t => (u t).val.fst) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
            eLpNorm G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
              eLpNorm (fun t => (u t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  have hv : AEStronglyMeasurable (fun t => (u t).val.fst) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((WithLp.continuous_fst p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable hu
  have hg : AEStronglyMeasurable (fun t => (u t).val.snd) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable hu
  obtain ⟨U,hU,hUt,hUmom⟩ := Wiener.BochnerFoundations.exists_lp_joint p D b T (fun t => (u t).val.fst) hv
  obtain ⟨G,hG,hGt,hGmom⟩ := Wiener.BochnerFoundations.exists_lp_joint p D b T (fun t => (u t).val.snd) hg
  refine ⟨U,G,hU,hG,?_,?_⟩
  · filter_upwards [hUt,hGt] with t htU htG
    refine ⟨htU,htG,?_⟩
    exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (u t).property) htU
      (fun i => htG.fun_comp (fun v : PParabolic.HilbertVec n => v i)))
  · intro q _hq hqtop hqu
    have _hqtop := hqtop
    have hqv : MemLp (fun t => (u t).val.fst) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      hqu.of_le hv (Eventually.of_forall fun t => WithLp.norm_fst_le _ (u t).val)
    have hqg : MemLp (fun t => (u t).val.snd) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      hqu.of_le hg (Eventually.of_forall fun t => WithLp.norm_snd_le _ (u t).val)
    refine ⟨hqv,hqg,fun hqp => ?_⟩
    subst q
    obtain ⟨hUmem,hUnorm⟩ := hUmom hqv
    obtain ⟨hGmem,hGnorm⟩ := hGmom hqg
    exact ⟨hUmem,hGmem,hUnorm,hGnorm⟩


theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_sobolev_weak_subsequence {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : ℕ → PParabolic.Sobolev p hD)
    (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : PParabolic.Sobolev p hD, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ L : StrongDual ℝ (PParabolic.Sobolev p hD),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v))) ∧
      ‖v‖ ≤ liminf (fun k => ‖u k‖) atTop := by
  exact PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence
    (PParabolic.FunctionSpaces.Internal.SobolevFoundations.full_sobolev_banach p hD).2.2.2.2.1 u hbound

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_zeroTrace_weak_subsequence {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : ℕ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : PParabolic.FunctionSpaces.ZeroTraceClass p hD, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v))) ∧
      ‖v‖ ≤ liminf (fun k => ‖u k‖) atTop := by
  let : NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) := Submodule.normedSpace _
  have hR := PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule
    (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD)
    (PParabolic.FunctionSpaces.Internal.SobolevFoundations.full_sobolev_banach p hD).2.2.2.2.1
  let e : PParabolic.FunctionSpaces.ZeroTraceClass p hD ≃ₗᵢ[ℝ] PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD :=
    { toFun := fun z => ⟨PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD z, z.property⟩
      invFun := fun z => ⟨z.val.val,z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  exact PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence
    (PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
      (X := PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) (Y := PParabolic.FunctionSpaces.ZeroTraceClass p hD)
      e.symm.toContinuousLinearEquiv hR) u hbound

end Wiener.BochnerFoundations
end
