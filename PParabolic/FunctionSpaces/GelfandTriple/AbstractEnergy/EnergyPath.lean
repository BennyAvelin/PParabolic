/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.Smoothing
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyLimit
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.AbstractEnergy
end Wiener.Evolution.AbstractEnergy


/-! Raw dense-triple energy path from the ORIGINAL normed V data.
hypothesis on original V and no approximation/trace/energy input are added. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace Wiener.Evolution.AbstractEnergy
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b T : ℝ}

open UniformSpace
variable [CompleteSpace H]
private def completionDualLift : StrongDual ℝ V →L[ℝ] StrongDual ℝ (Completion V) := by
  let ι : V →L[ℝ] Completion V := Completion.toComplL
  have hd : DenseRange ι := Completion.denseRange_coe
  have hi : IsUniformInducing ι := Completion.isUniformInducing_coe V
  let E : StrongDual ℝ V →ₗ[ℝ] StrongDual ℝ (Completion V) := {
    toFun := fun L => L.extend ι
    map_add' := by
      intro L M
      apply ContinuousLinearMap.extend_unique (L + M) hd hi
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.extend_eq _ hd hi]
    map_smul' := by
      intro c L
      apply ContinuousLinearMap.extend_unique (c • L) hd hi
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.extend_eq _ hd hi, RingHom.id_apply] }
  exact E.mkContinuous 1 (fun L => by
    change ‖L.extend ι‖ ≤ 1 * ‖L‖
    have hb : ∀ v, ‖v‖ ≤ (1 : ℝ≥0) * ‖ι v‖ := by
      intro v
      simp only [ι, Completion.coe_toComplL, Completion.norm_coe, NNReal.coe_one, one_mul, le_refl]
    exact ContinuousLinearMap.opNorm_extend_le L hd hb)

private theorem completionDualLift_apply (L : StrongDual ℝ V) (v : V) :
    completionDualLift L (v : Completion V) = L v := by
  change L.extend (Completion.toComplL : V →L[ℝ] Completion V)
    ((Completion.toComplL : V →L[ℝ] Completion V) v) = L v
  exact ContinuousLinearMap.extend_eq L Completion.denseRange_coe
    (Completion.isUniformInducing_coe V) v

private theorem completion_dual_canonical (j : V →L[ℝ] H) (h : H) :
    completionDualLift (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j h) =
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (j.extend (Completion.toComplL : V →L[ℝ] Completion V)) h := by
  apply ContinuousLinearMap.ext
  have he : (fun v : V => completionDualLift (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j h) (v : Completion V)) =
      fun v : V => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (j.extend (Completion.toComplL : V →L[ℝ] Completion V)) h
        (v : Completion V) := by
    funext v
    rw [completionDualLift_apply, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply]
    rw [show j.extend (Completion.toComplL : V →L[ℝ] Completion V)
      (v : Completion V) = j v from ContinuousLinearMap.extend_eq j
        Completion.denseRange_coe (Completion.isUniformInducing_coe V) v]
  have hall := Completion.denseRange_coe.equalizer
    (completionDualLift (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j h)).continuous
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (j.extend (Completion.toComplL : V →L[ℝ] Completion V)) h).continuous he
  exact congrFun hall

private theorem integrable_test_weight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ψ t.val • f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hf.bdd_smul C (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem exists_energy_path_complete [CompleteSpace V]
    (j : V →L[ℝ] H) (hbt : b < T) (p : PParabolic.Exponent)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V} {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => j (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (z t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃! U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
      (fun t => j (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (j v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖U t‖^2 - (1/2 : ℝ) * ‖U s‖^2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      ∀ K : ℝ, (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖j (z t)‖ ≤ K) →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖U t‖ ≤ K := by
  obtain ⟨f, _, _, hf, _, _, _, hJz, hzlim, hdlim, hJlim, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_smooth_approximation_complete j hbt hz hd hH hweak
  obtain ⟨U, ⟨hAE, _, hpair, henergy⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_closedTime_energy_limit_of_smooth_approximation j hbt hz hJz hd
      f hf hzlim hdlim hJlim
  refine ⟨U, ⟨hAE, hpair, ?_, henergy, ?_⟩, ?_⟩
  · intro v φ hφ hc hs
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (z t)) (j v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hAE] with t ht
        rw [ht]
      _ = _ := hweak v φ hφ hc hs
  · intro K hK
    apply PParabolic.FunctionSpaces.Internal.Evolution.norm_closedPath_le_of_ae hbt U K
    filter_upwards [hAE, hK] with t ht hKt
    rw [← ht]
    exact hKt
  · intro W hW
    exact PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt W U (hW.1.symm.trans hAE)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path
    (j : V →L[ℝ] H) (_hj : Function.Injective j) (_hdense : DenseRange j)
    (hbt : b < T) (p : PParabolic.Exponent)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V} {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => j (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (z t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃! U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
      (fun t => j (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (j v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖U t‖^2 - (1/2 : ℝ) * ‖U s‖^2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      ∀ K : ℝ, (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖j (z t)‖ ≤ K) →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖U t‖ ≤ K := by
  clear _hj _hdense
  let ι : V →L[ℝ] Completion V := Completion.toComplL
  let J : Completion V →L[ℝ] H := j.extend ι
  let E : StrongDual ℝ V →L[ℝ] StrongDual ℝ (Completion V) := Wiener.Evolution.AbstractEnergy.completionDualLift
  let zC : PParabolic.FunctionSpaces.Evolution.Time b T → Completion V := fun t => ι (z t)
  let dC : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (Completion V) := fun t => E (d t)
  have hJ (v : V) : J (ι v) = j v :=
    ContinuousLinearMap.extend_eq j Completion.denseRange_coe
      (Completion.isUniformInducing_coe V) v
  have hE (L : StrongDual ℝ V) (v : V) : E L (ι v) = L v :=
    Wiener.Evolution.AbstractEnergy.completionDualLift_apply L v
  have hzC : MemLp zC p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := ι.comp_memLp' hz
  have hdC : MemLp dC p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := E.comp_memLp' hd
  have hHC : MemLp (fun t => J (zC t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [zC, hJ] using hH
  have hwC : ∀ (v : Completion V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (J (zC t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, dC t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro v φ hφ hc hs
    have hzi : Integrable (fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).integrable_comp (j.integrable_comp (hz.integrable p.q_one_lt.le))
    have h₁ := Wiener.Evolution.AbstractEnergy.integrable_test_weight hzi (hφ.continuous_deriv (by simp))
    have h₂ := Wiener.Evolution.AbstractEnergy.integrable_test_weight (hd.integrable p.dual.q_one_lt.le) hφ.continuous
    let F : StrongDual ℝ V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp E
    have he := congrArg F (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.vector_distributional_identity j p hz hd hweak φ hφ hc hs)
    rw [map_neg, ← F.integral_comp_comm h₁, ← F.integral_comp_comm h₂] at he
    simp only [zC, hJ, dC]
    simpa only [F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      map_smul, smul_eq_mul, E, Wiener.Evolution.AbstractEnergy.completion_dual_canonical, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, J, ι,
      mul_comm] using he
  obtain ⟨U, ⟨hAE, hpair, hwU, henergy, hbound⟩, _⟩ :=
    Wiener.Evolution.AbstractEnergy.exists_energy_path_complete J hbt p hzC hdC hHC hwC
  have hAE' : (fun t => j (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    simpa only [zC, hJ] using hAE
  have hpair' : Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [dC, zC, hE] using hpair
  refine ⟨U, ⟨hAE', hpair', ?_, ?_, ?_⟩, ?_⟩
  · intro v φ hφ hc hs
    simpa only [dC, hE, hJ] using hwU (ι v) φ hφ hc hs
  · intro s t hst
    simpa only [dC, zC, hE] using henergy s t hst
  · intro K hK
    apply hbound K
    simpa only [zC, hJ] using hK
  · intro W hW
    exact PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt W U (hW.1.symm.trans hAE')

end Wiener.Evolution.AbstractEnergy
end
