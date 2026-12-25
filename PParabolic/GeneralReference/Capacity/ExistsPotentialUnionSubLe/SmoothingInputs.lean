/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.Proof
public import PParabolic.GeneralReference.MaxObstacle
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.CommonPenaltyOrder
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.SourceCapacityMass
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
import PParabolic.Capacity.Limits.ContinuousPotentialConvergence
import PParabolic.Supersolutions.API.EssentialLowerLimitIdentification
import PParabolic.Boundary.Regular.BarrierCharacterization
import Mathlib.Tactic

/-! Smoothing inputs for the potential union estimate. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC
namespace ExistsPotentialUnionSubLe

private theorem smoothing_ae_eq_of_sections
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ}
    {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => U (x,t)) =ᵐ[volume.restrict D] (fun x => V (x,t))) :
    U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] V := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  have hmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = μ.prod ν := by
    dsimp [μ, ν, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
  have hUm : AEStronglyMeasurable U (μ.prod ν) := by
    rw [← hmeasure]
    exact hU.value_memLp.aestronglyMeasurable
  have hVm : AEStronglyMeasurable V (μ.prod ν) := by
    rw [← hmeasure]
    exact hV.value_memLp.aestronglyMeasurable
  have hmksections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, hUm.mk U (x,t) = hVm.mk V (x,t) := by
    filter_upwards [hsections,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUm.ae_eq_mk,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hVm.ae_eq_mk]
      with t ht hUk hVk
    filter_upwards [ht, hUk, hVk] with x htx huk hvk
    exact huk.symm.trans (htx.trans hvk)
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
      hUm.mk U y = hVm.mk V y} :=
    measurableSet_eq_fun hUm.stronglyMeasurable_mk.measurable hVm.stronglyMeasurable_mk.measurable
  have hmk : hUm.mk U =ᵐ[μ.prod ν] hVm.mk V := by
    exact (Measure.ae_prod_iff_ae_ae hset).2
      ((Measure.ae_ae_comm hset).mpr hmksections)
  rw [hmeasure]
  exact hUm.ae_eq_mk.trans (hmk.trans hVm.ae_eq_mk.symm)

/-- If the two raw penalty equations have sources whose difference is nonpositive after `a`, restricting them to the later finite slab gives the weak difference residual required by the smoothing estimate. This residual is used by the full input theorem. (manuscript, `thm:removal`) -/
theorem smoothing_late_difference_residual
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (_hD : IsOpen D) (hDb : Bornology.IsBounded D) {b a T : ℝ}
    (hba : b ≤ a) (_haT : a < T)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g (⊤ : ℝ≥0∞)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hEqV : ∀ η : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * η.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hEqU : ∀ η : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, g y * η.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (hfg : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D b T),
      y ∈ PParabolic.spaceTimeCylinder D a T → f y - g y ≤ 0) :
    ∀ η : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D a T),
      (∀ y, 0 ≤ η.val y) →
      (∫ y,
        -(v y-u y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a T) ≤ 0 := by
  let Qo := PParabolic.spaceTimeCylinder D b T
  let Qi := PParabolic.spaceTimeCylinder D a T
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  have hsubset : Qi ⊆ Qo := by
    intro y hy
    change y.1 ∈ D ∧ a < y.2 ∧ y.2 < T at hy
    change y.1 ∈ D ∧ b < y.2 ∧ y.2 < T
    exact ⟨hy.1, lt_of_le_of_lt hba hy.2.1, hy.2.2⟩
  have hμ : μ = volume.restrict Qo := by
    dsimp [μ, Qo]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hμi : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a T =
      volume.restrict Qi := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hμrestrict : (volume.restrict Qo).restrict Qi = volume.restrict Qi := by
    rw [Measure.restrict_restrict_of_subset hsubset]
  intro η hη
  let ηo : PParabolic.Analysis.smoothTestSubmodule Qo :=
    ⟨η.val, η.property.1, η.property.2.1, by
      intro y hy
      exact hsubset (η.property.2.2 hy)⟩
  have hηlp : MemLp η.val 1 μ := by
    rw [hμ]
    exact (η.property.1.continuous.memLp_of_hasCompactSupport
      η.property.2.1).restrict Qo
  have hfi : Integrable (fun y => f y * η.val y) μ := hf.integrable_mul hηlp
  have hgi : Integrable (fun y => g y * η.val y) μ := hg.integrable_mul hηlp
  have hwiV : Integrable
      (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val) μ :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      (h := hv) hDb η.property.1 η.property.2.1
  have hwiU : Integrable
      (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val) μ :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      (h := hu) hDb η.property.1 η.property.2.1
  have hEq :
      (∫ y,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y ∂μ) =
        ∫ y, (f y - g y) * η.val y ∂μ := by
    calc
      _ = (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y ∂μ) -
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y ∂μ := by
        rw [← integral_sub hwiV hwiU]
      _ = (∫ y, f y * η.val y ∂μ) - ∫ y, g y * η.val y ∂μ := by
        rw [hEqV ηo, hEqU ηo]
      _ = ∫ y, (f y - g y) * η.val y ∂μ := by
        rw [← integral_sub hfi hgi]
        apply integral_congr_ae
        filter_upwards [] with y
        change f y * η.val y - g y * η.val y =
          (f y - g y) * η.val y
        ring
  have hfg' : ∀ᵐ y ∂μ, y ∈ Qi → f y - g y ≤ 0 := by
    rw [hμ]
    exact hfg
  have hsourceSign : ∀ᵐ y ∂μ,
      (f y-g y) * η.val y ≤ 0 := by
    filter_upwards [hfg'] with y hy
    by_cases hys : y ∈ tsupport η.val
    · have hyi : y ∈ Qi := η.property.2.2 hys
      exact mul_nonpos_of_nonpos_of_nonneg (hy hyi) (hη y)
    · have hηzero : η.val y = 0 := image_eq_zero_of_notMem_tsupport hys
      rw [hηzero, mul_zero]
  have hsourceLe : (∫ y, (f y-g y) * η.val y ∂μ) ≤ 0 := by
    exact integral_nonpos_of_ae hsourceSign
  have hweakSupport (y : PParabolic.Space n × ℝ) (hy : y ∉ Qi) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y -
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y = 0 := by
    have hηy : y ∉ tsupport η.val := fun hm => hy (η.property.2.2 hm)
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p v Gv η.val hηy,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u Gu η.val hηy]
    ring
  have hweakRestrict :
      (∫ y,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a T) =
      ∫ y,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y ∂μ := by
    rw [hμi, ← hμrestrict, hμ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume.restrict Qo) hweakSupport
  have hfinal :
      (∫ y,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a T) ≤ 0 := by
    rw [hweakRestrict, hEq]
    exact hsourceLe
  have hpoint (y : PParabolic.Space n × ℝ) :
      -(v y-u y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv η.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu η.val y := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
    ring
  rw [integral_congr_ae]
  · exact hfinal
  · filter_upwards [] with y
    exact hpoint y

private theorem smoothing_slab_mass_trace
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Q : PParabolic.GeneralReference.ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
    (ψ φ : PParabolic.GeneralReference.ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hφ : Continuous φ.function)
    (hψh : ∀ y, ψ.function y ≤ h) (hφh : ∀ y, φ.function y ≤ h)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFQ : F ⊆ PParabolic.GeneralReference.cylinder Q)
    (hφF : tsupport φ.function ⊆ F)
    (Q₀ : PParabolic.GeneralReference.ReferenceCylinder n)
    (hQdom : Q₀.domain = Q.domain) (hQbottom : Q₀.bottom = Q.bottom)
    (hQtop : Q.top < Q₀.top)
    (hsψ : tsupport ψ.function ⊆ PParabolic.GeneralReference.cylinder Q₀)
    (hsχ : tsupport (PParabolic.GeneralReference.maxObstacle ψ φ).function ⊆
      PParabolic.GeneralReference.cylinder Q₀)
    (hpE : PParabolic.IsEnergyExponent n p)
    (pathsE pathsF pathsU : ℕ → (T : ℝ) → (hT : Q₀.bottom < T) →
      PParabolic.FunctionSpaces.Evolution.HPath Q₀.domain.carrier Q₀.bottom T)
    (u z v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (GE GF GU : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : ∀ j T (hT : Q₀.bottom < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ.function)
        (pathsE j T hT) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) φ.function)
        (pathsF j T hT) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1)
          (PParabolic.GeneralReference.maxObstacle ψ φ).function)
        (pathsU j T hT))
    (hcompat : ∀ j T (hT : Q₀.bottom < T),
      (ContinuousOn (u j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsE j T hT) t :
              PParabolic.Space n → ℝ))) ∧
      (ContinuousOn (z j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => z j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsF j T hT) t :
              PParabolic.Space n → ℝ))) ∧
      (ContinuousOn (v j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => v j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsU j T hT) t :
              PParabolic.Space n → ℝ)))
    (hbounds : ∀ j y, y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      0 ≤ u j y ∧ u j y ≤ h ∧ 0 ≤ z j y ∧ z j y ≤ h ∧ 0 ≤ v j y ∧ v j y ≤ h)
    (henergy : ∀ j T (_hT : Q₀.bottom < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (u j) (GE j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (z j) (GF j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (v j) (GU j))
    (hintegrable : ∀ j,
      Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0)
        (volume.restrict (PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom)) ∧
      Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0)
        (volume.restrict (PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom)) ∧
      Integrable (fun y => ((j + 1 : ℕ) : ℝ) *
        max ((PParabolic.GeneralReference.maxObstacle ψ φ).function y - v j y) 0)
        (volume.restrict (PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom)))
    (horder : ∀ j y, y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      u j y ≤ v j y)
    (hsourceorder : ∀ j y,
      y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      ((j + 1 : ℕ) : ℝ) * max
          ((PParabolic.GeneralReference.maxObstacle ψ φ).function y - v j y) 0 ≤
        ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0 +
          ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0)
    {a T : ℝ} (hba : Q₀.bottom ≤ a) (haT : a < T) (j : ℕ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier a T
        (u j) (GE j) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier a T
        (v j) (GU j) ∧
    (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a T),
      MemLp (fun x => u j (x,t)) 2 (volume.restrict Q₀.domain.carrier) ∧
      MemLp (fun x => v j (x,t)) 2 (volume.restrict Q₀.domain.carrier) ∧
      (∫ x in Q₀.domain.carrier, |u j (x,t)|^2) +
        (∫ x in Q₀.domain.carrier, |v j (x,t)|^2) ≤ B) ∧
    (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        Q₀.domain.carrier a T, 0 ≤ v j y - u j y ∧ v j y - u j y ≤ B) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a T),
      ∃ w : PParabolic.FunctionSpaces.W10pFunction Q₀.domain.carrier p.q,
        (fun x => v j (x,t) - u j (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
          w.toW1pFunction.toFun ∧
        (fun x i => (GU j (x,t) - GE j (x,t)) i) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier] w.toW1pFunction.grad) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a T),
      (∫⁻ x in Q₀.domain.carrier, ENNReal.ofReal (v j (x,t) - u j (x,t))) ≤
        PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) {
          toReferenceCylinder := Q, height := h, compactSet := F,
          height_pos := hh, isCompact := hF, subset := hFQ }) := by
  have hI : Ioo a T ⊆ Ioo Q₀.bottom T := by
    intro t ht
    exact ⟨lt_of_le_of_lt hba ht.1, ht.2⟩
  have hT : Q₀.bottom < T := lt_of_le_of_lt hba haT
  have hEU := (henergy j T hT).1
  have hEV := (henergy j T hT).2.2
  have hEU' := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
    (h := hEU) (Set.Subset.rfl) hI
  have hEV' := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
    (h := hEV) (Set.Subset.rfl) hI
  have hUsec := (hcompat j T hT).1.2
  have hVsec := (hcompat j T hT).2.2.2
  obtain ⟨B₂, hL2⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_hpath_uniform_L2_slices hT
      (pathsE j T hT) (pathsU j T hT) (u j) (v j) hUsec hVsec
  have hL2' : ∀ᵐ t ∂volume.restrict (Ioo a T),
      MemLp (fun x => u j (x,t)) 2 (volume.restrict Q₀.domain.carrier) ∧
      MemLp (fun x => v j (x,t)) 2 (volume.restrict Q₀.domain.carrier) ∧
      (∫ x in Q₀.domain.carrier, |u j (x,t)|^2) +
        (∫ x in Q₀.domain.carrier, |v j (x,t)|^2) ≤ B₂ := by
    filter_upwards [ae_mono (Measure.restrict_mono hI le_rfl) hL2.2] with t ht
    simpa only [PParabolic.FunctionSpaces.spatialMeasure] using ht
  have hμslab : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      Q₀.domain.carrier a T = volume.restrict (PParabolic.spaceTimeCylinder
        Q₀.domain.carrier a T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hpositive : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      Q₀.domain.carrier a T, 0 ≤ v j y - u j y ∧ v j y - u j y ≤ h := by
    rw [hμslab]
    filter_upwards [ae_restrict_mem
      ((Q₀.domain.geometry.1.prod isOpen_Ioo).measurableSet)] with y hy
    have hy' : y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom := by
      change y.1 ∈ Q₀.domain.carrier ∧ a < y.2 ∧ y.2 < T at hy
      exact ⟨hy.1, lt_of_le_of_lt hba hy.2.1⟩
    have hu := hbounds j y hy'
    have hv := hbounds j y hy'
    exact ⟨sub_nonneg.mpr (horder j y hy'), by linarith [hu.1, hv.2.2.2.2.2]⟩
  have hχ : Continuous (PParabolic.GeneralReference.maxObstacle ψ φ).function := by
    change Continuous (fun y => max (ψ.function y) (φ.function y))
    exact hψ.max hφ
  have hχh : ∀ y, 0 ≤ (PParabolic.GeneralReference.maxObstacle ψ φ).function y ∧
      (PParabolic.GeneralReference.maxObstacle ψ φ).function y ≤ h := by
    intro y
    change 0 ≤ max (ψ.function y) (φ.function y) ∧
      max (ψ.function y) (φ.function y) ≤ h
    exact ⟨le_max_of_le_left (PParabolic.GeneralReference.ObstacleDatum.nonneg ψ y),
      max_le (hψh y) (hφh y)⟩
  have hψh' : ∀ y, 0 ≤ ψ.function y ∧ ψ.function y ≤ h := fun y =>
    ⟨PParabolic.GeneralReference.ObstacleDatum.nonneg ψ y, hψh y⟩
  have htrace := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_pair_zero_trace
    hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1
    (PParabolic.old_energy_exponent_bridge hn hp) hT (j + 1) h hh.le
    (PParabolic.GeneralReference.maxObstacle ψ φ).function ψ.function hχ hψ
    hχh hψh' (pathsU j T hT) (pathsE j T hT)
    (hsolution j T hT).2.2 (hsolution j T hT).1
    (v j) (u j) (GU j) (GE j) hEV hEU hVsec hUsec
  have htrace' : ∀ᵐ t ∂volume.restrict (Ioo a T),
      ∃ w : PParabolic.FunctionSpaces.W10pFunction Q₀.domain.carrier p.q,
        (fun x => v j (x,t) - u j (x,t)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
          w.toW1pFunction.toFun ∧
        (fun x i => (GU j (x,t) - GE j (x,t)) i) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier] w.toW1pFunction.grad :=
    ae_mono (Measure.restrict_mono hI le_rfl) htrace
  have hsourceMass := PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.source_capacity_mass
    hn p hp Q h hh ψ φ hψ hφ hψh hφh F hF hFQ hφF Q₀ hQdom hQbottom hQtop hsψ hsχ
    hpE pathsE pathsF pathsU u z v GE GF GU hsolution hcompat hbounds henergy
    hintegrable horder hsourceorder
  rcases hsourceMass j with
    ⟨ν, _hνloc, _hνreg, _hνsupp, _hrnonneg, _hrzero, _hrintegrable, _hνdensity,
      _hνmass, _hadmissible, _hcapmass, _hνfinite, hsliceMass⟩
  have hmass : ∀ᵐ t ∂volume.restrict (Ioo a T),
      (∫⁻ x in Q₀.domain.carrier, ENNReal.ofReal (v j (x,t) - u j (x,t))) ≤
        PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
          { toReferenceCylinder := Q, height := h, compactSet := F,
            height_pos := hh, isCompact := hF, subset := hFQ } := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [PParabolic.FunctionSpaces.spatialMeasure] using
      (hsliceMass T hT t ⟨le_of_lt (lt_of_le_of_lt hba ht.1), le_of_lt ht.2⟩).2.2
  exact ⟨hEU', hEV', ⟨B₂, hL2'⟩, ⟨h, hpositive⟩, htrace', hmass⟩

private theorem penalty_source_equation_on_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hpThreshold : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T)
    (N : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ h)
    (path : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hsolution : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hD hDb hpThreshold hbt 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) path)
    (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior path t : PParabolic.Space n → ℝ))
    (hUbound : ∀ y ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ U y) :
    ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, (N : ℝ) * max (ψ y - U y) 0 * η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  obtain ⟨raw, Graw, hrawEnergy, _hrawSuper, hrawSection, hrawEquation⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source
      hn p hD hDb hpThreshold hbt
      N h hh ψ hψ hψbound path hsolution
  have hsection' : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => raw (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => U (x,t)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hrawSection, hsection] with t hraw hU
    filter_upwards [hraw, hU] with x hraw hU
    exact hraw.trans hU.symm
  have hrawEq : raw =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] U :=
    smoothing_ae_eq_of_sections hrawEnergy henergy hsection'
  have hrawEnergy' :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hrawEnergy) hrawEq EventuallyEq.rfl
  have hgrad :=
    (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique
      p hD hD U Graw G hrawEnergy' henergy).1
  have hgrad' : Graw =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] G := by
    simpa only [inter_self, max_self, min_self] using hgrad
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  intro η
  have hweakAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G η.val =ᵐ[
      volume.restrict (PParabolic.spaceTimeCylinder D b T)]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw Graw η.val := by
    rw [← hμ]
    filter_upwards [hrawEq, hgrad'] with y hval hG
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hval, hG]
  have hsourceAE : (fun y => (N : ℝ) * max (ψ y - U y) 0) =ᵐ[
      volume.restrict (PParabolic.spaceTimeCylinder D b T)]
      (fun y => (N : ℝ) * max (ψ y - max (raw y) 0) 0) := by
    have hmem : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        y ∈ PParabolic.spaceTimeCylinder D b T := by
      rw [hμ]
      exact ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet
    rw [← hμ]
    filter_upwards [hrawEq, hmem] with y hval hy
    have hUy := hUbound y hy
    rw [hval, max_eq_left hUy]
  calc
    _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p raw Graw η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [hμ]
      exact integral_congr_ae hweakAE
    _ = ∫ y, (N : ℝ) * max (ψ y - max (raw y) 0) 0 * η.val y
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
      rw [hμ]
      exact hrawEquation η
    _ = ∫ y, (N : ℝ) * max (ψ y - U y) 0 * η.val y
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
      apply integral_congr_ae
      filter_upwards [hsourceAE.symm] with y hy
      rw [hy]
    _ = ∫ y, (N : ℝ) * max (ψ y - U y) 0 * η.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [hμ]


private theorem penalty_canonical_on_slab
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.GeneralReference.ReferenceDomain n)
    {b a T : ℝ} (hba : b ≤ a) (haT : a < T)
    (h : ℝ) (hh : 0 ≤ h)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ h)
    (path : PParabolic.FunctionSpaces.Evolution.HPath d.carrier b T)
    (N : ℕ)
    (hsolution : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      d.geometry.1 d.geometry.2.2.1 (PParabolic.old_energy_exponent_bridge hn hp)
      (lt_of_le_of_lt hba haT) 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) path)
    (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p d.carrier b T U G)
    (hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.carrier]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior path t : PParabolic.Space n → ℝ))
    (hcont : ContinuousOn U (closure d.carrier ×ˢ Icc b T))
    (hbound : ∀ y ∈ PParabolic.GeneralReference.continuation d b, 0 ≤ U y ∧ U y ≤ h) :
    ∀ z : PParabolic.spaceTimeCylinder d.carrier a T,
      ((U z.val : EReal) = PParabolic.pastEssLiminf
          (PParabolic.spaceTimeCylinder d.carrier a T) U z ∧
        (U z.val : EReal) = PParabolic.essLiminf
          (PParabolic.spaceTimeCylinder d.carrier a T) U z) := by
  let U₀ := PParabolic.spaceTimeCylinder d.carrier b T
  let U₁ := PParabolic.spaceTimeCylinder d.carrier a T
  have hU₀open : IsOpen U₀ := d.geometry.1.prod isOpen_Ioo
  have hU₁open : IsOpen U₁ := d.geometry.1.prod isOpen_Ioo
  have hU₁subset : U₁ ⊆ U₀ := by
    intro y hy
    change y.1 ∈ d.carrier ∧ a < y.2 ∧ y.2 < T at hy
    change y.1 ∈ d.carrier ∧ b < y.2 ∧ y.2 < T
    exact ⟨hy.1, lt_of_le_of_lt hba hy.2.1, hy.2.2⟩
  obtain ⟨raw, Graw, hrawEnergy, hrawSuper, hrawSection, _hrawEquation⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source
      hn p d.geometry.1 d.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp) (lt_of_le_of_lt hba haT)
      N h hh ψ hψ hψbound path hsolution
  have hrawSection' : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => raw (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.carrier]
        (fun x => U (x,t)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hrawSection, hsection] with t hraw hU
    filter_upwards [hraw, hU] with x hraw hU
    exact hraw.trans hU.symm
  have hrawEq : raw =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      d.carrier b T] U :=
    smoothing_ae_eq_of_sections hrawEnergy henergy hrawSection'
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure d.carrier b T =
      volume.restrict U₀ := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hrawEq' : raw =ᵐ[volume.restrict U₀] U := by
    rw [← hμ]
    exact hrawEq
  have hweakRaw : PParabolic.IsWeakSupersolution p U₀ raw :=
    PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hrawSuper)
  have hweak : PParabolic.IsWeakSupersolution p U₀ U :=
    PParabolic.IsWeakSupersolution.congr_ae_open p U₀ hU₀open raw U hweakRaw hrawEq'
  have hcont' : ContinuousOn U U₀ := by
    apply hcont.mono
    intro y hy
    change y.1 ∈ d.carrier ∧ b < y.2 ∧ y.2 < T at hy
    exact ⟨subset_closure hy.1, ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩⟩
  have hsuper : PParabolic.IsSuperparabolic p U₀ (fun y => (U y : EReal)) :=
    PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
      hn p U₀ hU₀open U hcont' hweak
  have hsuper' := PParabolic.IsSuperparabolic.restrict_open hsuper hU₁open hU₁subset
  have hlocal : ∀ y ∈ U₁, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 y ∧
      ∃ M : ℝ, ∀ z ∈ S ∩ U₁, |U z| ≤ M := by
    intro y hy
    refine ⟨Set.univ, univ_mem, h, ?_⟩
    intro z hz
    have hzCont : z ∈ PParabolic.GeneralReference.continuation d b := by
      have hz' : z ∈ U₁ := hz.2
      change z.1 ∈ d.carrier ∧ a < z.2 ∧ z.2 < T at hz'
      exact ⟨hz'.1, lt_of_le_of_lt hba hz'.2.1⟩
    have hbnd := hbound z hzCont
    simpa only [abs_of_nonneg hbnd.1] using hbnd.2
  have hcanonical := PParabolic.IsSuperparabolic.eq_essLiminf hn p (Or.inr hp)
    U₁ hU₁open U hsuper' hlocal
  intro z
  exact hcanonical z z.property

private theorem balayage_canonical
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b h : ℝ)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψh : ∀ y, ψ.function y ≤ h) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.GeneralReference.continuation D b,
        (U z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z) ∧
      ∀ z : PParabolic.GeneralReference.continuation D b,
        ((U z.val : EReal) = PParabolic.pastEssLiminf
            (PParabolic.GeneralReference.continuation D b) U z ∧
          (U z.val : EReal) = PParabolic.essLiminf
            (PParabolic.GeneralReference.continuation D b) U z) := by
  obtain ⟨U, hU⟩ := PParabolic.Internal.TierC.balayage_properties
    hn p (Or.inr hp) D b ψ
  let Ω := PParabolic.GeneralReference.continuation D b
  have hΩopen : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hlocal : ∀ y ∈ Ω, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 y ∧
      ∃ M : ℝ, ∀ z ∈ S ∩ Ω, |U z| ≤ M := by
    intro y hy
    refine ⟨Set.univ, univ_mem, h, ?_⟩
    intro z hz
    have hnonneg := hU.2.2.2.1 z hz.2
    have hbounded := hU.2.2.2.2.1 h hψh z hz.2
    simpa only [abs_of_nonneg hnonneg] using hbounded
  have hcanonical := PParabolic.IsSuperparabolic.eq_essLiminf hn p (Or.inr hp)
    Ω hΩopen U hU.2.1 hlocal
  refine ⟨U, hU.1, ?_⟩
  intro z
  exact hcanonical z.val z.property

set_option linter.style.haveILetI false in
private theorem smoothing_slab_residual
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val)
    (Q₀ : PParabolic.GeneralReference.ReferenceCylinder n) (h : ℝ)
    (hh : 0 < h)
    (ψ φ : PParabolic.GeneralReference.ObstacleDatum Q₀.domain Q₀.bottom)
    (hψ : Continuous ψ.function) (hφ : Continuous φ.function)
    (hψh : ∀ y, ψ.function y ≤ h) (hφh : ∀ y, φ.function y ≤ h)
    (tstar : ℝ) (htime : ∀ y ∈ tsupport φ.function, y.2 ≤ tstar)
    {a T : ℝ} (hbt : Q₀.bottom ≤ a) (hstarA : tstar ≤ a) (haT : a < T)
    (hpE : PParabolic.IsEnergyExponent n p)
    (pathsE pathsF pathsU : ℕ → (T : ℝ) → (hT : Q₀.bottom < T) →
      PParabolic.FunctionSpaces.Evolution.HPath Q₀.domain.carrier Q₀.bottom T)
    (u z v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (GE GF GU : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : ∀ j T (hT : Q₀.bottom < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ.function)
        (pathsE j T hT) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) φ.function)
        (pathsF j T hT) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1)
          (PParabolic.GeneralReference.maxObstacle ψ φ).function)
        (pathsU j T hT))
    (hcompat : ∀ j T (hT : Q₀.bottom < T),
      (ContinuousOn (u j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsE j T hT) t :
              PParabolic.Space n → ℝ))) ∧
      (ContinuousOn (z j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => z j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsF j T hT) t :
              PParabolic.Space n → ℝ))) ∧
      (ContinuousOn (v j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
          (fun x => v j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsU j T hT) t :
              PParabolic.Space n → ℝ)))
    (hbounds : ∀ j y, y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      0 ≤ u j y ∧ u j y ≤ h ∧ 0 ≤ z j y ∧ z j y ≤ h ∧ 0 ≤ v j y ∧ v j y ≤ h)
    (henergy : ∀ j T (_hT : Q₀.bottom < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (u j) (GE j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (z j) (GF j) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier Q₀.bottom T
        (v j) (GU j))
    (houtside : ∀ j y, y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      y ∉ tsupport φ.function →
      ((j + 1 : ℕ) : ℝ) *
          max ((PParabolic.GeneralReference.maxObstacle ψ φ).function y - v j y) 0 -
        ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0 ≤ 0)
    (hDb : Bornology.IsBounded Q₀.domain.carrier) (j : ℕ) :
    ∀ η : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder Q₀.domain.carrier a T),
      (∀ y, 0 ≤ η.val y) →
      (∫ y,
        -(v j y-u j y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GU j y)-PParabolic.Equation.pFlux p (GE j y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Q₀.domain.carrier a T) ≤ 0 := by
  let D := Q₀.domain.carrier
  let b := Q₀.bottom
  let χ := (PParabolic.GeneralReference.maxObstacle ψ φ).function
  let rE : PParabolic.Space n × ℝ → ℝ := fun y =>
    ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0
  let rUnion : PParabolic.Space n × ℝ → ℝ := fun y =>
    ((j + 1 : ℕ) : ℝ) * max (χ y - v j y) 0
  have hT : b < T := lt_of_le_of_lt hbt haT
  have hψbound : ∀ y, 0 ≤ ψ.function y ∧ ψ.function y ≤ h := fun y =>
    ⟨PParabolic.GeneralReference.ObstacleDatum.nonneg ψ y, hψh y⟩
  have hχ : Continuous χ := by
    change Continuous (fun y => max (ψ.function y) (φ.function y))
    exact hψ.max hφ
  have hχbound : ∀ y, 0 ≤ χ y ∧ χ y ≤ h := by
    intro y
    change 0 ≤ max (ψ.function y) (φ.function y) ∧
      max (ψ.function y) (φ.function y) ≤ h
    exact ⟨le_max_of_le_left (PParabolic.GeneralReference.ObstacleDatum.nonneg ψ y),
      max_le (hψh y) (hφh y)⟩
  have hUbound (y : PParabolic.Space n × ℝ)
      (hy : y ∈ PParabolic.spaceTimeCylinder D b T) : 0 ≤ u j y := by
    have hy' : y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom := by
      change y.1 ∈ D ∧ b < y.2 ∧ y.2 < T at hy
      exact ⟨hy.1, hy.2.1⟩
    exact (hbounds j y hy').1
  have hVbound (y : PParabolic.Space n × ℝ)
      (hy : y ∈ PParabolic.spaceTimeCylinder D b T) : 0 ≤ v j y := by
    have hy' : y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom := by
      change y.1 ∈ D ∧ b < y.2 ∧ y.2 < T at hy
      exact ⟨hy.1, hy.2.1⟩
    exact (hbounds j y hy').2.2.2.2.1
  have hEqU := penalty_source_equation_on_representative hn p
    Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1
    (PParabolic.old_energy_exponent_bridge hn hp) hT (j + 1) h hh.le
    ψ.function hψ hψbound (pathsE j T hT) (hsolution j T hT).1 (u j) (GE j)
    (henergy j T hT).1 (hcompat j T hT).1.2 hUbound
  have hEqV := penalty_source_equation_on_representative hn p
    Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1
    (PParabolic.old_energy_exponent_bridge hn hp) hT (j + 1) h hh.le
    χ hχ hχbound (pathsU j T hT) (hsolution j T hT).2.2 (v j) (GU j)
    (henergy j T hT).2.2 (hcompat j T hT).2.2.2 hVbound
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  have hfiniteD : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  letI : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hfMeas : AEStronglyMeasurable rUnion μ := by
    dsimp [rUnion, χ]
    exact (aemeasurable_const.mul ((hχ.aemeasurable.sub
      ((henergy j T hT).2.2.value_memLp.aestronglyMeasurable.aemeasurable)).max aemeasurable_const)).aestronglyMeasurable
  have hgMeas : AEStronglyMeasurable rE μ := by
    dsimp [rE]
    exact (aemeasurable_const.mul ((hψ.aemeasurable.sub
      ((henergy j T hT).1.value_memLp.aestronglyMeasurable.aemeasurable)).max aemeasurable_const)).aestronglyMeasurable
  have hfBound : ∀ᵐ y ∂μ, ‖rUnion y‖ ≤ ((j + 1 : ℕ) : ℝ) * h := by
    have hμeq : μ = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
      dsimp [μ]
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    rw [hμeq]
    filter_upwards [ae_restrict_mem (Q₀.domain.geometry.1.prod isOpen_Ioo).measurableSet]
      with y hy
    have hv := hVbound y hy
    have hχ' := hχbound y
    simp only [rUnion, χ]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le (le_trans (sub_le_self _ hv) hχ'.2) hh.le) (Nat.cast_nonneg _)
  have hgBound : ∀ᵐ y ∂μ, ‖rE y‖ ≤ ((j + 1 : ℕ) : ℝ) * h := by
    have hμeq : μ = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
      dsimp [μ]
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    rw [hμeq]
    filter_upwards [ae_restrict_mem (Q₀.domain.geometry.1.prod isOpen_Ioo).measurableSet]
      with y hy
    have hu := hUbound y hy
    have hψ' := hψbound y
    simp only [rE]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le (le_trans (sub_le_self _ hu) hψ'.2) hh.le) (Nat.cast_nonneg _)
  have hf : MemLp rUnion (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hfMeas (((j + 1 : ℕ) : ℝ) * h) hfBound
  have hg : MemLp rE (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hgMeas (((j + 1 : ℕ) : ℝ) * h) hgBound
  have hfg : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D b T),
      y ∈ PParabolic.spaceTimeCylinder D a T → rUnion y - rE y ≤ 0 := by
    filter_upwards [ae_restrict_mem (Q₀.domain.geometry.1.prod isOpen_Ioo).measurableSet]
      with y hy
    intro hyLate
    have hyCont : y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom := by
      change y.1 ∈ D ∧ b < y.2 ∧ y.2 < T at hy
      exact ⟨hy.1, hy.2.1⟩
    have hnot : y ∉ tsupport φ.function := by
      intro hsup
      have htime' := htime y hsup
      change y.1 ∈ D ∧ a < y.2 ∧ y.2 < T at hyLate
      linarith
    simpa [rUnion, rE, χ] using houtside j y hyCont hnot
  exact smoothing_late_difference_residual p (D := Q₀.domain.carrier)
    Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hbt haT (u j) (v j) (GE j) (GU j)
    ((henergy j T hT).1) ((henergy j T hT).2.2) rUnion rE hf hg hEqV hEqU hfg

/- The following theorem packages one common finite-horizon family for every slab and penalty index. -/

/-- Choose one common penalty family and derive all data for arbitrary-open-domain difference smoothing on every finite slab after the added source ends, starting at the later of that time and the common bottom. The family also has canonical past and full essential-liminf representatives on each slab. (manuscript, `thm:removal`) -/
theorem smoothing_inputs
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Q : PParabolic.GeneralReference.ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
    (ψ φ : PParabolic.GeneralReference.ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hφ : Continuous φ.function)
    (hψh : ∀ y, ψ.function y ≤ h) (hφh : ∀ y, φ.function y ≤ h)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFQ : F ⊆ PParabolic.GeneralReference.cylinder Q)
    (hφF : tsupport φ.function ⊆ F)
    (tstar : ℝ) (htime : ∀ y ∈ tsupport φ.function, y.2 ≤ tstar) :
    ∃ Uψ : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.GeneralReference.continuation Q.domain Q.bottom,
        (Uψ z.val : EReal) = PParabolic.GeneralReference.balayage p Q.domain Q.bottom ψ z) ∧
      (∀ z : PParabolic.GeneralReference.continuation Q.domain Q.bottom,
        (Uψ z.val : EReal) = PParabolic.pastEssLiminf
          (PParabolic.GeneralReference.continuation Q.domain Q.bottom) Uψ z ∧
        (Uψ z.val : EReal) = PParabolic.essLiminf
          (PParabolic.GeneralReference.continuation Q.domain Q.bottom) Uψ z) ∧
    ∃ Uχ : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.GeneralReference.continuation Q.domain Q.bottom,
        (Uχ z.val : EReal) = PParabolic.GeneralReference.balayage p Q.domain Q.bottom
          (PParabolic.GeneralReference.maxObstacle ψ φ) z) ∧
      (∀ z : PParabolic.GeneralReference.continuation Q.domain Q.bottom,
        (Uχ z.val : EReal) = PParabolic.pastEssLiminf
          (PParabolic.GeneralReference.continuation Q.domain Q.bottom) Uχ z ∧
        (Uχ z.val : EReal) = PParabolic.essLiminf
          (PParabolic.GeneralReference.continuation Q.domain Q.bottom) Uχ z) ∧
    0 ≤ (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
      { toReferenceCylinder := Q, height := h, compactSet := F,
        height_pos := hh, isCompact := hF, subset := hFQ }).toReal ∧
    ∃ Q₀ : PParabolic.GeneralReference.ReferenceCylinder n,
      Q₀.domain = Q.domain ∧ Q₀.bottom = Q.bottom ∧ Q.top < Q₀.top ∧
      tsupport ψ.function ⊆ PParabolic.GeneralReference.cylinder Q₀ ∧
      tsupport (PParabolic.GeneralReference.maxObstacle ψ φ).function ⊆
        PParabolic.GeneralReference.cylinder Q₀ ∧
      ∃ hpE : PParabolic.IsEnergyExponent n p,
      ∃ pathsE pathsF pathsU : ℕ → (T : ℝ) → (hT : Q₀.bottom < T) →
        PParabolic.FunctionSpaces.Evolution.HPath Q₀.domain.carrier Q₀.bottom T,
      ∃ u z v : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ GE GF GU : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j T (hT : Q₀.bottom < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ.function)
          (pathsE j T hT) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) φ.function)
          (pathsF j T hT) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1)
            (PParabolic.GeneralReference.maxObstacle ψ φ).function)
          (pathsU j T hT)) ∧
      (∀ j T (hT : Q₀.bottom < T),
        (ContinuousOn (u j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
            (fun x => u j (x, t.val)) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior
                (pathsE j T hT) t : PParabolic.Space n → ℝ))) ∧
        (ContinuousOn (z j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
            (fun x => z j (x, t.val)) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior
                (pathsF j T hT) t : PParabolic.Space n → ℝ))) ∧
        (ContinuousOn (v j) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom T) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure Q₀.bottom T,
            (fun x => v j (x, t.val)) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior
                (pathsU j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j y, y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
        0 ≤ u j y ∧ u j y ≤ h ∧ 0 ≤ z j y ∧ z j y ≤ h ∧ 0 ≤ v j y ∧ v j y ≤ h) ∧
      (∀ j T (_hT : Q₀.bottom < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier
          Q₀.bottom T (u j) (GE j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier
          Q₀.bottom T (z j) (GF j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier
          Q₀.bottom T (v j) (GU j)) ∧
      (∀ j,
        Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0)
          (volume.restrict (PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom)) ∧
        Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0)
          (volume.restrict (PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom)) ∧
        Integrable (fun y => ((j + 1 : ℕ) : ℝ) * max
          ((PParabolic.GeneralReference.maxObstacle ψ φ).function y - v j y) 0)
          (volume.restrict (PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom))) ∧
      (∀ j y, y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
        u j y ≤ v j y ∧
        ((j + 1 : ℕ) : ℝ) * max
            ((PParabolic.GeneralReference.maxObstacle ψ φ).function y - v j y) 0 ≤
          ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0 +
            ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0 ∧
        (y ∉ tsupport φ.function →
          ((j + 1 : ℕ) : ℝ) * max
              ((PParabolic.GeneralReference.maxObstacle ψ φ).function y - v j y) 0 -
            ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0 ≤ 0)) ∧
      (∀ j T (_hLate : max tstar Q₀.bottom < T),
        let a := max tstar Q₀.bottom
        let O := PParabolic.spaceTimeCylinder Q₀.domain.carrier a T
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier a T
            (u j) (GE j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Q₀.domain.carrier a T
            (v j) (GU j) ∧
        (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a T),
          MemLp (fun x => u j (x,t)) 2 (volume.restrict Q₀.domain.carrier) ∧
          MemLp (fun x => v j (x,t)) 2 (volume.restrict Q₀.domain.carrier) ∧
          (∫ x in Q₀.domain.carrier, |u j (x,t)|^2) +
            (∫ x in Q₀.domain.carrier, |v j (x,t)|^2) ≤ B) ∧
        (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            Q₀.domain.carrier a T, 0 ≤ v j y - u j y ∧ v j y - u j y ≤ B) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a T),
          ∃ w : PParabolic.FunctionSpaces.W10pFunction Q₀.domain.carrier p.q,
            (fun x => v j (x,t) - u j (x,t)) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
              w.toW1pFunction.toFun ∧
            (fun x i => (GU j (x,t)-GE j (x,t)) i) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure Q₀.domain.carrier]
              w.toW1pFunction.grad) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule O, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(v j y-u j y) *
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
              inner ℝ (PParabolic.Equation.pFlux p (GU j y)-PParabolic.Equation.pFlux p (GE j y))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
              Q₀.domain.carrier a T) ≤ 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a T),
          (∫⁻ x in Q₀.domain.carrier,
            ENNReal.ofReal (v j (x,t)-u j (x,t))) ≤
            PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
              { toReferenceCylinder := Q, height := h, compactSet := F,
                height_pos := hh, isCompact := hF, subset := hFQ }) ∧
        (∃ M : ℝ,
          M = (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
            { toReferenceCylinder := Q, height := h, compactSet := F,
              height_pos := hh, isCompact := hF, subset := hFQ }).toReal ∧
          0 ≤ M ∧
          ∀ᵐ t ∂volume.restrict (Ioo a T),
            (∫⁻ x in Q₀.domain.carrier,
              ENNReal.ofReal (v j (x,t)-u j (x,t))) ≤ ENNReal.ofReal M) ∧
        (∀ z₀ : O,
          ((u j z₀.val : EReal) = PParabolic.pastEssLiminf O (u j) z₀ ∧
            (u j z₀.val : EReal) = PParabolic.essLiminf O (u j) z₀) ∧
          ((v j z₀.val : EReal) = PParabolic.pastEssLiminf O (v j) z₀ ∧
            (v j z₀.val : EReal) = PParabolic.essLiminf O (v j) z₀))) := by
  classical
  obtain ⟨Q₀, hQdom, hQbottom, hQtop, hψQ₀, _hφQ, _hφQ₀, hχQ₀, _hUnionQ₀,
      hpE, pathsE, pathsF, pathsU, u, z, v, GE, GF, GU,
      hsolution, hcompat, _hzero, hbounds, _hgrad, henergy, hintegrable,
      hcomparison⟩ :=
    PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.exists_common_penalty_families_with_order_and_source_bounds hn p hp Q h hh ψ φ hψ hφ
      hψh hφh F hF hFQ hφF tstar htime
  have horder : ∀ j y, y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      u j y ≤ v j y := by
    intro j y hy
    exact (hcomparison j y hy).1
  have hsourceorder : ∀ j y,
      y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      ((j + 1 : ℕ) : ℝ) * max
          ((PParabolic.GeneralReference.maxObstacle ψ φ).function y - v j y) 0 ≤
        ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0 +
          ((j + 1 : ℕ) : ℝ) * max (φ.function y - z j y) 0 := by
    intro j y hy
    exact (hcomparison j y hy).2.2.1
  have houtside : ∀ j y,
      y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      y ∉ tsupport φ.function →
      ((j + 1 : ℕ) : ℝ) * max
          ((PParabolic.GeneralReference.maxObstacle ψ φ).function y - v j y) 0 -
        ((j + 1 : ℕ) : ℝ) * max (ψ.function y - u j y) 0 ≤ 0 := by
    intro j y hy hnot
    exact (hcomparison j y hy).2.2.2 hnot
  let ψ₀ : PParabolic.GeneralReference.ObstacleDatum Q₀.domain Q₀.bottom :=
    { function := ψ.function
      nonneg := ψ.nonneg
      bounded := ψ.bounded
      compactSupport := ψ.compactSupport
      support_subset := by simpa only [hQdom, hQbottom] using ψ.support_subset }
  let φ₀ : PParabolic.GeneralReference.ObstacleDatum Q₀.domain Q₀.bottom :=
    { function := φ.function
      nonneg := φ.nonneg
      bounded := φ.bounded
      compactSupport := φ.compactSupport
      support_subset := by simpa only [hQdom, hQbottom] using φ.support_subset }
  have houtside₀ : ∀ j y,
      y ∈ PParabolic.GeneralReference.continuation Q₀.domain Q₀.bottom →
      y ∉ tsupport φ₀.function →
      ((j + 1 : ℕ) : ℝ) * max
          ((PParabolic.GeneralReference.maxObstacle ψ₀ φ₀).function y - v j y) 0 -
        ((j + 1 : ℕ) : ℝ) * max (ψ₀.function y - u j y) 0 ≤ 0 := by
    intro j y hy hnot
    simpa [ψ₀, φ₀, PParabolic.GeneralReference.maxObstacle] using houtside j y hy hnot
  have hcapFinite : PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
      { toReferenceCylinder := Q, height := h, compactSet := F,
        height_pos := hh, isCompact := hF, subset := hFQ } < ⊤ :=
    (PParabolic.Internal.TierC.capacitaryMeasure_continuation hn p (Or.inr hp)
      { toReferenceCylinder := Q, height := h, compactSet := F,
        height_pos := hh, isCompact := hF, subset := hFQ }).2.2.2.2
  have hχupper : ∀ y, (PParabolic.GeneralReference.maxObstacle ψ φ).function y ≤ h := by
    intro y
    change max (ψ.function y) (φ.function y) ≤ h
    exact max_le (hψh y) (hφh y)
  obtain ⟨Uψ, hUψ, hcanonicalψ⟩ := balayage_canonical hn p hp
    Q.domain Q.bottom h ψ hψh
  obtain ⟨Uχ, hUχ, hcanonicalχ⟩ := balayage_canonical hn p hp
    Q.domain Q.bottom h (PParabolic.GeneralReference.maxObstacle ψ φ) hχupper
  refine ⟨Uψ, hUψ, hcanonicalψ, Uχ, hUχ, hcanonicalχ,
    ENNReal.toReal_nonneg, ?_⟩
  refine ⟨Q₀, hQdom, hQbottom, hQtop, hψQ₀, hχQ₀,
    hpE, pathsE, pathsF, pathsU, u, z, v, GE, GF, GU,
    hsolution, hcompat, hbounds, henergy, hintegrable, ?_, ?_⟩
  · intro j y hy
    exact ⟨horder j y hy, hsourceorder j y hy, houtside j y hy⟩
  · intro j T _hLate
    let a := max tstar Q₀.bottom
    have hba : Q₀.bottom ≤ a := le_max_right _ _
    have hstarA : tstar ≤ a := le_max_left _ _
    have haT : a < T := _hLate
    have hT : Q₀.bottom < T := lt_of_le_of_lt hba haT
    have hslice := smoothing_slab_mass_trace hn p hp Q h hh ψ φ hψ hφ hψh hφh
      F hF hFQ hφF Q₀ hQdom hQbottom hQtop hψQ₀ hχQ₀ hpE pathsE pathsF pathsU
      u z v GE GF GU hsolution hcompat hbounds henergy hintegrable horder hsourceorder
      hba haT j
    have hres := smoothing_slab_residual hn p hp Q₀ h hh ψ₀ φ₀ hψ hφ hψh hφh
      tstar htime hba hstarA haT hpE pathsE pathsF pathsU u z v GE GF GU
      hsolution hcompat hbounds henergy houtside₀ Q₀.domain.geometry.2.2.1 j
    have hψbound : ∀ y, 0 ≤ ψ.function y ∧ ψ.function y ≤ h := fun y =>
      ⟨PParabolic.GeneralReference.ObstacleDatum.nonneg ψ y, hψh y⟩
    have hχ : Continuous (PParabolic.GeneralReference.maxObstacle ψ φ).function := by
      change Continuous (fun y => max (ψ.function y) (φ.function y))
      exact hψ.max hφ
    have hχbound : ∀ y, 0 ≤ (PParabolic.GeneralReference.maxObstacle ψ φ).function y ∧
        (PParabolic.GeneralReference.maxObstacle ψ φ).function y ≤ h := by
      intro y
      change 0 ≤ max (ψ.function y) (φ.function y) ∧
        max (ψ.function y) (φ.function y) ≤ h
      exact ⟨le_max_of_le_left (PParabolic.GeneralReference.ObstacleDatum.nonneg ψ y),
        max_le (hψh y) (hφh y)⟩
    have hcanU := penalty_canonical_on_slab hn p hp Q₀.domain hba haT h hh.le
      ψ.function hψ (fun y => ⟨PParabolic.GeneralReference.ObstacleDatum.nonneg ψ y, hψh y⟩)
      (pathsE j T hT) (j + 1) (hsolution j T hT).1 (u j) (GE j)
      (henergy j T hT).1 (hcompat j T hT).1.2 (hcompat j T hT).1.1
      (fun y hy => ⟨(hbounds j y hy).1, (hbounds j y hy).2.1⟩)
    have hcanV := penalty_canonical_on_slab hn p hp Q₀.domain hba haT h hh.le
      (PParabolic.GeneralReference.maxObstacle ψ φ).function hχ hχbound
      (pathsU j T hT) (j + 1) (hsolution j T hT).2.2 (v j) (GU j)
      (henergy j T hT).2.2 (hcompat j T hT).2.2.2 (hcompat j T hT).2.2.1
      (fun y hy => ⟨(hbounds j y hy).2.2.2.2.1,
        (hbounds j y hy).2.2.2.2.2⟩)
    have hmassReal : ∃ M : ℝ,
        M = (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
          { toReferenceCylinder := Q, height := h, compactSet := F,
            height_pos := hh, isCompact := hF, subset := hFQ }).toReal ∧
        0 ≤ M ∧
        ∀ᵐ t ∂volume.restrict (Ioo a T),
          (∫⁻ x in Q₀.domain.carrier,
            ENNReal.ofReal (v j (x,t)-u j (x,t))) ≤ ENNReal.ofReal M := by
      refine ⟨(PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
        { toReferenceCylinder := Q, height := h, compactSet := F,
          height_pos := hh, isCompact := hF, subset := hFQ }).toReal, rfl,
        ENNReal.toReal_nonneg, ?_⟩
      have hcapEq := ENNReal.ofReal_toReal (ne_of_lt hcapFinite)
      filter_upwards [hslice.2.2.2.2.2] with t ht
      rw [hcapEq]
      exact ht
    refine ⟨hslice.1, hslice.2.1, hslice.2.2.1, hslice.2.2.2.1,
      hslice.2.2.2.2.1, hres, hslice.2.2.2.2.2, hmassReal, ?_⟩
    intro z₀
    exact ⟨hcanU z₀, hcanV z₀⟩

end ExistsPotentialUnionSubLe

end PParabolic.Internal.TierC

end
