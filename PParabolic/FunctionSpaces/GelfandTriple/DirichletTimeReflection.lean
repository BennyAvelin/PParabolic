/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeReflection
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.API.DirichletDualMap
public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding

import PParabolic.FunctionSpaces.GelfandTriple.DirichletDualDensity
import PParabolic.FunctionSpaces.TimeDependent.RealTimeReflection
import PParabolic.FunctionSpaces.TimeDependent.DistributionalPrimitive

/-! The Dirichlet pivot map, scalar tensor tests, and time reflection identity. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.FunctionSpaces.DirichletSpace

/-- The exact value-to-dual map used for the distributional derivative of a
gradient-norm Dirichlet profile. -/
noncomputable def valueToDual
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : PParabolic.IsEnergyExponent n p) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  (PParabolic.FunctionSpaces.DirichletSpace.hToDual
    (hn := hn) (ho := ho) (hb := hb) hp).comp
  (PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (ho := ho) (hb := hb) hp)

/-- A scalar smooth time test multiplied by one fixed Dirichlet vector, as an
actual class in the fixed Bochner `Lp` carrier. -/
noncomputable def continuousTimeTensorToLp
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ} (φ : ℝ → ℝ) (hφ : Continuous φ)
    (x : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    {f : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) //
      f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => φ t.val • x)} := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let f : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => φ t.val • x
  let hBound := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc b T) hφ.continuousOn
  let M := Classical.choose hBound
  have hM : ∀ y ∈ Icc b T, ‖φ y‖ ≤ M := Classical.choose_spec hBound
  have hmem : MemLp f p.q μ := by
    apply MemLp.of_bound ((hφ.comp continuous_subtype_val).smul continuous_const).aestronglyMeasurable
      (M * ‖x‖)
    filter_upwards with t
    change ‖φ t.val • x‖ ≤ M * ‖x‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM t.val ⟨t.property.1.le, t.property.2.le⟩)
      (norm_nonneg x)
  exact ⟨hmem.toLp f, hmem.coeFn_toLp⟩

/-- From the genuine weak time derivative on the fixed gradient-norm Bochner
carrier, extract its exact dual density, its continuous dual-valued primitive,
and the three-piece reflection. The reflected profile is the reflection of the
original `Lp` class; the signed derivative changes sign on both reflected
pieces, the joins carry no test mass, and no identity is asserted across the
outer zero-extension endpoints. -/
theorem exists_time_reflection_with_dual_derivative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (u : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (L : StrongDual ℝ
      (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hW : ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
        (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ), HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        L (continuousTimeTensorToLp φ hφ.continuous x).val =
          -(∫ t, valueToDual
              (PParabolic.old_energy_exponent_bridge hn hp2) (u t) x * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ d : Lp (StrongDual ℝ
        (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
       ((NormedSpace.inclusionInDoubleDual ℝ
          (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).flip.lpPairing
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q d = L) ∧
        ‖d‖ = ‖L‖) ∧
      ∃ U : ContinuousMap (PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
          (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)),
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          valueToDual (PParabolic.old_energy_exponent_bridge hn hp2) (u t) =
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
          U t - U s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        ((fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
            valueToDual (PParabolic.old_energy_exponent_bridge hn hp2)
              (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t)) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)]
          (fun t => PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
        MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
        MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
        (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t‖ ^ p.q.toReal
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
          3 * ∫ t, ‖u t‖ ^ p.q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
        (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d t‖ ^ p.dual.q.toReal
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
          3 * ∫ t, ‖d t‖ ^ p.dual.q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
        (∀ (F : StrongDual ℝ (StrongDual ℝ
              (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)))
            (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo (2*b-T) (2*T-b) →
          (∫ t, F (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d
                (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
            -(∫ t, F (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d t) * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b))) := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let Xstar := StrongDual ℝ X
  let j : X →L[ℝ] Xstar := valueToDual
    (PParabolic.old_energy_exponent_bridge hn hp2)
  obtain ⟨d, hrep, hdNorm⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_time_dual_density_norm_eq (n := n) (hn := hn) (p := p)
      (ho := ho) (hb := hb) (b := b) (T := T) L
  have huInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => u t) μ :=
    (Lp.memLp u).integrable p.q_one_lt.le
  have hdInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t) μ :=
    (Lp.memLp d).integrable p.dual.q_one_lt.le
  have hjuInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) μ :=
    j.integrable_comp huInt
  have hpq0 : p.q ≠ 0 := by
    intro hq
    have hq' := p.q_toReal
    rw [hq] at hq'
    simp at hq'
    exact (ne_of_gt p.pos) hq'.symm
  have hpqtop : p.q ≠ (∞ : ℝ≥0∞) := by
    intro hq
    have hq' := p.q_toReal
    rw [hq] at hq'
    simp at hq'
    exact (ne_of_gt p.pos) hq'.symm
  have hdualQ0 : p.dual.q ≠ 0 := by
    intro hq
    have hq' := p.dual.q_toReal
    rw [hq] at hq'
    simp at hq'
    exact (ne_of_gt p.dual.pos) hq'.symm
  have hdualQtop : p.dual.q ≠ (∞ : ℝ≥0∞) := by
    intro hq
    have hq' := p.dual.q_toReal
    rw [hq] at hq'
    simp at hq'
    exact (ne_of_gt p.dual.pos) hq'.symm
  have hscalar (x : X) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo b T) :
      (∫ t, (j (u t)) x * deriv φ t.val ∂μ) =
        -(∫ t, d t x * φ t.val ∂μ) := by
    have hpair : L (continuousTimeTensorToLp φ hφ.continuous x).val =
        ∫ t, d t (φ t.val • x) ∂μ := by
      rw [← hrep, ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [(continuousTimeTensorToLp φ hφ.continuous x).property] with t ht
      rw [ht]
      simp only [ContinuousLinearMap.flip_apply]
      unfold NormedSpace.inclusionInDoubleDual
      rfl
    have hW' := hW x φ hφ hφc hφs
    rw [hpair] at hW'
    have hpair' : (∫ t, d t x * φ t.val ∂μ) =
        -(∫ t, (j (u t)) x * deriv φ t.val ∂μ) := by
      calc
        _ = ∫ t, d t (φ t.val • x) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun t => by
            simp only [map_smul, smul_eq_mul]
            rw [mul_comm])
        _ = _ := hW'
    linarith
  have hweak : ∀ (F : StrongDual ℝ Xstar) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t, F (j (u t)) * deriv φ t.val ∂μ) =
        -(∫ t, F (d t) * φ t.val ∂μ) := by
    intro F φ hφ hφc hφs
    obtain ⟨x, hx⟩ := PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) F
    have hFx (z : Xstar) : F z = z x := by
      rw [← hx]
      rfl
    have hleft : (∫ t, F (j (u t)) * deriv φ t.val ∂μ) =
        ∫ t, (j (u t)) x * deriv φ t.val ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t =>
        congrArg (fun z : ℝ => z * deriv φ t.val) (hFx (j (u t))))
    have hright : (∫ t, F (d t) * φ t.val ∂μ) =
        ∫ t, d t x * φ t.val ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t =>
        congrArg (fun z : ℝ => z * φ t.val) (hFx (d t)))
    rw [hleft, hscalar x φ hφ hφc hφs, ← hright]
  obtain ⟨U, hU, hinc⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_representative_of_weak_derivative
      hbt hjuInt hdInt hweak
  have hprofile := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_ae_path
    hbt U hdInt hU hinc
  have hjprofile :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        j (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)]
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) := by
    filter_upwards with t
    dsimp only [PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile]
    rw [map_add, map_add]
    split_ifs <;> simp only [map_zero]
  have hprofPath := hjprofile.trans hprofile
  have hprofileRpow :=
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.integral_norm_rpow_profile
      hbt (Lp.memLp u) hpq0 hpqtop
  have hderivativeRpow :=
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.integral_norm_rpow_derivative
      hbt (Lp.memLp d) hdualQ0 hdualQtop
  refine ⟨d, ⟨hrep, hdNorm⟩, U, hU, hinc, hprofPath,
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_profile (Lp.memLp u),
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_derivative (Lp.memLp d),
    hprofileRpow, hderivativeRpow, ?_⟩
  intro F φ hφ hφc hφs
  exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_test_identity
    hbt U hdInt F hφ hφc hφs


end PParabolic.FunctionSpaces.DirichletSpace
end
