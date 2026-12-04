/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedOscillationAlgebra
public import PParabolic.Regularity.Degenerate.ForcedSourcePaths
public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn

/-! Time-test calculations and affine-equation proofs for the shifted and
complementary functions. The reaction dual is retained explicitly. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Weak
private theorem testTimeDerivative_time_mul {n : ℕ}
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (s : ℝ) :
    ∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => φ y * (y.2-s)) z =
      φ z + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s) := by
  intro ⟨x,t⟩
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => φ y * (y.2-s)
  have hψ : ContDiff ℝ 1 ψ := hφ.mul (contDiff_snd.sub contDiff_const)
  have hφtime := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection hφ x t
  have htime := (hasDerivAt_id t).sub_const s
  have hprod := (hφtime.mul htime).deriv
  have hψtime := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection hψ x t
  calc
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t) = deriv (fun r => φ (x,r) * (r-s)) t :=
      hψtime.deriv.symm
    _ = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t) * (t-s) + φ (x,t) := by
      have hmul : (fun r : ℝ => φ (x,r) * (r-s)) =
          (fun r => φ (x,r)) * (fun r => id r-s) := by
        funext r
        rfl
      rw [hmul]
      simpa only [id_eq, mul_one] using hprod
    _ = φ (x,t) + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t) * (t-s) := by ring

private theorem integrable_timeCoordinate_testDerivative_global {n : ℕ}
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (s : ℝ) : Integrable (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s)) volume := by
  have hderC : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hφ
  have hcder : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := hcφ.fderiv_apply ℝ (0,1)
  have htimeC : Continuous (fun z : PParabolic.Space n × ℝ => z.2-s) :=
    continuous_snd.sub continuous_const
  have hprodC : Continuous (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s)) :=
    hderC.mul htimeC
  have hprodCompact : HasCompactSupport
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s)) := by
    apply HasCompactSupport.intro hcφ.isCompact
    intro z hz
    have hfd := fderiv_of_notMem_tsupport ℝ hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd, zero_apply, zero_mul]
  exact hprodC.integrable_of_hasCompactSupport hprodCompact

private theorem integral_timeCoordinate_testDerivative_global {n : ℕ}
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (s : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s) ∂volume) = -(∫ z, φ z ∂volume) := by
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => φ z * (z.2-s)
  have hψ : ContDiff ℝ 1 ψ := hφ.mul (contDiff_snd.sub contDiff_const)
  have hcψ : HasCompactSupport ψ := by
    apply HasCompactSupport.intro hcφ.isCompact
    intro z hz
    have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [ψ, hzero]
  have hψzero : (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z ∂volume) = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero hψ hcψ
  have hφI : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hcφ
  have htermI : Integrable (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s)) volume :=
    integrable_timeCoordinate_testDerivative_global hφ hcφ s
  have htotal : (∫ z, φ z ∂volume) +
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s) ∂volume = 0 := by
    calc
      _ = ∫ z, φ z + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s) ∂volume :=
        (integral_add hφI htermI).symm
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact (testTimeDerivative_time_mul hφ s z).symm
      _ = 0 := hψzero
  apply eq_neg_of_add_eq_zero_left
  simpa only [add_comm] using htotal

private theorem integral_timeCoordinate_testDerivative {n : ℕ}
    {D : Set (PParabolic.Space n)} {a b : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b)) (s : ℝ) :
    (∫ z in D ×ˢ Ioo a b,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s) ∂volume) =
        -(∫ z in D ×ˢ Ioo a b, φ.val z ∂volume) := by
  have hφ : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by norm_num)
  have hcoord : ∫ z in D ×ˢ Ioo a b,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s) ∂volume =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s) ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnot : z ∉ tsupport φ.val := fun hs => hz (φ.property.2.2 hs)
    have hfd := fderiv_of_notMem_tsupport ℝ hnot
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd, zero_apply, zero_mul]
  have hφcorr : ∫ z in D ×ˢ Ioo a b, φ.val z ∂volume = ∫ z, φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnot : z ∉ tsupport φ.val := fun hs => hz (φ.property.2.2 hs)
    exact image_eq_zero_of_notMem_tsupport hnot
  rw [hcoord, hφcorr]
  exact integral_timeCoordinate_testDerivative_global hφ φ.property.2.1 s

private theorem integral_affine_test_timeDerivative {n : ℕ}
    {D : Set (PParabolic.Space n)} {a b : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b)) (c d s : ℝ) :
    (∫ z in D ×ˢ Ioo a b,
      (c + d * (z.2-s)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) =
        -d * ∫ z in D ×ˢ Ioo a b, φ.val z ∂volume := by
  have hφ : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by norm_num)
  have hderC : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hφ
  have hcder : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    φ.property.2.1.fderiv_apply ℝ (0,1)
  have hconstI : Integrable (fun z => c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume :=
    (hderC.integrable_of_hasCompactSupport hcder).const_mul c
  have hlinearI : Integrable
      (fun z => d * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s))) volume :=
    (integrable_timeCoordinate_testDerivative_global hφ φ.property.2.1 s).const_mul d
  have hdecomp : (fun z => (c+d*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
      fun z => c*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        d*(PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*(z.2-s)) := by
    funext z
    ring
  have hconstQ : (∫ z in D ×ˢ Ioo a b,
      c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
    have hconstSupport : ∫ z in D ×ˢ Ioo a b,
        c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume =
        ∫ z, c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hnot : z ∉ tsupport φ.val := fun hs => hz (φ.property.2.2 hs)
      have hfd := fderiv_of_notMem_tsupport ℝ hnot
      simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd, zero_apply, mul_zero]
    rw [hconstSupport, integral_const_mul,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero hφ φ.property.2.1, mul_zero]
  calc
    _ = ∫ z in D ×ˢ Ioo a b,
        c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z + d * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s))
        ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact congrFun hdecomp z
    _ = (∫ z in D ×ˢ Ioo a b, c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) +
        ∫ z in D ×ˢ Ioo a b,
          d * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s)) ∂volume := by
      exact integral_add
        (hconstI.mono_measure Measure.restrict_le_self)
        (hlinearI.mono_measure Measure.restrict_le_self)
    _ = -d * ∫ z in D ×ˢ Ioo a b, φ.val z ∂volume := by
      rw [hconstQ, integral_const_mul,
        integral_timeCoordinate_testDerivative φ s]
      ring


/-- The source affine shift and complement retain their exact forcing densities. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_forced_equations {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {s H : ℝ} {u f : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (m M F : ℝ)
    (hEq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H)),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (D ×ˢ Ioo s (s+H))) ∧
      Integrable (fun z => f z * φ.val z) (volume.restrict (D ×ˢ Ioo s (s+H))) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
        ∫ z, f z * φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) :
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H)),
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G φ.val z
        ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
      ∫ z, (f z + F)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H)),
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) φ.val z
        ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
      ∫ z, (F-f z)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) := by
  have hcorrI (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H))) (c d : ℝ) :
      Integrable (fun z => (c+d*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
        (volume.restrict (D ×ˢ Ioo s (s+H))) := by
    have hφ : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by simp)
    have hDφ : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hφ
    have hcDφ : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
      φ.property.2.1.fderiv_apply ℝ (0,1)
    have hconst : Integrable (fun z => c*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume :=
      (hDφ.integrable_of_hasCompactSupport hcDφ).const_mul c
    have hlinear : Integrable
        (fun z => d*(PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*(z.2-s))) volume :=
      (Wiener.LocalEnergy.Weak.integrable_timeCoordinate_testDerivative_global hφ φ.property.2.1 s).const_mul d
    have hdecomp : (fun z => (c+d*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
        fun z => c*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          d*(PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*(z.2-s)) := by
      funext z
      ring
    have hglob : Integrable (fun z => (c+d*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume := by
      rw [hdecomp]
      exact hconst.add hlinear
    exact hglob.mono_measure Measure.restrict_le_self
  have hφI (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H))) :
      Integrable φ.val (volume.restrict (D ×ˢ Ioo s (s+H))) := by
    have hglob : Integrable φ.val volume :=
      φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
    exact hglob.mono_measure Measure.restrict_le_self
  have hshiftWeak (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H))) :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G φ.val z
        ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
      ∫ z, (f z + F) * φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
    have hpoint : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G φ.val =
        fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z + (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift]
      ring
    have hIcorr := hcorrI φ m (-F)
    have hIcorr : Integrable (fun z => (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
        (volume.restrict (D ×ˢ Ioo s (s+H))) := by
      have hsum : (fun z => (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
          (fun z => (m+(-F)*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) := by
        funext z
        ring
      rw [hsum]
      exact hcorrI φ m (-F)
    have hshiftCorr :
        (∫ z, (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
          ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
          F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
      calc
        _ = ∫ z, (m+(-F)*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          ring
        _ = -(-F) * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) :=
          Wiener.LocalEnergy.Weak.integral_affine_test_timeDerivative φ m (-F) s
        _ = F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by ring
    have hpointAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G φ.val =ᵐ[
          volume.restrict (D ×ˢ Ioo s (s+H))]
          fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
            (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      exact Eventually.of_forall (fun z => congrFun hpoint z)
    calc
      _ = ∫ z, (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
          (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := integral_congr_ae hpointAE
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) +
          ∫ z, (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := integral_add (hEq φ).1 hIcorr
      _ = ∫ z, f z*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) +
          F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
        rw [(hEq φ).2.2, hshiftCorr]
      _ = ∫ z, (f z+F)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
        calc
          _ = ∫ z, f z*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) +
              ∫ z, F*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            rw [integral_const_mul]
          _ = ∫ z, f z*φ.val z + F*φ.val z
              ∂volume.restrict (D ×ˢ Ioo s (s+H)) :=
            (integral_add (hEq φ).2.1 ((hφI φ).const_mul F)).symm
          _ = ∫ z, (f z+F)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            apply integral_congr_ae
            filter_upwards [] with z
            ring
  have hcompWeak (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H))) :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s)
          (fun z => -G z) φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
      ∫ z, (F-f z) * φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
    have hpoint : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s)
        (fun z => -G z) φ.val =
        fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z + (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement, PParabolic.Equation.Internal.Evolution.pFlux_neg,
        inner_neg_left]
      ring
    have hIcorr : Integrable (fun z => (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
        (volume.restrict (D ×ˢ Ioo s (s+H))) := by
      have hsum : (fun z => (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
          (fun z => (-M+(-F)*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) := by
        funext z
        ring
      rw [hsum]
      exact hcorrI φ (-M) (-F)
    have hcompCorr :
        (∫ z, (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
          ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
          F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
      calc
        _ = ∫ z, (-M+(-F)*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          ring
        _ = -(-F) * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) :=
          Wiener.LocalEnergy.Weak.integral_affine_test_timeDerivative φ (-M) (-F) s
        _ = F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by ring
    have hpointAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) φ.val =ᵐ[
          volume.restrict (D ×ˢ Ioo s (s+H))]
          fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
            (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      exact Eventually.of_forall (fun z => congrFun hpoint z)
    calc
      _ = ∫ z, (-PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
          (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := integral_congr_ae hpointAE
      _ = ∫ z, -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
          ∂volume.restrict (D ×ˢ Ioo s (s+H)) +
          ∫ z, (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
        exact integral_add ((hEq φ).1.neg) hIcorr
      _ = -(∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
          ∂volume.restrict (D ×ˢ Ioo s (s+H))) +
          ∫ z, (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by rw [integral_neg]
      _ = ∫ z, (F-f z)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
        calc
          _ = -(∫ z, f z*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) +
              F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            rw [(hEq φ).2.2, hcompCorr]
          _ = ∫ z, F*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) -
              ∫ z, f z*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            rw [integral_const_mul]
            ring
          _ = ∫ z, F*φ.val z - f z*φ.val z
              ∂volume.restrict (D ×ˢ Ioo s (s+H)) :=
            (integral_sub ((hφI φ).const_mul F) (hEq φ).2.1).symm
          _ = ∫ z, (F-f z)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            apply integral_congr_ae
            filter_upwards [] with z
            ring
  exact ⟨hshiftWeak,hcompWeak⟩

/-- A scalar affine function of time preserves the full raw spatial energy. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_timeAffine {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G) (c F s : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun z => u z + (c+F*(z.2-s))) G := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let a : PParabolic.Space n × ℝ → ℝ := fun z => c+F*(z.2-s)
  have ham : AEStronglyMeasurable a (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const))).aestronglyMeasurable
  have hab : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖a z‖ ≤ |c|+|F| *(|b|+|T|+|s|) := by
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (D ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    have hm : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, z ∈ D ×ˢ Ioo b T := by
      rw [hμ]
      exact ae_restrict_mem (ho.measurableSet.prod measurableSet_Ioo)
    filter_upwards [hm] with z hz
    have ht : |z.2| ≤ |b|+|T| := abs_le.mpr
      ⟨by linarith only [hz.2.1,neg_abs_le b,abs_nonneg T],
       by linarith only [hz.2.2,le_abs_self T,abs_nonneg b]⟩
    have hts : |z.2-s| ≤ |b|+|T|+|s| :=
      (abs_sub _ _).trans (add_le_add ht (le_refl |s|))
    change |c+F*(z.2-s)| ≤ _
    calc
      _ ≤ |c|+|F*(z.2-s)| := abs_add_le _ _
      _ = |c|+|F| *|z.2-s| := by rw [abs_mul]
      _ ≤ _ := add_le_add (le_refl |c|) (mul_le_mul_of_nonneg_left hts (abs_nonneg F))
  have ha : MemLp a p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := MemLp.of_bound ham _ hab
  refine ⟨MemLp.add (f := u) (g := a) hE.value_memLp ha,hE.gradient_memLp,?_⟩
  filter_upwards [hE.weakGradient,PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp] with t hw hu hG
  have hs := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p hu (memLp_const (c+F*(t-s)))
    (fun i => hG.eval_piLp i) (fun _ => MemLp.zero) hw (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (c+F*(t-s)))
  simpa only [Pi.add_apply,Pi.zero_apply,add_zero] using hs


/-- Source range bounds before the small-forcing normalization. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_bounds_on_clock {n : ℕ}
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) {s H m M F : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} (hF0 : 0 ≤ F)
    (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)), m ≤ u z ∧ u z ≤ M) :
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)),
        0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s z ∧ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s z ≤ M-m+F*H) ∧
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)),
        0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s z ∧ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s z ≤ M-m+F*H) := by
  have hm : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)), z ∈ D ×ˢ Ioo s (s+H) :=
    ae_restrict_mem (ho.measurableSet.prod measurableSet_Ioo)
  have hboth : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)),
      (0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s z ∧ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s z ≤ M-m+F*H) ∧
      (0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s z ∧ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s z ≤ M-m+F*H) := by
    filter_upwards [hbound,hm] with z hz hzm
    have hdt : 0 ≤ z.2-s := sub_nonneg.mpr hzm.2.1.le
    have hdtH : z.2-s ≤ H := by linarith only [hzm.2.2]
    have h0 := mul_nonneg hF0 hdt
    have h1 := mul_le_mul_of_nonneg_left hdtH hF0
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift,PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement]
    constructor <;> constructor <;> linarith only [hz.1,hz.2,h0,h1]
  exact ⟨hboth.mono (fun _ hz => hz.1),hboth.mono (fun _ hz => hz.2)⟩


/-- Both literal source affine supersolutions carry the local paths required by
Harnack and persistence, derived solely from the original forced equation. -/
private theorem degenerate_affine_source_energy_paths {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {s H : ℝ} (hH : 0 < H)
    {u f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s (s+H) u G) (m M F : ℝ) (hF0 : 0 ≤ F)
    (hfm : AEStronglyMeasurable f (volume.restrict (D ×ˢ Ioo s (s+H))))
    (hf : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)), |f z| ≤ F)
    (hEq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H)),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (D ×ˢ Ioo s (s+H))) ∧
      Integrable (fun z => f z * φ.val z) (volume.restrict (D ×ˢ Ioo s (s+H))) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
        ∫ z, f z * φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)))
    (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)), m ≤ u z ∧ u z ≤ M) :
    (PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s (s+H)) (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp D s (s+H) (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G) ∧
    (PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s (s+H))
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp D s (s+H)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z)) := by
  have hSE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s (s+H) (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_timeAffine (hE := hE) ho hb (-m) F s))) _ EventuallyEq.rfl)
    exact Eventually.of_forall (fun z => by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift]; ring)
  have hCE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s (s+H) (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_timeAffine (hE := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE))) ho hb M F s))) _ EventuallyEq.rfl)
    exact Eventually.of_forall (fun z => by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement]; ring)
  have hbounds := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_bounds_on_clock ho hF0 hbound
  obtain ⟨hseq,hceq⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_forced_equations m M F hEq
  have hsf : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)), |f z+F| ≤ 2*F := by
    filter_upwards [hf] with z hz
    calc
      _ ≤ |f z|+|F| := abs_add_le _ _
      _ ≤ F+F := add_le_add hz (le_of_eq (abs_of_nonneg hF0))
      _ = 2*F := by ring
  have hcf : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)), |F-f z| ≤ 2*F := by
    filter_upwards [hf] with z hz
    calc
      _ ≤ |F|+|f z| := abs_sub _ _
      _ ≤ F+F := add_le_add (le_of_eq (abs_of_nonneg hF0)) hz
      _ = 2*F := by ring
  have hSP := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.boundedForcedEquation_hasLocalSourceEnergyPaths (hn := hn)
    ho hb hp (lt_add_of_pos_right s hH) hSE 0 (M-m+F*H) (2*F)
    (hfm.add aestronglyMeasurable_const) hsf hseq hbounds.1
  have hCP := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.boundedForcedEquation_hasLocalSourceEnergyPaths (hn := hn)
    ho hb hp (lt_add_of_pos_right s hH) hCE 0 (M-m+F*H) (2*F)
    (aestronglyMeasurable_const.sub hfm) hcf hceq hbounds.2
  have hraw := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_raw_supersolutions hH hE m M F hf hEq
  exact ⟨⟨hraw.1,hSP⟩,⟨hraw.2,hCP⟩⟩

end Wiener.LocalEnergy.Weak
