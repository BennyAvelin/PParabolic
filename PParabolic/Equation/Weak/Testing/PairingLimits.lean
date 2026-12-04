/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.Approximation.MixedSpaceTime
public import Mathlib.MeasureTheory.Measure.Support
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
import PParabolic.Analysis.ConjugateExponent
import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Regularity.Continuity.LocalSourceBounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

/-! Continuity of weak-equation and Riesz pairings under mixed test convergence.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Equation.LocalEnergy.Weak
/-- The general-domain approximation pairs an essentially bounded potential against the
`L¹` limit of the time derivatives, while Hölder continuity of the flux pairing
passes the spatial-gradient term to the limit.
-/
theorem tendsto_weak_pairing_of_L1_time {n : ℕ} (p : PParabolic.Exponent)
    (Q : Set (PParabolic.Space n × ℝ))
    (P : PParabolic.Space n × ℝ → ℝ)
    (H L : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (D : PParabolic.Space n × ℝ → ℝ)
    (φ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hPmeas : AEStronglyMeasurable P (volume.restrict Q))
    (hPbound : ∀ᵐ z ∂volume.restrict Q, P z ∈ Set.Icc (0 : ℝ) 1)
    (hH : MemLp H p.q (volume.restrict Q))
    (hL : MemLp L p.q (volume.restrict Q))
    (hD : MemLp D 1 (volume.restrict Q))
    (ht : ∀ j, MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j)) 1
      (volume.restrict Q))
    (hg : ∀ j, MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j)) p.q
      (volume.restrict Q))
    (htlim : Tendsto (fun j => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) - D) 1
      (volume.restrict Q)) atTop (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) - L) p.q
      (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto
      (fun j => ∫ z in Q,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j) z)
      atTop
      (𝓝 (∫ z in Q,
        -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z))) := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hPnorm : ∀ᵐ z ∂μ, ‖P z‖ ≤ 1 := by
    filter_upwards [hPbound] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  have hPtop : MemLp P ∞ μ := memLp_top_of_bound hPmeas 1 hPnorm
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let pair : Lp ℝ ∞ μ →L[ℝ] Lp ℝ 1 μ →L[ℝ] ℝ := B.lpPairing μ ∞ 1
  let pLp : Lp ℝ ∞ μ := hPtop.toLp P
  let dLp : Lp ℝ 1 μ := hD.toLp D
  let tLp : ℕ → Lp ℝ 1 μ := fun j => (ht j).toLp _
  have htimeLp : Tendsto tLp atTop (𝓝 dLp) := by
    dsimp [tLp, dLp]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ D hD).mpr htlim
  have htimePair : Tendsto (fun j => pair pLp (tLp j)) atTop
      (𝓝 (pair pLp dLp)) := ((pair pLp).continuous.tendsto dLp).comp htimeLp
  have hpair (j : ℕ) : pair pLp (tLp j) = ∫ z, P z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z ∂μ := by
    change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1) pLp (tLp j) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hPtop.coeFn_toLp, (ht j).coeFn_toLp] with z hPz htz
    rw [hPz, htz]
    rfl
  have hpairLimit : pair pLp dLp = ∫ z, P z * D z ∂μ := by
    change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1) pLp dLp = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hPtop.coeFn_toLp, hD.coeFn_toLp] with z hPz hDz
    rw [hPz, hDz]
    rfl
  have htime : Tendsto (fun j => ∫ z, P z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z ∂μ)
      atTop (𝓝 (∫ z, P z * D z ∂μ)) := by
    simpa only [hpair, hpairLimit] using htimePair
  have hflux := PParabolic.Equation.Internal.memLp_pFlux p hH
  have hzeroG : Tendsto (fun _ : ℕ => eLpNorm
      (fun z => PParabolic.Equation.pFlux p (H z) -
        PParabolic.Equation.pFlux p (H z)) p.dual.q μ) atTop (𝓝 0) := by
    have hz : (fun z => PParabolic.Equation.pFlux p (H z) -
        PParabolic.Equation.pFlux p (H z)) =
        (0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by
      funext z
      exact sub_self _
    rw [hz, eLpNorm_zero]
    exact tendsto_const_nhds
  have hspace := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
    p hflux hL (Eventually.of_forall fun j => ⟨hflux, hg j⟩) hzeroG hglim
  have htimeInt (j : ℕ) : Integrable (fun z => -P z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z) μ := by
    convert (hPtop.integrable_mul (ht j)).neg using 1
    funext z
    simp only [Pi.neg_apply, Pi.mul_apply, neg_mul]
  have hspaceInt (j : ℕ) : Integrable (fun z => inner ℝ
      (PParabolic.Equation.pFlux p (H z))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux (hg j)
  have htimeFinal : Integrable (fun z => -P z * D z) μ := by
    convert (hPtop.integrable_mul hD).neg using 1
    funext z
    simp only [Pi.neg_apply, Pi.mul_apply, neg_mul]
  have hspaceFinal : Integrable (fun z => inner ℝ
      (PParabolic.Equation.pFlux p (H z)) (L z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux hL
  dsimp only [μ] at htimeInt hspaceInt htimeFinal hspaceFinal htime hspace
  have hsum := htime.neg.add hspace
  have heq (j : ℕ) :
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j) z) =
        -(∫ z in Q, P z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z) +
          ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z) := by
    change (∫ z in Q,
        -P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z +
          inner ℝ (PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z)) = _
    rw [integral_add (htimeInt j) (hspaceInt j)]
    simp only [neg_mul, integral_neg]
  have heqFinal :
      (∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z)) =
        -(∫ z in Q, P z * D z) +
          ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z) := by
    rw [integral_add htimeFinal hspaceFinal]
    simp only [neg_mul, integral_neg]
  simpa only [heq, heqFinal] using hsum

/-- Once a compactly supported smooth test sequence and its Riesz identities are
available, its L¹ time and strong spatial limits pass the signed energy pairing to
the compact source measure.
-/
theorem tendsto_riesz_pairing_of_smooth_approximation
    {n : ℕ} (p : Exponent) (U Q : Set (Space n × ℝ)) (hQU : Q ⊆ U)
    (μ : Measure U) (hμreg : Measure.Regular μ) (K : Set U)
    (hK : IsCompact K) (hμK : μ K < ⊤) (hsupport : μ.support ⊆ K)
    (P : Space n × ℝ → ℝ) (J L : Space n × ℝ → HilbertVec n)
    (v : U → ℝ) (hv : ContinuousOn v K)
    (D : Space n × ℝ → ℝ)
    (ψ : ℕ → Analysis.smoothTestSubmodule U)
    (hψsupport : ∀ j, tsupport (ψ j).val ⊆ Q)
    (hψuniform : TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) v atTop K)
    (hPmeas : AEStronglyMeasurable P (volume.restrict Q))
    (hPbound : ∀ᵐ z ∂volume.restrict Q, P z ∈ Icc (0 : ℝ) 1)
    (hJ : MemLp J p.q (volume.restrict Q))
    (hL : MemLp L p.q (volume.restrict Q))
    (hD : MemLp D 1 (volume.restrict Q))
    (hTs : ∀ j, MemLp
      (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 1
      (volume.restrict Q))
    (hHs : ∀ j, MemLp
      (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q
      (volume.restrict Q))
    (hTlim : Tendsto (fun j => eLpNorm
      (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D) 1
      (volume.restrict Q)) atTop (𝓝 0))
    (hHlim : Tendsto (fun j => eLpNorm
      (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - L) p.q
      (volume.restrict Q)) atTop (𝓝 0))
    (hrep : ∀ φ : Analysis.smoothTestSubmodule U,
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val)
        (volume.restrict U) ∧
      (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val z) =
        ∫ z : U, φ.val z.val ∂μ) :
    Tendsto (fun j => ∫ z in Q,
      -P z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z +
        inner ℝ (Equation.pFlux p (J z))
          (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z)) atTop
      (𝓝 (∫ z : U, v z ∂μ)) := by
  let : Measure.Regular μ := hμreg
  have hPair := PParabolic.Equation.LocalEnergy.Weak.tendsto_weak_pairing_of_L1_time p Q P J L D
    (fun j => (ψ j).val) hPmeas hPbound hJ hL hD hTs hHs hTlim hHlim
  have hsource := PParabolic.Analysis.Internal.PotentialTheory.tendsto_integral_of_uniformOn_compact_support μ K hK hμK
    hsupport v hv (fun j z => (ψ j).val z.val)
    (fun j => ((ψ j).property.1.continuous.comp continuous_subtype_val).aestronglyMeasurable)
    hψuniform
  have hseq (j : ℕ) :
      (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z) =
        ∫ z : U, (ψ j).val z.val ∂μ := by
    have hzQ (z : Space n × ℝ) (hz : z ∉ Q) :
        Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p P J (ψ j).val (fun hs => hz (hψsupport j hs))
    have hzU (z : Space n × ℝ) (hz : z ∉ U) :
        Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z = 0 :=
      hzQ z (fun hq => hz (hQU hq))
    have heq :
        (∫ z in Q, Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z) =
          ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z := by
      calc
        _ = ∫ z, Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzQ
        _ = ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzU).symm
    simpa only [Equation.LocalEnergy.Weak.weakIntegrand] using heq.trans (hrep (ψ j)).2
  have henergy : Tendsto (fun j => ∫ z in Q,
      Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z) atTop
      (𝓝 (∫ z in Q, -P z * D z +
        inner ℝ (Equation.pFlux p (J z)) (L z))) := by
    simpa only [Equation.LocalEnergy.Weak.weakIntegrand] using hPair
  have hsource' : Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μ)
      atTop (𝓝 (∫ z, v z ∂μ)) := hsource
  have henergyEq : (fun j => ∫ z in Q,
      Equation.LocalEnergy.Weak.weakIntegrand p P J (ψ j).val z) =
      (fun j => ∫ z : U, (ψ j).val z.val ∂μ) := funext hseq
  have henergy' : Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μ) atTop
      (𝓝 (∫ z in Q, -P z * D z +
        inner ℝ (Equation.pFlux p (J z)) (L z))) := by
    simpa only [← henergyEq] using henergy
  have hsame := tendsto_nhds_unique henergy' hsource'
  have henergyFinal : Tendsto (fun j => ∫ z in Q,
      -P z * Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val z +
        inner ℝ (Equation.pFlux p (J z))
          (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val z)) atTop
      (𝓝 (∫ z in Q, -P z * D z +
        inner ℝ (Equation.pFlux p (J z)) (L z))) := by
    simpa only [Equation.LocalEnergy.Weak.weakIntegrand] using henergy
  simpa only [hsame] using henergyFinal

/-- The general-domain approximation and pairing results compose to give compact-smooth
tests and convergence of their signed weak-energy pairings under the stated mixed
profile data.
-/

theorem exists_smooth_mixed_weak_pairing_limit {n : ℕ}
    (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (f : Space n × ℝ → ℝ)
    (g : Space n × ℝ → HilbertVec n)
    (h : Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : MemLp h 2 (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ u : FunctionSpaces.W10pFunction D p.q,
        (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict D]
          fun x => HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → f z = 0)
    (hfcont : ContinuousOn f (D ×ˢ Ioo b T))
    (htime : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0, 1)
        ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T)))
    (P : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n)
    (hPmeas : AEStronglyMeasurable P (volume.restrict (D ×ˢ Ioo b T)))
    (hPbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), P z ∈ Icc (0 : ℝ) 1)
    (hH : MemLp H p.q (volume.restrict (D ×ˢ Ioo b T))) :
    ∃ a c : ℝ, ∃ v : ℕ → Space n × ℝ → ℝ,
      b < a ∧ a < c ∧ c < T ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
        tsupport (v j) ⊆ D ×ˢ Icc a c) ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ D ×ˢ Ioo b T →
        TendstoUniformlyOn v f atTop K) ∧
      (∀ j, MemLp (Equation.LocalEnergy.Weak.testTimeDerivative (v j)) 1
        (volume.restrict (D ×ˢ Ioo b T))) ∧
      (∀ j, MemLp (Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q
        (volume.restrict (D ×ˢ Ioo b T))) ∧
      Tendsto (fun j => eLpNorm
        (Equation.LocalEnergy.Weak.testTimeDerivative (v j) - h) 1
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm
        (Equation.LocalEnergy.Weak.testSpatialGradient (v j) - g) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z - f z) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ z in D ×ˢ Ioo b T,
        Equation.LocalEnergy.Weak.weakIntegrand p P H (v j) z) atTop
        (𝓝 (∫ z in D ×ˢ Ioo b T,
          -P z * h z + inner ℝ (Equation.pFlux p (H z)) (g z))) := by
  obtain ⟨a, c, v, hba, hac, hcT, hv, hval, _hcoord, hgrad, htime, huniform⟩ :=
    PParabolic.FunctionSpaces.exists_smooth_mixed_space_time_approximation
      p hD hDb b T hbt f g h M hM hf hg hh hfM hslices htsupport hfcont htime
  have htimeLp (j : ℕ) :
      MemLp (Equation.LocalEnergy.Weak.testTimeDerivative (v j)) 1
        (volume.restrict (D ×ˢ Ioo b T)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
      (hv j).1 (hv j).2.1 1 (volume.restrict (D ×ˢ Ioo b T))
  have hgradLp (j : ℕ) :
      MemLp (Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q
        (volume.restrict (D ×ˢ Ioo b T)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hv j).1 (hv j).2.1 p.q (volume.restrict (D ×ˢ Ioo b T))
  let : IsFiniteMeasure (volume.restrict (D ×ˢ Ioo b T)) :=
    isFiniteMeasure_restrict.mpr
      (hDb.prod (Metric.isBounded_Ioo b T)).measure_lt_top.ne
  have hh1 : MemLp h 1 (volume.restrict (D ×ˢ Ioo b T)) :=
    memLp_one_iff_integrable.mpr (hh.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞)))
  have htime' : Tendsto (fun j => eLpNorm
      (Equation.LocalEnergy.Weak.testTimeDerivative (v j) - h) 1
      (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) := by
    change Tendsto (fun j => eLpNorm
      (fun z => fderiv ℝ (v j) z (0, 1) - h z) 1
      (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)
    exact htime
  have hpair := PParabolic.Equation.LocalEnergy.Weak.tendsto_weak_pairing_of_L1_time
    p (D ×ˢ Ioo b T) P H g h v hPmeas hPbound hH hg hh1
    htimeLp hgradLp htime' hgrad
  exact ⟨a, c, v, hba, hac, hcT, hv, huniform, htimeLp, hgradLp,
    htime', hgrad, hval, hpair⟩

end PParabolic.Equation.LocalEnergy.Weak
