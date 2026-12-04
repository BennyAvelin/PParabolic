/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardCutoffProfile
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardPairingAssembly
public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.Equation.Weak.Testing.PairingLimits
public import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardPairings
public import PParabolic.FunctionSpaces.TimeDependent.ForwardExponential
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition

/-! Fixed finite-box, two-height data and the signed source pairing on a finite slab
for the parabolic capacity height comparison proof. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- The unit-height
reference datum used by the slab pairing. -/
abbrev unitHeightDatum {n : ℕ} (d : GeneralReference.CapacityDatum n) :
    GeneralReference.CapacityDatum n :=
  { d with height := 1, height_pos := by norm_num }

/-- The height-`lambda`
reference datum used by the slab pairing. -/
abbrev lowerHeightDatum {n : ℕ} (d : GeneralReference.CapacityDatum n)
    (lambda : ℝ) (hlambda : 0 < lambda) : GeneralReference.CapacityDatum n :=
  { d with height := lambda, height_pos := hlambda }

/-- The continuation carrier. -/
abbrev continuationDomain {n : ℕ} (d : GeneralReference.CapacityDatum n) :
    Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom

/-- The compact source set on
the continuation subtype. -/
abbrev compactSetInContinuation {n : ℕ} (d : GeneralReference.CapacityDatum n) :
    Set (continuationDomain d) := Subtype.val ⁻¹' d.compactSet

/-- The finite time slab. -/
abbrev crossEnergySlab {n : ℕ} (d : GeneralReference.CapacityDatum n)
    (a c : ℝ) : Set (Space n × ℝ) := d.domain.carrier ×ˢ Ioo a c

/-- The canonical unit-height
real potential. -/
abbrev unitHeightPotential {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) : Space n × ℝ → ℝ :=
  PParabolic.GeneralReference.compactBalayageToReal p (unitHeightDatum d)

/-- The canonical
height-`lambda` real potential. -/
abbrev lowerHeightPotential {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda) :
    Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p (lowerHeightDatum d lambda hlambda)

/-- The canonical unit-height
Riesz measure on the continuation. -/
noncomputable abbrev unitHeightMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (d : GeneralReference.CapacityDatum n) :
    Measure (continuationDomain d) :=
  GeneralReference.continuationMeasure hn p (Or.inr hp) (unitHeightDatum d)

/-- The canonical
height-`lambda` Riesz measure on the continuation. -/
noncomputable abbrev lowerHeightMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda) : Measure (continuationDomain d) :=
  GeneralReference.continuationMeasure hn p (Or.inr hp)
    (lowerHeightDatum d lambda hlambda)

/-- The signed difference of
the two canonical potentials. -/
abbrev potentialDifference {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda) :
    Space n × ℝ → ℝ := fun z =>
  lambda * unitHeightPotential p d z - lowerHeightPotential p d lambda hlambda z

/-- The scalar future average
of the signed potential difference. -/
noncomputable abbrev regularizedDifference {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (lambda τ : ℝ) (hlambda : 0 < lambda) :
    Space n × ℝ → ℝ :=
  PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ (potentialDifference p d lambda hlambda)

/-- The scalar derivative
profile for the prescribed slab cutoff. -/
abbrev crossEnergySlabDissipationWeight {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (lambda τ : ℝ) (hlambda : 0 < lambda)
    (θ : ℝ → ℝ) : Space n × ℝ → ℝ := fun z =>
  deriv θ z.2 * regularizedDifference p d lambda τ hlambda z +
    θ z.2 * ((regularizedDifference p d lambda τ hlambda z -
      potentialDifference p d lambda hlambda z) / τ)

/-- The signed future average
of the two given coherent gradients. -/
noncomputable abbrev regularizedGradientDifference {n : ℕ} (_p : Exponent)
    (_d : GeneralReference.CapacityDatum n) (lambda τ : ℝ) (_hlambda : 0 < lambda)
    (JOne JLambda : Space n × ℝ → HilbertVec n) : Space n × ℝ → HilbertVec n :=
  fun z => lambda • PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JOne z -
    PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JLambda z

/-- The canonical signed source
pairing at scale `tau`. -/
noncomputable abbrev sourcePairing {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (d : GeneralReference.CapacityDatum n) (lambda τ : ℝ)
    (hlambda : 0 < lambda) : ℝ :=
  (∫ z : continuationDomain d,
    -lambda * regularizedDifference p d lambda τ hlambda z.val
      ∂unitHeightMeasure hn p hp d) +
  ∫ z : continuationDomain d,
    regularizedDifference p d lambda τ hlambda z.val
      ∂lowerHeightMeasure hn p hp d lambda hlambda

/-- The compact-slab temporal
pairing. -/
noncomputable abbrev crossEnergySlabDissipationIntegral {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda) (θ : ℝ → ℝ) : ℝ :=
  ∫ z in crossEnergySlab d a c,
    potentialDifference p d lambda hlambda z *
      crossEnergySlabDissipationWeight p d lambda τ hlambda θ z

/-- The cutoff signed flux
pairing on the full continuation. -/
noncomputable abbrev cutoffFluxPairing {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (lambda τ : ℝ)
    (hlambda : 0 < lambda) (θ : ℝ → ℝ)
    (JOne JLambda : Space n × ℝ → HilbertVec n) : ℝ :=
  ∫ z in continuationDomain d,
    θ z.2 * (-lambda * inner ℝ (Equation.pFlux p (JOne z))
      (regularizedGradientDifference p d lambda τ hlambda JOne JLambda z) +
      inner ℝ (Equation.pFlux p (JLambda z))
        (regularizedGradientDifference p d lambda τ hlambda JOne JLambda z))

/-- Rewrite the scalar future average as its exponentially weighted integral. -/
theorem slab_average_scalar_rewrite
    {α : Type*} (τ : ℝ) (f : α × ℝ → ℝ) (z : α × ℝ) :
    PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ f z =
      τ⁻¹ * ∫ u in Ioi z.2, f (z.1,u) * Real.exp ((z.2-u)/τ) := by
  rw [PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage]
  calc
    (∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • f (z.1,u)) =
        ∫ u in Ioi z.2, τ⁻¹ * (f (z.1,u) * Real.exp ((z.2-u)/τ)) := by
          apply integral_congr_ae
          filter_upwards [] with u
          simp only [smul_eq_mul]
          ring
    _ = τ⁻¹ * ∫ u in Ioi z.2, f (z.1,u) * Real.exp ((z.2-u)/τ) := by
      rw [integral_const_mul]

private theorem slab_cutoff_zero
    {a c : ℝ} {θ : ℝ → ℝ} (hsθ : tsupport θ ⊆ Ioo a c)
    {t : ℝ} (ht : t ∉ Ioo a c) : θ t = 0 := by
  by_contra hne
  have htSupport : t ∈ tsupport θ :=
    subset_tsupport θ (Function.mem_support.mpr hne)
  exact ht (hsθ htSupport)

/-- The signed summed Riesz
identity on a finite slab, for the canonical measures and the given coherent
gradients. -/
theorem source_height_cross_energy_slab_pairing {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (hba : d.bottom < a) (hac : a < c)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ
        (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j)))
    (hKQ : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a c)
    (_hθnonneg : ∀ t, 0 ≤ θ t) (_hθle : ∀ t, θ t ≤ 1)
    (hθK : ∀ z ∈ d.compactSet, θ z.2 = 1)
    (JOne JLambda : Space n × ℝ → HilbertVec n)
    (hCohOne : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (continuationDomain d) (unitHeightPotential p d) JOne)
    (hCohLambda : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (continuationDomain d) (lowerHeightPotential p d lambda hlambda.1) JLambda)
    (hJOne : MemLp JOne p.q (volume.restrict (continuationDomain d)))
    (hJLambda : MemLp JLambda p.q (volume.restrict (continuationDomain d))) :
    sourcePairing hn p hp d lambda τ hlambda.1 =
      crossEnergySlabDissipationIntegral p d lambda τ a c hlambda.1 θ +
        cutoffFluxPairing p d lambda τ hlambda.1 θ JOne JLambda := by
  classical
  let D : Set (Space n) := d.domain.carrier
  let U : Set (Space n × ℝ) := continuationDomain d
  let Q : Set (Space n × ℝ) := crossEnergySlab d a c
  let dOne : GeneralReference.CapacityDatum n := unitHeightDatum d
  let dLambda : GeneralReference.CapacityDatum n :=
    lowerHeightDatum d lambda hlambda.1
  let POne : Space n × ℝ → ℝ := unitHeightPotential p d
  let PLambda : Space n × ℝ → ℝ := lowerHeightPotential p d lambda hlambda.1
  let q : Space n × ℝ → ℝ := potentialDifference p d lambda hlambda.1
  let μOne : Measure U := unitHeightMeasure hn p hp d
  let μLambda : Measure U := lowerHeightMeasure hn p hp d lambda hlambda.1
  let v : Space n × ℝ → ℝ := regularizedDifference p d lambda τ hlambda.1
  let L : Space n × ℝ → ℝ := crossEnergySlabDissipationWeight p d lambda τ hlambda.1 θ
  let LPair : Space n × ℝ → ℝ := fun z =>
    deriv θ z.2 * (τ⁻¹ * ∫ u in Ioi z.2,
      q (z.1,u) * Real.exp ((z.2-u)/τ)) +
    θ z.2 * (((τ⁻¹ * ∫ u in Ioi z.2,
      q (z.1,u) * Real.exp ((z.2-u)/τ)) - q z) / τ)
  let W : Space n × ℝ → HilbertVec n :=
    regularizedGradientDifference p d lambda τ hlambda.1 JOne JLambda
  have hDopen : IsOpen D := d.domain.geometry.1
  have hUopen : IsOpen U := by
    change IsOpen (D ×ˢ Ioi d.bottom)
    exact hDopen.prod isOpen_Ioi
  have hQopen : IsOpen Q := by
    change IsOpen (D ×ˢ Ioo a c)
    exact hDopen.prod isOpen_Ioo
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hQU : Q ⊆ U := by
    rintro z ⟨hzD, hzac⟩
    exact ⟨hzD, hba.trans hzac.1⟩
  have hDbounded : Bornology.IsBounded D := d.domain.geometry.2.2.1
  have hQfinite : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr
      (hDbounded.prod (Metric.isBounded_Ioo a c)).measure_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict Q) := hQfinite

  obtain ⟨_HOne0, _HLambda0, _JOne0, _JLambda0, _hWeakOne0, _hWeakLambda0,
      hBoundOne, hBoundLambda, _hLocOne0, _hRegOne0, _hCohOne0, _hRepOne0,
      _hSuppOne0, _hFiniteOne0, _hLocLambda0, _hRegLambda0, _hCohLambda0,
      _hRepLambda0, _hSuppLambda0, _hFiniteLambda0⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_pair_fixed_riesz_data hn p hp d lambda hlambda

  obtain ⟨HOnePair, HLambdaPair, ψ, JOnePair, JLambdaPair, hPairings⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_regularized_pairings hn p hp d lambda τ a c hlambda hτ
      hba hac lo hi s T hInterior hst hK hKQ θ hθ hcθ hsθ
  dsimp only at hPairings
  rcases hPairings with
      ⟨hWeakOne, hWeakLambda, _hContact, _hTubeOne, _hTubeLambda, _hSpatial,
        _hAvgContinuous, _hVContinuous, _hAvgOne, _hAvgDerivative, _hSupportTests,
        _hValueLimit, _hCoordinateLimit, _hUniformCompact, _hTestSupports,
        _hUniformK, _hScaledUniformK, _hTimeDerivativeLimit, _hGradientLimit,
        _hScaledTimeLimit, _hScaledGradientLimit, _hTimeMem, _hGradientMem,
        _hLocOne, hRegOnePair, hCohOnePair, _hRepOne, hSupportOne, _hFiniteOne,
        _hLocLambda, hRegLambdaPair, hCohLambdaPair, _hRepLambda, hSupportLambda,
        _hFiniteLambda, _hPairOne, _hPairLambda, hSum, _hLimitOne, _hLimitLambda,
        _hSourceOne, _hSourceLambda⟩

  have hHOneEq : HOnePair =ᵐ[volume.restrict U] JOnePair := by
    exact PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hUopen POne HOnePair JOnePair hWeakOne hCohOnePair
  have hHLambdaEq : HLambdaPair =ᵐ[volume.restrict U] JLambdaPair := by
    exact PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hUopen PLambda HLambdaPair JLambdaPair hWeakLambda hCohLambdaPair
  have hHOneGiven : HOnePair =ᵐ[volume.restrict U] JOne :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hUopen POne HOnePair JOne hWeakOne hCohOne
  have hHLambdaGiven : HLambdaPair =ᵐ[volume.restrict U] JLambda :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hUopen PLambda HLambdaPair JLambda hWeakLambda hCohLambda
  have hJOnePairEq : JOnePair =ᵐ[volume.restrict U] JOne :=
    hHOneEq.symm.trans hHOneGiven
  have hJLambdaPairEq : JLambdaPair =ᵐ[volume.restrict U] JLambda :=
    hHLambdaEq.symm.trans hHLambdaGiven
  have hHOneOnCylinder : HOnePair =ᵐ[volume.restrict (D ×ˢ Ioi d.bottom)] JOne := by
    simpa [D, U, continuationDomain, GeneralReference.continuation] using hHOneGiven
  have hHLambdaOnCylinder : HLambdaPair =ᵐ[volume.restrict (D ×ˢ Ioi d.bottom)] JLambda := by
    simpa [D, U, continuationDomain, GeneralReference.continuation] using hHLambdaGiven
  have hAvgOne : PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ HOnePair =ᵐ[volume.restrict U]
      PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JOne :=
    PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage_congr_ae D d.bottom
      d.domain.geometry.1.measurableSet HOnePair JOne hHOneOnCylinder τ
  have hAvgLambda : PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ HLambdaPair =ᵐ[volume.restrict U]
      PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ JLambda :=
    PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage_congr_ae D d.bottom
      d.domain.geometry.1.measurableSet HLambdaPair JLambda hHLambdaOnCylinder τ

  have hProfile := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_cutoff_profile hn p hp d lambda τ a c
    hlambda hτ hba hac lo hi s T hInterior hst hK hKQ θ hθ hcθ hsθ
    HOnePair HLambdaPair JOnePair JLambdaPair hWeakOne hWeakLambda
    (by intro z hz; exact hBoundOne z hz)
    (by intro z hz; exact hBoundLambda z hz)
    hCohOnePair hCohLambdaPair
  obtain ⟨_hHOne, _hHLambda, hJOnePairMem, hJLambdaPairMem, _hFcont,
      _hFmem, hGmem, hLmem, _hFbound, _hTimeSupport, _hSlices, _hWeakTime⟩ := hProfile

  have hAvgRewrite (z : Space n × ℝ) :
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ) = v z := by
    dsimp [v, regularizedDifference, q]
    exact (slab_average_scalar_rewrite τ
      (potentialDifference p d lambda hlambda.1) z).symm

  let GPair : Space n × ℝ → HilbertVec n := fun z => θ z.2 •
      (lambda • PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ HOnePair z -
        PParabolic.FunctionSpaces.Evolution.forwardExponentialAverage τ HLambdaPair z)
  have hGPair : GPair =ᵐ[volume.restrict U] (fun z => θ z.2 • W z) := by
    filter_upwards [hAvgOne, hAvgLambda] with z hzOne hzLambda
    dsimp [GPair, W, regularizedGradientDifference]
    rw [hzOne, hzLambda]
  have hGPairQ : GPair =ᵐ[volume.restrict Q] (fun z => θ z.2 • W z) := by
    rw [← Measure.restrict_restrict_of_subset hQU]
    change ∀ᵐ z ∂(volume.restrict U).restrict Q,
      GPair z = θ z.2 • W z
    rw [ae_restrict_iff' hQmeas]
    filter_upwards [hGPair] with z hz _
    exact hz
  have hJOnePairQAE : JOnePair =ᵐ[volume.restrict Q] JOne := by
    rw [← Measure.restrict_restrict_of_subset hQU]
    change ∀ᵐ z ∂(volume.restrict U).restrict Q, JOnePair z = JOne z
    rw [ae_restrict_iff' hQmeas]
    filter_upwards [hJOnePairEq] with z hz _
    exact hz
  have hJLambdaPairQAE : JLambdaPair =ᵐ[volume.restrict Q] JLambda := by
    rw [← Measure.restrict_restrict_of_subset hQU]
    change ∀ᵐ z ∂(volume.restrict U).restrict Q, JLambdaPair z = JLambda z
    rw [ae_restrict_iff' hQmeas]
    filter_upwards [hJLambdaPairEq] with z hz _
    exact hz
  have hLPairMem : MemLp LPair 2 (volume.restrict Q) := by
    convert hLmem using 1
  have hLPairEq (z : Space n × ℝ) : LPair z = L z := by
    change deriv θ z.2 * (τ⁻¹ * ∫ u in Ioi z.2,
      q (z.1,u) * Real.exp ((z.2-u)/τ)) +
      θ z.2 * (((τ⁻¹ * ∫ u in Ioi z.2,
        q (z.1,u) * Real.exp ((z.2-u)/τ)) - q z) / τ) =
      deriv θ z.2 * v z + θ z.2 * ((v z-q z)/τ)
    simp_rw [hAvgRewrite]
  have hLmem' : MemLp L 2 (volume.restrict Q) := by
    apply (memLp_congr_ae ?_).mp hLPairMem
    filter_upwards [] with z
    exact hLPairEq z
  have hThetaWmem : MemLp (fun z => θ z.2 • W z) p.q (volume.restrict Q) := by
    exact (memLp_congr_ae hGPairQ).mp hGmem

  have hPmeasOne : AEStronglyMeasurable POne (volume.restrict Q) := by
    exact hWeakOne.1.1.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hPmeasLambda : AEStronglyMeasurable PLambda (volume.restrict Q) := by
    exact hWeakLambda.1.1.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hPboundOne : ∀ᵐ z ∂volume.restrict Q, ‖POne z‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    have h := hBoundOne z (hQU hz)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hPboundLambda : ∀ᵐ z ∂volume.restrict Q, ‖PLambda z‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    have h := hBoundLambda z (hQU hz)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2.trans hlambda.2
  have hPOneMem : MemLp POne 2 (volume.restrict Q) :=
    MemLp.of_bound hPmeasOne 1 hPboundOne
  have hPLambdaMem : MemLp PLambda 2 (volume.restrict Q) :=
    MemLp.of_bound hPmeasLambda 1 hPboundLambda
  have hPotentialOnePair : Integrable (fun z => POne z * LPair z)
      (volume.restrict Q) := hPOneMem.integrable_mul hLPairMem
  have hPotentialLambdaPair : Integrable (fun z => PLambda z * LPair z)
      (volume.restrict Q) := hPLambdaMem.integrable_mul hLPairMem
  have hJOnePairQ : MemLp JOnePair p.q (volume.restrict Q) :=
    hJOnePairMem.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hJLambdaPairQ : MemLp JLambdaPair p.q (volume.restrict Q) :=
    hJLambdaPairMem.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hGfluxOne : Integrable (fun z =>
      inner ℝ (Equation.pFlux p (JOnePair z)) (GPair z)) (volume.restrict Q) := by
    apply Analysis.Internal.integrable_dual_inner p
      (Equation.Internal.memLp_pFlux p hJOnePairQ)
    exact hGmem
  have hGfluxLambda : Integrable (fun z =>
      inner ℝ (Equation.pFlux p (JLambdaPair z)) (GPair z)) (volume.restrict Q) := by
    apply Analysis.Internal.integrable_dual_inner p
      (Equation.Internal.memLp_pFlux p hJLambdaPairQ)
    exact hGmem

  let fOne : Space n × ℝ → ℝ := fun z =>
    -POne z * ((-lambda) • LPair z) +
      inner ℝ (Equation.pFlux p (JOnePair z))
        ((-lambda) • GPair z)
  let fLambda : Space n × ℝ → ℝ := fun z =>
    -PLambda z * LPair z +
      inner ℝ (Equation.pFlux p (JLambdaPair z)) (GPair z)
  have hfOne : Integrable fOne (volume.restrict Q) := by
    dsimp [fOne]
    have hp : Integrable (fun z => -POne z * ((-lambda) • LPair z))
        (volume.restrict Q) := by
      convert hPotentialOnePair.const_mul lambda using 1
      ext z
      simp [smul_eq_mul]
      ring
    have hscaled : Integrable (fun z =>
        inner ℝ (Equation.pFlux p (JOnePair z)) ((-lambda) • GPair z))
        (volume.restrict Q) := by
      convert hGfluxOne.const_mul (-lambda) using 1
      ext z
      simp only [inner_smul_right]
    exact hp.add hscaled
  have hfLambda : Integrable fLambda (volume.restrict Q) := by
    dsimp [fLambda]
    have hp : Integrable (fun z => -PLambda z * LPair z) (volume.restrict Q) := by
      have hneg := hPotentialLambdaPair.neg
      exact hneg.congr (ae_of_all _ fun z => by
        change -(PLambda z * LPair z) = -(PLambda z) * LPair z
        simp only [neg_mul])
    exact hp.add hGfluxLambda

  let flux : Space n × ℝ → ℝ := fun z => θ z.2 *
    (-lambda * inner ℝ (Equation.pFlux p (JOne z)) (W z) +
      inner ℝ (Equation.pFlux p (JLambda z)) (W z))
  have hSumRewritten :
      (∫ z in Q, fOne z) + (∫ z in Q, fLambda z) =
        crossEnergySlabDissipationIntegral p d lambda τ a c hlambda.1 θ +
          ∫ z in Q, θ z.2 *
            (-lambda * inner ℝ (Equation.pFlux p (JOne z)) (W z) +
              inner ℝ (Equation.pFlux p (JLambda z)) (W z)) := by
    rw [← integral_add hfOne hfLambda]
    have hPotentialPair : Integrable (fun z => q z * LPair z)
        (volume.restrict Q) := by
      convert (hPotentialOnePair.const_mul lambda).sub hPotentialLambdaPair using 1
      ext z
      dsimp [q]
      ring
    have hPotential : Integrable (fun z => q z * L z) (volume.restrict Q) := by
      apply (integrable_congr (ae_of_all _ fun z => ?_)).mpr hPotentialPair
      rw [hLPairEq]
    have hJOneQ : MemLp JOne p.q (volume.restrict Q) :=
      hJOne.mono_measure (Measure.restrict_mono hQU le_rfl)
    have hJLambdaQ : MemLp JLambda p.q (volume.restrict Q) :=
      hJLambda.mono_measure (Measure.restrict_mono hQU le_rfl)
    have hFluxPairOne := Analysis.Internal.integrable_dual_inner p
      (Equation.Internal.memLp_pFlux p hJOneQ) hThetaWmem
    have hFluxPairLambda := Analysis.Internal.integrable_dual_inner p
      (Equation.Internal.memLp_pFlux p hJLambdaQ) hThetaWmem
    have hFlux : Integrable flux (volume.restrict Q) := by
      have hsum := (hFluxPairOne.const_mul (-lambda)).add hFluxPairLambda
      apply (integrable_congr (ae_of_all _ fun z => ?_)).mpr hsum
      simp only [flux, inner_smul_right]
      dsimp
      ring
    calc
      (∫ z in Q, fOne z + fLambda z) =
          ∫ z in Q, q z * L z + flux z := by
        apply integral_congr_ae
        filter_upwards [hJOnePairQAE, hJLambdaPairQAE, hGPairQ] with
          z hzOne hzLambda hzG
        have hL : LPair z = L z := hLPairEq z
        dsimp [fOne, fLambda, flux]
        simp only [hzOne, hzLambda, hzG, hL, inner_smul_right]
        dsimp [q]
        ring
      _ = (∫ z in Q, q z * L z) + ∫ z in Q, flux z :=
        integral_add hPotential hFlux
      _ = crossEnergySlabDissipationIntegral p d lambda τ a c hlambda.1 θ +
          ∫ z in Q, flux z := rfl

  have hSupportOneAE : ∀ᵐ z ∂μOne, z ∈ μOne.support := by
    letI : Measure.Regular μOne := by
      simpa [μOne, unitHeightMeasure] using hRegOnePair
    exact μOne.support_mem_ae_of_regular
  have hSupportLambdaAE : ∀ᵐ z ∂μLambda, z ∈ μLambda.support := by
    letI : Measure.Regular μLambda := by
      simpa [μLambda, lowerHeightMeasure] using hRegLambdaPair
    exact μLambda.support_mem_ae_of_regular
  have hSourceOne :
      (∫ z : U, -lambda * (θ z.val.2 *
        (τ⁻¹ * ∫ u in Ioi z.val.2, q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)))
          ∂μOne) =
        ∫ z : U, -lambda * v z.val ∂μOne := by
    apply integral_congr_ae
    filter_upwards [hSupportOneAE] with z hz
    have hzK : z ∈ compactSetInContinuation d := hSupportOne hz
    have hθz : θ z.val.2 = 1 := hθK z.val hzK
    rw [hAvgRewrite, hθz]
    simp
  have hSourceLambda :
      (∫ z : U, θ z.val.2 *
        (τ⁻¹ * ∫ u in Ioi z.val.2, q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))
          ∂μLambda) =
        ∫ z : U, v z.val ∂μLambda := by
    apply integral_congr_ae
    filter_upwards [hSupportLambdaAE] with z hz
    have hzK : z ∈ compactSetInContinuation d := hSupportLambda hz
    have hθz : θ z.val.2 = 1 := hθK z.val hzK
    rw [hAvgRewrite, hθz]
    simp

  have hrestrict : (volume.restrict U).restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict hQmeas]
    have hset : Q ∩ U = Q := Set.inter_eq_left.mpr hQU
    rw [hset]
  have hθzero : ∀ z ∈ U, z ∉ Q → θ z.2 = 0 := by
    intro z hzU hzQ
    apply slab_cutoff_zero hsθ
    intro htime
    exact hzQ ⟨hzU.1, htime⟩
  have hFluxExtend :
      (∫ z in Q, flux z) = ∫ z in U, flux z := by
    calc
      (∫ z in Q, flux z) = ∫ z in Q, flux z ∂(volume.restrict U) := by
        rw [← hrestrict]
      _ = ∫ z, Q.indicator flux z ∂(volume.restrict U) := by
        rw [integral_indicator hQmeas]
      _ = ∫ z in U, flux z := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hzU
        by_cases hzQ : z ∈ Q
        · simp [hzQ]
        · simp [hzQ, flux, hθzero z hzU hzQ]

  have hSum := hSum
  rw [hSourceOne, hSourceLambda] at hSum
  calc
    sourcePairing hn p hp d lambda τ hlambda.1 =
        (∫ z in Q, fOne z) + ∫ z in Q, fLambda z := by
      convert hSum.symm using 2 <;> try rfl
    _ = crossEnergySlabDissipationIntegral p d lambda τ a c hlambda.1 θ + ∫ z in Q, flux z := by
      rw [hSumRewritten]
    _ = crossEnergySlabDissipationIntegral p d lambda τ a c hlambda.1 θ +
        cutoffFluxPairing p d lambda τ hlambda.1 θ JOne JLambda := by
      rw [hFluxExtend]


end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
