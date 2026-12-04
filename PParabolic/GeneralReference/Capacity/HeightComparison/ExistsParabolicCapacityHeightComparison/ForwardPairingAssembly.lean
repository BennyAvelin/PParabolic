/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.FunctionSpaces.Lp.NormConvergence
import PParabolic.FunctionSpaces.Sobolev.Approximation.MixedSpaceTimeL2TimeDerivative
import PParabolic.Equation.Weak.Testing.PairingLimits
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.Obstacle.Reduction.GlobalTruncationEnergy
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardCutoffProfile
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardPairings
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.BoxContact
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SpatialContinuity
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.GeneralReference.ContinuationMeasure

/-! Fixed finite-box, two-height forward pairing assembly for the capacity-height comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Internal.TierC

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem source_limit_of_weak_limit {n : ℕ}
    (p : Exponent) {U Q : Set (Space n × ℝ)} (hQU : Q ⊆ U)
    (P : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n)
    (μ : Measure U) (φ : ℕ → Analysis.smoothTestSubmodule U)
    (hs : ∀ j, tsupport (φ j).val ⊆ Q)
    (hrep : ∀ f : Analysis.smoothTestSubmodule U,
      (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p P J f.val z) =
        ∫ z : U, f.val z.val ∂μ)
    {m : ℝ}
    (hlim : Tendsto (fun j => ∫ z in Q,
      Equation.LocalEnergy.Weak.weakIntegrand p P J (φ j).val z)
        atTop (𝓝 m)) :
    Tendsto (fun j => ∫ z : U, (φ j).val z.val ∂μ) atTop (𝓝 m) := by
  have heq : (fun j => ∫ z in Q,
      Equation.LocalEnergy.Weak.weakIntegrand p P J (φ j).val z) =
      (fun j => ∫ z : U, (φ j).val z.val ∂μ) := by
    funext j
    have hzQ (z : Space n × ℝ) (hz : z ∉ Q) :
        Equation.LocalEnergy.Weak.weakIntegrand p P J (φ j).val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p P J (φ j).val (fun h => hz (hs j h))
    have hzU (z : Space n × ℝ) (hz : z ∉ U) :
        Equation.LocalEnergy.Weak.weakIntegrand p P J (φ j).val z = 0 :=
      hzQ z (fun h => hz (hQU h))
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzQ).trans
      ((setIntegral_eq_integral_of_forall_compl_eq_zero hzU).symm.trans (hrep (φ j)))
  rwa [heq] at hlim

/-- On a general reference domain, assemble the cutoff, approximation, and fixed Riesz data. -/
theorem forward_regularized_pairings {n N : ℕ}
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
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a c) :
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    let D := d.domain.carrier
    let U := GeneralReference.continuation d.domain d.bottom
    let Q : Set (Space n × ℝ) := D ×ˢ Ioo a c
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    let POne : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p dOne
    let PLambda : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p dLambda
    let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
    let v : Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let L : Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
    let μOne : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
    let μLambda : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda
    ∃ HOne HLambda : Space n × ℝ → HilbertVec n,
      ∃ ψ : ℕ → Analysis.smoothTestSubmodule U,
        ∃ JOne JLambda : Space n × ℝ → HilbertVec n,
          let G : Space n × ℝ → HilbertVec n := fun z => θ z.2 •
            (lambda • (∫ u in Ioi z.2,
              (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) -
              ∫ u in Ioi z.2,
                (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u))
          IsWeakSupersolutionWith p U POne HOne ∧
          IsWeakSupersolutionWith p U PLambda HLambda ∧
          (∀ j, ∀ x ∈ Set.pi Set.univ
              (fun i : Fin n => Icc (lo j i) (hi j i)),
            ∀ t ∈ Ioc (s j) (T j),
              POne (x,t) = 1 ∧ PLambda (x,t) = lambda ∧
                ContinuousAt POne (x,t) ∧ ContinuousAt PLambda (x,t)) ∧
          (∀ j : Fin N, ∀ ε : ℝ, 0 < ε →
            ∃ V : Set (Space n), IsOpen V ∧
              Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ⊆ V ∧
              ∃ δ : ℝ, 0 < δ ∧
                ∀ x ∈ V, ∀ t ∈ Ioo (T j-δ) (T j+δ),
                  1-ε ≤ POne (x,t) ∧ POne (x,t) ≤ 1) ∧
          (∀ j : Fin N, ∀ ε : ℝ, 0 < ε →
            ∃ V : Set (Space n), IsOpen V ∧
              Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ⊆ V ∧
              ∃ δ : ℝ, 0 < δ ∧
                ∀ x ∈ V, ∀ t ∈ Ioo (T j-δ) (T j+δ),
                  lambda-ε ≤ PLambda (x,t) ∧ PLambda (x,t) ≤ lambda) ∧
          (∀ t, d.bottom < t → (∀ j, t ≠ s j) →
            ContinuousOn (fun x => POne (x,t)) D ∧
            ContinuousOn (fun x => PLambda (x,t)) D ∧
            ContinuousOn (fun x => q (x,t)) D) ∧
          ContinuousOn avg U ∧ ContinuousOn v U ∧
          (∀ x t,
            τ⁻¹ * ∫ u in Ioi t, (-lambda * q (x,u)) * Real.exp ((t-u)/τ) =
              -lambda * avg (x,t)) ∧
          (∀ᵐ x ∂volume.restrict D,
            ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
              HasDerivAt (fun t => avg (x,t)) ((avg (x,t)-q (x,t))/τ) t ∧
              HasDerivAt
                (fun t => τ⁻¹ * ∫ u in Ioi t,
                  (-lambda * q (x,u)) * Real.exp ((t-u)/τ))
                ((-lambda * avg (x,t)-(-lambda*q (x,t)))/τ) t) ∧
          (∃ α' β' : ℝ, a < α' ∧ α' < β' ∧ β' < c ∧
            ∀ j, tsupport (ψ j).val ⊆ D ×ˢ Icc α' β') ∧
          Tendsto (fun j => eLpNorm (fun z => (ψ j).val z - v z)
            p.q (volume.restrict Q)) atTop (𝓝 0) ∧
          (∀ i : Fin n, Tendsto (fun j => eLpNorm
            (fun z => fderiv ℝ ((ψ j).val) z
                (FunctionSpaces.Internal.basisVec i, 0) - G z i)
              p.q (volume.restrict Q)) atTop (𝓝 0)) ∧
          (∀ W : Set (Space n × ℝ), IsCompact W → W ⊆ Q →
            TendstoUniformlyOn (fun j => (ψ j).val) v atTop W) ∧
          (∀ j, tsupport (ψ j).val ⊆ Q ∧
            tsupport ((-lambda) • ψ j).val ⊆ Q) ∧
          TendstoUniformlyOn
            (fun j (z : U) => (ψ j).val z.val)
            (fun z : U => v z.val) atTop K ∧
          TendstoUniformlyOn
            (fun j (z : U) => ((-lambda) • ψ j).val z.val)
            (fun z : U => -lambda * v z.val) atTop K ∧
          Tendsto (fun j => eLpNorm
            (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - L) 2
            (volume.restrict Q)) atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm
            (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G) p.q
            (volume.restrict Q)) atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm
            (Equation.LocalEnergy.Weak.testTimeDerivative ((-lambda) • ψ j).val -
              (-lambda) • L) 2 (volume.restrict Q)) atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm
            (Equation.LocalEnergy.Weak.testSpatialGradient ((-lambda) • ψ j).val -
              (-lambda) • G) p.q (volume.restrict Q)) atTop (𝓝 0) ∧
          (∀ j, MemLp
            (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2
              (volume.restrict Q)) ∧
          (∀ j, MemLp
            (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q
              (volume.restrict Q)) ∧
          IsLocallyFiniteMeasure μOne ∧ Measure.Regular μOne ∧
          Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
          (∀ φ : Analysis.smoothTestSubmodule U,
            Integrable (Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val)
              (volume.restrict U) ∧
            (∫ z in U,
              Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) =
                ∫ z : U, φ.val z.val ∂μOne) ∧
          μOne.support ⊆ K ∧ μOne univ < ⊤ ∧
          IsLocallyFiniteMeasure μLambda ∧ Measure.Regular μLambda ∧
          Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
          (∀ φ : Analysis.smoothTestSubmodule U,
            Integrable (Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val)
              (volume.restrict U) ∧
            (∫ z in U,
              Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) =
                ∫ z : U, φ.val z.val ∂μLambda) ∧
          μLambda.support ⊆ K ∧ μLambda univ < ⊤ ∧
          ((∫ z in Q,
              -POne z * ((-lambda) • L) z +
                inner ℝ (Equation.pFlux p (JOne z)) (((-lambda) • G) z)) =
              ∫ z : U, -lambda * v z.val ∂μOne) ∧
          ((∫ z in Q,
              -PLambda z * L z +
                inner ℝ (Equation.pFlux p (JLambda z)) (G z)) =
              ∫ z : U, v z.val ∂μLambda) ∧
          ((∫ z in Q,
              -POne z * ((-lambda) • L) z +
                inner ℝ (Equation.pFlux p (JOne z)) (((-lambda) • G) z)) +
            (∫ z in Q,
              -PLambda z * L z +
                inner ℝ (Equation.pFlux p (JLambda z)) (G z)) =
              (∫ z : U, -lambda * v z.val ∂μOne) +
                ∫ z : U, v z.val ∂μLambda) ∧
          Tendsto (fun j => ∫ z in Q,
            Equation.LocalEnergy.Weak.weakIntegrand p POne JOne ((-lambda) • ψ j).val z)
              atTop (𝓝 (∫ z : U, -lambda * v z.val ∂μOne)) ∧
          Tendsto (fun j => ∫ z in Q,
            Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda (ψ j).val z)
              atTop (𝓝 (∫ z : U, v z.val ∂μLambda)) ∧
          Tendsto (fun j => ∫ z : U, ((-lambda) • ψ j).val z.val ∂μOne)
            atTop (𝓝 (∫ z : U, -lambda * v z.val ∂μOne)) ∧
          Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μLambda)
            atTop (𝓝 (∫ z : U, v z.val ∂μLambda)) := by
  classical
  dsimp only
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let D : Set (Space n) := d.domain.carrier
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo a c
  let K : Set U := Subtype.val ⁻¹' d.compactSet
  let POne : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p dOne
  let PLambda : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p dLambda
  let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let avg : Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
  let v : Space n × ℝ → ℝ := fun z => θ z.2 * avg z
  let L : Space n × ℝ → ℝ := fun z =>
    deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
  let μOne : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
  let μLambda : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda
  have hDopen : IsOpen D := d.domain.geometry.1
  have hDbounded : Bornology.IsBounded D := d.domain.geometry.2.2.1
  have hQopen : IsOpen Q := hDopen.prod isOpen_Ioo
  have hQfinite : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (hDbounded.prod (Metric.isBounded_Ioo a c)).measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict Q) := hQfinite
  have hQU : Q ⊆ U := by
    rintro z ⟨hx, ht⟩
    exact ⟨hx, hba.trans ht.1⟩
  have hKU : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  have hKimage : (Subtype.val : U → Space n × ℝ) '' K = d.compactSet := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [K] using hy
    · intro hz
      refine ⟨⟨z, hKU hz⟩, ?_, rfl⟩
      simpa [K] using hz
  have hKcomp : IsCompact K := by
    have hiff : IsCompact K ↔
        IsCompact ((Subtype.val : U → Space n × ℝ) '' K) :=
      Topology.IsEmbedding.subtypeVal.isCompact_iff
    apply hiff.mpr
    rw [hKimage]
    exact d.isCompact
  obtain ⟨HOne, HLambda, JOne, JLambda, hWeakOne, hWeakLambda,
      hBoundOne, hBoundLambda, hLocOne, hRegOne, hCohOne, hRepOne,
      hSuppOne, hFiniteOne, hLocLambda, hRegLambda, hCohLambda,
      hRepLambda, hSuppLambda, hFiniteLambda⟩ :=
    forward_pair_fixed_riesz_data hn p hp d lambda hlambda
  let G : Space n × ℝ → HilbertVec n := fun z => θ z.2 •
    (lambda • (∫ u in Ioi z.2,
      (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) -
      ∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u))
  have hProfile := forward_cutoff_profile hn p hp d lambda τ a c
    hlambda hτ hba hac lo hi s T hInterior hst hK hKQ θ hθ hcθ hsθ
    HOne HLambda JOne JLambda hWeakOne hWeakLambda hBoundOne hBoundLambda
    hCohOne hCohLambda
  obtain ⟨hHOne, hHLambda, hJOne, hJLambda, hFcont, hFmem, hGmem,
      hL2, hFbound, hTimeSupport, hSlices, hWeakTime⟩ := hProfile
  obtain ⟨hAvgCont, hVcont, hAvgOne, hAvgDeriv⟩ :=
    forward_average_admissibility hn p hp d lambda τ hlambda hτ
      θ hθ lo hi s T hInterior hst hK
  obtain ⟨M, hM, hFboundAE⟩ := hFbound
  obtain ⟨α₀, β₀, ha₀, hαβ, hβc, hFGLsupport⟩ := hTimeSupport
  have htsupport : ∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
      ∀ᵐ z ∂volume.restrict Q, z.2 ∉ Icc α β → v z = 0 := by
    refine ⟨α₀, β₀, ha₀, hαβ, hβc, ?_⟩
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    intro hztime
    exact (hFGLsupport z.1 hz.1 z.2 hztime).1
  have htime : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z, v z * fderiv ℝ φ z (0,1) ∂volume.restrict Q) =
        -(∫ z, L z * φ z ∂volume.restrict Q) := by
    intro φ hφ hcφ hsφ
    simpa only [Equation.LocalEnergy.Weak.testTimeDerivative] using
      hWeakTime φ hφ hcφ hsφ
  have happrox := PParabolic.FunctionSpaces.exists_smooth_mixed_space_time_approximation_L2_time
    p hp hDopen hDbounded a c hac v G L M hM hFmem hGmem hL2 hFboundAE
    hSlices htsupport (hFcont.mono hQU) htime
  obtain ⟨α', β', w, ha', hα'β', hβ'c, hwreg, hwval, hwcoord,
      hwgrad, hwtime, hwuniform⟩ := happrox
  have hvsQ (j : ℕ) : tsupport (w j) ⊆ Q := by
    intro z hz
    have hs := (hwreg j).2.2 hz
    exact ⟨hs.1, ha'.trans_le hs.2.1, hs.2.2.trans_lt hβ'c⟩
  let ψ : ℕ → Analysis.smoothTestSubmodule U := fun j =>
    ⟨w j, (hwreg j).1, (hwreg j).2.1, (hvsQ j).trans hQU⟩
  have hTmem (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2
      (volume.restrict Q) :=
    Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
      (hwreg j).1 (hwreg j).2.1 2 (volume.restrict Q)
  have hHmem (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q
      (volume.restrict Q) :=
    Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hwreg j).1 (hwreg j).2.1 p.q (volume.restrict Q)
  have hTmemDiff (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - L) 2
      (volume.restrict Q) := (hTmem j).sub hL2
  have hTlim2 : Tendsto (fun j => eLpNorm
      (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - L) 2
        (volume.restrict Q)) atTop (𝓝 0) := by
    change Tendsto (fun j => eLpNorm
      (fun z => fderiv ℝ (w j) z (0,1) - L z) 2 (volume.restrict Q))
      atTop (𝓝 0)
    exact hwtime
  have hTlim1 := PParabolic.FunctionSpaces.tendsto_eLpNorm_one_of_tendsto_L2 hTmemDiff hTlim2
  have hTmem1 (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 1
      (volume.restrict Q) := (hTmem j).mono_exponent (by norm_num)
  have hTtarget : Tendsto (fun j => eLpNorm
      (Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - L) 2
        (volume.restrict Q)) atTop (𝓝 0) := hTlim2
  have hHtarget : Tendsto (fun j => eLpNorm
      (Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G) p.q
        (volume.restrict Q)) atTop (𝓝 0) := hwgrad
  have hValueTarget : Tendsto (fun j => eLpNorm
      (fun z => (ψ j).val z - v z) p.q (volume.restrict Q)) atTop (𝓝 0) := by
    change Tendsto (fun j => eLpNorm (fun z => w j z - v z) p.q
      (volume.restrict Q)) atTop (𝓝 0)
    exact hwval
  have hCoordinateTarget : ∀ i : Fin n, Tendsto (fun j => eLpNorm
      (fun z => fderiv ℝ ((ψ j).val) z
        (FunctionSpaces.Internal.basisVec i, 0) - G z i) p.q
          (volume.restrict Q)) atTop (𝓝 0) := by
    intro i
    change Tendsto (fun j => eLpNorm (fun z => fderiv ℝ (w j) z
      (FunctionSpaces.Internal.basisVec i, 0) - G z i) p.q
        (volume.restrict Q)) atTop (𝓝 0)
    exact hwcoord i
  have hUniformKambient := hwuniform d.compactSet d.isCompact hKQ
  have hUniformK : TendstoUniformlyOn
      (fun j (z : U) => (ψ j).val z.val) (fun z : U => v z.val) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hUniformKambient ⊢
    intro ε hε
    filter_upwards [hUniformKambient ε hε] with j hj z hz
    exact hj z.val hz
  have hscaled := PParabolic.Capacity.Internal.Necessity.smoothTest_strong_approximation_const_smul
    U Q K (volume.restrict Q) p ψ (fun z : U => v z.val) L G (-lambda)
    (fun j => hvsQ j) hUniformK hL2 hGmem hTmem hHmem hTtarget hHtarget
  obtain ⟨hScaledSupport, hScaledUniform, hScaledL2, hScaledGmem,
      hScaledTmem, hScaledHmem, hScaledTlim, hScaledHlim⟩ := hscaled
  have hScaledTmemDiff (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testTimeDerivative ((-lambda) • ψ j).val -
        (-lambda) • L) 2 (volume.restrict Q) := (hScaledTmem j).sub hScaledL2
  have hScaledTlim1 := PParabolic.FunctionSpaces.tendsto_eLpNorm_one_of_tendsto_L2 hScaledTmemDiff (by
    simpa [Equation.LocalEnergy.Weak.testTimeDerivative] using hScaledTlim)
  have hScaledTmem1 (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testTimeDerivative ((-lambda) • ψ j).val) 1
      (volume.restrict Q) := (hScaledTmem j).mono_exponent (by norm_num)
  have hScaledTtarget : Tendsto (fun j => eLpNorm
      (Equation.LocalEnergy.Weak.testTimeDerivative ((-lambda) • ψ j).val -
        (-lambda) • L) 2 (volume.restrict Q)) atTop (𝓝 0) := by
    simpa [Equation.LocalEnergy.Weak.testTimeDerivative] using hScaledTlim
  have hScaledHtarget : Tendsto (fun j => eLpNorm
      (Equation.LocalEnergy.Weak.testSpatialGradient ((-lambda) • ψ j).val -
        (-lambda) • G) p.q (volume.restrict Q)) atTop (𝓝 0) := hScaledHlim
  have hScaledHmem' (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testSpatialGradient ((-lambda) • ψ j).val) p.q
      (volume.restrict Q) := hScaledHmem j
  have hScaledHlim' := hScaledHlim
  have hHOneQ : MemLp JOne p.q (volume.restrict Q) :=
    hJOne.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hHLambdaQ : MemLp JLambda p.q (volume.restrict Q) :=
    hJLambda.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hL1 : MemLp L 1 (volume.restrict Q) := hL2.mono_exponent (by norm_num)
  have hScaledL1 : MemLp ((-lambda) • L) 1 (volume.restrict Q) :=
    hScaledL2.mono_exponent (by norm_num)
  have hPmeasOneU : AEStronglyMeasurable POne (volume.restrict U) := by
    simpa only [POne] using hWeakOne.1.1
  have hPmeasLambdaU : AEStronglyMeasurable PLambda (volume.restrict U) := by
    simpa only [PLambda] using hWeakLambda.1.1
  have hPmeasOne : AEStronglyMeasurable POne (volume.restrict Q) :=
    hPmeasOneU.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hPmeasLambda : AEStronglyMeasurable PLambda (volume.restrict Q) :=
    hPmeasLambdaU.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hPboundOne : ∀ᵐ z ∂volume.restrict Q, POne z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    exact hBoundOne z (hQU hz)
  have hPboundLambda : ∀ᵐ z ∂volume.restrict Q, PLambda z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    have h := hBoundLambda z (hQU hz)
    exact ⟨h.1, h.2.trans hlambda.2⟩
  have hWeakPairLambda := PParabolic.Equation.LocalEnergy.Weak.tendsto_weak_pairing_of_L1_time p Q PLambda JLambda G L
    (fun j => (ψ j).val) hPmeasLambda hPboundLambda hHLambdaQ hGmem hL1
    hTmem1 hHmem hTlim1 hHtarget
  have hWeakPairOne := PParabolic.Equation.LocalEnergy.Weak.tendsto_weak_pairing_of_L1_time p Q POne JOne
    ((-lambda) • G) ((-lambda) • L) (fun j => ((-lambda) • ψ j).val)
    hPmeasOne hPboundOne hHOneQ hScaledGmem hScaledL1 hScaledTmem1
    hScaledHmem hScaledTlim1 hScaledHtarget
  have hVcontK : ContinuousOn (fun z : U => v z.val) K := by
    exact hFcont.comp continuous_subtype_val.continuousOn
      (fun z hz => z.property)
  have hμOneK : μOne K < ⊤ :=
    (measure_mono (Set.subset_univ K)).trans_lt hFiniteOne
  have hμLambdaK : μLambda K < ⊤ :=
    (measure_mono (Set.subset_univ K)).trans_lt hFiniteLambda
  have hCondLambda := PParabolic.Equation.LocalEnergy.Weak.tendsto_riesz_pairing_of_smooth_approximation
    p U Q hQU μLambda hRegLambda K hKcomp hμLambdaK hSuppLambda
    PLambda JLambda G (fun z : U => v z.val) hVcontK L ψ
    (fun j => hvsQ j) hUniformK hPmeasLambda hPboundLambda hHLambdaQ hGmem hL1
    hTmem1 hHmem hTlim1 hHtarget hRepLambda
  have hVscaledContK : ContinuousOn (fun z : U => -lambda * v z.val) K :=
    hVcontK.const_mul (-lambda)
  have hCondOne := PParabolic.Equation.LocalEnergy.Weak.tendsto_riesz_pairing_of_smooth_approximation
    p U Q hQU μOne hRegOne K hKcomp hμOneK hSuppOne
    POne JOne ((-lambda) • G) (fun z : U => -lambda * v z.val)
    hVscaledContK ((-lambda) • L) (fun j => (-lambda) • ψ j)
    hScaledSupport hScaledUniform hPmeasOne hPboundOne hHOneQ
    hScaledGmem hScaledL1 hScaledTmem1 hScaledHmem hScaledTlim1
    hScaledHtarget hRepOne
  have hEnergyLambda :
      (∫ z in Q, -PLambda z * L z +
        inner ℝ (Equation.pFlux p (JLambda z)) (G z)) =
        ∫ z : U, v z.val ∂μLambda :=
    tendsto_nhds_unique hWeakPairLambda hCondLambda
  have hEnergyOne :
      (∫ z in Q, -POne z * ((-lambda) • L) z +
        inner ℝ (Equation.pFlux p (JOne z)) (((-lambda) • G) z)) =
        ∫ z : U, -lambda * v z.val ∂μOne := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      tendsto_nhds_unique hWeakPairOne hCondOne

  -- Geometry and the contact values for both canonical heights.
  have hKOne : dOne.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j)) := by simpa only [dOne] using hK
  have hKLambda : dLambda.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j)) := by simpa only [dLambda] using hK
  have hboxOne := box_contact hn p hp dOne lo hi s T
    hInterior hst hKOne
  have hboxLambda := box_contact hn p hp dLambda lo hi s T
    hInterior hst hKLambda
  obtain ⟨POneSpatial, hPOneRep, hPOneSpatial⟩ :=
    spatial_continuity_off_bottoms hn p hp dOne lo hi s T
      hInterior hst hKOne
  obtain ⟨PLambdaSpatial, hPLambdaRep, hPLambdaSpatial⟩ :=
    spatial_continuity_off_bottoms hn p hp dLambda lo hi s T
      hInterior hst hKLambda
  have hPOneEq (z : Space n × ℝ) (hz : z ∈ U) :
      POne z = POneSpatial z := by
    have hz' : z ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa [dOne, GeneralReference.continuation, U] using hz
    have heq := hPOneRep ⟨z, hz'⟩
    have hr := congrArg EReal.toReal heq
    simpa [POne, PParabolic.GeneralReference.compactBalayageToReal, dOne, hz'] using hr.symm
  have hPLambdaEq (z : Space n × ℝ) (hz : z ∈ U) :
      PLambda z = PLambdaSpatial z := by
    have hz' : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa [dLambda, GeneralReference.continuation, U] using hz
    have heq := hPLambdaRep ⟨z, hz'⟩
    have hr := congrArg EReal.toReal heq
    simpa [PLambda, PParabolic.GeneralReference.compactBalayageToReal, dLambda, hz'] using hr.symm
  have hContactOneValue (j : Fin N) (x : Space n)
      (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))
      (t : ℝ) (ht : t ∈ Ioc (s j) (T j)) : POne (x,t) = 1 := by
    have hz : (x,t) ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      have hb : d.bottom < s j := by
        have hbox : (x,s j) ∈ d.compactSet := by
          rw [hK]
          exact Set.mem_iUnion.mpr ⟨j, hx, le_rfl, (hst j).le⟩
        exact (d.subset hbox).2.1
      have hbox : (x,t) ∈ d.compactSet := by
        rw [hK]
        exact Set.mem_iUnion.mpr ⟨j, hx, ht.1.le, ht.2⟩
      exact ⟨(d.subset hbox).1, hb.trans ht.1⟩
    have heq := hboxOne.1 j ⟨(x,t), hz⟩ ⟨hx, ht⟩
    have hreal : (POneSpatial (x,t) : EReal) = (1 : EReal) :=
      (hPOneRep ⟨(x,t), by simpa [dOne, GeneralReference.continuation] using hz⟩).trans
        (by simpa [dOne] using heq)
    have hsp : POneSpatial (x,t) = 1 := EReal.coe_injective hreal
    exact (hPOneEq (x,t) hz).trans hsp
  have hContactLambdaValue (j : Fin N) (x : Space n)
      (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))
      (t : ℝ) (ht : t ∈ Ioc (s j) (T j)) : PLambda (x,t) = lambda := by
    have hbox : (x,t) ∈ d.compactSet := by
      rw [hK]
      exact Set.mem_iUnion.mpr ⟨j, hx, ht.1.le, ht.2⟩
    have hz : (x,t) ∈ GeneralReference.continuation dLambda.domain dLambda.bottom :=
      ⟨(d.subset hbox).1, (d.subset hbox).2.1⟩
    have heq := hboxLambda.1 j ⟨(x,t), by
      simpa [dLambda, GeneralReference.continuation] using hz⟩ ⟨hx, ht⟩
    have hreal : (PLambdaSpatial (x,t) : EReal) = (lambda : EReal) :=
      (hPLambdaRep ⟨(x,t), by simpa [dLambda, GeneralReference.continuation] using hz⟩).trans
        (by simpa [dLambda] using heq)
    have hsp : PLambdaSpatial (x,t) = lambda := EReal.coe_injective hreal
    exact (hPLambdaEq (x,t) hz).trans hsp
  have hUopen : IsOpen U := by
    change IsOpen (D ×ˢ Ioi d.bottom)
    exact hDopen.prod isOpen_Ioi
  have hrepOneData :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      dOne.domain dOne.bottom (GeneralReference.compactObstacle dOne)
  have hrepLambdaData :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      dLambda.domain dLambda.bottom (GeneralReference.compactObstacle dLambda)
  obtain ⟨uOne, huOne, hsuperOne, hweakRawOne, hnonnegOne,
      hboundRawOne, hzvOne, hstripOne, hparaOne⟩ := hrepOneData
  obtain ⟨uLambda, huLambda, hsuperLambda, hweakRawLambda, hnonnegLambda,
      hboundRawLambda, hzvLambda, hstripLambda, hparaLambda⟩ := hrepLambdaData
  have hrealOne : EqOn uOne POne U := by
    intro z hz
    calc
      uOne z = (GeneralReference.balayage p dOne.domain dOne.bottom
          (GeneralReference.compactObstacle dOne) ⟨z, by
            simpa [dOne, GeneralReference.continuation, U] using hz⟩).toReal := by
        rw [← huOne ⟨z, by simpa [dOne, GeneralReference.continuation, U] using hz⟩]
        simp
      _ = POne z := by
        have hzOne : z ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
          simpa [dOne, GeneralReference.continuation, U] using hz
        simp [POne, PParabolic.GeneralReference.compactBalayageToReal, dOne, hzOne]
  have hrealLambda : EqOn uLambda PLambda U := by
    intro z hz
    calc
      uLambda z = (GeneralReference.balayage p dLambda.domain dLambda.bottom
          (GeneralReference.compactObstacle dLambda) ⟨z, by
            simpa [dLambda, GeneralReference.continuation, U] using hz⟩).toReal := by
        rw [← huLambda ⟨z, by simpa [dLambda, GeneralReference.continuation, U] using hz⟩]
        simp
      _ = PLambda z := by
        have hzLambda : z ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
          simpa [dLambda, GeneralReference.continuation, U] using hz
        simp [PLambda, PParabolic.GeneralReference.compactBalayageToReal, dLambda, hzLambda]
  have hupperOne (z : Space n × ℝ) (hz : z ∈ U) : uOne z ≤ 1 := by
    rw [hrealOne hz]
    exact (hBoundOne z hz).2
  have hupperLambda (z : Space n × ℝ) (hz : z ∈ U) : uLambda z ≤ lambda := by
    rw [hrealLambda hz]
    exact (hBoundLambda z hz).2
  have hContinuousAtOne (j : Fin N) (x : Space n)
      (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))
      (t : ℝ) (ht : t ∈ Ioc (s j) (T j)) : ContinuousAt POne (x,t) := by
    have hz : (x,t) ∈ U := by
      have hbox : (x,t) ∈ d.compactSet := by
        rw [hK]
        exact Set.mem_iUnion.mpr ⟨j, hx, ht.1.le, ht.2⟩
      exact ⟨(d.subset hbox).1, (d.subset hbox).2.1⟩
    have hcontact : uOne (x,t) = 1 := by
      rw [hrealOne hz]
      exact hContactOneValue j x hx t ht
    have huAt := PParabolic.GeneralReference.continuousAt_of_eq_height p dOne uOne
      hsuperOne hupperOne (x,t) (by simpa [dOne, U] using hz) (by simpa [dOne] using hcontact)
    apply huAt.congr_of_eventuallyEq
    filter_upwards [hUopen.mem_nhds hz] with y hy
    exact (hrealOne hy).symm
  have hContinuousAtLambda (j : Fin N) (x : Space n)
      (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))
      (t : ℝ) (ht : t ∈ Ioc (s j) (T j)) : ContinuousAt PLambda (x,t) := by
    have hbox : (x,t) ∈ d.compactSet := by
      rw [hK]
      exact Set.mem_iUnion.mpr ⟨j, hx, ht.1.le, ht.2⟩
    have hz : (x,t) ∈ U := ⟨(d.subset hbox).1, (d.subset hbox).2.1⟩
    have hcontact : uLambda (x,t) = lambda := by
      rw [hrealLambda hz]
      exact hContactLambdaValue j x hx t ht
    have huAt := PParabolic.GeneralReference.continuousAt_of_eq_height p dLambda uLambda
      hsuperLambda hupperLambda (x,t) (by simpa [dLambda, U] using hz)
      (by simpa [dLambda] using hcontact)
    apply huAt.congr_of_eventuallyEq
    filter_upwards [hUopen.mem_nhds hz] with y hy
    exact (hrealLambda hy).symm
  have hTopTubeOne : ∀ j : Fin N, ∀ ε : ℝ, 0 < ε →
      ∃ V : Set (Space n), IsOpen V ∧
        Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ⊆ V ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V, ∀ t ∈ Ioo (T j-δ) (T j+δ),
          1-ε ≤ POne (x,t) ∧ POne (x,t) ≤ 1 := by
    intro j ε hε
    obtain ⟨V, δ, hVopen, hC, hVclosure, hδ, hbottom, htube⟩ := hboxOne.2.1 j ε hε
    refine ⟨V, hVopen, hC, δ, hδ, ?_⟩
    intro x hx t ht
    have hxD : x ∈ D := hVclosure (subset_closure hx)
    have htD : d.bottom < t := hbottom.trans ht.1
    have hz : (x,t) ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      exact ⟨hxD, by simpa [dOne] using htD⟩
    obtain ⟨hlow, hhigh⟩ := htube ⟨(x,t), hz⟩ hx ht
    have hrealE : ((1-ε : ℝ) : EReal) ≤ (uOne (x,t) : EReal) := by
      rw [huOne ⟨(x,t), hz⟩]
      simpa [dOne] using hlow
    have hhighE : (uOne (x,t) : EReal) ≤ (1 : EReal) := by
      rw [huOne ⟨(x,t), hz⟩]
      simpa [dOne] using hhigh
    have hlowR : 1-ε ≤ uOne (x,t) := EReal.coe_le_coe_iff.mp hrealE
    have hhighR : uOne (x,t) ≤ 1 := EReal.coe_le_coe_iff.mp hhighE
    rw [← hrealOne hz]
    exact ⟨hlowR, hhighR⟩
  have hTopTubeLambda : ∀ j : Fin N, ∀ ε : ℝ, 0 < ε →
      ∃ V : Set (Space n), IsOpen V ∧
        Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ⊆ V ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V, ∀ t ∈ Ioo (T j-δ) (T j+δ),
          lambda-ε ≤ PLambda (x,t) ∧ PLambda (x,t) ≤ lambda := by
    intro j ε hε
    obtain ⟨V, δ, hVopen, hC, hVclosure, hδ, hbottom, htube⟩ := hboxLambda.2.1 j ε hε
    refine ⟨V, hVopen, hC, δ, hδ, ?_⟩
    intro x hx t ht
    have hxD : x ∈ D := hVclosure (subset_closure hx)
    have htD : d.bottom < t := hbottom.trans ht.1
    have hz : (x,t) ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      exact ⟨hxD, by simpa [dLambda] using htD⟩
    obtain ⟨hlow, hhigh⟩ := htube ⟨(x,t), hz⟩ hx ht
    have hrealE : ((lambda-ε : ℝ) : EReal) ≤ (uLambda (x,t) : EReal) := by
      rw [huLambda ⟨(x,t), hz⟩]
      simpa [dLambda] using hlow
    have hhighE : (uLambda (x,t) : EReal) ≤ (lambda : EReal) := by
      rw [huLambda ⟨(x,t), hz⟩]
      simpa [dLambda] using hhigh
    have hlowR : lambda-ε ≤ uLambda (x,t) := EReal.coe_le_coe_iff.mp hrealE
    have hhighR : uLambda (x,t) ≤ lambda := EReal.coe_le_coe_iff.mp hhighE
    rw [← hrealLambda hz]
    exact ⟨hlowR, hhighR⟩
  have hspatial : ∀ t, d.bottom < t → (∀ j, t ≠ s j) →
      ContinuousOn (fun x => POne (x,t)) D ∧
      ContinuousOn (fun x => PLambda (x,t)) D ∧
      ContinuousOn (fun x => q (x,t)) D := by
    intro t ht hne
    have hOne := hPOneSpatial t (by simpa [dOne] using ht) hne
    have hLambda := hPLambdaSpatial t (by simpa [dLambda] using ht) hne
    have hOne' : ContinuousOn (fun x => POne (x,t)) D := by
      apply hOne.congr
      intro x hx
      exact hPOneEq (x,t) ⟨hx, ht⟩
    have hLambda' : ContinuousOn (fun x => PLambda (x,t)) D := by
      apply hLambda.congr
      intro x hx
      exact hPLambdaEq (x,t) ⟨hx, ht⟩
    exact ⟨hOne', hLambda', (hOne'.const_mul lambda).sub hLambda'⟩
  have hSupportPsi (j : ℕ) : tsupport (ψ j).val ⊆ Q := hvsQ j
  have hscaledUniformK := hScaledUniform
  have hrepOneTarget : ∀ φ : Analysis.smoothTestSubmodule U,
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val)
        (volume.restrict U) ∧
      (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) =
        ∫ z : U, φ.val z.val ∂μOne := hRepOne
  have hrepLambdaTarget : ∀ φ : Analysis.smoothTestSubmodule U,
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val)
        (volume.restrict U) ∧
      (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) =
        ∫ z : U, φ.val z.val ∂μLambda := hRepLambda
  refine ⟨HOne, HLambda, ψ, JOne, JLambda, ?_⟩
  refine ⟨hWeakOne, hWeakLambda, ?_, hTopTubeOne, hTopTubeLambda,
    hspatial, hAvgCont, hVcont, ?_, ?_, ?_, hValueTarget,
    hCoordinateTarget, hwuniform, ?_, hUniformK, hScaledUniform,
    hTtarget, hHtarget, hScaledTtarget, hScaledHtarget,
    (fun j => hTmem j), (fun j => hHmem j),
    hLocOne, hRegOne, hCohOne, hrepOneTarget, hSuppOne, hFiniteOne,
    hLocLambda, hRegLambda, hCohLambda, hrepLambdaTarget, hSuppLambda,
    hFiniteLambda, hEnergyOne, hEnergyLambda, ?_, hCondOne, hCondLambda, ?_, ?_⟩
  · intro j x hx t ht
    exact ⟨hContactOneValue j x hx t ht, hContactLambdaValue j x hx t ht,
      hContinuousAtOne j x hx t ht, hContinuousAtLambda j x hx t ht⟩
  · intro x t
    exact hAvgOne x t
  · simpa only [hAvgOne] using hAvgDeriv
  · exact ⟨α', β', ha', hα'β', hβ'c, fun j => (hwreg j).2.2⟩
  · intro j
    exact ⟨hSupportPsi j, hScaledSupport j⟩
  · exact congrArg₂ (· + ·) hEnergyOne hEnergyLambda
  · exact source_limit_of_weak_limit p hQU POne JOne μOne
      (fun j => (-lambda) • ψ j) hScaledSupport (fun f => (hRepOne f).2) hCondOne
  · exact source_limit_of_weak_limit p hQU PLambda JLambda μLambda ψ
      hvsQ (fun f => (hRepLambda f).2) hCondLambda

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
