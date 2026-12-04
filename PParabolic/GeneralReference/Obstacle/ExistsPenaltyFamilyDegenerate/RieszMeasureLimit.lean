/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimit
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.IdentifyEnvelope
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.MonotoneLimit
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Capacity.RieszMeasure.VagueLimit
import PParabolic.Obstacle.Penalty.DensityMeasures
import PParabolic.GeneralReference.Obstacle.ObstacleMeasureCharacterization
public import PParabolic.Equation.Weak.RawCoherentAdapters

/-! Proof-specific Riesz measure identification and vague convergence for the selected penalty family. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

/-- Retain the
same increasing representatives, global profile limit, density measures, and
 obstacle measure; prove the fixed limit's full Riesz identity and vague
convergence for those measures. (manuscript, `lem:penalty`) -/
theorem riesz_vague_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b a E C : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψbounds : ∀ z, ψ.function z ≤ a)
    (hp : PParabolic.IsEnergyExponent n p)
    (paths : ∀ _j T, b < T → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : ℕ → PParabolic.Space n × ℝ → ℝ) (M : ℕ → ℝ) (B : ℝ)
    (hsolve : ∀ j T (hT : b < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ.function (x, (t : ℝ)) - s) 0)
        (paths j T hT))
    (hsections : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t)
    (huMeas : ∀ j, AEStronglyMeasurable (u j)
      (volume.restrict (D.carrier ×ˢ Ioi b)))
    (huBounds : ∀ j z, 0 ≤ u j z ∧ u j z ≤ a)
    (hGcoh : ∀ j,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D.carrier ×ˢ Ioi b) (u j) (G j))
    (henergyOn : ∀ j T (_hT : b < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j))
    (hfdef : f = fun j z => ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0)
    (hMdef : M = fun j => ∫ z,
      f j z ∂volume.restrict (D.carrier ×ˢ Ioi b))
    (hfprops : ∀ j, (∀ z, 0 ≤ f j z) ∧ tsupport (f j) ⊆ tsupport ψ.function ∧
      (∀ z, f j z ≤ ((j + 1 : ℕ) : ℝ) * ψ.function z) ∧
      Integrable (f j) (volume.restrict (D.carrier ×ˢ Ioi b)))
    (hMbound : 0 ≤ B ∧ ∀ j, M j ≤ B)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hVsuper : ∀ j, PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioi b)
      (fun z => (V j z : EReal)))
    (hVcont : ∀ j, ContinuousOn (V j) (D.carrier ×ˢ Ioi b))
    (hVae : ∀ j, V j =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] u j)
    (hVbounds : ∀ j z, z ∈ D.carrier ×ˢ Ioi b →
      0 ≤ V j z ∧ V j z ≤ a)
    (hVorder : ∀ j z, z ∈ D.carrier ×ˢ Ioi b → V j z ≤ V (j + 1) z)
    (hbelow : ∀ j (z : PParabolic.GeneralReference.continuation D b),
      (V j z.val : EReal) ≤ PParabolic.GeneralReference.balayage p D b ψ z)
    (hdata : ∀ T (_hT : b < T),
      Nonempty (FiniteHorizonProfileLimitData p D b T a E C u G
        (fun z => sSup (range (fun j => V j z))))):
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, U z = sSup (range (fun j => V j z))) ∧
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ z : PParabolic.GeneralReference.continuation D b,
          (U z.val : EReal) =
            PParabolic.GeneralReference.balayage p D b ψ z) ∧
        ((fun z : PParabolic.GeneralReference.continuation D b => U z.val) =
          PParabolic.GeneralReference.obstaclePotential hn p (Or.inr hp2) D b ψ) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.GeneralReference.continuation D b) U H ∧
        PParabolic.IsRieszMeasure p
          (PParabolic.GeneralReference.continuation D b) U
          (PParabolic.GeneralReference.obstacleMeasure hn p (Or.inr hp2) D b ψ) ∧
        (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
          MemLp w p.q (volume.restrict (Ioi b)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi b),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x, t)) ∧
          (∀ T (d : FiniteHorizonProfileLimitData p D b T a E C u G U),
            ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.timeMeasure b T] d.limit) ∧
            H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
              d.gradient)) ∧
        (let Ω := PParabolic.GeneralReference.continuation D b
         let ν : ℕ → Measure Ω := fun j =>
           Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
             (volume.withDensity (fun z => ENNReal.ofReal (f j z)))
         let μ := PParabolic.GeneralReference.obstacleMeasure hn p (Or.inr hp2) D b ψ
         (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
           Integrable
             (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
             (volume.restrict Ω) ∧
           Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
           (∫ z in Ω,
             PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
             ∫ z : Ω, φ.val z.val ∂(ν j)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => φ.val z.val) μ ∧
          (∫ z in Ω,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
            ∫ z : Ω, φ.val z.val ∂μ) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z in Ω,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z)
            atTop (𝓝 (∫ z in Ω,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z)) ∧
          Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) atTop
            (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) ∧
        (∀ g : C_c(Ω, ℝ),
          Tendsto (fun j => ∫ z : Ω, g z ∂(ν j)) atTop
            (𝓝 (∫ z : Ω, g z ∂μ)))) := by
  classical
  have hpW : PParabolic.IsWienerExponent n p := Or.inr hp2
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.GeneralReference.continuation D b
  let ν : ℕ → Measure Ω := fun j =>
    Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (f j z)))
  let μ : Measure Ω := PParabolic.GeneralReference.obstacleMeasure hn p hpW D b ψ
  let U : PParabolic.Space n × ℝ → ℝ := fun z => sSup (range (fun j => V j z))
  have hΩ : IsOpen Ω := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  obtain ⟨U₀, hU₀eq, hmonotone₀⟩ :=
    monotone_limit hn p hp2 D b a ha V hVsuper hVcont hVbounds hVorder
  have hU₀U : U₀ = U := by
    funext z
    simpa only [U] using hU₀eq z
  subst U₀
  have hMdef' : ∀ j, M j = ∫ z,
      ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0 ∂
        volume.restrict (PParabolic.GeneralReference.continuation D b) := by
    intro j
    calc
      M j = ∫ z, f j z ∂volume.restrict (D.carrier ×ˢ Ioi b) := congrFun hMdef j
      _ = ∫ z, ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0
          ∂volume.restrict (D.carrier ×ˢ Ioi b) := by rw [hfdef]
      _ = ∫ z, ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0
          ∂volume.restrict (PParabolic.GeneralReference.continuation D b) := rfl
  have hmonotone :
      (∀ z, U z = sSup (range (fun j => V j z))) ∧
      LowerSemicontinuousOn (fun z => (U z : EReal)) Ω ∧
      PParabolic.IsSuperparabolic p Ω (fun z => (U z : EReal)) ∧
      PParabolic.IsWeakSupersolution p Ω U ∧
      (∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ a) ∧
      (∀ z ∈ Ω, Tendsto (fun j => V j z) atTop (𝓝 (U z))) := by
    simpa only [Ω, PParabolic.GeneralReference.continuation] using
      (⟨hU₀eq, hmonotone₀⟩ :
        (∀ z, U z = sSup (range (fun j => V j z))) ∧
        LowerSemicontinuousOn (fun z => (U z : EReal)) (D.carrier ×ˢ Ioi b) ∧
        PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioi b) (fun z => (U z : EReal)) ∧
        PParabolic.IsWeakSupersolution p (D.carrier ×ˢ Ioi b) U ∧
        (∀ z ∈ D.carrier ×ˢ Ioi b, 0 ≤ U z ∧ U z ≤ a) ∧
        (∀ z ∈ D.carrier ×ˢ Ioi b, Tendsto (fun j => V j z) atTop (𝓝 (U z))))
  have hidentified := identify_limit hn p hp2 D b a E C ha ψ hψcont
    u G V U hVae hVcont hVbounds hbelow M B hMdef' hMbound hmonotone hdata
  rcases hidentified with
    ⟨_hrawRatio, _hrawLimit, _hVLimit, _hcontactAE, _hcontact,
      hbalayage, hpotential, hprofile⟩
  rcases hprofile with ⟨w, H, hwMem, hwValue, horizon, hHm, hHE, _hPairInt⟩
  have hHcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U H := by
    refine ⟨hHm, ?_⟩
    intro D' hD' a' T' ha'T' hc hs
    exact (hHE D' hD' a' T' ha'T' hc hs).1
  have hψm : Measurable ψ.function := hψcont.measurable
  have hψsupport : tsupport ψ.function ⊆ D.carrier ×ˢ Ioi b := by
    simpa only [PParabolic.GeneralReference.continuation] using ψ.support_subset
  have hdensity := PParabolic.Obstacle.Penalty.exists_penalty_density_measures hn p D b a hp ψ.function hψm
    (fun z => ⟨ψ.nonneg z, hψbounds z⟩) ψ.compactSupport hψsupport
    paths u G f M hsolve hsections huMeas huBounds hGcoh henergyOn hfdef hMdef hfprops
  have hνdata (j : ℕ) :
      ν j Set.univ < ⊤ ∧ IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
      (ν j).support ⊆ {z : Ω | z.val ∈ tsupport ψ.function} ∧
      ν j Set.univ = ENNReal.ofReal (M j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
        (∫ z in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
          ∫ z : Ω, φ.val z.val ∂(ν j)) := by
    simpa only [Ω, ν, PParabolic.GeneralReference.continuation] using hdensity j
  have hνRiesz (j : ℕ) : PParabolic.IsRieszMeasure p Ω (u j) (ν j) := by
    refine ⟨(hνdata j).2.1, (hνdata j).2.2.1, G j, hGcoh j, ?_⟩
    intro φ
    exact ⟨((hνdata j).2.2.2.2.2 φ).1,
      ((hνdata j).2.2.2.2.2 φ).2.2⟩
  have hweak (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (u j) (G j) := by
    refine ⟨PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
      (huMeas j) (hGcoh j), ?_⟩
    intro φ hφ
    have hpair := (hνdata j).2.2.2.2.2 φ
    change 0 ≤ ∫ z in Ω,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z
    rw [hpair.2.2]
    exact integral_nonneg fun z => hφ z
  have hlim : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun j => u j z) atTop (𝓝 (U z)) := by
    filter_upwards [ae_all_iff.mpr fun j => (hVae j).symm,
      ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    have hseq : (fun j => u j z) = fun j => V j z := funext hz
    rw [hseq]
    exact hmonotone.2.2.2.2.2 z hzΩ
  have hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ u j z ∧ u j z ≤ upper := by
    intro K hK hKU
    refine ⟨0, a, ?_⟩
    intro j
    exact Filter.Eventually.of_forall (huBounds j)
  have hμPotential :
      PParabolic.GeneralReference.IsPotentialRieszMeasure p Ω
        (PParabolic.GeneralReference.balayage p D b ψ) μ := by
    apply (PParabolic.GeneralReference.obstacleMeasure_characterization
      hn p hpW D b ψ μ).2
    rfl
  obtain ⟨_, v, hv, hμv⟩ := hμPotential
  have hEq : EqOn v U Ω := by
    intro z hz
    apply EReal.coe_injective
    calc
      (v z : EReal) = PParabolic.GeneralReference.balayage p D b ψ ⟨z, hz⟩ :=
        hv ⟨z, hz⟩
      _ = (U z : EReal) := (hbalayage ⟨z, hz⟩).symm
  have hμRiesz : PParabolic.IsRieszMeasure p Ω U μ :=
    PParabolic.IsRieszMeasure.congr_on p Ω hΩ v U hEq μ hμv
  obtain ⟨H₀, hH₀, hνIdentity, hμIdentity₀, htestConv, _hlocalBound, hvague⟩ :=
    PParabolic.Capacity.Internal.tendsto_vaguely_of_local_ae_limit hn hpW Ω hΩ u G U hweak hbound hlim
      μ ν hμRiesz hνRiesz
  have hlocalBochner := hmonotone.2.2.2.1.1
  obtain ⟨Hcan, _hHcan, _hHEcan, _hPaircan, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hΩ U hlocalBochner
  have hH₀H : H₀ =ᵐ[volume.restrict Ω] H := by
    exact (huniq H₀ hH₀.1 hH₀.2).1.symm.trans
      (huniq H hHcoh.1 hHcoh.2).1
  have hμIdentity (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val)
        (volume.restrict Ω) ∧
      Integrable (fun z : Ω => φ.val z.val) μ ∧
      (∫ z in Ω,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
        ∫ z : Ω, φ.val z.val ∂μ := by
    obtain ⟨hInt, hTestInt, hEqμ⟩ := hμIdentity₀ φ
    have hIntegrandAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H₀ φ.val =ᵐ[
          volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val := by
      filter_upwards [hH₀H] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    refine ⟨hInt.congr hIntegrandAE, hTestInt, ?_⟩
    calc
      (∫ z in Ω,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
          ∫ z in Ω,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H₀ φ.val z :=
        (integral_congr_ae hIntegrandAE).symm
      _ = ∫ z : Ω, φ.val z.val ∂μ := hEqμ
  have htestConv' :
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z)
          atTop (𝓝 (∫ z in Ω,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z)) ∧
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μ)) := by
    intro φ
    refine ⟨?_, (htestConv φ).2⟩
    have hIntegrandAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H₀ φ.val =ᵐ[
          volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val := by
      filter_upwards [hH₀H] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    have hEqIntegral :
        (∫ z in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H₀ φ.val z) =
        ∫ z in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z :=
      integral_congr_ae hIntegrandAE
    simpa only [hEqIntegral] using (htestConv φ).1
  refine ⟨U, ?_, H, hbalayage, hpotential, hHcoh, hμRiesz,
    ⟨w, hwMem, hwValue, horizon⟩, ?_⟩
  · intro z
    rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j φ
      simpa only [ν, Ω, PParabolic.GeneralReference.continuation] using hνIdentity j φ
    · simpa only [ν, μ, Ω, PParabolic.GeneralReference.continuation] using hμIdentity
    · simpa only [ν, μ, Ω, PParabolic.GeneralReference.continuation] using htestConv'
    · simpa only [ν, μ, Ω, PParabolic.GeneralReference.continuation] using hvague

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
