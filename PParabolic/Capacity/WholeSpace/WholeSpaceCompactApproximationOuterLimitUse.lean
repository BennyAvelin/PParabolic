/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
public import PParabolic.Capacity.Infrastructure.Necessity.OuterObstacleInclusionLimit
public import PParabolic.Capacity.Capacity.ReductionRieszSupport
public import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

namespace Wiener.Necessity
open Wiener.Comparison Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak

private theorem compact_sequence_eventually_subset_open_WSB1c {n : ℕ}
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hdec : Antitone Kj) (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hsub : ∀ j, Kj j ⊆ S) (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (hKO : (⋂ j, Kj j) ⊆ O) :
    ∃ N : ℕ, ∀ j, N ≤ j → Kj j ⊆ O := by
  classical
  let T : Set (PParabolic.Space n × ℝ) := S \ O
  have hTclosed : IsClosed T := by
    dsimp [T]
    exact hS.isClosed.inter hO.isClosed_compl
  have hTcompact : IsCompact T := hS.of_isClosed_subset hTclosed Set.sdiff_subset
  have hcover : T ⊆ ⋃ i, (Kj i)ᶜ := by
    intro z hz
    have hznot : z ∉ ⋂ j, Kj j := by
      intro hzK
      exact hz.2 (hKO hzK)
    obtain ⟨i, hi⟩ := not_forall.mp (by simpa only [Set.mem_iInter] using hznot)
    exact Set.mem_iUnion.mpr ⟨i, by simpa using hi⟩
  obtain ⟨I, hI⟩ := hTcompact.elim_finite_subcover
    (fun i => (Kj i)ᶜ) (fun i => (hKj i).isClosed.isOpen_compl) hcover
  refine ⟨I.sup id, ?_⟩
  intro j hNj z hzj
  by_cases hzO : z ∈ O
  · exact hzO
  · have hzT : z ∈ T := ⟨hsub j hzj, hzO⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI hzT)
    obtain ⟨hiI, hiz⟩ := Set.mem_iUnion.mp hi
    have hnoti : z ∉ Kj i := by simpa using hiz
    have hij : i ≤ j := (Finset.le_sup (f := id) hiI).trans hNj
    exact False.elim (hnoti (hdec hij hzj))

private theorem off_source_equation_for_coherent_gradient_WSB1c {n : ℕ}
    (p : PParabolic.Exponent) (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsClosed S)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u)
    (hOff : PParabolic.IsWeakSolution p (Ω \ S) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      tsupport φ.val ⊆ Ω \ S →
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = 0 := by
  let V : Set (PParabolic.Space n × ℝ) := Ω \ S
  have hV : IsOpen V := hΩ.sdiff hS
  have hVΩ : V ⊆ Ω := Set.sdiff_subset
  have hLocalV : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u := by
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩
    intro D hD a b hbc hcompact hsubset
    exact hLocal.2 D hD a b hbc hcompact (hsubset.trans hVΩ)
  have hGonV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩
    intro D hD a b hbc hcompact hsubset
    exact hG.2 D hD a b hbc hcompact (hsubset.trans hVΩ)
  obtain ⟨Goff, hGoff, hOffEq⟩ := hOff.2
  intro φ hφ
  let φV : PParabolic.Analysis.smoothTestSubmodule V :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hφ⟩
  have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients
    p V hV u hLocalV G Goff hGonV hGoff φV
  have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hmem => hy (hφ hmem))
  have hzeroΩ (y : PParabolic.Space n × ℝ) (hy : y ∉ Ω) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hmem => hy (hφ hmem).1)
  have hleft :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV).symm
  calc
    (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := hleft
    _ = ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Goff φV.val y := hpair
    _ = 0 := hOffEq φV

/-- For a decreasing continuous obstacle family whose supports intersect in
`K`, the reductions and balayages converge to those of the compact indicator
of `K`; the associated Riesz measures converge to the compact potential's
measure. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.decreasing_outer_obstacle_E10_application_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ S)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψK : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ z, Antitone (fun j => ψ j z))
    (hSupportInter : (⋂ j, tsupport (ψ j)) = K) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let ψK := K.indicator (fun _ => a)
    let P := fun j z => PParabolic.balayage p R b (ψ j) z
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω) (ν : ℕ → Measure Ω)
        (uSource : PParabolic.Space n × ℝ → ℝ) (μSource : Measure Ω),
      (∀ j z, z ∈ Ω → P j z = (U j z : EReal)) ∧
      (∀ j z, z ∈ Ω → P (j + 1) z ≤ P j z) ∧
      (∀ z ∈ Ω, Tendsto (fun j => P j z) atTop
        (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z))) ∧
      (∀ᵐ z ∂volume.restrict Ω,
        Tendsto (fun j => P j z) atTop
          (𝓝 (PParabolic.balayage p R b ψK z))) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μSource))) ∧
      (∀ j, (ν j).support ⊆ {z : Ω | z.val ∈ S}) ∧
      (∀ᵐ z ∂volume.restrict Ω,
        (uSource z : EReal) = PParabolic.balayage p R b ψK z) ∧
      PParabolic.IsWeakSupersolutionWith p Ω
        (fun z => (PParabolic.balayage p R b ψK z).toReal) H ∧
      (∀ᵐ z ∂volume.restrict Ω,
        uSource z = (PParabolic.balayage p R b ψK z).toReal) ∧
      IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p R b ψK z).toReal) H φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) μSource ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p R b ψK z).toReal) H φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂μSource) ∧
      μ = μSource ∧
      μSource.support ⊆ {z : Ω | z.val ∈ K} ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μSource Set.univ)) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  let P : ℕ → PParabolic.Space n × ℝ → EReal :=
    fun j z => PParabolic.balayage p R b (ψ j) z
  let aCap : ℝ := if a = 0 then 1 else a
  have haCap : 0 < aCap := by
    by_cases ha0 : a = 0
    · simp [aCap, ha0]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      simpa [aCap, ha0] using hapos
  have haLeCap : a ≤ aCap := by
    by_cases ha0 : a = 0
    · simp [aCap, ha0]
    · simp [aCap, ha0]
  have hψzero (j : ℕ) (z : PParabolic.Space n × ℝ) (ha0 : a = 0) : ψ j z = 0 := by
    have hb := hψbounds j z
    rw [ha0] at hb
    exact le_antisymm hb.2 hb.1
  have hSupportEmpty (j : ℕ) (ha0 : a = 0) : tsupport (ψ j) = ∅ := by
    have hEq : ψ j = fun _ => (0 : ℝ) := funext (hψzero j · ha0)
    simp [hEq]
  have hKempty (ha0 : a = 0) : K = ∅ := by
    ext z
    constructor
    · intro hzK
      rw [← hSupportInter] at hzK
      have hz0 := (Set.mem_iInter.mp hzK) 0
      rw [hSupportEmpty 0 ha0] at hz0
      exact hz0
    · intro hz
      simp at hz
  have hψboundsCap : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ aCap := by
    intro j z
    by_cases ha0 : a = 0
    · rw [hψzero j z ha0]
      simp [aCap, ha0]
    · simpa [aCap, ha0] using hψbounds j z
  have hψKCap : ∀ j z, z ∈ K → ψ j z = aCap := by
    intro j z hzK
    by_cases ha0 : a = 0
    · rw [hKempty ha0] at hzK
      exact False.elim hzK
    · simpa [aCap, ha0] using hψK j z hzK
  have hCapEqOnK (z : PParabolic.Space n × ℝ) (hzK : z ∈ K) : aCap = a := by
    by_cases ha0 : a = 0
    · rw [hKempty ha0] at hzK
      exact False.elim hzK
    · simp [aCap, ha0]
  have hCapIndicator : K.indicator (fun _ => aCap) = ψK := by
    funext z
    by_cases hzK : z ∈ K
    · simp [ψK, hzK, hCapEqOnK z hzK]
    · simp [ψK, hzK]
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hψcompact (j : ℕ) : HasCompactSupport (ψ j) := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro z hz
    exact hψsupport j (subset_tsupport (f := ψ j) hz)
  have hψΩ (j : ℕ) : tsupport (ψ j) ⊆ Ω := (hψsupport j).trans hSΩ
  have hSupportMono : Antitone (fun j => tsupport (ψ j)) := by
    apply antitone_nat_of_succ_le
    intro j z hz
    change z ∈ closure (Function.support (ψ (j + 1))) at hz
    have hSuppStep : Function.support (ψ (j + 1)) ⊆ Function.support (ψ j) := by
      intro y hy
      change ψ (j + 1) y ≠ 0 at hy
      change ψ j y ≠ 0
      have hpos : 0 < ψ (j + 1) y :=
        lt_of_le_of_ne (hψbounds (j + 1) y).1 (Ne.symm hy)
      exact ne_of_gt (lt_of_lt_of_le hpos (hψanti y (Nat.le_succ j)))
    exact closure_mono hSuppStep hz
  have hψevent : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O := by
    intro O hO hKO
    obtain ⟨N, hN⟩ := Wiener.Necessity.compact_sequence_eventually_subset_open_WSB1c
      (fun j => tsupport (ψ j)) hψcompact hSupportMono S hS hψsupport O hO
      (by rw [hSupportInter]; exact hKO)
    exact Filter.eventually_atTop.2 ⟨N, hN⟩
  obtain ⟨U, G, hUred, hUraw, hUbound, hWlim, H, hHraw, μ, ν,
      hμloc, hμreg, hNuReg, hMuRep, hNuRep, hNuLim, hSourceIdentified⟩ :=
    PParabolic.Capacity.Internal.Capacity.ext_outer_limit_E8_source hn p hp Ω hΩ aCap haCap K hK hKΩ ψ
      hψcont hψcompact hψΩ hψboundsCap hψKCap (fun j z => hψanti z (Nat.le_succ j))
      (fun O hO hKO => Filter.eventually_atTop.1 (hψevent O hO hKO))
  obtain ⟨uSource, μSource, hSourceRaw, hSourceAE, hLimitAE,
      hμSourceLoc, hμSourceReg, hμSourceRep, hμEq⟩ := hSourceIdentified
  have hψKbounds (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ ψK z ∧ ψK z ≤ a := by
    by_cases hzK : z ∈ K <;> simp [ψK, hzK, ha]
  have hψKboundsCap (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ ψK z ∧ ψK z ≤ aCap := by
    exact ⟨(hψKbounds z hz).1, (hψKbounds z hz).2.trans haLeCap⟩
  have hBalEq : ∀ z ∈ Ω,
      PParabolic.boundedBalayage p Ω ψK aCap z =
        PParabolic.balayage p R b ψK z := by
    intro z hz
    calc
      PParabolic.boundedBalayage p Ω ψK aCap z =
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK) z :=
        PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
          p Ω hΩ aCap haCap.le ψK (fun y hy => hψKboundsCap y hy) z hz
      _ = PParabolic.balayage p R b ψK z := rfl
  have hOuter := PParabolic.Capacity.Internal.Necessity.continuous_obstacle_outer_limit_raw_source hn p hp R b aCap hR haCap
    K hK ψ (fun j => ⟨hψcont j, hψcompact j, hψΩ j, hψboundsCap j, hψKCap j⟩)
    (fun z => hψanti z) hψevent hKΩ
  rcases hOuter with ⟨hPmono, hRawLower, _hTail, _hWle, hRawEq, _hObstacle, _hDetails⟩
  have hRawLowerSource (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z ≤ P j z := by
    rw [← hCapIndicator]
    exact hRawLower j z hz
  have hRawEqSource (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (⨅ j, P j z) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z := by
    rw [← hCapIndicator]
    exact hRawEq z hz
  have hPointwiseSource (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      P j z = (U j z : EReal) := by
    change PParabolic.Analysis.Comparison.lowerRegularization Ω
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (U j z : EReal)
    exact hUred j z hz
  have hPointwiseLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => P j z) atTop
        (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z)) := by
    have hanti : Antitone (fun j => P j z) := by
      apply antitone_nat_of_succ_le
      intro j
      exact hPmono j z hz
    have hbelow : BddBelow (Set.range fun j => P j z) := by
      refine ⟨PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z, ?_⟩
      rintro y ⟨j, rfl⟩
      exact hRawLowerSource j z hz
    have hT : Tendsto (fun j => P j z) atTop
        (𝓝 (⨅ j, P j z)) := by
      exact tendsto_atTop_ciInf hanti hbelow
    rw [hRawEqSource z hz] at hT
    exact hT
  have hPointwiseAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun j => P j z) atTop
        (𝓝 (PParabolic.balayage p R b ψK z)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hWlim, hLimitAE]
      with z hz hT hlim
    have hTcast : Tendsto (fun j => (U j z : EReal)) atTop
        (𝓝 ((sInf (Set.range fun j => U j z) : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hT
    have hlim' : ((sInf (Set.range fun j => U j z) : ℝ) : EReal) =
        PParabolic.balayage p R b ψK z := by
      calc
        _ = PParabolic.boundedBalayage p Ω ψK aCap z := by
          simpa only [hCapIndicator] using hlim
        _ = PParabolic.balayage p R b ψK z := hBalEq z hz
    have hSeq : (fun j => P j z) = fun j => (U j z : EReal) :=
      funext (fun j => hPointwiseSource j z hz)
    rw [hSeq, ← hlim']
    exact hTcast
  have hPot (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
        PParabolic.IsWeakSupersolution p Ω V ∧
        PParabolic.IsWeakSolution p (Ω \ tsupport (ψ j)) V ∧
        ∀ z ∈ Ω, PParabolic.balayage p R b (ψ j) z = (V z : EReal) := by
    obtain ⟨V, hcont, hweak, hrange, _hbottom, _hlateral, _htrace,
        _hcontact, hoff, _hsuper, _hminimum, hred, _hstrip, _hdecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha
        (ψ j) (hψcont j) (hψcompact j) (hψΩ j) (hψbounds j)
    exact ⟨V, hcont, hweak, hoff, fun z hz => (hred z hz).2⟩
  have hνsupport (j : ℕ) :
      (ν j).support ⊆ {z : Ω | z.val ∈ tsupport (ψ j)} := by
    obtain ⟨V, _hcont, hVweak, hVoff, hVred⟩ := hPot j
    have hVU (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : V z = U j z := by
      apply EReal.coe_injective
      calc
        (V z : EReal) = P j z := (hVred z hz).symm
        _ = (U j z : EReal) := hPointwiseSource j z hz
    have hUae : U j =ᵐ[volume.restrict Ω] V := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      exact (hVU z hz).symm
    have hRawV := PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source hUae (hUraw j)
    have hGcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω V (G j) :=
      hRawV.1.coherent
    have hOffEq := Wiener.Necessity.off_source_equation_for_coherent_gradient_WSB1c
      p Ω hΩ (tsupport (ψ j)) (isClosed_tsupport (ψ j)) V hVweak.1
      hVoff (G j) hGcoherent
    have hRepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V (G j) φ.val y) =
          ∫ z : Ω, φ.val z.val ∂(ν j) := by
      intro φ
      have hIntegrand :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val =ᵐ[volume.restrict Ω]
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V (G j) φ.val := by
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hVU z hz]
      calc
        _ = ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val y :=
          (integral_congr_ae hIntegrand).symm
        _ = ∫ z : Ω, φ.val z.val ∂(ν j) := (hNuRep j φ).2.2
    exact @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation n
      p hn Ω hΩ V (G j) (ν j) (hNuReg j).1 (hNuReg j).2 hRepresentation
      (tsupport (ψ j)) (isClosed_tsupport (ψ j)) hOffEq
  let SΩ : Set Ω := {z | z.val ∈ S}
  let fS : S → Ω := fun z => ⟨z.val, hSΩ z.property⟩
  have hfS : Continuous fS := continuous_subtype_val.subtype_mk _
  have hScompactSpace : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hSsub : IsCompact (Set.univ : Set S) :=
    @isCompact_univ S inferInstance hScompactSpace
  have hSΩcompact : IsCompact SΩ := by
    have himage : fS '' Set.univ = SΩ := by
      ext z
      constructor
      · rintro ⟨y, _hy, rfl⟩
        exact y.property
      · intro hz
        exact ⟨⟨z.val, hz⟩, Set.mem_univ _, Subtype.ext rfl⟩
    rw [← himage]
    exact hSsub.image hfS
  have hνsupportS (j : ℕ) : (ν j).support ⊆ SΩ := by
    intro z hz
    exact hψsupport j (hνsupport j hz)
  obtain ⟨_hμsupport, _hνzero, _hνfinite, _hμfinite, hMass, _χ⟩ :=
    @PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit n Ω hΩ ν μ
      (fun j => (hNuReg j).2) hμreg (fun j => (hNuReg j).1) hμloc SΩ
      hSΩcompact hνsupportS hNuLim
  have hMassSource : Tendsto (fun j => (ν j) Set.univ) atTop
      (𝓝 (μSource Set.univ)) := by
    rw [← hμEq]
    exact hMass
  have hNuLimSource (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μSource)) := by
    rw [← hμEq]
    exact hNuLim φ
  have hSourceAEpoint : ∀ᵐ z ∂volume.restrict Ω,
      (uSource z : EReal) = PParabolic.balayage p R b ψK z := by
    filter_upwards [hSourceAE, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    have hz' : (uSource z : EReal) = PParabolic.boundedBalayage p Ω ψK aCap z := by
      simpa only [hCapIndicator] using hz
    exact hz'.trans (hBalEq z hzΩ)
  have hSourceAE' : uSource =ᵐ[volume.restrict Ω]
      (fun z => (PParabolic.balayage p R b ψK z).toReal) := by
    filter_upwards [hSourceAEpoint] with z hz
    have hReal := congrArg EReal.toReal hz
    simpa only [EReal.toReal_coe] using hReal
  have hSourceRaw' := PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source hSourceAE' hSourceRaw
  have hSourceRep' (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun z => (PParabolic.balayage p R b ψK z).toReal) H φ.val)
        (volume.restrict Ω) ∧
      Integrable (fun z : Ω => φ.val z.val) μSource ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun z => (PParabolic.balayage p R b ψK z).toReal) H φ.val z
        ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂μSource := by
    have hIntegrand : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uSource H φ.val =ᵐ[volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p R b ψK z).toReal) H φ.val := by
      filter_upwards [hSourceAE'] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    exact ⟨(hμSourceRep φ).1.congr hIntegrand,
      (hμSourceRep φ).2.1,
      (integral_congr_ae hIntegrand).symm.trans (hμSourceRep φ).2.2⟩
  have hOffLimit (φ : PParabolic.Analysis.smoothTestSubmodule Ω)
      (hφ : tsupport φ.val ⊆ Ω \ K) :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun z => (PParabolic.balayage p R b ψK z).toReal) H φ.val y) = 0 := by
    let O : Set (PParabolic.Space n × ℝ) := Ω \ tsupport φ.val
    have hO : IsOpen O := hΩ.sdiff (isClosed_tsupport φ.val)
    have hKO : K ⊆ O := by
      intro z hzK
      refine ⟨hKΩ hzK, ?_⟩
      intro hzφ
      exact (hφ hzφ).2 hzK
    obtain ⟨N, hN⟩ := Wiener.Necessity.compact_sequence_eventually_subset_open_WSB1c
      (fun j => tsupport (ψ j)) hψcompact hSupportMono S hS hψsupport O hO
      (by rw [hSupportInter]; exact hKO)
    have hzeroEventually : ∀ᶠ j in atTop,
        (∫ z : Ω, φ.val z.val ∂(ν j)) = 0 := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun j hj => hN j hj⟩]
        with j hj
      have hνae : ∀ᵐ z ∂(ν j), z.val ∈ O := by
        filter_upwards [@MeasureTheory.Measure.support_mem_ae_of_regular _ _ _
          (ν j) (hNuReg j).2] with z hz
        have hs := hνsupport j hz
        exact ⟨z.property, fun hφz => (hj hs).2 hφz⟩
      have hφzero : (fun z : Ω => φ.val z.val) =ᵐ[ν j] 0 := by
        filter_upwards [hνae] with z hz
        apply image_eq_zero_of_notMem_tsupport
        exact hz.2
      exact integral_eq_zero_of_ae hφzero
    have hEventuallyEq :
        (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [hzeroEventually] with j hj
      exact hj
    have hlim0 : Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) atTop (𝓝 0) :=
      (tendsto_congr' hEventuallyEq).2 tendsto_const_nhds
    have hMeasureLim : Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μSource)) := by
      rw [← hμEq]
      exact hNuLim φ
    have hμzero : (∫ z : Ω, φ.val z.val ∂μSource) = 0 :=
      (tendsto_nhds_unique hlim0 hMeasureLim).symm
    rw [(hSourceRep' φ).2.2]
    exact hμzero
  have hμSourceSupport : μSource.support ⊆ {z : Ω | z.val ∈ K} := by
    exact @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation n p hn Ω hΩ
      (fun z => (PParabolic.balayage p R b ψK z).toReal) H μSource
      hμSourceLoc hμSourceReg (fun φ => (hSourceRep' φ).2.2) K hK.isClosed hOffLimit
  refine ⟨U, G, H, μ, ν, uSource, μSource, ?_, ?_, ?_, hPointwiseAE,
    ?_, hNuRep, hNuLimSource, ?_, hSourceAEpoint, hSourceRaw', hSourceAE',
    hμSourceLoc, hμSourceReg, hSourceRep', hμEq, hμSourceSupport, hMassSource⟩
  · exact fun j z hz => hPointwiseSource j z hz
  · exact hPmono
  · exact hPointwiseLimit
  · exact hUraw
  · exact hνsupportS
end Wiener.Necessity
