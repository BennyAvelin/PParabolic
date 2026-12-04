/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.API.ExplicitGradientWeakSolutions
import PParabolic.Equation.Weak.OpenDomainNecessity
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.Regularity.Degenerate.InteriorContinuity
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import PParabolic.Supersolutions.API.EssentialLowerLimitIdentification
import PParabolic.Supersolutions.LocalRestriction
import PParabolic.Regularity.Continuity.ReceiverLocalWeakSupersolution

/-! Homogeneity of the penalty limit on its strict inactive region. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Obstacle.Internal

/-- (manuscript, `subsec:penalization`): the compactly local zero-residual tails of the same penalty
family pass through the shared local gradient and flux limit. The resulting homogeneous solution
is identified pointwise with the same bounded canonical limit, including on the part of the
inactive set lying inside `tsupport ψ`. -/
theorem isPParabolic_on_strictly_inactive_set {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpW : PParabolic.IsWienerExponent n p) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : ℕ → PParabolic.Space n × ℝ → ℝ)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hVae : ∀ j, V j =ᵐ[volume.restrict
      (PParabolic.GeneralReference.continuation D b)] (u j))
    (hVbounds : ∀ j z, z ∈ PParabolic.GeneralReference.continuation D b →
      0 ≤ V j z ∧ V j z ≤ a)
    (hmonotone :
      (∀ z, U z = sSup (range (fun j => V j z))) ∧
      LowerSemicontinuousOn (fun z => (U z : EReal))
        (PParabolic.GeneralReference.continuation D b) ∧
      PParabolic.IsSuperparabolic p (PParabolic.GeneralReference.continuation D b)
        (fun z => (U z : EReal)) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.GeneralReference.continuation D b) U ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b, 0 ≤ U z ∧ U z ≤ a) ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        Tendsto (fun j => V j z) atTop (𝓝 (U z))))
    (hInactiveOpen : IsOpen {z | z ∈ PParabolic.GeneralReference.continuation D b ∧
      ψ.function z < U z})
    (hTail : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
      K ⊆ {z | z ∈ PParabolic.GeneralReference.continuation D b ∧
        ψ.function z < U z} →
      ∃ N₀ : ℕ,
        (∀ j, N₀ ≤ j → ∀ z ∈ K, ψ.function z < V j z) ∧
        (∀ j, N₀ ≤ j → f j =ᵐ[volume.restrict K] (fun _ => 0)) ∧
        (∀ j, N₀ ≤ j → ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.GeneralReference.continuation D b),
          tsupport φ.val ⊆ K →
          (∫ y in PParabolic.GeneralReference.continuation D b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y) = 0))
    (humeas : ∀ j, AEStronglyMeasurable (u j)
      (volume.restrict (PParabolic.GeneralReference.continuation D b)))
    (hcoh : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.GeneralReference.continuation D b) (u j) (G j))
    (hfnonneg : ∀ j z, 0 ≤ f j z)
    (hsource : ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.continuation D b)),
      (∫ y in PParabolic.GeneralReference.continuation D b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y) =
      ∫ y in PParabolic.GeneralReference.continuation D b, f j y * φ.val y)
    : PParabolic.IsPParabolic p
        {z | z ∈ PParabolic.GeneralReference.continuation D b ∧ ψ.function z < U z} U := by
  classical
  let Ω := PParabolic.GeneralReference.continuation D b
  let I : Set (PParabolic.Space n × ℝ) :=
    {z | z ∈ Ω ∧ ψ.function z < U z}
  have hΩopen : IsOpen Ω := by
    change IsOpen (D.carrier ×ˢ Set.Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hIopen : IsOpen I := hInactiveOpen
  have hIΩ : I ⊆ Ω := fun _ hz => hz.1
  have hweakΩ : ∀ j, PParabolic.IsWeakSupersolutionWith p Ω (u j) (G j) := by
    intro j
    have hraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
      (humeas j) (hcoh j)
    refine ⟨hraw, ?_⟩
    intro φ hφ
    rw [hsource j φ]
    apply integral_nonneg
    intro z
    exact mul_nonneg (hfnonneg j z) (hφ z)
  have hweakI : ∀ j, PParabolic.IsWeakSupersolutionWith p I (u j) (G j) := by
    intro j
    exact PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_supersolution_restrict_open
      hIopen hIΩ (hweakΩ j)
  have hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ I →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ u j z ∧ u j z ≤ upper := by
    intro K hK hKI
    refine ⟨0, a, ?_⟩
    intro j
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_mono (Measure.restrict_mono (hKI.trans hIΩ) le_rfl) (hVae j)] with z hzK hzV
    rw [← hzV]
    exact hVbounds j z (hKI hzK).1
  have hlim : ∀ᵐ z ∂volume.restrict I,
      Tendsto (fun j => u j z) atTop (𝓝 (U z)) := by
    have hVallΩ : ∀ᵐ z ∂volume.restrict Ω, ∀ j, V j z = u j z :=
      ae_all_iff.mpr hVae
    have hVallI : ∀ᵐ z ∂volume.restrict I, ∀ j, V j z = u j z :=
      ae_mono (Measure.restrict_mono hIΩ le_rfl) hVallΩ
    filter_upwards [hVallI, ae_restrict_mem hIopen.measurableSet] with z hz hzI
    have hpoint := hmonotone.2.2.2.2.2 z hzI.1
    have hEq : (fun j => u j z) = fun j => V j z := by
      funext j
      exact (hz j).symm
    simpa only [hEq] using hpoint
  obtain ⟨H, hHcoh, hstable⟩ :=
    PParabolic.Equation.LocalEnergy.Weak.exists_coherent_gradient_of_local_ae_limit
      hn hpW I hIopen u G U hweakI hbound hlim
  have hUmeas : AEStronglyMeasurable U (volume.restrict I) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hweakI j).1.1) hlim
  have hrawH := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
    hUmeas hHcoh
  have hequation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule I,
      (∫ y in I, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val y) = 0 := by
    intro φ
    let K := tsupport φ.val
    have hK : IsCompact K := φ.property.2.1
    have hKI : K ⊆ I := φ.property.2.2
    let : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨N₀, _, _, htail⟩ := hTail K hK hKI
    let φΩ : PParabolic.Analysis.smoothTestSubmodule Ω :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hKI.trans hIΩ⟩
    have hstableK := hstable K hK hKI
    obtain ⟨_, _, _, _, _, _, _, _, hpair, _⟩ := hstableK
    let dt := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
    let W := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
    have hdtCont : Continuous dt :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative
        (φ.property.1.of_le (by simp))
    have hdtMem : MemLp dt 1 (volume.restrict K) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
        φ.property.1 φ.property.2.1 1 volume).restrict K
    have hdtInt : Integrable dt (volume.restrict K) := hdtMem.integrable (by norm_num)
    have hW : MemLp W p.q (volume.restrict K) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
        φ.property.1 φ.property.2.1 p.q volume).restrict K
    obtain ⟨hfluxJ, hfluxH, hfluxConv⟩ := hpair W hW
    obtain ⟨lower, upper, hbounds⟩ := hbound K hK hKI
    let C := max |lower| |upper|
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let timeJ (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => -(u j z) * dt z
    let timeH : PParabolic.Space n × ℝ → ℝ := fun z => -(U z) * dt z
    have htimeMeas (j : ℕ) : AEStronglyMeasurable (timeJ j)
        (volume.restrict K) := by
      have hu : AEStronglyMeasurable (u j) (volume.restrict K) :=
        (hweakI j).1.1.mono_measure (Measure.restrict_mono hKI le_rfl)
      exact hu.neg.mul hdtCont.aestronglyMeasurable
    have htimeHMeas : AEStronglyMeasurable timeH (volume.restrict K) := by
      have hu : AEStronglyMeasurable U (volume.restrict K) :=
        hUmeas.mono_measure (Measure.restrict_mono hKI le_rfl)
      exact hu.neg.mul hdtCont.aestronglyMeasurable
    have htimeBase : Integrable (fun z => C * |dt z|) (volume.restrict K) :=
      hdtInt.norm.const_mul C
    have htimeDom (j : ℕ) : ∀ᵐ z ∂volume.restrict K,
        ‖timeJ j z‖ ≤ C * |dt z| := by
      filter_upwards [hbounds j] with z hz
      have hlo : -C ≤ lower := by
        have := abs_le.mp (le_max_left |lower| |upper|)
        dsimp [C]
        linarith
      have hup : upper ≤ C := by
        have := abs_le.mp (le_max_right |lower| |upper|)
        dsimp [C]
        linarith
      have huabs : |u j z| ≤ C := abs_le.mpr ⟨hlo.trans hz.1, hz.2.trans hup⟩
      dsimp [timeJ]
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right huabs (abs_nonneg _)
    have htimeHBound : ∀ᵐ z ∂volume.restrict K,
        ‖timeH z‖ ≤ C * |dt z| := by
      have hlimK := ae_mono (Measure.restrict_mono hKI le_rfl) hlim
      filter_upwards [ae_all_iff.mpr hbounds, hlimK] with z hz hconv
      have hlo : -C ≤ lower := by
        have := abs_le.mp (le_max_left |lower| |upper|)
        dsimp [C]
        linarith
      have hup : upper ≤ C := by
        have := abs_le.mp (le_max_right |lower| |upper|)
        dsimp [C]
        linarith
      have hrange : ∀ᶠ j : ℕ in atTop, u j z ∈ Icc lower upper :=
        Eventually.of_forall fun j => ⟨(hz j).1, (hz j).2⟩
      have hUrange : U z ∈ Icc lower upper := isClosed_Icc.mem_of_tendsto hconv hrange
      have hUabs : |U z| ≤ C := abs_le.mpr ⟨hlo.trans hUrange.1, hUrange.2.trans hup⟩
      dsimp [timeH]
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right hUabs (abs_nonneg _)
    have htimeJInt (j : ℕ) : Integrable (timeJ j) (volume.restrict K) :=
      htimeBase.mono' (htimeMeas j) (htimeDom j)
    have htimeHInt : Integrable timeH (volume.restrict K) :=
      htimeBase.mono' htimeHMeas htimeHBound
    have htimeConv : Tendsto (fun j => ∫ z, timeJ j z ∂volume.restrict K)
        atTop (𝓝 (∫ z, timeH z ∂volume.restrict K)) := by
      have htimePoint : ∀ᵐ z ∂volume.restrict K,
          Tendsto (fun j => timeJ j z) atTop (𝓝 (timeH z)) := by
        have hlimK := ae_mono (Measure.restrict_mono hKI le_rfl) hlim
        filter_upwards [hlimK] with z hz
        simpa [timeJ, timeH, dt, mul_neg] using hz.mul_const (-dt z)
      exact tendsto_integral_of_dominated_convergence
        (fun z => C * |dt z|) htimeMeas htimeBase htimeDom htimePoint
    let fluxJ (j : ℕ) : PParabolic.Space n × ℝ → ℝ :=
      fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (W z)
    let fluxH : PParabolic.Space n × ℝ → ℝ :=
      fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (W z)
    have hdecompJ (j : ℕ) :
        (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (u j) (G j) φ.val z) =
          (∫ z, timeJ j z ∂volume.restrict K) + ∫ z, fluxJ j z ∂volume.restrict K := by
      simpa [timeJ, fluxJ, dt, W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using
        (integral_add (htimeJInt j) (hfluxJ j))
    have hdecompH :
        (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
          (∫ z, timeH z ∂volume.restrict K) + ∫ z, fluxH z ∂volume.restrict K := by
      simpa [timeH, fluxH, dt, W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using
        (integral_add htimeHInt hfluxH)
    have hconvK : Tendsto (fun j => ∫ z in K,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z)
        atTop (𝓝 (∫ z in K,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z)) := by
      simpa only [hdecompJ, hdecompH] using htimeConv.add hfluxConv
    have hwholeI (j : ℕ) :
        (∫ z in I, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (u j) (G j) φ.val z) =
        (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (u j) (G j) φ.val z) := by
      have hIeq := setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
        (s := I) (μ := volume) (fun z hz =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p (u j) (G j) φ.val (fun hm => hz (hKI hm)))
      have hKeq := setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
        (s := K) (μ := volume) (fun z hz =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p (u j) (G j) φ.val hz)
      exact hIeq.trans hKeq.symm
    have hwholeH :
        (∫ z in I, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) =
        (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z) := by
      have hIeq := setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val)
        (s := I) (μ := volume) (fun z hz =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p U H φ.val (fun hm => hz (hKI hm)))
      have hKeq := setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val)
        (s := K) (μ := volume) (fun z hz =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p U H φ.val hz)
      exact hIeq.trans hKeq.symm
    have hconvI : Tendsto (fun j => ∫ z in I,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z)
        atTop (𝓝 (∫ z in I,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z)) := by
      have hconv' := Filter.Tendsto.congr'
        (Eventually.of_forall fun j => (hwholeI j).symm) hconvK
      rw [hwholeH]
      exact hconv'
    have hwholeΩ (j : ℕ) :
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (u j) (G j) φ.val z) =
        (∫ z in K, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (u j) (G j) φ.val z) := by
      have hΩeq := setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
        (s := Ω) (μ := volume) (fun z hz =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p (u j) (G j) φ.val (fun hm => hz ((hKI.trans hIΩ) hm)))
      have hKeq := setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
        (s := K) (μ := volume) (fun z hz =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p (u j) (G j) φ.val hz)
      exact hΩeq.trans hKeq.symm
    have hIeqΩ (j : ℕ) :
        (∫ z in I, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (u j) (G j) φ.val z) =
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (u j) (G j) φ.val z) := (hwholeI j).trans (hwholeΩ j).symm
    have hzeroEventually : ∀ᶠ j : ℕ in atTop,
        (∫ z in I, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (u j) (G j) φ.val z) = 0 := by
      filter_upwards [Ici_mem_atTop N₀] with j hj
      rw [hIeqΩ j]
      exact htail j hj φΩ (by simpa only [K] using subset_rfl)
    have hzero : Tendsto (fun j => ∫ z in I,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z)
        atTop (𝓝 0) :=
      Filter.Tendsto.congr'
        (hzeroEventually.mono fun j hj => hj.symm) tendsto_const_nhds
    exact tendsto_nhds_unique hconvI hzero
  have hsolutionWith : PParabolic.IsWeakSolutionWith p I U H :=
    ⟨hrawH, hequation⟩
  have hsolution : PParabolic.IsWeakSolution p I U :=
    (PParabolic.isWeakSolution_iff_existsWith p I U).mp ⟨H, hsolutionWith⟩
  have hUbound : ∀ᵐ z ∂volume.restrict I, |U z| ≤ max a |a| := by
    filter_upwards [ae_restrict_mem hIopen.measurableSet] with z hz
    have hb := hmonotone.2.2.2.2.1 z hz.1
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans (le_max_left a |a|)
  obtain ⟨v, hvAE, hvP⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity
      hn p (Or.inr hp2)).1 I hIopen U hsolution (max a |a|)
      (by positivity) hUbound
  have hloc : ∀ z ∈ Ω, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ S ∩ Ω, |U y| ≤ M := by
    intro z hz
    refine ⟨Set.univ, Filter.univ_mem, a, ?_⟩
    intro y hy
    have hb := hmonotone.2.2.2.2.1 y hy.2
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hcanon := PParabolic.IsSuperparabolic.eq_essLiminf
    hn p hpW Ω hΩopen U hmonotone.2.2.1 hloc
  have hpoint : ∀ z ∈ I, v z = U z := by
    intro z hz
    let zΩ : Ω := ⟨z, hz.1⟩
    let zI : I := ⟨z, hz⟩
    have hrestrict := PParabolic.Supersolutions.Comparison.essLiminf_restrict_open
      Ω I hIopen hIΩ U z hz hz.1
    have hcongr := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae
      I hvAE zI
    have hvAt : ContinuousAt v z := (hvP.1 z hz).continuousAt (hIopen.mem_nhds hz)
    have hvess := PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      I hIopen v zI hvAt
    have hUess := (hcanon z hz.1).2
    apply EReal.coe_injective
    calc
      (v z : EReal) = PParabolic.essLiminf I v zI := hvess.symm
      _ = PParabolic.essLiminf I U zI := hcongr
      _ = PParabolic.essLiminf Ω U zΩ := hrestrict.1
      _ = (U z : EReal) := hUess.symm
  have hcontU : ContinuousOn U I := by
    exact hvP.1.congr (fun z hz => (hpoint z hz).symm)
  have hparaI : PParabolic.IsPParabolic p I U := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.weak_definitions_on_open_domain
      p I hIopen U).2.2.2.2.mpr ⟨hcontU, hsolution⟩
  simpa only [I] using hparaI

end PParabolic.Obstacle.Internal
