/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.MassMinimumTailSupport
public import PParabolic.Capacity.MassMinimumTailBarrier
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Perron.Capacity.BoundedCanonicalBridge
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Analysis.TestFunctions.TestCarrier
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
namespace Wiener.Capacity
open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal ContDiff

/-- The source torsion profile and its distributional p-Laplacian. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_torsion_profile_identities {n : ℕ} (p : PParabolic.Exponent) (R R₁ : ℝ) :
    let d := p.val / (p.val - 1)
    let k := (n : ℝ) * d ^ (p.val - 1)
    (∀ x : PParabolic.Space n, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x =
      R₁ ^ d - PParabolic.spatialLength x ^ d) ∧
    PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p = k ∧
    (∀ (φ : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.euclideanBall R →
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
      k * ∫ x, φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
  dsimp only
  refine ⟨?_, rfl, ?_⟩
  · intro x
    rfl
  · intro φ hφ hc hs
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_weak_pLaplacian_all_exponents p R φ hφ hc hs

/-- The source superlevel set, the containing compact set and its actual cutoff. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_tail_cutoff_geometry {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c : ℝ) (hR : 0 < R) (hbc : b < c)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.euclideanBall R ×ˢ Ioi b)
    (U v : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∃ H : ℝ, ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c, 0 ≤ U z ∧ U z ≤ H)
    (hcont : ∀ T : ℝ, b < T → ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hbottom : ∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0)
    (hlateral : ∀ T : ℝ, b < T → ∀ x ∈ frontier (PParabolic.euclideanBall R),
      ∀ t ∈ Icc b T, U (x,t) = 0)
    (hhom : ∀ T : ℝ, c < T → PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) U)
    (hv : ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi b, 0 ≤ v z)
    (ε : ℝ) (hε : 0 < ε) :
    let Ω := PParabolic.euclideanBall R ×ˢ Ioi b
    let E := Ω ∩ {z | ε ≤ U z}
    let C := K ∪ E
    IsCompact E ∧ E ⊆ Ω ∧ IsCompact C ∧ C ⊆ Ω ∧ K ⊆ C ∧ E ⊆ C ∧
    (∀ z ∈ Ω \ C, U z < ε ∧ ε ≤ v z + ε ∧ min (U z) (v z + ε) = U z) ∧
    ∃ ζ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ω ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ᶠ z in 𝓝ˢ C, ζ z = 1) ∧
      Function.support (fun z => fderiv ℝ ζ z) ⊆ Ω \ C ∧
      (∀ z ∈ Function.support (fun z => fderiv ℝ ζ z),
        min (U z) (v z + ε) = U z) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioi b
  let E : Set (PParabolic.Space n × ℝ) := Ω ∩ {z | ε ≤ U z}
  let C : Set (PParabolic.Space n × ℝ) := K ∪ E
  obtain ⟨_δ, _T, _hδ, _hT, _hearly, _hlate, hEcompact, _hEbound⟩ :=
    PParabolic.Capacity.Internal.Capacity.mass_minimum_positive_superlevel_compact_source hn p hp R b c hR hbc U hbound
      hcont hbottom hlateral hhom ε hε
  have hEΩ : E ⊆ Ω := inter_subset_left
  have hCcompact : IsCompact C := hK.union hEcompact
  have hCΩ : C ⊆ Ω := union_subset hKΩ hEΩ
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have houtside : ∀ z ∈ Ω \ C, U z < ε ∧ ε ≤ v z + ε ∧
      min (U z) (v z + ε) = U z := by
    intro z hz
    have hlt : U z < ε := by
      by_contra hnot
      have hzE : z ∈ E := ⟨hz.1, le_of_not_gt hnot⟩
      exact hz.2 (Or.inr hzE)
    have hve : ε ≤ v z + ε := by linarith [hv z hz.1]
    exact ⟨hlt, hve, min_eq_left (hlt.le.trans hve)⟩
  obtain ⟨ζ, hζ, hcζ, hsζ, hζ01, hζone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hCcompact hΩopen hCΩ
  have hderiv : Function.support (fun z => fderiv ℝ ζ z) ⊆ Ω \ C := by
    intro z hz
    have hzΩ : z ∈ Ω := by
      by_contra hnot
      exact hz (fderiv_of_notMem_tsupport ℝ (fun hz' => hnot (hsζ hz')))
    have hzC : z ∉ C := by
      intro hzC
      have he : ζ =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) :=
        eventually_nhdsSet_iff_forall.mp hζone z hzC
      exact hz (he.fderiv_eq.trans (fderiv_const_apply _))
    exact ⟨hzΩ, hzC⟩
  refine ⟨hEcompact, hEΩ, hCcompact, hCΩ, subset_union_left, subset_union_right,
    houtside, ζ, hζ, hcζ, hsζ, ?_, hζone, hderiv, ?_⟩
  · intro z
    exact ⟨(hζ01 z).1, (hζ01 z).2⟩
  · intro z hz
    exact (houtside z (hderiv hz)).2.2


/-- The displayed spatial-supremum bound for the actual torsion amplitude. -/
private theorem mass_minimum_tail_sup_bound_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R c : ℝ) (hR : 0 < R) (U : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∃ H : ℝ, ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c, 0 ≤ U z ∧ U z ≤ H)
    (hcont : ∀ T : ℝ, c < T → ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc c T))
    (hlateral : ∀ T : ℝ, c < T → ∀ x ∈ frontier (PParabolic.euclideanBall R),
      ∀ t ∈ Icc c T, U (x,t) = 0)
    (hhom : ∀ T : ℝ, c < T → PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) U) :
    ∃ H : ℝ, (∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c, 0 ≤ U z ∧ U z ≤ H) ∧
    let A := max H 0 + 1
    let R₁ := 2 * R
    let M := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let m := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let k := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
    ∃ B : ℝ → ℝ,
      ((A = 0 ∧ B = 0) ∨
       (2 < p.val ∧ 0 < A ∧ B = PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k (A/m) c) ∨
       (p.val < 2 ∧ B = fun t =>
         (max ((A/m)^(2-p.val)-(2-p.val)*k*(t-c)/M) 0)^(1/(2-p.val)))) ∧
      (∀ t, c < t → sSup ((fun x : PParabolic.Space n => U (x,t)) '' PParabolic.euclideanBall R) ≤ M * B t) ∧
      Tendsto (fun t => M * B t) atTop (𝓝 0) := by
  classical
  obtain ⟨_hdecay, H, hH, _hA, B, hbranch, hprofile, _hBc, hBnonneg,
    _hBanti, hBlim, _hBzero, _hBderiv, _hBformula, hTail⟩ :=
    PParabolic.Capacity.Internal.Capacity.mass_minimum_tail_pointwise_barrier_source hn p hp R c hR U hbound hcont hlateral hhom
  refine ⟨H, hH, B, hbranch, ?_, ?_⟩
  · intro t ht
    have hzero : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall R := by
      simp [PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm, hR]
    have hnonempty : ((fun x : PParabolic.Space n => U (x,t)) '' PParabolic.euclideanBall R).Nonempty :=
      ⟨U (0,t), 0, hzero, rfl⟩
    apply csSup_le hnonempty
    rintro y ⟨x, hx, rfl⟩
    have hT : c < t + 1 := by linarith
    have htT : t ∈ Ioo c (t + 1) := ⟨ht, by linarith⟩
    have hpoint := ((hTail (t + 1) hT).2.2.2.2 x hx t htT)
    have hU := EReal.coe_le_coe_iff.mp hpoint
    have hF := (hprofile x hx).2.2
    have hB := hBnonneg t ht.le
    exact hU.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hF hB)
  · simpa only [mul_zero] using tendsto_const_nhds.mul hBlim


/-- Positivity bounds for the two cutoff pairings, allowing infinite total mass. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_cutoff_measure_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : MeasurableSet K) (ζ : α → ℝ)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1)
    (hζK : ∀ x ∈ K, ζ x = 1) (hζi : Integrable ζ μ) :
    μ K ≤ ENNReal.ofReal (∫ x, ζ x ∂μ) ∧
      ENNReal.ofReal (∫ x, ζ x ∂μ) ≤ μ univ := by
  have hlin := ofReal_integral_eq_lintegral_ofReal hζi (ae_of_all μ hζ0)
  constructor
  · rw [hlin]
    calc
      μ K = ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
        rw [lintegral_indicator hK]
        simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (ζ x) ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K
        · simp [hx, hζK x hx]
        · simp [hx]
  · rw [hlin]
    calc
      (∫⁻ x, ENNReal.ofReal (ζ x) ∂μ) ≤ ∫⁻ _x : α, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro x
        simpa using ENNReal.ofReal_le_ofReal (hζ1 x)
      _ = μ univ := by simp


private theorem coherent_gradient_congr_on_tail {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g V)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V g G := by
  have hAE : f =ᵐ[volume.restrict V] g := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hfg hz
  refine ⟨hG.1, ?_⟩
  intro D hD a c hac hc hsub
  have hC : PParabolic.spaceTimeCylinder D a c ⊆ V := by
    intro z hz
    exact hsub (subset_closure hz)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict V := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hc hsub)) (ae_mono hmeasure hAE) EventuallyEq.rfl)

/-- The distributional cutoff pairing where the two source functions agree near its derivatives. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_cutoff_pairing_source {n : ℕ} (p : PParabolic.Exponent)
    (Ω V : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    (U w : PParabolic.Space n × ℝ → ℝ) (hw : PParabolic.IsWeakSupersolution p Ω w)
    (heq : EqOn U w V) (ζ : PParabolic.Analysis.smoothTestSubmodule Ω)
    (hderiv : Function.support (fun z => fderiv ℝ ζ.val z) ⊆ V)
    (GU Gw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hGU : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U GU)
    (hGw : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w Gw)
    (μU μw : Measure Ω) [IsLocallyFiniteMeasure μU] [IsLocallyFiniteMeasure μw]
    (hμU : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU φ) (volume.restrict Ω) ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU φ z) = ∫ z : Ω, φ.val z.val ∂μU)
    (hμw : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ) (volume.restrict Ω) ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ z) = ∫ z : Ω, φ.val z.val ∂μw) :
    Integrable (fun z : Ω => ζ.val z.val) μU ∧
    Integrable (fun z : Ω => ζ.val z.val) μw ∧
    ((∫ z : Ω, ζ.val z.val ∂μw) - (∫ z : Ω, ζ.val z.val ∂μU) =
      ∫ z in Ω, -(w z - U z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (Gw z) - PParabolic.Equation.pFlux p (GU z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ.val z)) ∧
    (∫ z in Ω, -(w z - U z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (Gw z) - PParabolic.Equation.pFlux p (GU z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ.val z)) = 0 := by
  have hwV := PParabolic.IsWeakSupersolution.restrict_open p Ω V hΩ hV hVΩ w hw
  have hGwV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V w Gw := by
    refine ⟨hGw.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩
    intro D hD a b hab hc hsub
    exact hGw.2 D hD a b hab hc (hsub.trans hVΩ)
  have hGUV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V U GU := by
    refine ⟨hGU.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩
    intro D hD a b hab hc hsub
    exact hGU.2 D hD a b hab hc (hsub.trans hVΩ)
  have hGUw := Wiener.Capacity.coherent_gradient_congr_on_tail p V hV U w heq GU hGUV
  obtain ⟨G, _hGm, _hGE, _hGi, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hV w hwV.1
  have hgradV : Gw =ᵐ[volume.restrict V] GU :=
    (huniq Gw hGwV.1 hGwV.2).1.symm.trans (huniq GU hGUw.1 hGUw.2).1
  have hgrad : ∀ᵐ z ∂volume.restrict Ω, z ∈ V → Gw z = GU z := by
    have hgrad' : Gw =ᵐ[(volume.restrict Ω).restrict V] GU := by
      rw [Measure.restrict_restrict_of_subset hVΩ]
      exact hgradV
    exact (ae_restrict_iff' hV.measurableSet).mp hgrad'
  have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw ζ.val =ᵐ[volume.restrict Ω]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU ζ.val := by
    filter_upwards [hgrad] with z hz
    by_cases hzV : z ∈ V
    · simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, ← heq hzV, hz hzV]
    · have hfd : fderiv ℝ ζ.val z = 0 := by
        by_contra hnot
        exact hzV (hderiv hnot)
      have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z = 0 := by simp [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd]
      have hx : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ.val z = 0 := by
        apply PiLp.ext
        intro i
        simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hfd, zero_apply,
          PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, ht, mul_zero, hx, inner_zero_right, add_zero]
  have hIntegral := integral_congr_ae hpair
  have hdiff : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw ζ z - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU ζ z) = 0 := by
    rw [integral_sub (hμw ζ).1 (hμU ζ).1, hIntegral, sub_self]
  have halg (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw ζ z - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU ζ z =
        -(w z - U z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (Gw z) - PParabolic.Equation.pFlux p (GU z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ.val z) := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
    ring
  have hdiff' : (∫ z in Ω, -(w z - U z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (Gw z) - PParabolic.Equation.pFlux p (GU z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ.val z)) = 0 := by
    simpa only [halg] using hdiff
  have hiU : Integrable (fun z : Ω => ζ.val z.val) μU :=
    (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest ζ).integrable
  have hiw : Integrable (fun z : Ω => ζ.val z.val) μw :=
    (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest ζ).integrable
  refine ⟨hiU, hiw, ?_, hdiff'⟩
  rw [← (hμw ζ).2, ← (hμU ζ).2, ← integral_sub (hμw ζ).1 (hμU ζ).1]
  exact integral_congr_ae (ae_of_all _ halg)


/-- The source minimum, compact cutoff, weak pairing and Riesz-mass estimate. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_tail_pairing_and_mass_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c : ℝ) (hR : 0 < R) (hbc : b < c)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (U v : PParabolic.Space n × ℝ → ℝ)
    (hUcont : ContinuousOn U (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hUsuper : PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) (fun z => (U z : EReal)))
    (hUbound : ∃ M : ℝ, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ U z ∧ U z ≤ M)
    (hgap : (1 : EReal) < ⨅ z : K, (U z.val : EReal))
    (hcont : ∀ T : ℝ, b < T → ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hbottom : ∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0)
    (hlateral : ∀ T : ℝ, b < T → ∀ x ∈ frontier (PParabolic.euclideanBall R),
      ∀ t ∈ Icc b T, U (x,t) = 0)
    (hhom : ∀ T : ℝ, c < T → PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) U)
    (hvweak : PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) v)
    (hvcanon : ∀ z : PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.essLiminf (PParabolic.Analysis.Comparison.continuationCylinder R b) v z = (v z.val : EReal))
    (hvbound : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ v z ∧ v z ≤ 1) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ (ε : ℝ) (C : Set (PParabolic.Space n × ℝ)) (ζ : PParabolic.Space n × ℝ → ℝ)
      (μU μw μv : Measure Ω) (GU Gw Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      0 < ε ∧ ((1 + 2 * ε : ℝ) : EReal) < ⨅ z : K, (U z.val : EReal) ∧
      (∀ z ∈ K, 1 + 2 * ε < U z) ∧ C = K ∪ (Ω ∩ {z | ε ≤ U z}) ∧
      IsCompact C ∧ C ⊆ Ω ∧ K ⊆ C ∧
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ω ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ᶠ z in 𝓝ˢ C, ζ z = 1) ∧
      (∀ z ∈ Ω \ C, U z < ε ∧ ε ≤ v z + ε ∧ min (U z) (v z + ε) = U z) ∧
      Function.support (fun z => fderiv ℝ ζ z) ⊆ Ω \ C ∧
      IsLocallyFiniteMeasure μU ∧ Measure.Regular μU ∧
      IsLocallyFiniteMeasure μw ∧ Measure.Regular μw ∧
      IsLocallyFiniteMeasure μv ∧ Measure.Regular μv ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (fun z => min (U z) (v z + ε)) Gw ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v Gv ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU φ) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU φ z) = ∫ z : Ω, φ.val z.val ∂μU) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => min (U z) (v z + ε)) Gw φ) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => min (U z) (v z + ε)) Gw φ z) =
          ∫ z : Ω, φ.val z.val ∂μw) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ z) = ∫ z : Ω, φ.val z.val ∂μv) ∧
      let w := fun z => min (U z) (v z + ε)
      ((∫ z : Ω, ζ z.val ∂μw) - (∫ z : Ω, ζ z.val ∂μU) =
        ∫ z in Ω, -(w z - U z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z +
          inner ℝ (PParabolic.Equation.pFlux p (Gw z) - PParabolic.Equation.pFlux p (GU z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) ∧
      (∫ z in Ω, -(w z - U z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z +
          inner ℝ (PParabolic.Equation.pFlux p (Gw z) - PParabolic.Equation.pFlux p (GU z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) = 0 ∧
      μv (Subtype.val ⁻¹' K) = μw (Subtype.val ⁻¹' K) ∧
      μw (Subtype.val ⁻¹' K) ≤ ENNReal.ofReal (∫ z : Ω, ζ z.val ∂μw) ∧
      ENNReal.ofReal (∫ z : Ω, ζ z.val ∂μw) = ENNReal.ofReal (∫ z : Ω, ζ z.val ∂μU) ∧
      ENNReal.ofReal (∫ z : Ω, ζ z.val ∂μU) ≤ μU univ := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hboundTail : ∃ H : ℝ, ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c, 0 ≤ U z ∧ U z ≤ H := by
    obtain ⟨H, hH⟩ := hUbound
    refine ⟨H, ?_⟩
    intro z hz
    exact hH z ⟨hz.1, hbc.trans hz.2⟩
  have hUabs : ∃ M : ℝ, ∀ z ∈ Ω, |U z| ≤ M := by
    obtain ⟨M, hM⟩ := hUbound
    refine ⟨M, ?_⟩
    intro z hz
    rw [abs_of_nonneg (hM z hz).1]
    exact (hM z hz).2
  have hUweak := ((PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hp Ω hΩ).1 U hUsuper hUabs).1
  obtain ⟨μU, ⟨hμUloc, hμUreg, GU, hGU, hμUrep⟩, _huniqU⟩ :=
    PParabolic.existsUnique_rieszMeasure p Ω hΩ U hUweak
  have hlocal := PParabolic.Capacity.Internal.Capacity.mass_minimum_local_step hn p hp R b hR K hK hKΩ U v hUcont hUsuper hUbound
    hgap hvweak hvcanon hvbound
  dsimp only at hlocal
  obtain ⟨ε,hε,hεinf,hKstrict,_hOopen,_hKO,_hOΩ,_hOprops,_hwSuper,_hwB,hwweak,
    μw,μv,hμwloc,hμwreg,hμvloc,hμvreg,⟨Gw,hGw,hμwrep⟩,⟨Gv,hGv,hμvrep⟩,hmass⟩ := hlocal
  have hgeo := PParabolic.Capacity.Internal.Capacity.mass_minimum_tail_cutoff_geometry hn p hp R b c hR hbc K hK hKΩ U v hboundTail
    hcont hbottom hlateral hhom (fun z hz => (hvbound z hz).1) ε hε
  dsimp only at hgeo
  obtain ⟨_hEcompact,_hEΩ,hCcompact,hCΩ,hKC,_hEC,houtside,ζ,hζ,hζc,hζs,
    hζ01,hζone,hderiv,_hderivEq⟩ := hgeo
  let C : Set (PParabolic.Space n × ℝ) := K ∪ (Ω ∩ {z | ε ≤ U z})
  let w : PParabolic.Space n × ℝ → ℝ := fun z => min (U z) (v z + ε)
  let φ : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨ζ,hζ,hζc,hζs⟩
  have hV : IsOpen (Ω \ C) := hΩ.inter hCcompact.isClosed.isOpen_compl
  have heq : EqOn U w (Ω \ C) := by
    intro z hz
    exact (houtside z hz).2.2.symm
  let : IsLocallyFiniteMeasure μU := hμUloc
  let : IsLocallyFiniteMeasure μw := hμwloc
  have hpair := PParabolic.Capacity.Internal.Capacity.mass_minimum_cutoff_pairing_source p Ω (Ω \ C) hΩ hV sdiff_subset U w hwweak
    heq φ hderiv GU Gw hGU hGw μU μw hμUrep hμwrep
  have hKmeas : MeasurableSet (Subtype.val ⁻¹' K : Set Ω) :=
    hK.isClosed.measurableSet.preimage measurable_subtype_coe
  have hζK : ∀ z : Ω, z ∈ Subtype.val ⁻¹' K → ζ z.val = 1 := by
    intro z hz
    exact subset_of_mem_nhdsSet hζone (hKC hz)
  have hμwBounds := PParabolic.Capacity.Internal.Capacity.mass_minimum_cutoff_measure_bounds μw (Subtype.val ⁻¹' K) hKmeas
    (fun z : Ω => ζ z.val) (fun z => (hζ01 z.val).1) (fun z => (hζ01 z.val).2) hζK hpair.2.1
  have hμUBounds := PParabolic.Capacity.Internal.Capacity.mass_minimum_cutoff_measure_bounds μU (Subtype.val ⁻¹' K) hKmeas
    (fun z : Ω => ζ z.val) (fun z => (hζ01 z.val).1) (fun z => (hζ01 z.val).2) hζK hpair.1
  have hreal : (∫ z : Ω, ζ z.val ∂μw) = ∫ z : Ω, ζ z.val ∂μU :=
    sub_eq_zero.mp (hpair.2.2.1.trans hpair.2.2.2)
  refine ⟨ε,C,ζ,μU,μw,μv,GU,Gw,Gv,hε,hεinf,hKstrict,rfl,hCcompact,hCΩ,hKC,hζ,hζc,hζs,hζ01,
    hζone,houtside,hderiv,hμUloc,hμUreg,hμwloc,hμwreg,hμvloc,hμvreg,hGU,hGw,hGv,
    hμUrep,hμwrep,hμvrep,hpair.2.2.1,hpair.2.2.2,hmass.symm,hμwBounds.1,?_,hμUBounds.2⟩
  rw [hreal]



private theorem superparabolic_congr_on_tail_step {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, (he hz ▸ hfinite)⟩
  · intro a b s t hab hst hcl h hc hp hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

/-- The actual continuous homogeneous tail is subparabolic on every finite cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_tail_subparabolic_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R c : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∃ H : ℝ, ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c, 0 ≤ u z ∧ u z ≤ H)
    (hcont : ∀ T : ℝ, c < T → ContinuousOn u (closure (PParabolic.euclideanBall R) ×ˢ Icc c T))
    (hhom : ∀ T : ℝ, c < T → PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) u) :
    ∀ T : ℝ, c < T →
      PParabolic.IsSubparabolic p (PParabolic.euclideanBall R ×ˢ Ioo c T) (fun z => (u z : EReal)) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  obtain ⟨H,hH⟩ := hbound
  intro T hT
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo c T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hnegLower : ∀ z ∈ Q, ∃ W : Set (PParabolic.Space n × ℝ), W ∈ 𝓝 z ∧
      ∃ q : ℝ, ∀ᵐ y ∂(volume.restrict Q).restrict W, q ≤ -u y := by
    intro z hz
    refine ⟨univ, univ_mem, -max H 0, ?_⟩
    have hAE : ∀ᵐ y ∂(volume.restrict Q).restrict univ, y ∈ Q := by
      simpa only [Measure.restrict_univ] using ae_restrict_mem hQ.measurableSet
    filter_upwards [hAE] with y hy
    have hb := hH y ⟨hy.1, hy.2.1⟩
    exact neg_le_neg (hb.2.trans (le_max_left _ _))
  have hnegWeak : PParabolic.IsWeakSupersolution p Q (fun z => -u z) := by
    obtain ⟨G, hG⟩ := PParabolic.Equation.Internal.Comparison.openSolution_neg_exists_raw (hhom T hT)
    exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Q hQ (fun z => -u z)).mpr ⟨G,hG⟩
  obtain ⟨vcan, hcan, hvcan⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p Q hQ (fun z => -u z) hnegWeak hnegLower
  have hUcontQ : ContinuousOn (fun z => -u z) Q := by
    apply (hcont T hT).neg.mono
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hEq : EqOn vcan (fun z => -(u z : EReal)) Q := by
    intro z hz
    rw [hcan ⟨z,hz⟩]
    apply PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Q hQ (fun y => -u y) ⟨z,hz⟩
    exact (hUcontQ z hz).continuousAt (hQ.mem_nhds hz)
  change PParabolic.IsSuperparabolic p Q (fun z => -(u z : EReal))
  exact Wiener.Capacity.superparabolic_congr_on_tail_step hvcan hEq


/-- The literal singular amplitude is C¹ through its zero continuation. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_singular_amplitude_c1 (p : PParabolic.Exponent) (hp : p.val < 2)
    (M k A c : ℝ) (hM : 0 < M) (hk : 0 < k) (hA : 0 ≤ A) :
    ContDiff ℝ 1 (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c) ∧
    (∀ t, HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c)
      (-(k/M) * (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c t) ^
        (p.val - 1)) t) ∧
    (∀ t, c + M * A ^ (2 - p.val) / ((2 - p.val) * k) ≤ t →
      PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c t = 0) := by
  let B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c
  have hode (t : ℝ) : HasDerivAt B (-(k/M) * B t ^ (p.val-1)) t :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_ode p hp M k A c t hM hk hA
  have hB : Continuous B :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous p hp M k A hM hk hA c
  have hpow : Continuous (fun t => B t ^ (p.val-1)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact hB.continuousAt.rpow_const (Or.inr (sub_pos.mpr p.one_lt).le)
  have hderiv : deriv B = fun t => -(k/M) * B t ^ (p.val-1) := by
    funext t
    exact (hode t).deriv
  have hc1 : ContDiff ℝ 1 B := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hode t).differentiableAt, ?_⟩
    rw [hderiv]
    exact continuous_const.mul hpow
  exact ⟨hc1, hode, fun t ht =>
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_zero_after p hp M k A hM hk hA c t ht⟩


/-- One source amplitude supplies all finite-cylinder barrier and boundary claims. -/
private theorem mass_minimum_tail_barrier_complete_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R c : ℝ) (hR : 0 < R) (u : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∃ H : ℝ, ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c, 0 ≤ u z ∧ u z ≤ H)
    (hcont : ∀ T : ℝ, c < T → ContinuousOn u (closure (PParabolic.euclideanBall R) ×ˢ Icc c T))
    (hlateral : ∀ T : ℝ, c < T → ∀ x ∈ frontier (PParabolic.euclideanBall R),
      ∀ t ∈ Icc c T, u (x,t) = 0)
    (hhom : ∀ T : ℝ, c < T → PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) u) :
    (∀ T : ℝ, c < T → PParabolic.IsSubparabolic p (PParabolic.euclideanBall R ×ˢ Ioo c T) (fun z => (u z : EReal))) ∧
    ∃ H : ℝ, (∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c, 0 ≤ u z ∧ u z ≤ H) ∧
    let A := max H 0 + 1
    0 < A ∧
    let R₁ := 2 * R
    let M := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let m := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let k := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
    ∃ B : ℝ → ℝ,
      ((A = 0 ∧ B = 0) ∨
       (2 < p.val ∧ 0 < A ∧ B = PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k (A/m) c) ∨
       (p.val < 2 ∧ B = fun t =>
         (max ((A/m)^(2-p.val)-(2-p.val)*k*(t-c)/M) 0)^(1/(2-p.val)))) ∧
      (∀ x : PParabolic.Space n, x ∈ PParabolic.euclideanBall R → 0 < m ∧
        m ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ∧
        PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ≤ M) ∧
      B c = A/m ∧ (∀ t, c ≤ t → 0 ≤ B t) ∧ AntitoneOn B (Ici c) ∧
      Tendsto B atTop (𝓝 0) ∧
      (p.val < 2 → ∃ te, c ≤ te ∧ ∀ t, te ≤ t → B t = 0) ∧
      (∀ t, c < t → HasDerivAt B (-(k/M)*B t^(p.val-1)) t) ∧
      (∀ (t : ℝ) (x : PParabolic.Space n), c < t → x ∈ PParabolic.euclideanBall R →
        deriv B t * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x + k * B t^(p.val-1) =
          k * B t^(p.val-1) * (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x/M) ∧
        0 ≤ k * B t^(p.val-1) * (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x/M)) ∧
      (∀ T : ℝ, c < T →
        PParabolic.IsWeakSupersolution p (PParabolic.euclideanBall R ×ˢ Ioo c T)
          (fun z : PParabolic.Space n × ℝ => B z.2 * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ z.1) ∧
        PParabolic.IsSuperparabolic p (PParabolic.euclideanBall R ×ˢ Ioo c T)
          (fun z : PParabolic.Space n × ℝ => ((B z.2 * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ z.1 : ℝ) : EReal)) ∧
        ContinuousOn (fun z : PParabolic.Space n × ℝ => B z.2 * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ z.1)
          (PParabolic.euclideanBall R ×ˢ Ici c) ∧
        (∀ z : ↥(PParabolic.euclideanBall (n := n) R ×ˢ Ioo c T),
          PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo c T)
            (fun y : PParabolic.Space n × ℝ => B y.2 * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y.1) z =
          ((B z.1.2 * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ z.1.1 : ℝ) : EReal)) ∧
        ∀ (x : PParabolic.Space n), x ∈ PParabolic.euclideanBall R → ∀ (t : ℝ), t ∈ Ioo c T →
          (u (x,t) : EReal) ≤ ((B t * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x : ℝ) : EReal)) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), u (x,c) ≤ A ∧
        A ≤ B c * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x) ∧
      (∀ T : ℝ, c < T → ∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc c T,
        u (x,t) = 0 ∧ 0 ≤ B t * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x) ∧
      (∀ t, c < t → sSup ((fun x : PParabolic.Space n => u (x,t)) '' PParabolic.euclideanBall R) ≤ M * B t) ∧
      Tendsto (fun t => M * B t) atTop (𝓝 0) ∧
      (p.val < 2 → ContDiff ℝ 1 B) := by
  classical
  have hsub := PParabolic.Capacity.Internal.Capacity.mass_minimum_tail_subparabolic_source hn p R c u hbound hcont hhom
  obtain ⟨_hdecay,H,hH,hA,B,hbranch,hprofile,hBc,hBnonneg,hBanti,hBlim,hBzero,
    hBderiv,hBformula,hTail⟩ :=
    PParabolic.Capacity.Internal.Capacity.mass_minimum_tail_pointwise_barrier_source hn p hp R c hR u hbound hcont hlateral hhom
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let A : ℝ := max H 0 + 1
  let R₁ : ℝ := 2 * R
  let M : ℝ := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m : ℝ := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let k : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
  have hcenter : (0 : PParabolic.Space n) ∈ D := by simp [D, PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm, hR]
  have hmpos : 0 < m := (hprofile 0 hcenter).1
  have hprofileClosure : ∀ x ∈ closure D,
      m ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ∧
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ≤ M := by
    intro x hx
    have hclosed : IsClosed
        ((fun y : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y) ⁻¹' Icc m M) :=
      isClosed_Icc.preimage (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R₁).continuous
    have hDsub : D ⊆
        (fun y : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y) ⁻¹' Icc m M := by
      intro y hy
      exact ⟨(hprofile y hy).2.1, (hprofile y hy).2.2⟩
    exact closure_minimal hDsub hclosed hx
  have hUclosed (T : ℝ) (hT : c < T) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc c T) : 0 ≤ u z ∧ u z ≤ A := by
    have hCclosed : IsClosed (closure D ×ˢ Icc c T) := isClosed_closure.prod isClosed_Icc
    have hRange : IsClosed
        ((closure D ×ˢ Icc c T) ∩ (fun y => u y) ⁻¹' Icc (0:ℝ) (max H 0)) :=
      (hcont T hT).preimage_isClosed_of_isClosed hCclosed isClosed_Icc
    have hQinside : D ×ˢ Ioo c T ⊆
        (closure D ×ˢ Icc c T) ∩ (fun y => u y) ⁻¹' Icc (0:ℝ) (max H 0) := by
      intro y hy
      have hby := hH y ⟨hy.1,hy.2.1⟩
      exact ⟨⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩,⟨hby.1,hby.2.trans (le_max_left _ _)⟩⟩
    have hz' : z ∈ closure (D ×ˢ Ioo c T) := by
      rw [closure_prod_eq, closure_Ioo hT.ne]
      exact hz
    have hmem := closure_minimal hQinside hRange hz'
    exact ⟨hmem.2.1, hmem.2.2.trans (by dsimp [A]; linarith)⟩
  have hbottom : ∀ x ∈ closure D, u (x,c) ≤ A ∧
      A ≤ B c * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
    intro x hx
    have hT : c < c + 1 := by linarith
    refine ⟨(hUclosed (c+1) hT (x,c) ⟨hx,le_rfl,by linarith⟩).2, ?_⟩
    have hF := (hprofileClosure x hx).1
    rw [hBc]
    calc
      A = (A/m) * m := by field_simp [hmpos.ne']
      _ ≤ (A/m) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x :=
        mul_le_mul_of_nonneg_left hF (div_nonneg hA.le hmpos.le)
  have hside : ∀ T : ℝ, c < T → ∀ x ∈ frontier D, ∀ t ∈ Icc c T,
      u (x,t) = 0 ∧ 0 ≤ B t * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
    intro T hT x hx t ht
    refine ⟨hlateral T hT x hx t ht, ?_⟩
    have hxC : x ∈ closure D := frontier_subset_closure hx
    exact mul_nonneg (hBnonneg t ht.1) (hmpos.le.trans (hprofileClosure x hxC).1)
  have hsup : ∀ t, c < t → sSup ((fun x : PParabolic.Space n => u (x,t)) '' D) ≤ M * B t := by
    intro t ht
    have hnonempty : ((fun x : PParabolic.Space n => u (x,t)) '' D).Nonempty := ⟨u (0,t),0,hcenter,rfl⟩
    apply csSup_le hnonempty
    rintro y ⟨x,hx,rfl⟩
    have hT : c < t + 1 := by linarith
    have htT : t ∈ Ioo c (t + 1) := ⟨ht, by linarith⟩
    have hpoint := ((hTail (t + 1) hT).2.2.2.2 x hx t htT)
    have hU := EReal.coe_le_coe_iff.mp hpoint
    exact hU.trans (by simpa only [M, R₁, mul_comm] using
      mul_le_mul_of_nonneg_left (hprofile x hx).2.2 (hBnonneg t ht.le))
  have hMpos : 0 < M := Real.rpow_pos_of_pos (by dsimp [R₁]; linarith) _
  have hkpos : 0 < k := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p
  have hAdiv : 0 ≤ A/m := div_nonneg hA.le hmpos.le
  have hc1 : p.val < 2 → ContDiff ℝ 1 B := by
    intro hs
    rcases hbranch with hzero | hhigh | hsmall
    · exact False.elim ((ne_of_gt hA) hzero.1)
    · exact False.elim ((not_lt_of_ge hhigh.1.le) hs)
    · have hBeq : B = PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hs M k (A/m) hMpos hkpos hAdiv c := by
        funext t
        change B t = (max ((A/m)^(2-p.val) - (2-p.val)*k*(t-c)/M) 0)^(1/(2-p.val))
        simpa only [A, m, M, k, R₁] using congrFun hsmall.2 t
      rw [hBeq]
      exact (PParabolic.Capacity.Internal.Capacity.mass_minimum_singular_amplitude_c1 p hs M k (A/m) c hMpos hkpos hAdiv).1
  refine ⟨hsub,H,hH,hA,B,hbranch,hprofile,hBc,hBnonneg,hBanti,hBlim,hBzero,hBderiv,
    hBformula,hTail,hbottom,hside,hsup,?_,hc1⟩
  simpa only [mul_zero] using tendsto_const_nhds.mul hBlim


/-- The classical divergence of the actual torsion flux is the source constant. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_torsion_classical_divergence {n : ℕ} (p : PParabolic.Exponent) (R₁ : ℝ) :
    let d := p.val / (p.val - 1)
    let k := (n : ℝ) * d ^ (p.val - 1)
    (∀ (x : PParabolic.Space n) (i : Fin n),
      fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x i) ∧
    (∀ x : PParabolic.Space n,
      PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x) =
        -(d ^ (p.val - 1)) • PParabolic.HilbertVec.ofVec x) ∧
    ∀ x : PParabolic.Space n,
      -(∑ i : Fin n, fderiv ℝ
        (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y) i)
        x (PParabolic.FunctionSpaces.Internal.basisVec i)) = k := by
  dsimp only
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_fderiv_basis p R₁, ?_, ?_⟩
  · intro x
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_flux p x
  · intro x
    have hcoord (i : Fin n) :
        fderiv ℝ (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y) i)
          x (PParabolic.FunctionSpaces.Internal.basisVec i) = -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val-1)) := by
      have hfun : (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p y) i) =
          (fun y : PParabolic.Space n => -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val-1)) * y i) := by
        funext y
        rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_flux]
        simp [PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
      rw [hfun]
      have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := x)).const_mul
        (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val-1)))
      change (fderiv ℝ (fun y : PParabolic.Space n => -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val-1)) *
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) y) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [hd.fderiv]
      simp [PParabolic.FunctionSpaces.Internal.basisVec]
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower]
    ring

end Wiener.Capacity
