/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicScaling
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Perron.Capacity.BoundedCanonicalBridge
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Capacity

private theorem coherent_gradient_congr_on {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g V)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V g G := by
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

private theorem integral_add_zero_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem integral_const_mul_testTimeDerivative_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {φ : PParabolic.Analysis.smoothTestSubmodule U} (k : ℝ) :
    (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0 := by
  have hglobalProd : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂(volume : Measure (PParabolic.Space n)).prod volume) = 0 := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ k
  have hglobal : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
    rw [Measure.volume_eq_prod]
    exact hglobalProd
  have hrestrict : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) =
      ∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm))
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
  rw [hrestrict]
  exact hglobal

private theorem integral_weakIntegrand_add_const_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (k : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y+k) G φ.val z ∂volume.restrict U) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z ∂volume.restrict U := by
  have hprod : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
      ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hi : Integrable (fun z => (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict U) :=
    (hglobal.mono_measure Measure.restrict_le_self).const_mul (-k)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y+k) G φ.val =ᵐ[volume.restrict U]
      fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z + (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    filter_upwards [] with z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [integral_congr_ae heq]
  exact integral_add_zero_local _ _ hi
    (integral_const_mul_testTimeDerivative_open (φ := φ) (-k))

private theorem rawEnergy_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z+k) G := by
  refine ⟨h.1.add aestronglyMeasurable_const, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hE := h.2.2 D hD hDc a b hab hDU
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := hE) (hDc.isBounded.subset subset_closure) k)

/-- A constant shift preserves the positive residual and its Riesz measure. -/
private theorem weakRieszMeasure_add_const_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (μ : Measure U) (hμloc : IsLocallyFiniteMeasure μ) (hμreg : Measure.Regular μ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (hμ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂μ)
    (k : ℝ) :
    let v := fun z => u z + k
    PParabolic.IsWeakSupersolution p U v ∧
    (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v H ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ z) = ∫ z : U, φ.val z.val ∂μ) ∧
    (∀ ρ : Measure U, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v H ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ z) = ∫ z : U, φ.val z.val ∂ρ) → ρ = μ) := by
  dsimp only
  obtain ⟨G0, hG0, hpos⟩ := hu.2
  have hraw0 := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hG0
  have hraw0' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z + k) G0 :=
    rawEnergy_add_const hraw0 k
  have hv : PParabolic.IsWeakSupersolution p U (fun z => u z + k) := by
    refine ⟨hraw0'.localBochnerSobolev, G0, hraw0'.coherent, ?_⟩
    intro φ hφ
    rw [integral_weakIntegrand_add_const_open]
    exact hpos φ hφ
  have hraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hG
  have hraw' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z + k) G := rawEnergy_add_const hraw k
  have hshiftG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => u z + k) G := hraw'.coherent
  obtain ⟨_H, _hHm, _hHE, _hHi, hgrad⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU (fun z => u z + k) hv.1
  have hrep (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z + k) G φ) (volume.restrict U) ∧
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z + k) G φ z) =
        ∫ z : U, φ.val z.val ∂μ := by
    refine ⟨?_, ?_⟩
    · exact ((hgrad G hshiftG.1 hshiftG.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2).1
    · rw [integral_weakIntegrand_add_const_open]
      exact hμ φ
  obtain ⟨ν, _hν, huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU (fun z => u z + k) hv
  have hμeq : μ = ν := huniq μ ⟨hμloc, hμreg, G, hshiftG, hrep⟩
  refine ⟨hv, ⟨G, hshiftG, hrep⟩, ?_⟩
  intro ρ hρloc hρreg hρ
  exact (huniq ρ ⟨hρloc, hρreg, hρ⟩).trans hμeq.symm

/-- Riesz measures agree on an open set where their weak supersolutions agree. -/
private theorem weakRieszMeasure_locality_of_eqOn {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsWeakSupersolution p U f) (hg : PParabolic.IsWeakSupersolution p U g)
    (hfg : EqOn f g V)
    (μ ν : Measure U) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U f G)
    (hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U g H)
    (hμ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ z) = ∫ z : U, φ.val z.val ∂μ)
    (hν : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g H φ z) = ∫ z : U, φ.val z.val ∂ν) :
    ∀ F : Set (PParabolic.Space n × ℝ), F ⊆ V →
      μ (Subtype.val ⁻¹' F) = ν (Subtype.val ⁻¹' F) := by
  have hfV := PParabolic.IsWeakSupersolution.restrict_open p U V hU hV hVU f hf
  have hgV := PParabolic.IsWeakSupersolution.restrict_open p U V hU hV hVU g hg
  obtain ⟨μV, hμV, _⟩ := PParabolic.existsUnique_rieszMeasure p V hV f hfV
  obtain ⟨νV, hνV, hνuniq⟩ := PParabolic.existsUnique_rieszMeasure p V hV g hgV
  obtain ⟨hμVloc, hμVreg, GF, hGF, hμVrep⟩ := hμV
  obtain ⟨hνVloc, hνVreg, GH, hGH, hνVrep⟩ := hνV
  have hGFg := coherent_gradient_congr_on p V hV f g hfg GF hGF
  have hrepG (φ : PParabolic.Analysis.smoothTestSubmodule V) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g GF φ) (volume.restrict V) ∧
      (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g GF φ z) = ∫ z : V, φ.val z.val ∂μV := by
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f GF φ =ᵐ[volume.restrict V] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g GF φ := by
      filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hfg hz]
    exact ⟨(hμVrep φ).1.congr heq, (integral_congr_ae heq.symm).trans (hμVrep φ).2⟩
  have hlocalEq : μV = νV := hνuniq μV ⟨hμVloc, hμVreg, GF, hGFg, hrepG⟩
  have hrestrictF := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U V hU hV hVU
    f hf G hG μ hμ μV hμVloc hμVreg GF hGF hμVrep
  have hrestrictG := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U V hU hV hVU
    g hg H hH ν hν νV hνVloc hνVreg GH hGH hνVrep
  intro F hF
  calc
    μ (Subtype.val ⁻¹' F) = μV (Subtype.val ⁻¹' F) := (hrestrictF F hF).symm
    _ = νV (Subtype.val ⁻¹' F) := by rw [hlocalEq]
    _ = ν (Subtype.val ⁻¹' F) := hrestrictG F hF


private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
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
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, (he hz ▸ hfin)⟩
  · intro a b s t hab hst hcl h hc hp hb z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

/-- The minimum in the mass comparison, with its source measures identified. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_local_step {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b : ℝ) (_hR : 0 < R) (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (U v : PParabolic.Space n × ℝ → ℝ)
    (hUcont : ContinuousOn U (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hUsuper : PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b)
      (fun z => (U z : EReal)))
    (hUbound : ∃ M : ℝ, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ U z ∧ U z ≤ M)
    (hgap : (1 : EReal) < ⨅ z : K, (U z.val : EReal))
    (hvweak : PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) v)
    (hvcanon : ∀ z : PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.essLiminf (PParabolic.Analysis.Comparison.continuationCylinder R b) v z =
        (v z.val : EReal))
    (hvbound : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ v z ∧ v z ≤ 1) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ ε : ℝ, 0 < ε ∧ ((1 + 2*ε : ℝ) : EReal) < ⨅ z : K, (U z.val : EReal) ∧
      (∀ z ∈ K, 1 + 2*ε < U z) ∧
      let w := fun z => min (U z) (v z + ε)
      let O := Ω ∩ {z | 1 + 2*ε < U z}
      IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
      (∀ z ∈ O, 1 + 2*ε < U z ∧ v z + ε ≤ 1 + ε ∧ w z = v z + ε) ∧
      PParabolic.IsSuperparabolic p Ω (fun z => (w z : EReal)) ∧
      (∃ M : ℝ, ∀ z ∈ Ω, |w z| ≤ M) ∧
      PParabolic.IsWeakSupersolution p Ω w ∧
      ∃ μw μv : Measure Ω,
        IsLocallyFiniteMeasure μw ∧ Measure.Regular μw ∧
        IsLocallyFiniteMeasure μv ∧ Measure.Regular μv ∧
        (∃ Gw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w Gw ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw φ z) = ∫ z : Ω, φ.val z.val ∂μw) ∧
        (∃ Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v Gv ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ z) = ∫ z : Ω, φ.val z.val ∂μv) ∧
        μw (Subtype.val ⁻¹' K) = μv (Subtype.val ⁻¹' K) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨m, hmE, hmInf⟩ := EReal.exists_between_coe_real hgap
  have hm : 1 < m := EReal.coe_lt_coe_iff.mp (by simpa using hmE)
  have hKm : ∀ z ∈ K, m ≤ U z := by
    intro z hz
    exact EReal.coe_le_coe_iff.mp (hmInf.le.trans (iInf_le (fun z : K => (U z.val : EReal)) ⟨z, hz⟩))
  let ε : ℝ := (m - 1) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεm : 1 + 2*ε < m := by dsimp [ε]; linarith
  have hKstrict : ∀ z ∈ K, 1 + 2*ε < U z := by
    intro z hz
    exact hεm.trans_le (hKm z hz)
  let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {z | 1 + 2*ε < U z}
  let w : PParabolic.Space n × ℝ → ℝ := fun z => min (U z) (v z + ε)
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hn : {y | 1 + 2*ε < U y} ∈ 𝓝[Ω] z :=
      (hUcont z hz.1).eventually (Ioi_mem_nhds hz.2)
    rw [hΩ.nhdsWithin_eq hz.1] at hn
    filter_upwards [hn, hΩ.mem_nhds hz.1] with y hy hyΩ
    exact ⟨hyΩ, hy⟩
  have hKO : K ⊆ O := fun z hz => ⟨hKΩ hz, hKstrict z hz⟩
  have hOΩ : O ⊆ Ω := inter_subset_left
  have hOprops : ∀ z ∈ O, 1 + 2*ε < U z ∧ v z + ε ≤ 1 + ε ∧ w z = v z + ε := by
    intro z hz
    have hv := hvbound z hz.1
    have hstrict : 1 + 2*ε < U z := hz.2
    have hle : v z + ε ≤ U z := by linarith [hstrict, hv.2, hε]
    exact ⟨hstrict, by linarith [hv.2], min_eq_right hle⟩
  have hvAE : ∀ᵐ z ∂volume.restrict Ω, |v z| ≤ 1 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact abs_le.mpr ⟨by linarith [(hvbound z hz).1], (hvbound z hz).2⟩
  obtain ⟨vstar, hvstar, hvstarSuper⟩ :=
    (PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hp Ω hΩ).2.1 v hvweak ⟨1, hvAE⟩
  have hvSuper : PParabolic.IsSuperparabolic p Ω (fun z => (v z : EReal)) := by
    apply Wiener.Capacity.superparabolic_congr_on hvstarSuper
    intro z hz
    exact (hvstar ⟨z, hz⟩).trans (hvcanon ⟨z, hz⟩)
  have hvshift : PParabolic.IsSuperparabolic p Ω (fun z => ((v z + ε : ℝ) : EReal)) :=
    PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source p Ω v hvSuper ε
  have hwSuper : PParabolic.IsSuperparabolic p Ω (fun z => (w z : EReal)) := by
    have hcoemin : (fun z => (w z : EReal)) =
        (fun z => min (U z : EReal) ((v z + ε : ℝ) : EReal)) := by
      funext z
      change ((min (U z) (v z + ε) : ℝ) : EReal) =
        min (U z : EReal) ((v z + ε : ℝ) : EReal)
      by_cases hz : U z ≤ v z + ε
      · rw [min_eq_left hz, min_eq_left (EReal.coe_le_coe_iff.mpr hz)]
      · have hz' : v z + ε ≤ U z := le_of_not_ge hz
        rw [min_eq_right hz', min_eq_right (EReal.coe_le_coe_iff.mpr hz')]
    rw [hcoemin]
    exact hUsuper.min hvshift
  obtain ⟨M, hM⟩ := hUbound
  have hwbound : ∀ z ∈ Ω, |w z| ≤ M := by
    intro z hz
    have h0 : 0 ≤ w z := by
      dsimp [w]
      exact le_min (hM z hz).1 (add_nonneg (hvbound z hz).1 hε.le)
    rw [abs_of_nonneg h0]
    exact (min_le_left _ _).trans (hM z hz).2
  have hwweak := ((PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hp Ω hΩ).1
    w hwSuper ⟨M, hwbound⟩).1
  obtain ⟨μw, hμw, _hμwuniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ w hwweak
  obtain ⟨μv, hμv, _hμvuniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ v hvweak
  obtain ⟨hμwloc, hμwreg, Gw, hGw, hμwrep⟩ := hμw
  obtain ⟨hμvloc, hμvreg, Gv, hGv, hμvrep⟩ := hμv
  have hshift := Wiener.Capacity.weakRieszMeasure_add_const_source p Ω hΩ v hvweak μv hμvloc hμvreg
    Gv hGv (fun φ => (hμvrep φ).2) ε
  obtain ⟨hvshiftWeak, ⟨Gq, hGq, hqrep⟩, _⟩ := hshift
  have heq : EqOn w (fun z => v z + ε) O := fun z hz => (hOprops z hz).2.2
  let : IsLocallyFiniteMeasure μw := hμwloc
  let : IsLocallyFiniteMeasure μv := hμvloc
  have hmass := Wiener.Capacity.weakRieszMeasure_locality_of_eqOn p Ω O hΩ hO hOΩ
    w (fun z => v z + ε) hwweak hvshiftWeak heq μw μv Gw Gq hGw hGq
    (fun φ => (hμwrep φ).2) (fun φ => (hqrep φ).2) K hKO
  have hεInf : ((1 + 2*ε : ℝ) : EReal) < ⨅ z : K, (U z.val : EReal) :=
    (EReal.coe_lt_coe_iff.mpr hεm).trans hmInf
  exact ⟨ε, hε, hεInf, hKstrict, hO, hKO, hOΩ, hOprops, hwSuper, ⟨M, hwbound⟩,
    hwweak, μw, μv, hμwloc, hμwreg, hμvloc, hμvreg,
    ⟨Gw, hGw, hμwrep⟩, ⟨Gv, hGv, hμvrep⟩, hmass⟩

end Wiener.Capacity
