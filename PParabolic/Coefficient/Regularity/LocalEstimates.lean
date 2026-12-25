/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Penalty.Definitions
public import PParabolic.Regularity.Coefficient.Propagation.Receiver
public import PParabolic.Regularity.Coefficient.Harnack.Tests
public import PParabolic.Regularity.Coefficient.Continuity.Positivity
public import PParabolic.Regularity.Coefficient.Harnack.ColdMoments
public import PParabolic.Coefficient.Regularity.SingularReceiver
import PParabolic.Regularity.Harnack.Selection.Intervals
import PParabolic.Regularity.Degenerate.Cold.ReverseHolderNumerics

/-! Local estimates for structural parabolic equations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate (theta)
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (quantitativePhysicalBall)

/-- The reflected deficit has zero initial trace on strict inner balls
and spatial averages bounded by the initial floor. -/
theorem _root_.PParabolic.Coefficient.Internal.persistenceDeficit {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (A : StructureOperator n) [IsPStructure p ν Λ A] :
    ∀ (x₀ : Space n) (R b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n), 0 < R → 0 < b → t₁ < t₂ →
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂) u G →
      (∃ M, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂),
        0 ≤ u z ∧ u z ≤ M)) →
      HasInitialTraceAtLeast x₀ R b t₁ t₂ u →
      _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂)
        (Propagation.deficit b u) (Propagation.deficitGradient b u G) ∧
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂),
        0 ≤ Propagation.deficit b u z ∧ Propagation.deficit b u z ≤ b) ∧
      (∀ r, 0 < r → r < R →
        Propagation.HasZeroInitialTrace (quantitativePhysicalBall x₀ r) t₁ t₂ (Propagation.deficit b u)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        sliceAverage (quantitativePhysicalBall x₀ R) (Propagation.deficit b u) t ≤ b) := by
  intro x₀ R b t₁ t₂ u G hR hb ht hu hbounded htrace
  obtain ⟨M, hM⟩ := hbounded
  have hnon := hM.mono fun _ hz => hz.1
  have hstructure : IsPStructure p ν Λ A :=
    { ‹IsPStructure p ν Λ A› with ν_pos := hν, Λ_pos := hΛ }
  obtain ⟨hsub, hbounds, hzero⟩ :=
    @Propagation.reflectedDeficitAt n hn p hp ν Λ A hstructure
      x₀ R b t₁ t₂ u G hR hb ht hu hnon htrace
  refine ⟨hsub, hbounds, hzero, ?_⟩
  let D := quantitativePhysicalBall x₀ R
  let μ : Measure (Space n) := volume.restrict D
  have hfinite : volume D < ⊤ :=
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ R).measure_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos : 0 < volume D :=
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R).measure_pos volume
      ⟨x₀, by simpa [D, quantitativePhysicalBall, Analysis.spatialLength_eq_norm] using hR⟩
  have hreal : 0 < (volume D).toReal := ENNReal.toReal_pos hpos.ne' hfinite.ne
  have hprod : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo t₁ t₂)),
      0 ≤ Propagation.deficit b u z ∧ Propagation.deficit b u z ≤ b := by
    rw [show μ.prod (volume.restrict (Ioo t₁ t₂)) =
      volume.restrict (spaceTimeCylinder D t₁ t₂) from Measure.prod_restrict D (Ioo t₁ t₂)]
    exact hbounds
  filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod] with t ht
  have hmass : (∫ x, Propagation.deficit b u (x,t) ∂μ) ≤ ∫ _, b ∂μ :=
    integral_mono_of_nonneg (ht.mono fun _ hx => hx.1) (integrable_const b)
      (ht.mono fun _ hx => hx.2)
  change (volume D).toReal⁻¹ * (∫ x, Propagation.deficit b u (x,t) ∂μ) ≤ b
  refine (mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hreal.le)).trans_eq ?_
  change (volume D).toReal⁻¹ * (∫ _ in D, b) = b
  rw [setIntegral_const, measureReal_def, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hreal.ne', one_mul]

/-- A bounded subsolution with zero initial trace vanishes on the inner ball
up to a structural intrinsic time. -/
theorem kpFinitePropagation {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (x₀ : Space n) (R b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < b → t₁ < t₂ →
        _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂) u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂),
          0 ≤ u z ∧ u z ≤ b) →
        Tendsto (fun t => eLpNorm (fun x => u (x,t)) 2
          (volume.restrict (quantitativePhysicalBall x₀ R)))
          (Equation.LocalEnergy.Weak.initialTraceFilter t₁ t₂) (𝓝 0) →
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R / 2)) t₁
          (min t₂ (t₁ + κ * b ^ (2 - p.val) * R ^ p.val))), u z = 0 := by
  obtain ⟨κ, hκ, hprop⟩ := Propagation.exists_finitePropagationAt n hn p hp hν hΛ
  refine ⟨κ, hκ, ?_⟩
  intro A _ x₀ R b t₁ t₂ u G hR hb ht hu hbounds htrace
  apply hprop A x₀ R b t₁ t₂ u G hR hb ht hu hbounds
  intro r hr hrR
  have hsub := Propagation.quantitativePhysicalBall_mono x₀ hrR.le
  have hpos : 0 < (volume : Measure (Space n)) (quantitativePhysicalBall x₀ r) :=
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ r).measure_pos volume
      ⟨x₀, by simpa [quantitativePhysicalBall, Analysis.spatialLength_eq_norm] using hr⟩
  refine ⟨hpos, ht, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htrace
    (fun _ => zero_le) (fun t => eLpNorm_mono_measure (fun x => u (x,t))
      (Measure.restrict_mono hsub le_rfl))

/-- The reflected deficiency vanishes up to the intrinsic finite-propagation time. -/
theorem _root_.PParabolic.Coefficient.Internal.persistenceFinitePropagation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (x₀ : Space n) (R b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < b → t₁ < t₂ →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A
          (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂) u G →
        (∃ M, (∀ᵐ z ∂volume.restrict
          (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂), 0 ≤ u z ∧ u z ≤ M)) →
        HasInitialTraceAtLeast x₀ R b t₁ t₂ u →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R / 2)) t₁
          (min t₂ (t₁ + κ * b ^ (2 - p.val) * R ^ p.val))), Propagation.deficit b u z = 0) := by
  obtain ⟨κ, hκ, hprop⟩ := Propagation.exists_finitePropagationAt n hn p hp hν hΛ
  refine ⟨κ, hκ, ?_⟩
  intro A _ x₀ R b t₁ t₂ u G hR hb ht hu hbounded htrace
  obtain ⟨hsub, hbounds, hzero, _⟩ :=
    persistenceDeficit hn p hp ν Λ hν hΛ A x₀ R b t₁ t₂ u G hR hb ht hu hbounded htrace
  exact hprop A x₀ R b t₁ t₂ (Propagation.deficit b u) (Propagation.deficitGradient b u G)
    hR hb ht hsub hbounds hzero

/-- The initial floor persists pointwise for the canonical representative. -/
theorem _root_.PParabolic.Coefficient.Internal.persistenceEstimate {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (x₀ : Space n) (R b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < b → t₁ < t₂ →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A
          (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂) u G →
        (∃ M, (∀ᵐ z ∂volume.restrict
          (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂), 0 ≤ u z ∧ u z ≤ M)) →
        HasInitialTraceAtLeast x₀ R b t₁ t₂ u →
        ∀ z : spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂,
          z.val ∈ spaceTimeCylinder (quantitativePhysicalBall x₀ (R / 2)) t₁
            (min t₂ (t₁ + κ * b ^ (2 - p.val) * R ^ p.val)) →
          (b : EReal) ≤ essLiminf (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂) u z := by
  obtain ⟨κ, hκ, hprop⟩ := persistenceFinitePropagation hn p hp ν Λ hν hΛ
  refine ⟨κ, hκ, ?_⟩
  intro A _ x₀ R b t₁ t₂ u G hR hb ht hu hbounded htrace z hz
  have hfloor := (hprop A x₀ R b t₁ t₂ u G hR hb ht hu hbounded htrace).mono
    fun y hy => sub_nonpos.mp ((le_max_left (b - u y) 0).trans_eq hy)
  exact Propagation.canonical_floor
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ (R / 2))
    ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R).prod isOpen_Ioo)
    hfloor z hz

/-- The structural persistence lemma with the original initial trace. -/
theorem _root_.PParabolic.Coefficient.Internal.persistence {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (x₀ : Space n) (R b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < b → t₁ < t₂ →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A
          (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂) u G →
        (∃ M, (∀ᵐ z ∂volume.restrict
          (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂), 0 ≤ u z ∧ u z ≤ M)) →
        HasInitialTraceAtLeast x₀ R b t₁ t₂ u →
        ∀ z : spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂,
          z.val ∈ spaceTimeCylinder (quantitativePhysicalBall x₀ (R / 2)) t₁
            (min t₂ (t₁ + κ * b ^ (2 - p.val) * R ^ p.val)) →
          (b : EReal) ≤ essLiminf (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂) u z :=
  persistenceEstimate hn p hp ν Λ hν hΛ

open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)

/-- The signed test pairings recover the components of the flux on compact subsets. -/
private theorem aeMeasurable_flux_of_weak_data {n : ℕ} {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hu : WeakData p A U u G 0) :
    AEMeasurable (fun z => A z (G z)) (volume.restrict U) := by
  classical
  have hcompact (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      AEMeasurable (fun z => A z (G z)) (volume.restrict K) := by
    obtain ⟨χ, hχ, hcχ, hsχ, _, hχone⟩ :=
      Analysis.Internal.exists_smooth_compact_cutoff hK hu.isOpen hKU
    have hc (i : Fin n) : AEMeasurable (fun z => A z (G z) i) (volume.restrict K) := by
      let l : Space n × ℝ →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (Space n) ℝ)
      let φ : Analysis.smoothTestSubmodule U :=
        ⟨fun z => χ z * l z, hχ.mul l.contDiff, hcχ.mul_right,
          tsupport_mul_subset_left.trans hsχ⟩
      have hm := ((hu.integrableTests φ).1.aemeasurable).mono_measure
        (Measure.restrict_mono hKU le_rfl)
      apply hm.congr
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have heq : φ.val =ᶠ[𝓝 z] l :=
        ((eventually_nhdsSet_iff_forall.mp hχone) z hz).mono
          fun y hy => by change χ y * l y = l y; rw [hy, one_mul]
      have hd : fderiv ℝ φ.val z = l := heq.fderiv_eq.trans l.fderiv
      have ht : testTimeDerivative φ.val z = 0 := by
        rw [testTimeDerivative, hd]
        simp [l]
      have hx : testSpatialGradient φ.val z = EuclideanSpace.single i 1 := by
        ext j
        simp [testSpatialGradient, hd, l,
          FunctionSpaces.Internal.basisVec_apply, eq_comm]
      rw [weakIntegrand, ht, mul_zero, zero_add, hx]
      simpa using EuclideanSpace.inner_single_right i (1 : ℝ) (A z (G z))
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr hc)
  choose r hr hrU using fun z : U => Metric.mem_nhds_iff.mp (hu.isOpen.mem_nhds z.property)
  let W : U → Set (Space n × ℝ) := fun z => Metric.ball z.val (r z / 2)
  have hW (z : U) : W z ⊆ Metric.closedBall z.val (r z / 2) :=
    Metric.ball_subset_closedBall
  have hK (z : U) : Metric.closedBall z.val (r z / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self (hr z))).trans (hrU z)
  have hcov : U ⊆ ⋃ z, W z := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩, Metric.mem_ball_self (half_pos (hr ⟨z,hz⟩))⟩
  obtain ⟨I, hI, hcovI⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    W (fun _ => Metric.isOpen_ball) hcov
  have hWU : U = ⋃ z : I, W z.val := by
    rw [iUnion_subtype]
    exact Subset.antisymm hcovI (iUnion₂_subset fun z _ => (hW z).trans (hK z))
  let : Countable I := hI.to_subtype
  rw [hWU, aemeasurable_iUnion_iff]
  intro z
  exact (hcompact _ (isCompact_closedBall _ _) (hK z.val)).mono_measure
    (Measure.restrict_mono (hW z.val) le_rfl)


open Equation (pFlux)
open Equation.Internal (continuous_pFlux norm_pFlux pFlux_zero)
open Existence.Internal (inner_pFlux_self)
open Elliptic.Internal (pFlux_strictMono)

private def signedPower (q x : ℝ) : ℝ := (max x 0) ^ q - (max (-x) 0) ^ q

private theorem signed_power_of_nonneg {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    signedPower q x = x ^ q := by
  simp [signedPower, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow hq.ne']

private theorem signed_power_neg (q x : ℝ) : signedPower q (-x) = -signedPower q x := by
  simp [signedPower]

private theorem signed_power_mono {q : ℝ} (hq : 0 ≤ q) : Monotone (signedPower q) := by
  intro x y hxy
  apply sub_le_sub
  · exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right _ hxy) hq
  · exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right _ (neg_le_neg hxy)) hq

private theorem abs_signed_power {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |signedPower q x| = |x| ^ q := by
  rcases le_total 0 x with hx | hx
  · rw [signed_power_of_nonneg hq hx, abs_of_nonneg hx, abs_of_nonneg (Real.rpow_nonneg hx _)]
  · have hh := signed_power_of_nonneg hq (neg_nonneg.mpr hx)
    rw [signed_power_neg] at hh
    rw [abs_of_nonpos hx, ← hh, abs_of_nonpos]
    exact neg_nonneg.mp (hh ▸ Real.rpow_nonneg (neg_nonneg.mpr hx) q)

/-- A monotone radial field plus a monotone term acting along one spatial direction. -/
private theorem is_p_structure_directional {n : ℕ} (p : Exponent) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) {w : Space n × ℝ → HilbertVec n} {d : Space n × ℝ → ℝ}
    (hw : Measurable w) (hd : Measurable d) (hwM : ∀ z, ‖w z‖ ≤ M) (hda : ∀ z, a ≤ d z) :
    IsPStructure p a (a + M * (M / a) ^ (p.val - 1))
      (fun z ξ => a • pFlux p ξ + signedPower (p.val - 1) (inner ℝ (w z) ξ / d z) • w z) := by
  let q := p.val - 1
  have hq : 0 < q := sub_pos.mpr p.one_lt
  have hcont : Continuous (signedPower q) :=
    ((Real.continuous_rpow_const hq.le).comp (continuous_id.max continuous_const)).sub
      ((Real.continuous_rpow_const hq.le).comp (continuous_neg.max continuous_const))
  have hdpos (z : Space n × ℝ) : 0 < d z := ha.trans_le (hda z)
  have hmono (z : Space n × ℝ) :
      Monotone (fun x : ℝ => signedPower q (x / d z)) :=
    fun _ _ h => signed_power_mono hq.le (div_le_div_of_nonneg_right h (hdpos z).le)
  have hpair (z : Space n × ℝ) (x y : ℝ) :
      0 ≤ (signedPower q (x / d z) - signedPower q (y / d z)) * (x - y) := by
    rcases le_total y x with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hmono z h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono z h)) (sub_nonpos.mpr h)
  refine ⟨ha, add_pos_of_pos_of_nonneg ha (by positivity), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ
    have hproj := (continuous_inner (𝕜 := ℝ) (E := HilbertVec n)).measurable.comp (hw.prodMk (measurable_const (a := ξ)))
    exact measurable_const.add ((hcont.measurable.comp (hproj.div hd)).smul hw)
  · exact Eventually.of_forall fun z => ((continuous_pFlux p).const_smul a).add
      ((hcont.comp ((continuous_const.inner continuous_id).div_const (d z))).smul continuous_const)
  · refine Eventually.of_forall fun z ξ => ?_
    have h := hpair z (inner ℝ (w z) ξ) 0
    simp only [zero_div, signed_power_of_nonneg hq le_rfl, Real.zero_rpow hq.ne', sub_zero] at h
    simp only [inner_add_left, real_inner_smul_left, inner_pFlux_self]
    exact le_add_of_nonneg_right h
  · refine Eventually.of_forall fun z ξ => ?_
    have hquot : |inner ℝ (w z) ξ / d z| ≤ (M / a) * ‖ξ‖ := by
      rw [abs_div, abs_of_pos (hdpos z)]
      calc
        _ ≤ (M * ‖ξ‖) / d z := div_le_div_of_nonneg_right
          ((abs_real_inner_le_norm (w z) ξ).trans (mul_le_mul_of_nonneg_right (hwM z) (norm_nonneg _)))
          (hdpos z).le
        _ ≤ (M * ‖ξ‖) / a := div_le_div_of_nonneg_left (by positivity) ha (hda z)
        _ = _ := by ring
    calc
      _ ≤ ‖a • pFlux p ξ‖ + ‖signedPower q (inner ℝ (w z) ξ / d z) • w z‖ :=
        norm_add_le _ _
      _ ≤ a * ‖ξ‖ ^ q + (((M / a) * ‖ξ‖) ^ q) * M := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha,
          norm_pFlux, abs_signed_power hq]
        exact add_le_add_right (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hquot hq.le)
          (hwM z) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)) _
      _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ M / a) (norm_nonneg _)]; ring
  · refine Eventually.of_forall fun z ξ η hne => ?_
    have h := hpair z (inner ℝ (w z) ξ) (inner ℝ (w z) η)
    rw [← inner_sub_right] at h
    have hmain := mul_pos ha (pFlux_strictMono p ξ η hne)
    rw [add_sub_add_comm, ← smul_sub, ← sub_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    exact add_pos_of_pos_of_nonneg hmain h
  · exact Eventually.of_forall fun z ξ => by
      simp only [Equation.Internal.Evolution.pFlux_neg, inner_neg_right, neg_div, signed_power_neg,
        neg_smul, smul_neg, neg_add_rev, add_comm]

/-- Realize the actual flux of one coherent pair by a measurable structural field. -/
private theorem exists_structural_field_with_flux {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hu : WeakData p A U u G 0)
    (hA : ∀ᵐ z ∂volume.restrict U, A z 0 = 0 ∧ ∀ ξ,
      ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ ∧ ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)) :
    ∃ a L : ℝ, ∃ B : StructureOperator n, IsPStructure p a L B ∧
      (∀ᵐ z ∂volume.restrict U, B z (G z) = A z (G z)) := by
  let F : Space n × ℝ → HilbertVec n := fun z => A z (G z)
  have hG := hu.coherent.1.aemeasurable
  have hF := aeMeasurable_flux_of_weak_data hu
  let g := hG.mk G
  let f := hF.mk F
  let a := ν / 2
  let M := Λ + a
  let q := p.val - 1
  have hq : 0 < q := sub_pos.mpr p.one_lt
  have ha : 0 < a := half_pos hν
  have hM : 0 ≤ M := add_nonneg hΛ.le ha.le
  let v (z : Space n × ℝ) := f z - a • pFlux p (g z)
  let W (z : Space n × ℝ) := (‖g z‖ ^ q)⁻¹ • v z
  let w (z : Space n × ℝ) := if ‖W z‖ ≤ M then W z else 0
  let d (z : Space n × ℝ) := max a (inner ℝ (w z) (g z) / ‖g z‖)
  have hv : Measurable v := hF.measurable_mk.sub
    (((continuous_pFlux p).measurable.comp hG.measurable_mk).const_smul a)
  have hW : Measurable W := ((hG.measurable_mk.norm.pow_const q).inv).smul hv
  have hw : Measurable w := hW.piecewise (measurableSet_le hW.norm measurable_const) measurable_const
  have hd : Measurable d := measurable_const.max
    ((continuous_inner.measurable.comp (hw.prodMk hG.measurable_mk)).div hG.measurable_mk.norm)
  have hwM (z : Space n × ℝ) : ‖w z‖ ≤ M := by
    by_cases hz : ‖W z‖ ≤ M <;> simp [w, hz, hM]
  let B : StructureOperator n := fun z ξ =>
    a • pFlux p ξ + signedPower q (inner ℝ (w z) ξ / d z) • w z
  refine ⟨a, a + M * (M / a) ^ q, B,
    is_p_structure_directional p ha hM hw hd hwM (fun _ => le_max_left _ _), ?_⟩
  filter_upwards [hG.ae_eq_mk, hF.ae_eq_mk, hA] with z hgz hfz hz
  change G z = g z at hgz
  change A z (G z) = f z at hfz
  by_cases hg0 : g z = 0
  · rw [hgz, hg0, hz.1]
    simp [B, signedPower, Real.zero_rpow hq.ne']
  have hg : 0 < ‖g z‖ := norm_pos_iff.mpr hg0
  have hgq : 0 < ‖g z‖ ^ q := Real.rpow_pos_of_pos hg _
  have hvbound : ‖v z‖ ≤ M * ‖g z‖ ^ q := by
    calc
      _ ≤ ‖f z‖ + ‖a • pFlux p (g z)‖ := norm_sub_le _ _
      _ ≤ Λ * ‖g z‖ ^ q + a * ‖g z‖ ^ q := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, norm_pFlux, ← hfz, ← hgz]
        exact add_le_add_left (hz.2 (G z)).2 _
      _ = _ := by dsimp only [M]; ring
  have hWb : ‖W z‖ ≤ M := by
    dsimp only [W]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgq), ← div_eq_inv_mul]
    exact (div_le_iff₀ hgq).mpr hvbound
  have hwz : w z = W z := if_pos hWb
  have hda : a ≤ inner ℝ (w z) (g z) / ‖g z‖ := by
    have hpair : ν * ‖g z‖ ^ p.val ≤ inner ℝ (f z) (g z) := by
      rw [← hgz, ← hfz]
      exact (hz.2 (G z)).1
    have hvpair : a * ‖g z‖ ^ p.val ≤ inner ℝ (v z) (g z) := by
      dsimp only [v]
      rw [inner_sub_left, real_inner_smul_left, inner_pFlux_self]
      have hsum : a + a = ν := by dsimp [a]; ring
      rw [le_sub_iff_add_le, ← add_mul, hsum]
      exact hpair
    rw [le_div_iff₀ hg, hwz]
    dsimp only [W]
    rw [real_inner_smul_left, ← div_eq_inv_mul,
      le_div_iff₀ hgq, mul_assoc, mul_comm ‖g z‖, ← Real.rpow_add_one hg.ne']
    rw [show q + 1 = p.val from sub_add_cancel _ _]
    exact hvpair
  have heq : inner ℝ (w z) (g z) / d z = ‖g z‖ := by
    dsimp only [d]
    rw [max_eq_right hda, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀]
    exact ne_of_gt (lt_of_lt_of_le (by positivity : 0 < a * ‖g z‖)
      ((le_div_iff₀ hg).mp hda))
  rw [hfz, hgz]
  change a • pFlux p (g z) + signedPower q (inner ℝ (w z) (g z) / d z) • w z = f z
  rw [heq, signed_power_of_nonneg hq hg.le, hwz]
  dsimp only [W]
  rw [smul_smul, mul_inv_cancel₀ hgq.ne',
    one_smul]
  simp [v, add_sub_cancel]


open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak.Renormalized
  (nonlinearGradient memLp_testSpatialGradient_C1)

/-- The compact-test positive-part inequality for a structural subsolution,
obtained from the smooth bounded multipliers used in the propagation proof. -/
private theorem integral_positive_part_nonpos {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c e : ℝ} (hae : a < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D a e) (hφ0 : ∀ z, 0 ≤ φ z) :
    (∫ z, weakIntegrand A (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0)
      φ z ∂cylinderMeasure D a e) ≤ 0 := by
  let μ := cylinderMeasure D a e
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D a e) from Measure.prod_restrict D (Ioo a e)]
    exact Measure.restrict_le_self
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a e)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a e))))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hec.le) le_rfl)
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let N (j : ℕ) (r : ℝ) := Real.smoothTransition (r / ε j)
  let J (j : ℕ) (r : ℝ) := ∫ t in (0 : ℝ)..r, N j t
  let F : Space n × ℝ → HilbertVec n := fun z => A z (G z)
  let dφ := testSpatialGradient φ
  let dₜφ := testTimeDerivative φ
  have hN (j : ℕ) : ContDiff ℝ 1 (N j) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have hN0 (j : ℕ) (r : ℝ) : 0 ≤ N j r := Real.smoothTransition.nonneg _
  have hN1 (j : ℕ) (r : ℝ) : N j r ≤ 1 := Real.smoothTransition.le_one _
  have hder (j : ℕ) (r : ℝ) : HasDerivAt (J j) (N j r) r :=
    intervalIntegral.integral_hasDerivAt_right
      ((hN j).continuous.intervalIntegrable _ _)
      ((hN j).continuous.stronglyMeasurableAtFilter volume (𝓝 r)) (hN j).continuous.continuousAt
  have hJ (j : ℕ) : ContDiff ℝ 1 (J j) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hder j r).differentiableAt, ?_⟩
    rw [show deriv (J j) = N j from funext (fun r => (hder j r).deriv)]
    exact (hN j).continuous
  have hNₘ (j : ℕ) : Monotone (N j) :=
    fun r s hrs => Real.smoothTransition.monotone (div_le_div_of_nonneg_right hrs (hepos j).le)
  obtain ⟨L, hL0, hL⟩ := Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  have hNder (j : ℕ) (r : ℝ) : |deriv (N j) r| ≤ L / ε j := by
    have hdiff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
    have h := (hdiff (r / ε j)).hasDerivAt.comp r
      ((hasDerivAt_id r).div_const (ε j))
    change HasDerivAt (N j) (deriv Real.smoothTransition (r / ε j) * (1 / ε j)) r at h
    rw [h.deriv, abs_mul, abs_of_pos (one_div_pos.mpr (hepos j)), ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hL _) (hepos j).le
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hFm := (Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub
  have hφ1 := hφ.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hi := Analysis.Internal.integrable_dual_inner p hFm
    (memLp_testSpatialGradient_C1 hφ1 hcφ p.q μ)
  have hdt : MemLp dₜφ ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  let S (j : ℕ) (z : Space n × ℝ) := N j (u z) * inner ℝ (F z) (dφ z)
  let B (j : ℕ) (z : Space n × ℝ) := φ z * deriv (N j) (u z) * inner ℝ (F z) (G z)
  have hS (j : ℕ) : Integrable (S j) μ := hi.norm.mono'
    (((hN j).continuous.comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hi.1)
    (Eventually.of_forall fun z => by
      dsimp only [S]
      rw [norm_mul, Real.norm_of_nonneg (hN0 j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN1 j _))
  have hB (j : ℕ) : Integrable (B j) μ := by
    have hm := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hUm.aestronglyMeasurable hGm (hN j) (hNder j)
    have hf := Analysis.Internal.integrable_dual_inner p hFm
      ((hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp φ ⊤ μ).smul hm)
    apply hf.congr
    filter_upwards with z
    change inner ℝ (F z) (φ z • (deriv (N j) (u z) • G z)) = B j z
    rw [smul_smul, inner_smul_right]
  have hB0 (j : ℕ) : 0 ≤ ∫ z, B j z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hz
    have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
    have hflux : 0 ≤ inner ℝ (F z) (G z) :=
      (mul_nonneg hν.le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hz (G z))
    exact mul_nonneg (mul_nonneg (hφ0 _) ((hNₘ j).deriv_nonneg)) hflux
  have hsign (j : ℕ) : -(∫ z, J j (u z) * dₜφ z ∂μ) + ∫ z, S j z ∂μ ≤ 0 := by
    have h := Harnack.Internal.renormalized_sub_nonpos_of_bounded_multiplier
      ho hb le_rfl hae hec (ν := ν) (Λ := Λ) hu hE hφ1 hcφ hsφ hφ0
      (hN j) (hJ j) (hder j) (hN0 j) (hN1 j) (hNder j)
    have heq : (fun z => inner ℝ (F z) (nonlinearGradient φ (N j) u G z)) = B j + S j := by
      funext z
      simp only [nonlinearGradient, inner_add_right, inner_smul_right, Pi.add_apply, B, S, dφ]
    rw [heq] at h
    change -(∫ z, J j (u z) * dₜφ z ∂μ) + (∫ z, B j z + S j z ∂μ) ≤ 0 at h
    rw [integral_add (hB j) (hS j)] at h
    linarith only [h, hB0 j]
  have hJlim (r : ℝ) : Tendsto (fun j => J j r) atTop (𝓝 (max r 0)) := by
    have hbelow : Tendsto (fun j => max r 0 - ε j) atTop (𝓝 (max r 0)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := max r 0)).sub helim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hbelow tendsto_const_nhds
    · exact fun j => (Harnack.Internal.integral_smoothTransition_bounds (hepos j) r).2.2
    · exact fun j => (Harnack.Internal.integral_smoothTransition_bounds (hepos j) r).2.1
  have hNlim (r : ℝ) : Tendsto (fun j => N j r) atTop (𝓝 (if 0 < r then 1 else 0)) := by
    by_cases hr : 0 < r
    · rw [if_pos hr]
      apply tendsto_const_nhds.congr'
      filter_upwards [helim.eventually (gt_mem_nhds hr)] with j hj
      exact (Real.smoothTransition.one_of_one_le ((le_div_iff₀ (hepos j)).2
        (by simpa only [one_mul] using hj.le))).symm
    · rw [if_neg hr]
      exact tendsto_const_nhds.congr fun j =>
        (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hr) (hepos j).le)).symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖u z‖ * ‖dₜφ z‖)
    (Eventually.of_forall fun j => ((hJ j).continuous.comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hdt.aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      change ‖J j (u z) * dₜφ z‖ ≤ _
      have hJ0 : 0 ≤ J j (u z) := (Harnack.Internal.integral_smoothTransition_bounds (hepos j) (u z)).1
      rw [norm_mul, Real.norm_of_nonneg hJ0]
      exact mul_le_mul_of_nonneg_right
        ((Harnack.Internal.integral_smoothTransition_bounds (hepos j) (u z)).2.1.trans
          (max_le (by exact le_abs_self _) (norm_nonneg _))) (norm_nonneg _))
    ((hUm.integrable p.q_one_lt.le).norm.mul_of_top_left hdt.norm)
    (Eventually.of_forall fun z => (hJlim (u z)).mul tendsto_const_nhds)
  have hs := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖inner ℝ (F z) (dφ z)‖) (Eventually.of_forall fun j => (hS j).1)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      dsimp only [S]
      rw [norm_mul, Real.norm_of_nonneg (hN0 j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN1 j _))
    hi.norm (Eventually.of_forall fun z => (hNlim (u z)).mul tendsto_const_nhds)
  have hlimit := le_of_tendsto (ht.neg.add hs) (Eventually.of_forall hsign)
  have hIt : Integrable (fun z => -(max (u z) 0 * dₜφ z)) μ := by
    apply ((hUm.integrable p.q_one_lt.le).norm.mul_of_top_left hdt.norm).mono'
    · exact (((continuous_id.max continuous_const).comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hdt.aestronglyMeasurable).neg
    · filter_upwards with z
      simp only [norm_neg, norm_mul, Real.norm_of_nonneg (le_max_right (u z) 0)]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)
  have hIs : Integrable (fun z => (if 0 < u z then 1 else 0) * inner ℝ (F z) (dφ z)) μ := by
    have hm := hUm.aestronglyMeasurable.aemeasurable
    have hmask : AEMeasurable (fun z => if 0 < u z then (1 : ℝ) else 0) μ := by
      have hs : MeasurableSet {z | 0 < hm.mk u z} :=
        measurableSet_lt measurable_const hm.measurable_mk
      refine ((measurable_const (a := (1 : ℝ))).indicator hs).aemeasurable.congr ?_
      filter_upwards [hm.ae_eq_mk] with z hz
      by_cases h : 0 < u z <;> simp [← hz, h]
    apply hi.norm.mono' (hmask.aestronglyMeasurable.mul hi.1)
    filter_upwards with z
    by_cases hz : 0 < u z <;> simp [hz]
  have heq :
      weakIntegrand A (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0) φ =ᵐ[μ]
        fun z => -(max (u z) 0 * dₜφ z) +
          (if 0 < u z then 1 else 0) * inner ℝ (F z) (dφ z) := by
    filter_upwards [ae_mono hμ (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
    by_cases hh : 0 < u z <;> simp [weakIntegrand, F, dₜφ, dφ, hh, hz, neg_mul]
  rw [integral_congr_ae heq, integral_add hIt hIs, integral_neg]
  exact hlimit

private theorem weak_integrand_sum_test {n : ℕ} {ι : Type*} [Fintype ι]
    (A : StructureOperator n) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (φ : ι → Space n × ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    weakIntegrand A u G (∑ i, φ i) = ∑ i, weakIntegrand A u G (φ i) := by
  classical
  have h (s : Finset ι) :
      weakIntegrand A u G (∑ i ∈ s, φ i) = ∑ i ∈ s, weakIntegrand A u G (φ i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      funext z
      exact weakIntegrand_eq_zero_of_notMem_tsupport (by simp)
    | insert i s hi ih =>
      have hs : ContDiff ℝ ∞ (∑ j ∈ s, φ j) := by
        have heq : (∑ j ∈ s, φ j) = fun z => ∑ j ∈ s, φ j z := by
          funext z
          simp only [Finset.sum_apply]
        rw [heq]
        exact ContDiff.sum (s := s) (fun j _ => hφ j)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, weakIntegrand_add_test (hφ i) hs, ih]
  exact h Finset.univ

private theorem structural_positive_part {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {B : StructureOperator n} [IsPStructure p ν Λ B]
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p B U u G) :
    _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p B U (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0) := by
  classical
  let v : Space n × ℝ → ℝ := fun z => max (u z) 0
  let H : Space n × ℝ → HilbertVec n := fun z => if 0 < u z then G z else 0
  have hE : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H := by
    have h := (hu.neg (ν := ν) (Λ := Λ)).1.rawEnergy.min_const 0
    have hn := (WeakData.of_rawEnergy (ν := ν) (Λ := Λ) (A := B) hu.1.isOpen h MemLp.zero).neg
      (ν := ν) (Λ := Λ)
    have hv : (-(fun z => min ((-u) z) 0)) = v := by
      funext z
      change -min (-u z) 0 = max (u z) 0
      by_cases hz : 0 ≤ u z
      · rw [min_eq_left (neg_nonpos.mpr hz), neg_neg, max_eq_left hz]
      · rw [min_eq_right (neg_nonneg.mpr (le_of_not_ge hz)), neg_zero,
          max_eq_right (le_of_not_ge hz)]
    have hG : (-(fun z => if (-u) z < 0 then (-G) z else 0)) = H := by
      funext z
      by_cases hz : 0 < u z <;> simp [H, hz]
    rw [hv, hG] at hn
    exact hn.rawEnergy
  have hd : WeakData p B U v H 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hu.1.isOpen hE MemLp.zero
  refine ⟨hd, ?_⟩
  intro φ hφ
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  choose D a b hD hc hlt hQ hmem using
    Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hd.isOpen
  let V : U → Set (Space n × ℝ) := fun z => spaceTimeCylinder (D z) (a z) (b z)
  have hopen (z : U) : IsOpen (V z) := (hD z).prod isOpen_Ioo
  have hsub (z : U) : V z ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hQ z)
  have hbounded (z : U) : Bornology.IsBounded (V z) :=
    ((hc z).prod isCompact_Icc).isBounded.subset
      (Set.prod_mono subset_closure Ioo_subset_Icc_self)
  have hcover : tsupport φ.val ⊆ ⋃ z : U, V z := fun z hz =>
    mem_iUnion.mpr ⟨⟨z, φ.property.2.2 hz⟩, hmem _⟩
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover V hopen hcover
  let I := {z : U // z ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {z : U // z ∈ s})
  have hsI : tsupport φ.val ⊆ ⋃ i : I, V i.val := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨χ, hχ, hcχ, hsχ, hχ0, hχ1⟩ :=
    Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1
      (fun i : I => V i.val) (fun i => hopen i.val) (fun i => hbounded i.val) hsI
  let ψ : I → Space n × ℝ → ℝ := fun i z => χ i z * φ.val z
  have hψ (i : I) : ContDiff ℝ ∞ (ψ i) := (hχ i).mul φ.property.1
  have hsψ (i : I) : tsupport (ψ i) ⊆ V i.val := tsupport_mul_subset_left.trans (hsχ i)
  have hsum : (∑ i, ψ i) = φ.val := by
    funext z
    simp only [Finset.sum_apply, ψ, ← Finset.sum_mul]
    by_cases hz : z ∈ tsupport φ.val
    · rw [hχ1 z hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hEach (i : I) : Integrable (weakIntegrand B v H (ψ i)) (volume.restrict U) ∧
      (∫ z in U, weakIntegrand B v H (ψ i) z) ≤ 0 := by
    let j := i.val
    let Φ : Analysis.smoothTestSubmodule (V j) := ⟨ψ i, hψ i, (hcχ i).mul_right, hsψ i⟩
    have hΦ : ∀ z, 0 ≤ Φ.val z := fun z => mul_nonneg (hχ0 i z) (hφ z)
    refine ⟨hd.integrableTests (smoothTestOfSubset (hsub j) Φ), ?_⟩
    change (∫ z in U, weakIntegrand B v H (smoothTestOfSubset (hsub j) Φ).val z) ≤ 0
    rw [← integral_weakIntegrand_of_subset (hsub j) Φ]
    obtain ⟨D', ho, hcD, hDD, a', e, haa, hae, heb, hsΦ⟩ :=
      Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder (hD j) (hlt j)
        Φ.property.2.1 Φ.property.2.2
    let c := (e + b j) / 2
    have hec : e < c := by dsimp [c]; linarith
    have hcb : c < b j := by dsimp [c]; linarith
    have hQ' : closure D' ×ˢ Icc a' c ⊆ V j := fun z hz =>
      ⟨hDD hz.1, haa.trans_le hz.2.1, hz.2.2.trans_lt hcb⟩
    have hsub' : spaceTimeCylinder D' a' c ⊆ V j :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ'
    have hWin := (hu.restrict (hopen j) (hsub j)).restrict (ho.prod isOpen_Ioo) hsub'
    have hFull := hu.1.rawEnergy.2.2 D' ho hcD a' c (hae.trans hec) (hQ'.trans (hsub j))
    have hsign := integral_positive_part_nonpos ho (hcD.isBounded.subset subset_closure)
      hae hec (ν := ν) (Λ := Λ) hWin hFull Φ.property.1 Φ.property.2.1 hsΦ hΦ
    rw [show cylinderMeasure D' a' e = volume.restrict (spaceTimeCylinder D' a' e)
      from Measure.prod_restrict _ _] at hsign
    let Φ' : Analysis.smoothTestSubmodule (spaceTimeCylinder D' a' e) :=
      ⟨Φ.val, Φ.property.1, Φ.property.2.1, hsΦ⟩
    exact integral_weakIntegrand_of_subset
      ((Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hec.le)).trans hsub') Φ' ▸ hsign
  rw [← hsum, weak_integrand_sum_test B v H ψ hψ]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (hEach i).1)]
  exact Finset.sum_nonpos (fun i _ => (hEach i).2)

private theorem canonical_lower_min {n : ℕ} {U : Set (Space n × ℝ)} (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (k : ℝ) (z : U) :
    essLiminf U (fun y => min (u y) k) z = min (essLiminf U u z) (k : EReal) := by
  rw [Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball,
    Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball]
  trans ⨆ r : ℝ, ⨆ _ : 0 < r,
    min (essInf (fun y => (u y : EReal))
      ((volume.restrict U).restrict (Metric.ball z.val r))) (k : EReal)
  · apply iSup_congr
    intro r
    apply iSup_congr
    intro hr
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
    apply Equation.Internal.LocalEnergy.Weak.essInf_min_positive_measure u k
      (Metric.ball z.val r ∩ U) (Metric.isOpen_ball.measurableSet.inter hU.measurableSet)
    exact Measure.measure_pos_of_mem_nhds volume
      (inter_mem (Metric.ball_mem_nhds z.val hr) (hU.mem_nhds z.property))
  · change (⨆ r : ℝ, ⨆ _ : 0 < r, _ ⊓ (k : EReal)) =
      (⨆ r : ℝ, ⨆ _ : 0 < r, _) ⊓ (k : EReal)
    rw [iSup_inf_eq]
    exact congrArg (fun f : ℝ → EReal => ⨆ r, f r) (funext fun _ => (iSup_inf_eq _ _).symm)

private theorem weak_super_congr_flux {n : ℕ} {p : Exponent} {A B : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G)
    (hAB : ∀ᵐ z ∂volume.restrict U, A z (G z) = B z (G z)) :
    _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p B U u G := by
  have hEq (φ : Space n × ℝ → ℝ) :
      weakIntegrand A u G φ =ᵐ[volume.restrict U] weakIntegrand B u G φ := by
    filter_upwards [hAB] with z hz
    simp only [weakIntegrand, hz]
  refine ⟨{ hu.1 with integrableTests := fun φ => (hu.1.integrableTests φ).congr (hEq φ.val) }, ?_⟩
  intro φ hφ
  rw [← integral_congr_ae (hEq φ.val)]
  exact hu.2 φ hφ

/-- Truncating a structural supersolution above a constant preserves the
weak inequality and truncates its essential lower representative. -/
theorem weakTruncation {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hA : ∀ᵐ z ∂volume.restrict U, Continuous (A z) ∧ A z 0 = 0 ∧ ∀ ξ,
      ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ ∧ ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (k : ℝ)
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G) :
    _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U (fun z => min (u z) k) (fun z => if u z < k then G z else 0) ∧
      ∀ z : U, essLiminf U (fun y => min (u y) k) z = min (essLiminf U u z) (k : EReal) := by
  obtain ⟨a, L, B, hB, hFlux⟩ :=
    exists_structural_field_with_flux hν hΛ hu.1 (hA.mono fun _ hz => hz.2)
  let : IsPStructure p a L B := hB
  have huB := weak_super_congr_flux hu (EventuallyEq.symm hFlux)
  have hv : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p B U (fun z => k - u z) (-G) := by
    simpa only [neg_zero] using huB.const_sub (ν := a) (Λ := L) k
  have hw := (structural_positive_part (ν := a) (Λ := L) hv).const_sub (ν := a) (Λ := L) k
  have hvalue : (fun z => k - max (k - u z) 0) = fun z => min (u z) k := by
    funext z
    rcases le_total (u z) k with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, sub_zero]
  have hgrad : (-(fun z => if 0 < k - u z then (-G) z else 0)) =
      fun z => if u z < k then G z else 0 := by
    funext z
    by_cases h : u z < k <;> simp [sub_pos, h]
  rw [hvalue, hgrad, neg_zero] at hw
  refine ⟨weak_super_congr_flux hw ?_, canonical_lower_min hU u k⟩
  filter_upwards [hFlux, hA, ae_mono Measure.restrict_le_self
    (ae_flux_zero p (ν := a) (Λ := L) B)] with z hz hAz hBz
  by_cases h : u z < k
  · simpa only [if_pos h] using hz
  · simp [h, hAz.2.1, hBz]
end PParabolic.Coefficient.Internal

/-! The structural upper estimate uses the interior square test from
`Propagation.ZeroBottomEnergy` with the original `Lᵖ` data. Nonnegative forward
averages supply the test sign. Selecting the bottom by its mean square yields the
open terminal energy bound, which feeds the two parabolic Sobolev estimates. -/

namespace PParabolic.Coefficient.Internal
open Propagation
variable {n : ℕ}

open Equation.LocalEnergy.Weak (cylinderMeasure initialTraceFilter)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp forwardDifferenceQuotient)
open FunctionSpaces
open Analysis.Internal (movingTimeAverage)

open Equation.LocalEnergy.Weak (HasEnergyOn testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak.Trace
open FunctionSpaces.Evolution (Time timeMeasure)

open Equation.Internal.LocalEnergy.Weak (movingTimeAverage_hilbertVec_coord_ae
  memLp_joint_vector_average)

/-- The time extension of the actual flux of `eq:coefficient-equation` (forthcoming revision of
arXiv:2610.26466) has the same conjugate integrability on the full product. -/
private theorem memLp_flux_time_extension {p : Exponent} {D : Set (Space n)}
    {a c : ℝ} {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {G : Space n × ℝ → HilbertVec n}
    (hG : MemLp G p.q (cylinderMeasure D a c)) :
    MemLp ((Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))) p.dual.q
      ((volume.restrict D).prod volume) := by
  rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet,
    ← Measure.prod_restrict (μ := volume.restrict D) (ν := volume),
    Measure.restrict_univ]
  exact _root_.PParabolic.Coefficient.Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG

open Equation.Internal.LocalEnergy.Weak.Renormalized
  (averagedValue averagedGradient averaged_hasEnergyOn averagedValue_range)
open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffElement cutoffElement_value_ae cutoffElement_gradient_ae
    continuous_spatialGradient hasCompactSupport_spatialGradient)

/-- The time primitive for the square test in `lem:persistence`, integrated
over the spatial fibers. -/
private theorem integral_forward_square_mul_eq {D : Set (Space n)}
    {f : Space n × ℝ → ℝ} (hf : MemLp f 2 ((volume.restrict D).prod volume))
    {h a t : ℝ} (hh : 0 < h) (hat : a < t) (q : Space n → ℝ)
    (hqm : Measurable q) (hq₀ : ∀ x, 0 ≤ q x) (hq₁ : ∀ x, q x ≤ 1)
    (hV : ∀ b : ℝ, MemLp (fun x => movingTimeAverage h (fun r => f (x,r)) b) 2
      (volume.restrict D))
    (hi : Integrable (fun z => forwardDifferenceQuotient h f z *
      (q z.1 * movingTimeAverage h (fun r => f (z.1,r)) z.2)) (cylinderMeasure D a t)) :
    (∫ z, forwardDifferenceQuotient h f z *
      (q z.1 * movingTimeAverage h (fun r => f (z.1,r)) z.2) ∂cylinderMeasure D a t) =
    (∫ x in D, (1/2 : ℝ) * q x *
      (movingTimeAverage h (fun r => f (x,r)) t)^2) -
    (∫ x in D, (1/2 : ℝ) * q x *
      (movingTimeAverage h (fun r => f (x,r)) a)^2) := by
  let V (t : ℝ) (x : Space n) := movingTimeAverage h (fun r => f (x,r)) t
  let two : Exponent := ⟨2, by norm_num⟩
  have hf' : MemLp f two.q ((volume.restrict D).prod volume) := by
    simpa [two, Exponent.q] using hf
  have hs := Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume.restrict D) two hf'
  have hex (b : ℝ) : Integrable (fun x => (1/2 : ℝ) * q x * (V b x)^2) (volume.restrict D) := by
    have hi := FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square q hqm hq₀ hq₁
      ((hV b).toLp (V b))
    apply (hi.const_mul (1/2 : ℝ)).congr
    filter_upwards [(hV b).coeFn_toLp] with x hx
    rw [hx, mul_assoc]
  rw [cylinderMeasure, integral_prod _ hi, ← integral_sub (hex t) (hex a)]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  let J := fun s : ℝ => s^2 / 2
  have hJ : ContDiff ℝ 1 J := (contDiff_id.pow 2).div_const 2
  have hdJ (s : ℝ) : deriv J s = s := by
    simp [J, deriv_div_const]
  have hq : AbsolutelyContinuousOnInterval (fun _ : ℝ => q x) a t :=
    (contDiff_const (c := q x) : ContDiff ℝ 1 (fun _ : ℝ => q x)).contDiffOn.absolutelyContinuousOnInterval
  have h := Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time
    (hx.locallyIntegrable two.q_one_lt.le) hJ hh hq
  rw [intervalIntegral.integral_of_le hat.le] at h
  simp only [hdJ, deriv_const, mul_zero, intervalIntegral.integral_zero, sub_zero] at h
  rw [← restrict_Ioo_eq_restrict_Ioc] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with b
    simp only [forwardDifferenceQuotient]
    ring
  · dsimp [J, V]
    ring

/-- The buffered square energy inequality from the (u_h q) test in
`lem:persistence`. The two endpoints are strictly inside the averaging slab. -/
private theorem forward_square_energy {p : Exponent} {D : Set (Space n)}
    (hn : 2 ≤ n) (hp : 2 < p.val) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c a' t h : ℝ} (ha : a < a') (hat : a' < t) (ht : t < c - h) (hh : 0 < h)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    (hB : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z)
    (q : Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (hV : ∀ b : ℝ, MemLp (fun x => averagedValue h a c u (x,b)) 2 (volume.restrict D)) :
    let V := averagedValue h a c u
    let H := averagedGradient h a c G
    let Fh := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
    (∫ x in D, (1/2 : ℝ) * q x * V (x,t)^2) +
      (∫ z, inner ℝ (Fh z) (q z.1 • H z + V z • smoothSpatialGradient q z.1)
        ∂cylinderMeasure D a' t) ≤
    ∫ x in D, (1/2 : ℝ) * q x * V (x,a')^2 := by
  dsimp only
  let V := averagedValue h a c u
  let H := averagedGradient h a c G
  let f := sourceTimeExtension a c u
  let Q := forwardDifferenceQuotient h f
  let Fh : Space n × ℝ → HilbertVec n := fun z => movingTimeAverage h
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo a' t)
  let μ := cylinderMeasure D a' t
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have h2p : (2 : ℝ≥0∞) ≤ p.q := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hf2 : MemLp f 2 (μx.prod volume) :=
    sourceTimeExtension_memLp _ (hE.value_memLp.mono_exponent h2p)
  have hQ := (Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient
    hf2 h).mono_measure (Measure.prod_mono (ν := μt) le_rfl Measure.restrict_le_self)
  have hE' := averaged_hasEnergyOn hb hE hh a' t
  have hv := hE'.value_memLp.mono_exponent h2p
  have hG := hE'.gradient_memLp
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ μx).comp_fst μt
  have hdqtop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ μx).comp_fst μt
  have hFh : MemLp Fh p.dual.q μ := by
    have h := memLp_joint_vector_average μx p.dual
      (memLp_flux_time_extension (ν := ν) (Λ := Λ) A hE.gradient_memLp) hh
    apply (h.mono_measure (Measure.prod_mono (ν := μt) le_rfl Measure.restrict_le_self)).ae_eq
    filter_upwards with z
    apply congrArg (fun F => movingTimeAverage _ F z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [hr]
  have hvq : MemLp (fun z => q z.1 * V z) 2 μ := hqtop.mul hv
  have hi : Integrable (fun z => Q z * (q z.1 * V z)) μ := hQ.integrable_mul hvq
  have hj : Integrable (fun z => inner ℝ (Fh z) (q z.1 • H z +
      V z • smoothSpatialGradient q z.1)) μ :=
    Analysis.Internal.integrable_dual_inner p hFh
      ((hqtop.smul hG).add (MemLp.smul (p := p.q) (q := ⊤) (r := p.q)
        hE'.value_memLp hdqtop))
  have hs := localAveragedTestingAt (ν := ν) (Λ := Λ) (A := A) hn hp
    D ho hb a c h u G hh (ha.trans (hat.trans ht)) hu hE.value_memLp hE.gradient_memLp
  have hs' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.le ht.le) hs
  obtain ⟨z, _, hzs⟩ := HasEnergyOn.Internal.exists_profile (h := hE') ho hb
  have hnon : ∀ᵐ z ∂μx.prod volume, 0 ≤ f z := by
    have H := (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)).mp
      (show ∀ᵐ z ∂(μx.prod volume).restrict (univ ×ˢ Ioo a c), 0 ≤ u z by
        rwa [← Measure.prod_restrict, Measure.restrict_univ])
    filter_upwards [H] with z hz
    by_cases hz' : z ∈ univ ×ˢ Ioo a c
    · simpa only [f, sourceTimeExtension, indicator_of_mem hz'] using hz hz'
    · simp [f, sourceTimeExtension, indicator_of_notMem hz']
  have hr : ∀ᵐ x ∂μx, ∀ b : ℝ, 0 ≤ V (x,b) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hnon] with x hx
    intro b
    change 0 ≤ h⁻¹ * ∫ r in Ioc 0 h, f (x,b+r)
    exact mul_nonneg (inv_nonneg.mpr hh.le) (integral_nonneg_of_ae
      (ae_restrict_of_ae ((measurePreserving_add_left volume b).quasiMeasurePreserving.ae hx)))
  have hr' : ∀ᵐ b ∂μt, ∀ᵐ x ∂μx, 0 ≤ V (x,b) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.quasiMeasurePreserving_snd (μ := μt) (ν := μx)).ae hr |>.mono
        fun z hz => hz z.1)
  have hsign : ∀ᵐ b ∂μt,
      (∫ x, Q (x,b) * (q x * V (x,b)) ∂μx) +
        (∫ x, inner ℝ (Fh (x,b)) (q x • H (x,b) + V (x,b) • smoothSpatialGradient q x) ∂μx) ≤ 0 := by
    filter_upwards [hs', hzs, hr'] with b hb' hzb hVb
    let w := cutoffElement hn hb q hq hcq hsq (z b)
    have hw : w.scalarLp =ᵐ[μx] fun x => q x * V (x,b) := by
      filter_upwards [cutoffElement_value_ae hn hb q hq hcq hsq (z b), hzb.1] with x hx hvx
      exact hx.trans (congrArg (q x * ·) hvx)
    have hwg : w.gradientLp =ᵐ[μx] fun x =>
        q x • H (x,b) + V (x,b) • smoothSpatialGradient q x := by
      filter_upwards [cutoffElement_gradient_ae hn hb q hq hcq hsq (z b), hzb.1, hzb.2]
        with x hx hvx hgx
      rw [hx, hvx, hgx]
    have hw0 : ∀ᵐ x ∂μx, 0 ≤ w.scalarLp x := by
      filter_upwards [hw, hVb] with x hx hx'
      rw [hx]
      exact mul_nonneg (hq0 x) hx'
    have h := (hb' w hw0).2.2
    change (∫ x, Q (x,b) * w.scalarLp x ∂μx) +
      (∫ x, inner ℝ (Fh (x,b)) (w.gradientLp x) ∂μx) ≤ 0 at h
    rw [integral_congr_ae (hw.mono fun _ hx => congrArg (_ * ·) hx),
      integral_congr_ae (hwg.mono fun _ hx => congrArg (inner ℝ _) hx)] at h
    exact h
  have hle := integral_nonpos_of_ae hsign
  rw [integral_add (hi.integral_prod_right) (hj.integral_prod_right),
    ← integral_prod_symm _ hi, ← integral_prod_symm _ hj] at hle
  have htime := integral_forward_square_mul_eq hf2 hh hat q hq.continuous.measurable hq0 hq1 hV hi
  change (∫ z, Q z * (q z.1 * V z) ∂μ) = _ at htime
  change (∫ z, Q z * (q z.1 * V z) ∂μ) +
    (∫ z, inner ℝ (Fh z) (q z.1 • H z + V z • smoothSpatialGradient q z.1) ∂μ) ≤ 0 at hle
  have htime' : (∫ z, Q z * (q z.1 * V z) ∂μ) =
      (∫ x in D, (1/2 : ℝ) * q x * V (x,t)^2) -
        (∫ x in D, (1/2 : ℝ) * q x * V (x,a')^2) := htime
  rw [htime'] at hle
  change (∫ x in D, (1/2 : ℝ) * q x * V (x,t)^2) +
      (∫ z, inner ℝ (Fh z) (q z.1 • H z + V z • smoothSpatialGradient q z.1) ∂μ) ≤
    (∫ x in D, (1/2 : ℝ) * q x * V (x,a')^2)
  linarith only [hle]

/-- Young absorption in the interior square estimate of `lem:persistence`,
with the coercivity and growth constants fixed before the coefficient field. -/
private theorem exists_weighted_energy_absorption (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {a t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      {η : Space n → ℝ}, (hη : ContDiff ℝ ∞ η) → HasCompactSupport η →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → MemLp u p.q (cylinderMeasure D a t) →
      MemLp G p.q (cylinderMeasure D a t) →
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      X/2 + (∫ z, inner ℝ (A z (G z)) (η z.1 ^ p.val • G z +
        u z • ((p.val * η z.1 ^ (p.val - 1)) • smoothSpatialGradient η z.1))
        ∂cylinderMeasure D a t) ≤ Y/2 →
      ENNReal.ofReal X + _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment p D a t η G ≤
        ENNReal.ofReal C * (ENNReal.ofReal Y + _root_.PParabolic.Coefficient.Propagation.cutoffError p D a t ⟨η, hη⟩ u) := by
  obtain ⟨C₀, hC₀, hYoung⟩ := exists_structural_cutoff_young_constant p hν hΛ
  let L := max 1 ν⁻¹
  let C := L * max 1 (2 * C₀)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := mul_pos hL (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro n A _ D a t u G η hη hcη hη01 hu hG X Y hX hY henergy
  let μ := cylinderMeasure D a t
  let q := fun x => η x ^ p.val
  let F := fun z => A z (G z)
  let dη := smoothSpatialGradient η
  let g := fun z : Space n × ℝ => q z.1 * ‖G z‖ ^ p.val
  let e := fun z : Space n × ℝ => ‖u z‖ ^ p.val * ‖dη z.1‖ ^ p.val
  let B := fun z : Space n × ℝ => q z.1 • G z + u z • smoothSpatialGradient q z.1
  obtain ⟨hq, hcq, _, hdq⟩ := cutoff_rpow p.one_lt.le hη hcη
  let : IsFiniteMeasure (volume.restrict (Ioo a t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ (volume.restrict D)).comp_fst _
  have htop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ (volume.restrict D)).comp_fst _
  have hF : MemLp F p.dual.q μ := memLp_flux p (ν := ν) (Λ := Λ) A
    (by rw [show μ = volume.restrict (spaceTimeCylinder D a t)
      from Measure.prod_restrict D (Ioo a t)]; exact Measure.restrict_le_self) hG
  have hBi : MemLp B p.q μ :=
    (hqtop.smul hG).add (MemLp.smul (p := p.q) (q := ⊤) (r := p.q) hu htop)
  have hpair := Analysis.Internal.integrable_dual_inner p hF hBi
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (Real.rpow_nonneg (hη01 z.1).1 _) (by positivity)
  have he0 : ∀ z, 0 ≤ e z := fun _ => by dsimp [e]; positivity
  have hiG : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] using hG.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hiU : Integrable (fun z => ‖u z‖ ^ p.val) μ := by
    simpa [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] using hu.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hgi : Integrable g μ := hiG.mul_of_top_right hqtop
  have hdηc := continuous_spatialGradient (hη.of_le (by simp))
  have hdηk := hasCompactSupport_spatialGradient hcη
  have hdηtop : MemLp (fun z : Space n × ℝ => ‖dη z.1‖ ^ p.val) ⊤ μ := by
    have hc : Continuous (fun x => ‖dη x‖ ^ p.val) :=
      (Real.continuous_rpow_const p.pos.le).comp hdηc.norm
    have hk : HasCompactSupport (fun x => ‖dη x‖ ^ p.val) := by
      apply hdηk.mono
      intro x hx
      by_contra h
      exact (Function.mem_support.mp hx) (by rw [show dη x = 0 from Function.notMem_support.mp h, norm_zero,
        Real.zero_rpow p.pos.ne'])
    exact (hc.memLp_of_hasCompactSupport hk : MemLp _ ⊤ (volume.restrict D)).comp_fst _
  have hei : Integrable e μ := hiU.mul_of_top_left hdηtop
  have hstruct : ∀ᵐ z ∂μ, ∀ ξ : HilbertVec n,
      ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ ∧ ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1) := by
    have hμ : μ ≤ volume := by
      rw [show μ = volume.restrict (spaceTimeCylinder D a t)
        from Measure.prod_restrict D (Ioo a t)]
      exact Measure.restrict_le_self
    filter_upwards [ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hz' ξ
    exact ⟨hz ξ, hz' ξ⟩
  have hpoint : ∀ᵐ z ∂μ, (ν / 2) * g z - C₀ * e z ≤ inner ℝ (F z) (B z) := by
    filter_upwards [hstruct] with z hz
    have hmain := mul_le_mul_of_nonneg_left (hz (G z)).1
      (Real.rpow_nonneg (hη01 z.1).1 p.val)
    have herror := hYoung (F z) (G z) (dη z.1) (u z) (η z.1) (hη01 z.1).1 (hz (G z)).2
    have habs := (neg_abs_le ((p.val * η z.1 ^ (p.val - 1) * u z) * inner ℝ (F z) (dη z.1)))
    dsimp only [B, g, e, q, dη]
    rw [inner_add_right, inner_smul_right, hdq, smul_smul, inner_smul_right]
    simp only [Real.norm_eq_abs] at herror ⊢
    rw [mul_comm (u z) (p.val * η z.1 ^ (p.val - 1))]
    nlinarith only [hmain, herror, habs]
  have hpairLower := integral_mono_ae ((hgi.const_mul (ν / 2)).sub (hei.const_mul C₀))
    hpair hpoint
  have hsplit := integral_sub (hgi.const_mul (ν / 2)) (hei.const_mul C₀)
  change (∫ z, (ν / 2) * g z - C₀ * e z ∂μ) ≤ _ at hpairLower
  rw [hsplit, integral_const_mul, integral_const_mul] at hpairLower
  simp_rw [← hdq] at henergy
  have henergy' : X + ν * (∫ z, g z ∂μ) ≤ Y + 2 * C₀ * (∫ z, e z ∂μ) := by
    linarith only [henergy, hpairLower]
  have hG0 := integral_nonneg (f := g) hg0 (μ := μ)
  have hE0 := integral_nonneg (f := e) he0 (μ := μ)
  have hνL : 1 ≤ L * ν := by
    calc
      1 = ν⁻¹ * ν := (inv_mul_cancel₀ hν.ne').symm
      _ ≤ L * ν := mul_le_mul_of_nonneg_right (le_max_right _ _) hν.le
  have hscaled : X + (∫ z, g z ∂μ) ≤ C * (Y + (∫ z, e z ∂μ)) := by
    calc
      _ ≤ L * (X + ν * (∫ z, g z ∂μ)) := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add (le_mul_of_one_le_left hX (le_max_left _ _))
          (le_mul_of_one_le_left hG0 hνL)
      _ ≤ L * (Y + 2 * C₀ * (∫ z, e z ∂μ)) := mul_le_mul_of_nonneg_left henergy' hL.le
      _ ≤ L * (max 1 (2 * C₀) * Y + max 1 (2 * C₀) * (∫ z, e z ∂μ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_mul_of_one_le_left hY (le_max_left _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0)) hL.le
      _ = _ := by dsimp only [C]; ring
  have hμ : μ = volume.restrict (spaceTimeCylinder D a t) := Measure.prod_restrict D (Ioo a t)
  have hgm : _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment p D a t η G = ENNReal.ofReal (∫ z, g z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    unfold _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment
    rw [← hμ]
    apply lintegral_congr
    intro z
    change _ = ENNReal.ofReal (η z.1 ^ p.val * ‖G z‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hη01 z.1).1 _),
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 z.1).1 p.pos.le, Real.enorm_eq_ofReal (hη01 z.1).1,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
  have hem : _root_.PParabolic.Coefficient.Propagation.cutoffError p D a t ⟨η, hη⟩ u = ENNReal.ofReal (∫ z, e z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hei (Eventually.of_forall he0)]
    unfold _root_.PParabolic.Coefficient.Propagation.cutoffError
    rw [← hμ]
    apply lintegral_congr
    intro z
    change ‖u z‖ₑ ^ p.val * ‖dη z.1‖ₑ ^ p.val =
      ENNReal.ofReal (‖u z‖ ^ p.val * ‖dη z.1‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm, ofReal_norm]
  rw [hgm, hem, ← ENNReal.ofReal_add hX hG0, ← ENNReal.ofReal_add hY hE0,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hscaled

/-- The good endpoints and square primitive for the fixed spatial weight in
`lem:persistence`. The good event works for every positive averaging width. -/
private theorem exists_weighted_energy_endpoints {p : Exponent} (hp : 2 < p.val)
    {D : Set (Space n)} (hb : Bornology.IsBounded D) {a c : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D a c u G) (q : Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    (∀ h b : ℝ, MemLp (fun x => averagedValue h a c u (x,b)) 2 (volume.restrict D)) ∧
    ∀ᵐ b ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,b)) 2 (volume.restrict D) ∧
      Tendsto (fun h => ∫ x in D, (1/2 : ℝ) * q x * (averagedValue h a c u (x,b)) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in D, (1/2 : ℝ) * q x * (u (x,b)) ^ 2)) := by
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo a c)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let two : Exponent := ⟨2, by norm_num⟩
  have he : two.q = 2 := by norm_num [two, Exponent.q]
  have h2p : two.q ≤ p.q := ENNReal.ofReal_le_ofReal hp.le
  have hf := hE.value_memLp.mono_exponent h2p
  obtain ⟨v, hv, hvs⟩ := Analysis.Internal.exists_lp_sections (μ := μx) (ν := μt) two u hf
  let Z := (Ioo a c).indicator v
  have hZ : MemLp Z two.q volume := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hv
  have hZs : ∀ᵐ b ∂volume, (Z b : Space n → ℝ) =ᵐ[μx] fun x => sourceTimeExtension a c u (x,b) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hvs] with b hb
    by_cases h : b ∈ Ioo a c
    · rw [show Z b = v b from indicator_of_mem h _]
      filter_upwards [hb h] with x hx
      rw [hx, sourceTimeExtension, indicator_of_mem (show (x,b) ∈ Set.univ ×ˢ Ioo a c from ⟨mem_univ _,h⟩)]
    · rw [show Z b = 0 from indicator_of_notMem h _]
      filter_upwards [Lp.coeFn_zero ℝ two.q μx] with x hx
      simp only [sourceTimeExtension, Set.mem_prod, mem_univ, true_and,h, not_false_eq_true,
        indicator_of_notMem, hx, Pi.zero_apply]
  have hId (h b : ℝ) := Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite two
    (sourceTimeExtension_memLp _ hf) hZ hZs h b
  constructor
  · intro h b
    simpa only [he, averagedValue] using (Lp.memLp (movingTimeAverage h Z b)).ae_eq (hId h b)
  filter_upwards [ae_restrict_of_ae hZs,
    ae_restrict_of_ae (Equation.Internal.LocalEnergy.Weak.Testing.ae_tendsto_movingTimeAverage_of_memLp two hZ),
    ae_restrict_mem (μ := volume) (s := Ioo a c) measurableSet_Ioo] with b hbs hbconv hbmem
  have hbu : (Z b : Space n → ℝ) =ᵐ[μx] fun x => u (x,b) := by
    filter_upwards [hbs] with x hx
    simpa [sourceTimeExtension, hbmem] using hx
  refine ⟨by simpa only [he] using (Lp.memLp (Z b)).ae_eq hbu, ?_⟩
  let E (v : Lp ℝ two.q μx) := (1/2 : ℝ) * ∫ x, q x * (v x)^2 ∂μx
  have hEcAux (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r = 2) :
      Continuous (fun v : Lp ℝ r μx => (1/2 : ℝ) * ∫ x, q x * (v x)^2 ∂μx) := by
    subst r
    exact FunctionSpaces.Internal.LocalEnergy.continuous_weightedEnergy q hq hq0 hq1
  let : Fact (1 ≤ two.q) := ⟨two.q_one_lt.le⟩
  have hEc : Continuous E := hEcAux _ he
  have hEnt (w : Lp ℝ two.q μx) {f : Space n → ℝ} (hw : (w : Space n → ℝ) =ᵐ[μx] f) :
      E w = ∫ x in D, (1/2 : ℝ) * q x * (f x)^2 := by
    dsimp only [E]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx, mul_assoc]
  have hd := (hEc.tendsto (Z b)).comp hbconv
  simpa only [Function.comp_def, averagedValue, hEnt _ hbu, hEnt _ (hId _ _)] using hd

private theorem exists_good_weighted_energy {p : Exponent} {D : Set (Space n)}
    (hn : 2 ≤ n) (hp : 2 < p.val) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    (hB : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z)
    (q : Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
      ∀ a' t, a' ∈ good → t ∈ good → a < a' → a' < t → t < c →
      MemLp (fun x => u (x,a')) 2 (volume.restrict D) ∧
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (1/2 : ℝ) * q x * (u (x,t))^2) +
        (∫ z, inner ℝ (A z (G z)) (q z.1 • G z + u z • smoothSpatialGradient q z.1)
          ∂cylinderMeasure D a' t) ≤
      ∫ x in D, (1/2 : ℝ) * q x * (u (x,a'))^2 := by
  obtain ⟨hV, hgood⟩ := exists_weighted_energy_endpoints hp hb hE q hq.continuous.measurable hq0 hq1
  let good := {t : ℝ | MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
    Tendsto (fun h => ∫ x in D, (1/2 : ℝ) * q x * averagedValue h a c u (x,t) ^ 2)
      (𝓝[>] 0) (𝓝 (∫ x in D, (1/2 : ℝ) * q x * u (x,t) ^ 2))}
  refine ⟨good, hgood, ?_⟩
  intro a' t ha' ht' ha hat ht
  obtain ⟨ha2, halim⟩ := ha'
  obtain ⟨ht2, htlim⟩ := ht'
  refine ⟨ha2, ht2, ?_⟩
  let μx := volume.restrict D
  let μ := cylinderMeasure D a' t
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have helim' : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨helim, Eventually.of_forall hepos⟩
  let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j)
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  let Hh (j : ℕ) := averagedGradient (ε j) a c G
  let Uh (j : ℕ) := averagedValue (ε j) a c u
  obtain ⟨hFm, hUt, hHt, hFt⟩ := tendsto_forwardAverages_on_cylinder ho ha.le ht.le
    (ν := ν) (Λ := Λ) (A := A) hE.value_memLp hE.gradient_memLp hepos helim
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo ha.le ht.le) le_rfl)
  have hU := hE.value_memLp.mono_measure hsub
  have hG := hE.gradient_memLp.mono_measure hsub
  have havg (j : ℕ) := averaged_hasEnergyOn hb hE (hepos j) a' t
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ μx).comp_fst _
  let dq := smoothSpatialGradient q
  have hdc := continuous_spatialGradient hq
  have hdk := hasCompactSupport_spatialGradient hcq
  have hdtop : MemLp (fun z : Space n × ℝ => dq z.1) ⊤ μ :=
    (hdc.memLp_of_hasCompactSupport hdk : MemLp dq ⊤ μx).comp_fst _
  let B (v : Space n × ℝ → ℝ) (g : Space n × ℝ → HilbertVec n) :=
    fun z : Space n × ℝ => q z.1 • g z + v z • dq z.1
  have hBm {v : Space n × ℝ → ℝ} {g : Space n × ℝ → HilbertVec n}
      (hv : MemLp v p.q μ) (hg : MemLp g p.q μ) : MemLp (B v g) p.q μ :=
    (hqtop.smul hg).add (hv.smul (q := ⊤) (r := p.q) hdtop)
  have hBt : Tendsto (fun j => eLpNorm (B (Uh j) (Hh j) - B u G) p.q μ) atTop (𝓝 0) := by
    obtain ⟨CQ, hCQ⟩ := hq.continuous.norm.bddAbove_range_of_hasCompactSupport hcq.norm
    obtain ⟨CD, hCD⟩ := hdc.norm.bddAbove_range_of_hasCompactSupport hdk.norm
    have h₁ := Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul
      (C := CQ) (f := fun j z => q z.1 • (Hh j z - G z)) hHt
      (Eventually.of_forall fun j => Eventually.of_forall fun z => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCQ (mem_range_self _)) (norm_nonneg _))
      (Eventually.of_forall fun j => hqtop.aestronglyMeasurable.smul
        (((havg j).gradient_memLp).sub hG).aestronglyMeasurable)
    have h₂ := Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul
      (C := CD) (f := fun j z => (Uh j z - u z) • dq z.1) hUt
      (Eventually.of_forall fun j => Eventually.of_forall fun z => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCD (mem_range_self _)) (norm_nonneg _))
      (Eventually.of_forall fun j => (((havg j).value_memLp).sub hU).aestronglyMeasurable.smul
        hdtop.aestronglyMeasurable)
    apply (Analysis.Internal.tendsto_eLpNorm_add_zero p.q_one_lt.le
      (fun j => hqtop.aestronglyMeasurable.smul (((havg j).gradient_memLp).sub hG).aestronglyMeasurable)
      (fun j => (((havg j).value_memLp).sub hU).aestronglyMeasurable.smul hdtop.aestronglyMeasurable)
      h₁ h₂).congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards with z
    dsimp [B]
    rw [smul_sub, sub_smul]
    abel
  have hpair := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p
    ((_root_.PParabolic.Coefficient.Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub) (hBm hU hG)
    hFm (fun j => hBm (havg j).value_memLp (havg j).gradient_memLp) hFt hBt
  apply le_of_tendsto_of_tendsto ((htlim.comp helim').add hpair) (halim.comp helim')
  filter_upwards [helim.eventually (gt_mem_nhds (sub_pos.mpr ht))] with j hj
  have h := forward_square_energy hn hp ho hb ha hat (by linarith : t < c - ε j)
    (hepos j) (ν := ν) (Λ := Λ) hu hE hB q hq hcq hsq hq0 hq1 (hV (ε j))
  exact h

/-- The buffered cutoff estimate for `lem:persistence`, with one common
full-measure set for the lower and upper endpoints. -/
private theorem exists_interior_energy_at_nonnegative (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (D : Set (Space n)) (a c : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
        IsOpen D → Bornology.IsBounded D → a < c →
        _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G →
        Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), 0 ≤ u z) →
        (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
          ∀ a' t, a' ∈ good → t ∈ good → a < a' → a' < t → t < c →
            _root_.PParabolic.Coefficient.Propagation.weightedSliceMoment p D η u t + _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment p D a' t η G ≤
              ENNReal.ofReal C * (_root_.PParabolic.Coefficient.Propagation.weightedSliceMoment p D η u a' + _root_.PParabolic.Coefficient.Propagation.cutoffError p D a' t ⟨η, hη⟩ u) := by
  obtain ⟨C, hC, hAbsorb⟩ := exists_weighted_energy_absorption p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ D a c u G η ho hb _ hu hE hB hη hcη hsη hη01
  let q := fun x => η x ^ p.val
  obtain ⟨hq, hcq, hqs, hdq⟩ := cutoff_rpow p.one_lt.le hη hcη
  have hq0 (x : Space n) : 0 ≤ q x := Real.rpow_nonneg (hη01 x).1 _
  have hq1 (x : Space n) : q x ≤ 1 := Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le
  have hB' : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hB
  obtain ⟨good, hgood, hest⟩ :=
    exists_good_weighted_energy hn hp ho hb (ν := ν) (Λ := Λ) hu hE hB' q hq hcq
      (hqs.trans hsη) hq0 hq1
  refine ⟨good, hgood, ?_⟩
  intro a' t ha' ht' ha hat ht
  obtain ⟨ha2, ht2, hab⟩ := hest a' t ha' ht' ha hat ht
  let X (t : ℝ) := ∫ x in D, q x * (u (x,t))^2
  have hX0 (t : ℝ) : 0 ≤ X t := integral_nonneg fun x => mul_nonneg (hq0 x) (sq_nonneg _)
  have heq (b : ℝ) (hb : MemLp (fun x => u (x,b)) 2 (volume.restrict D)) :
      _root_.PParabolic.Coefficient.Propagation.weightedSliceMoment p D η u b = ENNReal.ofReal (X b) := by
    have hi : Integrable (fun x => q x * (u (x,b))^2) (volume.restrict D) := by
      have hi := FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square q hq.continuous.measurable
        hq0 hq1 (hb.toLp _)
      apply hi.congr
      filter_upwards [hb.coeFn_toLp] with x hx
      rw [hx]
    dsimp only [X]
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg (hq0 x) (sq_nonneg _))]
    apply lintegral_congr
    intro x
    have hsquare : ‖u (x,b)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((u (x,b))^2) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    rw [hsquare, ENNReal.ofReal_mul (hq0 x), Real.enorm_eq_ofReal (hη01 x).1,
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 p.pos.le, mul_comm]

  rw [heq a' ha2, heq t ht2]
  have hμ : cylinderMeasure D a' t ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo ha.le ht.le) le_rfl)
  apply hAbsorb A hη hcη hη01 (hE.value_memLp.mono_measure hμ)
    (hE.gradient_memLp.mono_measure hμ) (X t) (X a') (hX0 _) (hX0 _)
  have hHalf (b : ℝ) : (∫ x in D, (1/2 : ℝ) * q x * (u (x,b))^2) = X b / 2 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    change (1/2 : ℝ) * X b = X b / 2
    ring
  rw [hHalf, hHalf] at hab
  dsimp only [q] at hab
  simp_rw [hdq] at hab
  exact hab


/-- A good startup time can be chosen by the mean square on the initial collar. -/
private theorem exists_small_weighted_start {D : Set (Space n)} {a d c : ℝ} (had : a < d)
    (hdc : d < c) {u : Space n × ℝ → ℝ} {η : Space n → ℝ}
    (hη : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (p : Exponent)
    (hu : AEStronglyMeasurable u (cylinderMeasure D a c)) {S : Set ℝ}
    (hS : ∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ S) :
    ∃ b ∈ S, b ∈ Ioo a d ∧
      _root_.PParabolic.Coefficient.Propagation.weightedSliceMoment p D η u b ≤
        (ENNReal.ofReal (d-a))⁻¹ * ∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂cylinderMeasure D a c := by
  let μ := volume.restrict (Ioo a d)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμ : μ ≠ 0 := by
    intro hz
    have hz' : volume (Ioo a d) = 0 := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
    exact (sub_pos.mpr had).not_ge hz'
  have hsub : cylinderMeasure D a d ≤ cylinderMeasure D a c := Measure.prod_mono le_rfl
    (Measure.restrict_mono (Ioo_subset_Ioo_right hdc.le) le_rfl)
  let F : Space n × ℝ → ℝ≥0∞ := fun z => ‖u z‖ₑ ^ (2 : ℝ) * ‖η z.1‖ₑ ^ p.val
  have hm : AEMeasurable F (cylinderMeasure D a d) :=
    ((hu.mono_measure hsub).enorm.pow_const _).mul
      ((hη.comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
  have hslice : AEMeasurable (_root_.PParabolic.Coefficient.Propagation.weightedSliceMoment p D η u) μ :=
    hm.lintegral_prod_left
  let bad := (S ∩ Ioo a d)ᶜ
  have hbad : μ bad = 0 := by
    apply (ae_iff (p := fun t => t ∈ S ∩ Ioo a d)).mp
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hdc.le) le_rfl) hS,
      ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo a d)] with t ht ht'
    exact ⟨ht, ht'⟩
  obtain ⟨b, hb, hmean⟩ := exists_notMem_null_le_laverage hμ hslice hbad
  have hb' : b ∈ S ∩ Ioo a d := not_not.mp hb
  refine ⟨b, hb'.1, hb'.2, hmean.trans ?_⟩
  have hvol : μ univ = ENNReal.ofReal (d-a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [laverage, hvol, lintegral_smul_measure, smul_eq_mul]
  apply mul_le_mul' le_rfl
  change (∫⁻ t, (∫⁻ x in D, F (x,t)) ∂μ) ≤ _
  rw [← lintegral_prod_symm F hm]
  apply (lintegral_mono ?_).trans (lintegral_mono' hsub le_rfl)
  intro z
  apply mul_le_of_le_one_right'
  rw [Real.enorm_eq_ofReal (hη01 z.1).1]
  exact ENNReal.rpow_le_one
    ((ENNReal.ofReal_le_ofReal (hη01 z.1).2).trans_eq ENNReal.ofReal_one) p.pos.le

/-- Select the startup time using the L² moment and carry the bound to the open top. -/
private theorem exists_upper_window_energy (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (a d c : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (η : Space n → ℝ) (hη : ContDiff ℝ ∞ η),
      IsOpen D → Bornology.IsBounded D → a < d → d < c →
      _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G → HasEnergyOn p D a c u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), 0 ≤ u z) →
      HasCompactSupport η → tsupport η ⊆ D → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      let B := ENNReal.ofReal C *
        ((ENNReal.ofReal (d-a))⁻¹ * (∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂cylinderMeasure D a c) +
         _root_.PParabolic.Coefficient.Propagation.cutoffError p D a c ⟨η, hη⟩ u)
      essSup (_root_.PParabolic.Coefficient.Propagation.weightedSliceMoment p D η u) (volume.restrict (Ioo d c)) ≤ B ∧
        _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment p D d c η G ≤ B := by
  obtain ⟨C, hC, hCE⟩ := exists_interior_energy_at_nonnegative n hn p hp hν hΛ
  refine ⟨C,hC,?_⟩
  intro A _ D a d c u G η hη ho hb had hdc hu hE hnon hcη hsη hη01 B
  obtain ⟨good,hgood,hest⟩ := hCE A D a c u G η ho hb (had.trans hdc) hu hE hnon hη hcη hsη hη01
  obtain ⟨b,hbG,hb,hbsmall⟩ := exists_small_weighted_start had hdc hη.continuous hη01 p
    hE.value_memLp.aestronglyMeasurable hgood
  have hwindow := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left had.le) hgood
  have hstep (t : ℝ) (ht : t ∈ Ioo d c) (htG : t ∈ good) :
      _root_.PParabolic.Coefficient.Propagation.weightedSliceMoment p D η u t + _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment p D b t η G ≤ B := by
    apply (hest b t hbG htG hb.1 (hb.2.trans ht.1) ht.2).trans
    apply mul_le_mul' le_rfl
    exact add_le_add hbsmall (lintegral_mono_set
      (Set.prod_mono subset_rfl (Ioo_subset_Ioo hb.1.le ht.2.le)))
  constructor
  · apply essSup_le_of_ae_le B
    filter_upwards [hwindow, ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo d c)]
      with t htG ht
    exact le_self_add.trans (hstep t ht htG)
  · have hg (e : ℝ) (he : e < c) : _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment p D d e η G ≤ B := by
      let S := Ioo (max d e) c
      have hvol : volume S ≠ 0 := by
        dsimp [S]
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hdc he))).ne'
      have hS : S ⊆ Ioo d c := Ioo_subset_Ioo_left (le_max_left _ _)
      have : NeBot (ae (volume.restrict S)) := ae_neBot.2 (fun h => hvol (Measure.restrict_eq_zero.mp h))
      obtain ⟨t, htG, ht⟩ := ((ae_restrict_of_ae_restrict_of_subset hS hwindow).and
        (ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioo)).exists
      exact (lintegral_mono_set (Set.prod_mono subset_rfl
        (Ioo_subset_Ioo hb.2.le ((le_max_right d e).trans ht.1.le)))).trans
        (le_add_self.trans (hstep t (hS ht) htG))
    let t (j : ℕ) := c - 1 / ((j : ℝ) + 1)
    have htt : Tendsto t atTop (𝓝 c) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hlt (j : ℕ) : t j < c := sub_lt_self _ (by positivity)
    have htmono : Monotone t := by
      intro i j hij
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hij)) _
    have hU : (⋃ j : ℕ, D ×ˢ Ioo d (t j)) = D ×ˢ Ioo d c := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        exact ⟨hj.1,hj.2.1,hj.2.2.trans (hlt j)⟩
      · intro hz
        obtain ⟨j,hj⟩ := (htt.eventually (lt_mem_nhds hz.2.2)).exists
        exact mem_iUnion.mpr ⟨j,hz.1,hz.2.1,hj⟩
    unfold _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment
    change (∫⁻ z in D ×ˢ Ioo d c, _) ≤ B
    rw [← hU, setLIntegral_iUnion_of_directed _
      (fun i j => ⟨max i j,
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (htmono (le_max_left _ _))),
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (htmono (le_max_right _ _)))⟩)]
    exact iSup_le fun j => hg (t j) (hlt j)

private theorem enorm_cutoff_gradient_rpow_le {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {e u : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (G Dη : HilbertVec n) :
    ‖e ^ (p.val / 2) • G + (u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ ^ p.val ≤
      ((2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((p.val / 2) ^ p.val))) *
        (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + ‖u‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
  let P := (2 : ℝ≥0∞) ^ (p.val - 1)
  let C := ENNReal.ofReal ((p.val / 2) ^ p.val)
  have e₁ : ‖e‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal he]
    simpa using ENNReal.ofReal_le_ofReal he₁
  have pow_eq (a : ℝ) (ha : 0 ≤ a) : ‖e ^ a‖ₑ = ‖e‖ₑ ^ a := by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg he _), Real.enorm_eq_ofReal he,
      ENNReal.ofReal_rpow_of_nonneg he ha]
  have hmain : ‖e ^ (p.val / 2) • G‖ₑ ^ p.val ≤ ‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val := by
    rw [enorm_smul, pow_eq _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ← ENNReal.rpow_mul]
    exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge e₁
      (le_mul_of_one_le_left p.pos.le (by linarith))) le_rfl
  have herr : ‖(u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ ^ p.val ≤
      C * (‖u‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
    have hcoeff : ‖p.val / 2‖ₑ ^ p.val = C := by
      rw [Real.enorm_eq_ofReal (by positivity : 0 ≤ p.val / 2)]
      exact ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ p.val / 2) p.pos.le
    rw [enorm_smul, enorm_mul, enorm_mul, pow_eq _ (by linarith),
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, hcoeff, ← ENNReal.rpow_mul]
    have hpow : ‖e‖ₑ ^ ((p.val / 2 - 1) * p.val) ≤ 1 := by
      rw [← ENNReal.one_rpow ((p.val / 2 - 1) * p.val)]
      exact ENNReal.rpow_le_rpow e₁ (mul_nonneg (by linarith) p.pos.le)
    calc
      _ ≤ ‖u‖ₑ ^ p.val * (C * 1) * ‖Dη‖ₑ ^ p.val :=
        mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hpow)) le_rfl
      _ = _ := by rw [mul_one]; ac_rfl
  calc
    _ ≤ (‖e ^ (p.val / 2) • G‖ₑ + ‖(u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ) ^ p.val :=
      ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le
    _ ≤ P * (‖e ^ (p.val / 2) • G‖ₑ ^ p.val +
        ‖(u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ ^ p.val) := by
      simpa only [P, mul_add] using ENNReal.rpow_add_le_mul_rpow_add_rpow
        ‖e ^ (p.val / 2) • G‖ₑ ‖(u * (p.val / 2 * e ^ (p.val / 2 - 1))) • Dη‖ₑ p.one_lt.le
    _ ≤ P * (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + C * (‖u‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val)) :=
      mul_le_mul' le_rfl (add_le_add hmain herr)
    _ ≤ _ := by
      change P * (_ + _) ≤ (P * (1 + C)) * (_ + _)
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      rw [mul_add]
      exact add_le_add (by exact le_mul_of_one_le_left' (le_self_add (a := 1)))
        (mul_le_mul' le_add_self le_rfl)


open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffPair cutoffPair_mem_zeroTrace cutoffPair_value_ae cutoffPair_gradient_ae)


/-- Both moment gains use the same local energy: a slice L¹ budget for the
mass estimate or the slice L² budget derived by the square test. -/
private theorem exists_upper_parabolic_gain (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (x : Space n) (r R a d c : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      0 < r → r < R → R ≤ 2 → a < d → d < c →
      _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x R) a c) u G →
      HasEnergyOn p (quantitativePhysicalBall x R) a c u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x R) a c), 0 ≤ u z) →
      let X := (ENNReal.ofReal (d-a))⁻¹ *
        (∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂cylinderMeasure (quantitativePhysicalBall x R) a c) +
        ENNReal.ofReal ((R-r)^(-p.val)) * moment p.val (spaceTimeCylinder (quantitativePhysicalBall x R) a c) u
      (∀ M : ℝ≥0∞, M ≠ ⊤ →
        essSup (fun t => ∫⁻ y in quantitativePhysicalBall x R, ‖u (y,t)‖ₑ) (volume.restrict (Ioo d c)) ≤ M →
        moment (p.val + theta n p) (spaceTimeCylinder (quantitativePhysicalBall x r) d c) u ≤
          C * M ^ (theta n p) * X) ∧
      moment (p.val + 2 * theta n p) (spaceTimeCylinder (quantitativePhysicalBall x r) d c) u ≤ C * X ^ (1+theta n p) := by
  obtain ⟨CE,hCE,henergy⟩ := exists_upper_window_energy n hn p hp hν hΛ
  obtain ⟨CK,hCK,hcut⟩ := exists_nested_ball_cutoffs
  obtain ⟨CS,hCS,hSob⟩ := FunctionSpaces.Internal.exists_moser_parabolic_sobolev_constant hn p
  let BP : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((p.val / 2) ^ p.val))
  let BF := max 1 (ENNReal.ofReal (CK ^ p.val))
  let W := (ENNReal.ofReal CE + 1) * BF
  let P := BP * W
  let S := (CS : ℝ≥0∞) * P
  have hθ : 0 ≤ theta n p := (Regularity.Internal.LocalEnergy.Upper.Degenerate.theta_pos hn p).le
  have hW : W ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)
    (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top).ne
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hW
  have hS : S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hP
  refine ⟨S + S * W^(theta n p), ENNReal.add_ne_top.mpr
    ⟨hS, ENNReal.mul_ne_top hS (ENNReal.rpow_ne_top_of_nonneg hθ hW)⟩, ?_⟩
  intro A _ x r R a d c u G hr hrR hR had hdc hu hE hnon X
  let D := quantitativePhysicalBall x R
  let σ := volume.restrict (Ioo d c)
  let μ := cylinderMeasure D d c
  have ho : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _
  obtain ⟨η,hη,hcη,hsη,hη01,hη1,hdη⟩ := hcut x hr hrR
  let q := fun y => η y ^ (p.val/2)
  obtain ⟨hq,hcq,hsq,hdq⟩ := cutoff_rpow (by linarith : 1 ≤ p.val/2) hη hcη
  let f : Space n × ℝ → ℝ := fun z => q z.1 * u z
  let g : Space n × ℝ → HilbertVec n := fun z => q z.1 • G z + u z • smoothSpatialGradient q z.1
  let Z := _root_.PParabolic.Coefficient.Propagation.cutoffError p D a c ⟨η,hη⟩ u
  let Y := (ENNReal.ofReal (d-a))⁻¹ *
    (∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂cylinderMeasure D a c)
  have hμ : μ = volume.restrict (spaceTimeCylinder D d c) := Measure.prod_restrict _ _
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_left had.le) le_rfl)
  have hE' := HasEnergyOn.Internal.restrict hE (U := D) subset_rfl (Ioo_subset_Ioo_left had.le)
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hfm : AEStronglyMeasurable f μ :=
    ((hq.continuous.comp continuous_fst).aestronglyMeasurable).mul hUm.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ :=
    ((hq.continuous.comp continuous_fst).aestronglyMeasurable.smul hGm.aestronglyMeasurable).add
      (hUm.aestronglyMeasurable.smul (((continuous_spatialGradient hq).comp continuous_fst).aestronglyMeasurable))
  have hZm : Z ≤ BF * ENNReal.ofReal ((R-r)^(-p.val)) *
      moment p.val (spaceTimeCylinder D a c) u := by
    have hg : ENNReal.ofReal (CK/(R-r)) ^ p.val =
        ENNReal.ofReal (CK^p.val) * ENNReal.ofReal ((R-r)^(-p.val)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) p.pos.le,
        Real.div_rpow hCK.le (sub_nonneg.mpr hrR.le), Real.rpow_neg (sub_nonneg.mpr hrR.le),
        div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    let μ₀ := volume.restrict (spaceTimeCylinder D a c)
    have hμ₀ : cylinderMeasure D a c = μ₀ := Measure.prod_restrict _ _
    change (∫⁻ z, ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ∂μ₀) ≤ _
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (CK/(R-r)) ^ p.val * ‖u z‖ₑ ^ p.val ∂μ₀ := by
        apply lintegral_mono
        intro z
        change ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ≤
          ENNReal.ofReal (CK/(R-r)) ^ p.val * ‖u z‖ₑ ^ p.val
        exact (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
          ((ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hdη z.1))) p.pos.le)).trans_eq (mul_comm _ _)
      _ ≤ _ := by
        rw [lintegral_const_mul'' _ ((hμ₀ ▸ hE.value_memLp.aestronglyMeasurable).enorm.pow_const _), hg]
        exact mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) le_rfl
  have hYZ : Y + Z ≤ BF * X := by
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left' (le_max_left _ _)) ?_
    rw [← mul_assoc]
    exact hZm
  obtain ⟨hH,hJ⟩ := henergy A D a d c u G η hη ho hb had hdc hu hE hnon hcη hsη hη01
  have hJ' : _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment p D d c η G + _root_.PParabolic.Coefficient.Propagation.cutoffError p D d c ⟨η,hη⟩ u ≤ W * X := by
    calc
      _ ≤ ENNReal.ofReal CE * (Y+Z) + Z :=
        add_le_add hJ (lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left had.le)))
      _ ≤ (ENNReal.ofReal CE+1) * (Y+Z) := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl le_add_self
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl hYZ
  have hgf : (∫⁻ z, ‖g z‖ₑ ^ p.val ∂μ) ≤ P * X := by
    let J : Space n × ℝ → ℝ≥0∞ := fun z => ‖η z.1‖ₑ ^ p.val * ‖G z‖ₑ ^ p.val
    let E : Space n × ℝ → ℝ≥0∞ := fun z => ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val
    have hj : AEMeasurable J μ :=
      ((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm.pow_const _).mul
        (hGm.aestronglyMeasurable.enorm.pow_const _)
    have he : AEMeasurable E μ := (hUm.aestronglyMeasurable.enorm.pow_const _).mul
      (((continuous_spatialGradient (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    calc
      _ ≤ ∫⁻ z, BP * (J z + E z) ∂μ := by
        apply lintegral_mono
        intro z
        dsimp only [g, J, E, q, BP]
        rw [hdq, smul_smul]
        exact enorm_cutoff_gradient_rpow_le p hp (hη01 _).1 (hη01 _).2 _ _
      _ ≤ _ := by
        change (∫⁻ z, BP * (J + E) z ∂μ) ≤ (BP*W)*X
        rw [lintegral_const_mul'' _ (hj.add he)]
        change BP * (∫⁻ z, J z + E z ∂μ) ≤ _
        rw [lintegral_add_left' hj]
        have hJE : (∫⁻ z, J z ∂μ) + (∫⁻ z, E z ∂μ) ≤ W*X := by
          simpa only [hμ, J, E, _root_.PParabolic.Coefficient.Propagation.weightedGradientMoment, _root_.PParabolic.Coefficient.Propagation.cutoffError] using hJ'
        exact (mul_le_mul' (show BP ≤ BP from le_rfl) hJE).trans_eq (mul_assoc BP W X).symm
  obtain ⟨prof,_,hprof⟩ := HasEnergyOn.Internal.exists_profile (h := hE') ho hb
  have hslice : ∀ᵐ t ∂σ, ∃ w : W10pFunction D p.q,
      (fun y => f (y,t)) =ᵐ[volume.restrict D] w.toFun ∧
      (fun y => g (y,t)) =ᵐ[volume.restrict D] fun y => HilbertVec.ofVec (w.grad y) := by
    filter_upwards [hprof] with t ht
    obtain ⟨w, hw, hwg⟩ := cutoffPair_mem_zeroTrace (prof t) q hq hcq (hsq.trans hsη)
    refine ⟨w, ?_, ?_⟩
    · apply EventuallyEq.trans _ hw
      filter_upwards [ht.1, cutoffPair_value_ae (prof t) q hq hcq] with y hy hy'
      rw [hy', hy]
    · filter_upwards [ht.1, ht.2, cutoffPair_gradient_ae (prof t) q hq hcq, hwg] with y hy hyg hgrad hwx
      dsimp only [g, Prod.fst]
      rw [← hy, ← hyg, ← hgrad]
      exact hwx
  have hSob' (δ : ℝ) (hδ : 0 < δ) (M : ℝ≥0∞) (hM : M ≠ ⊤)
      (hm : essSup (fun t => ∫⁻ y in D, ‖f (y,t)‖ₑ ^ δ) σ ≤ M) :
      moment (p.val + δ * theta n p) (spaceTimeCylinder (quantitativePhysicalBall x r) d c) u ≤ S * M ^ (theta n p) * X := by
    have hf : moment (p.val + δ * theta n p) (spaceTimeCylinder (quantitativePhysicalBall x r) d c) u =
        ∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall x r) d c, ‖f z‖ₑ ^ (p.val + δ * theta n p) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x r).prod isOpen_Ioo).measurableSet] with z hz
      simp only [f, q, hη1 _ hz.1, Real.one_rpow, one_mul]
    rw [hf]
    apply (lintegral_mono_set (Set.prod_mono (quantitativePhysicalBall_mono x hrR.le) subset_rfl)).trans
    change (∫⁻ z in spaceTimeCylinder D d c, ‖f z‖ₑ ^ (p.val + δ * theta n p)) ≤ _
    rw [← hμ]
    change (∫⁻ z, ‖f z‖ₑ ^ (p.val + δ * theta n p) ∂(volume.restrict D).prod σ) ≤ _
    rw [lintegral_prod_symm _ (hfm.enorm.pow_const _)]
    have hs := hSob x R (hr.trans hrR) hR δ hδ σ (fun t y => f (y,t)) (fun t y => g (y,t))
      hslice (ne_top_of_le_ne_top hM hm)
    rw [← lintegral_prod_symm _ (hgm.enorm.pow_const _)] at hs
    apply hs.trans
    have hh := mul_le_mul' (mul_le_mul' (show (CS : ℝ≥0∞) ≤ CS from le_rfl) (ENNReal.rpow_le_rpow hm hθ)) hgf
    exact hh.trans_eq (by dsimp only [S]; ac_rfl)
  constructor
  · intro M hM hm
    have hle : essSup (fun t => ∫⁻ y in D, ‖f (y,t)‖ₑ ^ (1 : ℝ)) σ ≤ M := by
      apply le_trans _ hm
      refine essSup_mono_ae ?_ (by isBoundedDefault) (by isBoundedDefault)
      apply Eventually.of_forall
      intro t
      simp_rw [ENNReal.rpow_one]
      apply lintegral_mono
      intro y
      change ‖q y * u (y,t)‖ₑ ≤ _
      rw [enorm_mul]
      apply mul_le_of_le_one_left'
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hη01 y).1 _)]
      simpa using ENNReal.ofReal_le_ofReal
        (Real.rpow_le_one (hη01 y).1 (hη01 y).2 (by positivity : 0 ≤ p.val/2))
    exact (by simpa only [one_mul] using hSob' 1 one_pos M hM hle :
      moment (p.val + theta n p) (spaceTimeCylinder (quantitativePhysicalBall x r) d c) u ≤ S * M^(theta n p) * X).trans
        (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl)
  · by_cases hX : X = ⊤
    · have hpos : S + S * W^(theta n p) ≠ 0 := by
        have hSP : 0 < S := by dsimp [S,P,BP,W,BF]; positivity
        exact (hSP.trans_le le_self_add).ne'
      rw [hX, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top hpos]
      exact le_top
    have hle : essSup (fun t => ∫⁻ y in D, ‖f (y,t)‖ₑ ^ (2 : ℝ)) σ ≤ W * X := by
      have hbudget : ENNReal.ofReal CE * (Y+Z) ≤ W*X := by
        dsimp only [W]
        rw [mul_assoc]
        exact mul_le_mul' le_self_add hYZ
      apply le_trans _ hbudget
      apply le_trans _ hH
      refine essSup_mono_ae ?_ (by isBoundedDefault) (by isBoundedDefault)
      apply Eventually.of_forall
      intro t
      apply lintegral_mono
      intro y
      change ‖η y ^ (p.val / 2) * u (y,t)‖ₑ ^ (2 : ℝ) ≤
        ‖u (y,t)‖ₑ ^ (2 : ℝ) * ‖η y‖ₑ ^ p.val
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        Real.enorm_eq_ofReal (Real.rpow_nonneg (hη01 y).1 _),
        ← ENNReal.ofReal_rpow_of_nonneg (hη01 y).1 (by positivity),
        ← ENNReal.rpow_mul, div_mul_cancel₀ _ (by norm_num),
        ← Real.enorm_eq_ofReal (hη01 y).1, mul_comm]
    apply (hSob' 2 (by norm_num) (W * X) (ENNReal.mul_ne_top hW hX) hle).trans
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθ, ENNReal.rpow_one]
    calc
      _ = S * W^(theta n p) * (X * X^(theta n p)) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_add_self le_rfl

private def unitWindow (n : ℕ) (s : ℝ) :=
  spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (1+s)) ((1-s)/2) 1

private theorem unit_window_mono {n : ℕ} {r s : ℝ} (hrs : r ≤ s) :
    unitWindow n r ⊆ unitWindow n s :=
  Set.prod_mono (quantitativePhysicalBall_mono _ (by linarith))
    (Ioo_subset_Ioo_left (by linarith))

private theorem moment_ge_two_on_unit_window {n : ℕ} {p : Exponent} (hp : 2 < p.val)
    {s : ℝ} {u : Space n × ℝ → ℝ} (h : ∀ᵐ z ∂volume.restrict (unitWindow n s), 1 ≤ u z) :
    moment 2 (unitWindow n s) u ≤ moment p.val (unitWindow n s) u := by
  apply lintegral_mono_ae
  filter_upwards [h] with z hz
  have hn : (1 : ℝ≥0∞) ≤ ‖u z‖ₑ := by
    rw [Real.enorm_eq_ofReal (zero_le_one.trans hz), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hz
  exact ENNReal.rpow_le_rpow_of_exponent_le hn hp.le

private theorem moment_finite {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} (h : MemLp u p.q (volume.restrict U)) :
    moment p.val U u ≠ ⊤ := by
  have h' := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := p.q)
    (ENNReal.ofReal_ne_zero_iff.mpr p.pos) ENNReal.ofReal_ne_top h.eLpNorm_lt_top
  simpa only [moment, Exponent.q_toReal] using h'.ne

/-- The buffered unit-cylinder mass estimate via Sobolev gain and radius absorption. -/
private theorem exists_normalized_upper_mass_moment (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (unitWindow n 1) u G →
      HasEnergyOn p (quantitativePhysicalBall 0 2) 0 1 u G →
      (∀ᵐ z ∂volume.restrict (unitWindow n 1), 1 ≤ u z) →
      ∀ M : ℝ, 0 ≤ M →
      essSup (fun t => ∫⁻ y in quantitativePhysicalBall (0 : Space n) 2, ‖u (y,t)‖ₑ)
        (volume.restrict (Ioo 0 1)) ≤ ENNReal.ofReal M →
      moment p.val (unitWindow n (1/2)) u ≤ ENNReal.ofReal (C * M ^ p.val) := by
  obtain ⟨K,hK, hgain⟩ := exists_upper_parabolic_gain n hn p hp hν hΛ
  let V := (volume (unitWindow n 1)).toReal+1
  let θ₀ := theta n p
  let α := p.val/(p.val+θ₀)
  have hθ : 0 < θ₀ := Regularity.Internal.LocalEnergy.Upper.Degenerate.theta_pos hn p
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hV : 0 < V := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let W := V^(1-α)
  have hW : 0 < W := Real.rpow_pos_of_pos hV _
  obtain ⟨D,hD,hAbs⟩ :=
    Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_gain_absorption_constant p.pos hθ
      (show 0 < 3*(K.toReal+1) by positivity) hW
  let b := p.val^2/θ₀
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨l,hl₀,hl₁,hl⟩ :=
    Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) hb
  let C := D*(1/2:ℝ)^(-b)*(1-l)^(-b)/(1-(1/2:ℝ)*l^(-b))
  have hC : 0 < C := div_pos
    (mul_pos (mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (sub_pos.mpr hl₁) _)) (sub_pos.mpr hl)
  refine ⟨C,hC,?_⟩
  intro A _ u G hu hE hnon M hM hmass
  let F (s : ℝ) := moment p.val (unitWindow n s) u
  let Q₀ := unitWindow n 1
  have hQ₀ : Q₀ = spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 2) 0 1 := by
    norm_num [Q₀,unitWindow]
  have hE₀ : MemLp u p.q (volume.restrict Q₀) := by
    rw [hQ₀, ← (show cylinderMeasure (quantitativePhysicalBall (0 : Space n) 2) 0 1 =
      volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 2) 0 1) from Measure.prod_restrict _ _)]
    exact hE.value_memLp
  have hF (s : ℝ) (hs : s ≤ 1) : F s ≠ ⊤ :=
    moment_finite (hE₀.mono_measure (Measure.restrict_mono (unit_window_mono hs) le_rfl))
  have hbounded : ∀ s ∈ Ico (1/2:ℝ) 1, (F s).toReal ≤ (F 1).toReal := fun s hs =>
    ENNReal.toReal_mono (hF 1 le_rfl) (lintegral_mono_set (unit_window_mono hs.2.le))
  have hstep (r s : ℝ) (hr : (1/2:ℝ) ≤ r) (hrs : r < s) (hs : s < 1) :
      (F r).toReal ≤ (1/2:ℝ) * (F s).toReal + (D * M ^ p.val) * (s-r)^(-b) := by
    have hr1 := hrs.le.trans hs.le
    have hdiff : 0 < s-r := sub_pos.mpr hrs
    have hr0 : 0 < 1+r := by linarith
    have hρ : 0 < (1-r)/2 := by linarith
    have hμs : cylinderMeasure (quantitativePhysicalBall (0 : Space n) (1+s)) ((1-s)/2) 1 =
        volume.restrict (unitWindow n s) := Measure.prod_restrict _ _
    have hE' := HasEnergyOn.Internal.restrict hE
      (quantitativePhysicalBall_mono (0 : Space n) (show 1+s ≤ 2 by linarith))
      (show Ioo ((1-s)/2) 1 ⊆ Ioo (0:ℝ) 1 from Ioo_subset_Ioo_left (by linarith))
    have hu' := hu.restrict
      ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) (1+s)).prod isOpen_Ioo)
      (unit_window_mono hs.le)
    have hnon' : ∀ᵐ z ∂volume.restrict (unitWindow n s), 1 ≤ u z := ae_mono (Measure.restrict_mono (unit_window_mono hs.le) le_rfl) hnon
    have hg := (hgain A 0 (1+r) (1+s) ((1-s)/2) ((1-r)/2) 1 u G
      hr0 (by linarith) (by linarith) (by linarith) (by linarith) hu' hE'
      (hnon'.mono fun _ hz => zero_le_one.trans hz)).1
      (ENNReal.ofReal M) ENNReal.ofReal_ne_top
    have hmass' : essSup (fun t => ∫⁻ y in quantitativePhysicalBall (0 : Space n) (1+s), ‖u (y,t)‖ₑ)
        (volume.restrict (Ioo ((1-r)/2) 1)) ≤ ENNReal.ofReal M := by
      apply essSup_le_of_ae_le _
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hρ.le) le_rfl)
        (ae_le_essSup (f := fun t => ∫⁻ y in quantitativePhysicalBall (0 : Space n) 2, ‖u (y,t)‖ₑ))] with t ht
      exact (lintegral_mono_set (quantitativePhysicalBall_mono _ (by linarith))).trans (ht.trans hmass)
    specialize hg hmass'
    change moment (p.val+θ₀) (unitWindow n r) u ≤ K * ENNReal.ofReal M^θ₀ * _ at hg
    have hpower : (s-r)⁻¹ ≤ (s-r)^(-p.val) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hdiff (by linarith) (by linarith)
    have hX :
        (ENNReal.ofReal ((1-r)/2-(1-s)/2))⁻¹ *
          (∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂cylinderMeasure (quantitativePhysicalBall (0 : Space n) (1+s)) ((1-s)/2) 1) +
          ENNReal.ofReal ((1+s-(1+r))^(-p.val)) * F s ≤
        ENNReal.ofReal 3 * ENNReal.ofReal ((s-r)^(-p.val)) * F s := by
      rw [hμs, show (1-r)/2-(1-s)/2 = (s-r)/2 by ring, show 1+s-(1+r) = s-r by ring,
        ← ENNReal.ofReal_inv_of_pos (half_pos hdiff)]
      have hInv : ((s-r)/2)⁻¹ ≤ 2 * (s-r)^(-p.val) := by
        rw [inv_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hpower (by norm_num)
      let J := ENNReal.ofReal ((s-r)^(-p.val))
      have hInv' : ENNReal.ofReal (((s-r)/2)⁻¹) ≤ ENNReal.ofReal 2 * J :=
        (ENNReal.ofReal_le_ofReal hInv).trans_eq (ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2))
      calc
        _ ≤ ENNReal.ofReal 2 * J * F s + J * F s :=
          add_le_add (mul_le_mul' hInv' (moment_ge_two_on_unit_window hp hnon')) le_rfl
        _ = _ := by
          have h3 : ENNReal.ofReal 3 = ENNReal.ofReal 2 + 1 := by
            rw [show (3:ℝ) = 2+1 by norm_num, ENNReal.ofReal_add (by norm_num) zero_le_one, ENNReal.ofReal_one]
          change ENNReal.ofReal 2 * J * F s + J * F s = ENNReal.ofReal 3 * J * F s
          rw [h3]
          ring
    have hgain' : moment (p.val+θ₀) (unitWindow n r) u ≤
        ENNReal.ofReal (3*(K.toReal+1)*M^θ₀*(s-r)^(-p.val)*(F s).toReal) := by
      have hh := hg.trans (mul_le_mul' le_rfl hX)
      have hK' : K ≤ ENNReal.ofReal (K.toReal+1) := by
        exact (ENNReal.ofReal_toReal hK).symm.trans_le
          (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
      have hh' := hh.trans (mul_le_mul' (mul_le_mul' hK' le_rfl) le_rfl)
      apply hh'.trans_eq
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (hF s hs.le), ← ENNReal.ofReal_rpow_of_nonneg hM hθ.le]
      norm_num only [ENNReal.ofReal_ofNat]
      ac_rfl
    let μ := volume.restrict (unitWindow n r)
    have hVol : μ univ ≤ ENNReal.ofReal V := by
      have hfin : volume Q₀ ≠ ⊤ := by
        rw [hQ₀]
        exact ((FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) 2).prod
          (Metric.isBounded_Ioo (0:ℝ) 1)).measure_lt_top.ne
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (unit_window_mono hr1)).trans
        ((ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)))
    have hHold := power_moment_le_higher_moment μ hα hα₁
      (hE₀.aestronglyMeasurable.mono_measure (Measure.restrict_mono (unit_window_mono hr1) le_rfl)).enorm p.val
    have hαq : p.val/α = p.val+θ₀ := by dsimp only [α]; field_simp [p.pos.ne']
    rw [hαq] at hHold
    have hh := hHold.trans (mul_le_mul' (ENNReal.rpow_le_rpow hgain' hα.le)
      (ENNReal.rpow_le_rpow hVol (sub_nonneg.mpr hα₁.le)))
    have hreal :
        (F r).toReal ≤ W*(3*(K.toReal+1)*M^θ₀*(s-r)^(-p.val)*(F s).toReal)^α := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_toReal (hF r hr1)]
      apply hh.trans_eq
      rw [mul_comm, ENNReal.ofReal_mul hW.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hα.le,
        ENNReal.ofReal_rpow_of_nonneg hV.le (sub_nonneg.mpr hα₁.le)]
    simpa only [b, mul_right_comm D] using hAbs M _ _ (s-r) hM ENNReal.toReal_nonneg hdiff hreal
  have hh := Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling
    (M := fun s => (F s).toReal) (sigma := 1/2) (rho := 1)
    (by norm_num) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    hl₀ hl₁ hl hbounded hstep
  have hh' : (F (1/2)).toReal ≤ C * M ^ p.val := hh.trans_eq (by
    dsimp only [C]
    norm_num only [show (1:ℝ)-1/2 = 1/2 by norm_num]
    ring)
  simpa only [ENNReal.ofReal_toReal (hF (1/2) (by norm_num))] using ENNReal.ofReal_le_ofReal hh'

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

/-- A level proportional to the square root of the initial p-moment
extinguishes the De Giorgi recurrence on the smaller cylinder. -/
private theorem exists_upper_iteration_level {C B θ : ℝ} (hC : 0 < C) (hB : 1 < B) (hθ : 0 < θ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ I : ℝ, 0 ≤ I →
      let L := K * (max 1 I) ^ (1/2 : ℝ)
      1 ≤ L ∧ ∀ Y : ℕ → ℝ, (∀ j, 0 ≤ Y j) → Y 0 ≤ I →
      (∀ j : ℕ, Y (j+1) ≤ C * L ^ (-(2*θ)) * B^j * (Y j) ^ (1+θ)) →
      Tendsto Y atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hκsmall⟩ :=
    Propagation.exists_small_clock (γ := 1+θ) hC hB (show 0 < 2*θ by positivity)
  let K := max 1 κ⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K,hK,?_⟩
  intro I _ L
  let J := max 1 I
  have hJ : 1 ≤ J := le_max_left _ _
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hL : 1 ≤ L := by
    change 1 ≤ K * J ^ (1/2 : ℝ)
    exact one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hJ (by norm_num))
  refine ⟨hL,?_⟩
  intro Y hY hY0 hstep
  let Z (j : ℕ) := Y j / J
  have hZ (j : ℕ) : 0 ≤ Z j := div_nonneg (hY j) hJ₀.le
  have hZ₀ : Z 0 ≤ 1 := (div_le_one hJ₀).mpr (hY0.trans (le_max_right _ _))
  have hcoef : K⁻¹ ≤ κ := by
    exact inv_le_comm₀ hK₀ hκ |>.mpr (le_max_right _ _)
  have hc : C*K^(-(2*θ)) ≤ B^(-((1+θ)-1)⁻¹) := by
    rw [Real.rpow_neg hK₀.le, ← Real.inv_rpow hK₀.le]
    exact hκsmall K⁻¹ (inv_nonneg.mpr hK₀.le) hcoef
  have hnorm (j : ℕ) : Y j = J * Z j := by
    dsimp [Z]
    field_simp
  have hpow : L^(-(2*θ)) * J^(1+θ) = K^(-(2*θ)) * J := by
    change (K * J ^ (1/2:ℝ))^(-(2*θ)) * J^(1+θ) = _
    rw [Real.mul_rpow hK₀.le (Real.rpow_nonneg hJ₀.le _), ← Real.rpow_mul hJ₀.le,
      mul_assoc, ← Real.rpow_add hJ₀, show (1/2:ℝ)*(-(2*θ)) + (1+θ) = 1 by ring, Real.rpow_one]
  have hrec (j : ℕ) : Z (j+1) ≤ C*K^(-(2*θ))*B^j*(Z j)^(1+θ) := by
    apply (div_le_iff₀ hJ₀).mpr
    calc
      Y (j+1) ≤ C*L^(-(2*θ))*B^j*(Y j)^(1+θ) := hstep j
      _ = C*K^(-(2*θ))*B^j*(Z j)^(1+θ)*J := by
        rw [hnorm j, Real.mul_rpow hJ₀.le (hZ j)]
        calc
          _ = C * B^j * (Z j)^(1+θ) * (L^(-(2*θ))*J^(1+θ)) := by ring
          _ = _ := by rw [hpow]; ring
  have hlim := Propagation.tendsto_zero_of_power_recurrence hB (show 1 < 1+θ by linarith)
    Z hZ hZ₀ hc hrec
  simpa only [← hnorm, mul_zero] using hlim.const_mul J

/-- Vanishing moments of rising positive parts yield the essential level bound. -/
private theorem ae_le_of_truncated_moments_tendsto_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℝ} (hu : AEStronglyMeasurable u μ) {p : ℝ} (hp : 0 < p) {k : ℝ}
    (l : ℕ → ℝ) (hl : ∀ j, l j ≤ k) (Y : ℕ → ℝ)
    (hY : ∀ j, (∫⁻ z, ‖max (u z - l j) 0‖ₑ ^ p ∂μ) ≤ ENNReal.ofReal (Y j))
    (hlim : Tendsto Y atTop (𝓝 0)) :
    ∀ᵐ z ∂μ, u z ≤ k := by
  let v := fun z => max (u z - k) 0
  have hv : AEStronglyMeasurable v μ :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hu
  have hZ (j : ℕ) : (∫⁻ z, ‖v z‖ₑ ^ p ∂μ) ≤ ENNReal.ofReal (Y j) := by
    apply le_trans _ (hY j)
    apply lintegral_mono
    intro z
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [Real.enorm_eq_ofReal (le_max_right _ _), Real.enorm_eq_ofReal (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (max_le_max_right _ (sub_le_sub_left (hl j) _))
  have hz : (∫⁻ z, ‖v z‖ₑ ^ p ∂μ) = 0 := by
    apply le_antisymm _ zero_le
    have hlim' : Tendsto (fun j => ENNReal.ofReal (Y j)) atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hlim
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim' (Eventually.of_forall hZ)
  filter_upwards [Propagation.ae_zero_of_zero_power_moment μ hv hp hz] with z hz
  exact sub_nonpos.mp ((le_max_left (u z-k) 0).trans_eq hz)

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

/-- A positive difference between cut levels converts the higher moment
of the larger truncation into the lower moment of the smaller truncation. -/
private theorem upper_level_power {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {k l : ℝ} (hkl : k < l) (v : ℝ) :
    ‖max (v-l) 0‖ₑ ^ r ≤ ENNReal.ofReal ((l-k)^(r-s)) * ‖max (v-k) 0‖ₑ ^ s := by
  by_cases hv : v ≤ l
  · simp [max_eq_right (sub_nonpos.mpr hv), ENNReal.zero_rpow_of_pos hr]
  have hv' : l < v := lt_of_not_ge hv
  have h₀ : 0 < v-k := sub_pos.mpr (hkl.trans hv')
  have h₁ : 0 < v-l := sub_pos.mpr hv'
  rw [max_eq_left h₁.le, max_eq_left h₀.le,
    Real.enorm_eq_ofReal h₁.le, Real.enorm_eq_ofReal h₀.le,
    ENNReal.ofReal_rpow_of_nonneg h₁.le hr.le,
    ENNReal.ofReal_rpow_of_nonneg h₀.le (hr.le.trans hrs),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hkl).le _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (v-l)^r ≤ (v-k)^r := Real.rpow_le_rpow h₁.le (sub_le_sub_left hkl.le _) hr.le
    _ = (v-k)^(r-s) * (v-k)^s := by
      rw [← Real.rpow_add h₀, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hkl) (by linarith) (sub_nonpos.mpr hrs))
        (Real.rpow_nonneg h₀.le _)

private theorem upper_level_moment {n : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {k l : ℝ} (hkl : k < l) {Q : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict Q)) :
    Propagation.moment r Q (fun z => max (u z-l) 0) ≤
      ENNReal.ofReal ((l-k)^(r-s)) * Propagation.moment s Q (fun z => max (u z-k) 0) := by
  have hm : AEStronglyMeasurable (fun z => max (u z-k) 0) (volume.restrict Q) :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hu
  unfold Propagation.moment
  exact (lintegral_mono fun z => upper_level_power hr hrs hkl (u z)).trans_eq
    (lintegral_const_mul'' _ (hm.enorm.pow_const _))

private theorem upper_geometric_step {p θ K L I V : ℝ} (hp : 2 < p) (hθ : 0 < θ)
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hI : 0 ≤ I) (j : ℕ)
    (hV : V ≤ (L/(8*2^j))^(-(2*θ)) * K *
      (2*(4*2^j)*(L/(8*2^j))^(2-p)*I + (4*2^j)^p*I)^(1+θ)) :
    V ≤ (K * 2^(1+θ) * 8^(p*(1+θ)+2*θ)) * L^(-(2*θ)) *
      (2^(p*(1+θ)+2*θ))^j * I^(1+θ) := by
  let D : ℝ := 8*2^j
  have hD : 1 ≤ D := by
    have H : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    dsimp [D]
    linarith
  have hpos : 0 < D := zero_lt_one.trans_le hD
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have he : 0 ≤ p-2 := by linarith
  have htravel : (L/D)^(2-p) ≤ D^(p-2) := by
    rw [show 2-p = -(p-2) by ring, Real.rpow_neg (div_nonneg hL₀.le hpos.le),
      ← Real.inv_rpow (div_nonneg hL₀.le hpos.le), inv_div]
    exact Real.rpow_le_rpow (div_nonneg hpos.le hL₀.le) (div_le_self hpos.le hL) he
  have hspace : (4*2^j:ℝ)^p ≤ D^p :=
    Real.rpow_le_rpow (by positivity) (show (4:ℝ)*2^j ≤ D from
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by linarith)
  have htime : 2*(4*2^j)*(L/D)^(2-p) ≤ D^p := by
    rw [show 2*(4*2^j:ℝ) = D by dsimp [D]; ring]
    calc
      _ ≤ D * D^(p-2) := mul_le_mul_of_nonneg_left htravel hpos.le
      _ = D^(p-1) := by
        conv_lhs => lhs; rw [← Real.rpow_one D]
        rw [← Real.rpow_add hpos, show (1:ℝ)+(p-2)=p-1 by ring]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD (by linarith)
  have hX : 2*(4*2^j)*(L/D)^(2-p)*I + (4*2^j)^p*I ≤ 2*D^p*I := by
    refine (add_le_add (mul_le_mul_of_nonneg_right htime hI)
      (mul_le_mul_of_nonneg_right hspace hI)).trans_eq ?_
    ring
  have hX₀ : 0 ≤ 2*(4*2^j)*(L/D)^(2-p)*I + (4*2^j)^p*I := by positivity
  apply hV.trans
  calc
    _ ≤ (L/D)^(-(2*θ))*K*(2*D^p*I)^(1+θ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hX₀ hX (by linarith)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2*D^p) hI,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_mul hpos.le, Real.div_rpow hL₀.le hpos.le,
        Real.rpow_neg hpos.le, div_inv_eq_mul]
      have hDpow : D^(2*θ)*D^(p*(1+θ)) =
          8^(p*(1+θ)+2*θ)*(2^(p*(1+θ)+2*θ))^j := by
        rw [← Real.rpow_add hpos, show 2*θ+p*(1+θ)=p*(1+θ)+2*θ by ring]
        dsimp only [D]
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
          mul_comm (j : ℝ)]
      calc
        _ = K * 2^(1+θ) * L^(-(2*θ)) * I^(1+θ) * (D^(2*θ)*D^(p*(1+θ))) := by ring
        _ = _ := by rw [hDpow]; ring

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal
open FunctionSpaces
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Propagation

/-- Raw positive-part subsolutions with their local energy suffice for the
unit-cylinder essential bound. -/
private theorem exists_normalized_upper_bound_of_truncations (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ),
      AEStronglyMeasurable u (volume.restrict (unitWindow n 1)) →
      (∀ k : ℝ, ∃ G : Space n × ℝ → HilbertVec n,
        _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (unitWindow n 1) (fun z => max (u z-k) 0) G ∧
        HasEnergyOn p (quantitativePhysicalBall 0 2) 0 1 (fun z => max (u z-k) 0) G) →
      ∀ I : ℝ, 0 ≤ I → moment p.val (unitWindow n (1/2)) u ≤ ENNReal.ofReal I →
      ∀ᵐ z ∂volume.restrict (unitWindow n 0), u z ≤ B * (max 1 I)^(1/2:ℝ) := by
  obtain ⟨K,hK,hgain⟩ := exists_upper_parabolic_gain n hn p hp hν hΛ
  let θ₀ := theta n p
  let β := p.val*(1+θ₀)+2*θ₀
  let K' := K.toReal + 1
  let C := K' * 2^(1+θ₀) * 8^β
  have hθ : 0 < θ₀ := Regularity.Internal.LocalEnergy.Upper.Degenerate.theta_pos hn p
  have hC : 0 < C := by dsimp [C,K']; positivity
  obtain ⟨B,hB,hiter⟩ := exists_upper_iteration_level hC
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (show 0 < β by dsimp [β]; positivity)) hθ
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  intro A _ u hu htrunc I hI hI'
  let L := B * (max 1 I)^(1/2:ℝ)
  let r (j : ℕ) : ℝ := 1/(2*2^j)
  let k (j : ℕ) := L * (1-r j)
  let v (k : ℝ) (z : Space n × ℝ) := max (u z-k) 0
  let E (j : ℕ) := moment p.val (unitWindow n (r j)) (v (k j))
  let Y (j : ℕ) := (E j).toReal
  have hL : 1 ≤ L := (hiter I hI).1
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hr₀ (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hr₁ (j : ℕ) : r j ≤ 1/2 := by
    have H : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hrj (j : ℕ) : r j - r (j+1) = 1/(4*2^j) := by
    dsimp [r]
    rw [pow_succ]
    field_simp
    ring
  have hrdec (j : ℕ) : r (j+1) < r j := by
    apply sub_pos.mp
    rw [hrj]
    positivity
  have hY₀ : Y 0 ≤ I := by
    have hk₀ : 0 ≤ k 0 := mul_nonneg hL₀.le (sub_nonneg.mpr ((hr₁ 0).trans (by norm_num)))
    have he : E 0 ≤ ENNReal.ofReal I := by
      apply le_trans _ hI'
      norm_num only [E, r, pow_zero, mul_one]
      apply lintegral_mono
      intro z
      apply ENNReal.rpow_le_rpow _ p.pos.le
      rw [Real.enorm_eq_ofReal (le_max_right _ _), Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le
        ((sub_le_self _ hk₀).trans (le_abs_self _)) (abs_nonneg _))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hI)
  have hU (s : ℝ) (hs : s ≤ 1) : AEStronglyMeasurable u (volume.restrict (unitWindow n s)) :=
    hu.mono_measure (Measure.restrict_mono (unit_window_mono hs) le_rfl)
  have hE (j : ℕ) : E j ≠ ⊤ := by
    obtain ⟨G, _, hG⟩ := htrunc (k j)
    have hQ : cylinderMeasure (quantitativePhysicalBall (0 : Space n) 2) 0 1 = volume.restrict (unitWindow n 1) := by
      norm_num [unitWindow, show cylinderMeasure (quantitativePhysicalBall (0 : Space n) 2) 0 1 =
        volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 2) 0 1) from Measure.prod_restrict _ _]
    exact moment_finite ((hQ ▸ hG.value_memLp).mono_measure
      (Measure.restrict_mono (unit_window_mono ((hr₁ j).trans (by norm_num))) le_rfl))
  have hrec (j : ℕ) : Y (j+1) ≤ C*L^(-(2*θ₀))*(2^β)^j*(Y j)^(1+θ₀) := by
    let a := (1-r j)/2
    let d := (1-r (j+1))/2
    let R := 1+r j
    let r' := 1+r (j+1)
    let m := (k j + k (j+1))/2
    let Δ := L/(8*2^j)
    have hΔ : 0 < Δ := by dsimp [Δ]; positivity
    have hmk : m - k j = Δ := by
      have hh := hrj j
      dsimp only [m,k,Δ]
      calc
        _ = L * (r j-r (j+1))/2 := by ring
        _ = _ := by rw [hh]; ring
    have hkm : k (j+1) - m = Δ := by dsimp [m] at hmk ⊢; linarith
    have hm₀ : k j < m := sub_pos.mp (hmk ▸ hΔ)
    have hm₁ : m < k (j+1) := sub_pos.mp (hkm ▸ hΔ)
    obtain ⟨G, hG, hGE⟩ := htrunc m
    have hsub : unitWindow n (r j) ⊆ unitWindow n 1 :=
      unit_window_mono ((hr₁ j).trans (by norm_num))
    have hOpen : IsOpen (unitWindow n (r j)) :=
      (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
    have hG' := hG.restrict hOpen hsub
    have hGE' : HasEnergyOn p (quantitativePhysicalBall 0 R) a 1 (v m) G :=
      HasEnergyOn.Internal.restrict hGE (quantitativePhysicalBall_mono _ (by dsimp [R]; linarith only [hr₁ j]))
        (Ioo_subset_Ioo_left (by dsimp [a]; linarith only [hr₁ j]))
    have hg := (hgain A 0 r' R a d 1 (v m) G
      (by dsimp [r']; linarith only [hr₀ (j+1)]) (by dsimp [r',R]; linarith only [hrdec j])
      (by dsimp [R]; linarith only [hr₁ j])
      (by dsimp [a,d]; linarith only [hrdec j]) (by dsimp [d]; linarith only [hr₀ (j+1)])
      hG' hGE' (Eventually.of_forall fun z => le_max_right _ _)).2
    have h2 := upper_level_moment (show 0 < (2:ℝ) by norm_num) hp.le hm₀
      (hU (r j) ((hr₁ j).trans (by norm_num)))
    have hP := upper_level_moment p.pos (show p.val ≤ p.val+2*θ₀ by linarith) hm₁
      (hU (r (j+1)) ((hr₁ (j+1)).trans (by norm_num)))
    have hmid : moment p.val (unitWindow n (r j)) (v m) ≤ E j := by
      apply lintegral_mono
      intro z
      apply ENNReal.rpow_le_rpow _ p.pos.le
      rw [Real.enorm_eq_ofReal (le_max_right _ _), Real.enorm_eq_ofReal (le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal (max_le_max_right _ (sub_le_sub_left hm₀.le _))
    have hx : (ENNReal.ofReal (d-a))⁻¹ *
        (∫⁻ z, ‖v m z‖ₑ ^ (2 : ℝ) ∂cylinderMeasure (quantitativePhysicalBall 0 R) a 1) +
        ENNReal.ofReal ((R-r')^(-p.val)) * moment p.val (unitWindow n (r j)) (v m) ≤
        ENNReal.ofReal (2*(4*2^j)*Δ^(2-p.val)*Y j + (4*2^j)^p.val*Y j) := by
      have hμ : cylinderMeasure (quantitativePhysicalBall (0 : Space n) R) a 1 =
          volume.restrict (unitWindow n (r j)) := Measure.prod_restrict _ _
      have hgap : R-r' = 1/(4*2^j) := by dsimp [R,r']; linarith only [hrj j]
      have htime : d-a = 1/(2*(4*2^j)) := by
        dsimp only [d,a]
        rw [show (1-r (j+1))/2-(1-r j)/2 = (r j-r (j+1))/2 by ring, hrj]
        ring
      have htime' : (ENNReal.ofReal (d-a))⁻¹ = ENNReal.ofReal (2*(4*2^j)) := by
        rw [htime, ← ENNReal.ofReal_inv_of_pos (by positivity), one_div, inv_inv]
      have hgap' : ENNReal.ofReal ((R-r')^(-p.val)) = ENNReal.ofReal ((4*2^j)^p.val) := by
        rw [hgap, one_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
        simp
      rw [hμ, htime', hgap']
      have h2' : moment 2 (unitWindow n (r j)) (v m) ≤ ENNReal.ofReal (Δ^(2-p.val)*Y j) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hE j)]
        simpa only [v, E, hmk] using h2
      have hmid' := hmid.trans_eq (ENNReal.ofReal_toReal (hE j)).symm
      have hfirst := mul_le_mul' (show ENNReal.ofReal (2*(4*2^j)) ≤ _ from le_rfl) h2'
      have hsecond := mul_le_mul' (show ENNReal.ofReal ((4*2^j)^p.val) ≤ _ from le_rfl) hmid'
      apply (add_le_add hfirst hsecond).trans_eq
      have hRHS : 2*(4*2^j)*Δ^(2-p.val)*Y j = 2*(4*2^j)*(Δ^(2-p.val)*Y j) := by ring
      rw [hRHS, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := 2*(4*2^j)) (by positivity),
        ENNReal.ofReal_mul (p := (4*2^j)^p.val) (by positivity)]
    have hg' := hg.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hx (by linarith)))
    have hP' : E (j+1) ≤ ENNReal.ofReal (Δ^(-(2*θ₀))) *
        moment (p.val+2*θ₀) (unitWindow n (r (j+1))) (v m) := by
      simpa only [E, v, hkm, show p.val-(p.val+2*θ₀) = -(2*θ₀) by ring] using hP
    have hK' : K ≤ ENNReal.ofReal K' := (ENNReal.ofReal_toReal hK).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
    have hh := hP'.trans (mul_le_mul' le_rfl (hg'.trans (mul_le_mul' hK' le_rfl)))
    have hbnd : (Y (j+1)) ≤ Δ^(-(2*θ₀))*K'*
        (2*(4*2^j)*Δ^(2-p.val)*Y j + (4*2^j)^p.val*Y j)^(1+θ₀) := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_toReal (hE (j+1))]
      apply hh.trans_eq
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ← mul_assoc]
    exact upper_geometric_step hp hθ (by positivity) hL ENNReal.toReal_nonneg j hbnd
  have hlim := (hiter I hI).2 Y (fun _ => ENNReal.toReal_nonneg) hY₀ hrec
  apply ae_le_of_truncated_moments_tendsto_zero _ (hU 0 zero_le_one) p.pos k
    (fun j => mul_le_of_le_one_right hL₀.le (by linarith only [hr₀ j])) Y _ hlim
  intro j
  rw [ENNReal.ofReal_toReal (hE j)]
  exact lintegral_mono_set (unit_window_mono (hr₀ j).le)

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal
open FunctionSpaces
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Propagation

/-- Raw structural unit estimate, with the full unit cylinder buffered in
the weak equation domain. The constants are uniform in that buffer. -/
private theorem exists_normalized_upper_bound (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      closure (quantitativePhysicalBall (0 : Space n) 2) ×ˢ Icc (0:ℝ) 1 ⊆ U →
      _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (unitWindow n 1), 1 ≤ u z) →
      ∀ M : ℝ, 0 ≤ M →
      essSup (fun t => ∫⁻ y in quantitativePhysicalBall (0 : Space n) 2, ‖u (y,t)‖ₑ)
        (volume.restrict (Ioo 0 1)) ≤ ENNReal.ofReal M →
      ∀ᵐ z ∂volume.restrict (unitWindow n 0), u z ≤ B*(1+M^(p.val-1)) := by
  obtain ⟨Cm,hCm,hmoment⟩ := exists_normalized_upper_mass_moment n hn p hp hν hΛ
  obtain ⟨Cs,hCs,hupper⟩ := exists_normalized_upper_bound_of_truncations n hn p hp hν hΛ
  let B := Cs * (1+Cm^(1/2:ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro A _ U u G hbuffer hu hnon M hM hmass
  let D := quantitativePhysicalBall (0 : Space n) 2
  have ho : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _
  have hQ : unitWindow n 1 = spaceTimeCylinder D 0 1 := by norm_num [unitWindow,D]
  have hQμ : cylinderMeasure D 0 1 = volume.restrict (unitWindow n 1) := by
    rw [hQ]
    exact Measure.prod_restrict _ _
  have hQU : unitWindow n 1 ⊆ U := hQ ▸ (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hbuffer
  have huE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure _ _ zero_lt_one hbuffer
  have hcut (k : ℝ) : ∃ H, _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (unitWindow n 1) (fun z => max (u z-k) 0) H ∧
      HasEnergyOn p D 0 1 (fun z => max (u z-k) 0) H := by
    have H := structural_positive_part (ν := ν) (Λ := Λ) (hu.add_const (-k))
    refine ⟨fun z => if 0 < u z-k then G z else 0, ?_, ?_⟩
    · simpa only [sub_eq_add_neg] using H.restrict (hQ ▸ ho.prod isOpen_Ioo) hQU
    · simpa only [sub_eq_add_neg] using H.1.rawEnergy.2.2 D ho hb.isCompact_closure _ _ zero_lt_one hbuffer
  have hu' := hu.restrict (hQ ▸ ho.prod isOpen_Ioo) hQU
  have hMM := hmoment A u G hu' huE hnon M hM hmass
  have h := hupper A u (hQμ ▸ huE.value_memLp.aestronglyMeasurable) hcut (Cm*M^p.val)
    (by positivity) hMM
  filter_upwards [h] with z hz
  apply hz.trans
  have hpower : (max 1 (Cm*M^p.val))^(1/2:ℝ) =
      max 1 (Cm^(1/2:ℝ)*M^(p.val/2)) := by
    rw [Real.rpow_max zero_le_one (by positivity) (by norm_num : (0:ℝ) ≤ 1/2),
      Real.one_rpow, Real.mul_rpow hCm.le (Real.rpow_nonneg hM _), ← Real.rpow_mul hM]
    rw [show p.val * (1/2:ℝ) = p.val/2 by ring]
  have hMP : M^(p.val/2) ≤ 1+M^(p.val-1) := by
    rcases le_or_gt M 1 with hm | hm
    · exact (Real.rpow_le_one hM hm (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le hm.le (by linarith)).trans (le_add_of_nonneg_left zero_le_one)
  rw [hpower]
  have hbound : max 1 (Cm^(1/2:ℝ)*M^(p.val/2)) ≤ (1+Cm^(1/2:ℝ))*(1+M^(p.val-1)) := by
    rw [add_mul, one_mul]
    exact max_le ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      ((mul_le_mul_of_nonneg_left hMP (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
  simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left hbound hCs.le

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Scaling
open Equation.Internal.LocalEnergy.Scaling
open FunctionSpaces (quantitativePhysicalBall)

private theorem upper_shift_power {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    (1+a)^q ≤ 2^q*(a^q+1) := by
  have hm : 1+a ≤ 2*max 1 a := by
    have h1 := le_max_left (1:ℝ) a
    have h2 := le_max_right (1:ℝ) a
    linarith only [h1,h2]
  calc
    (1+a)^q ≤ (2*max 1 a)^q := Real.rpow_le_rpow (by positivity) hm hq
    _ = 2^q*max 1 (a^q) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
        (le_trans zero_le_one (le_max_left _ _)),
        Real.rpow_max zero_le_one ha hq, Real.one_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (max_le (by have := Real.rpow_nonneg ha q; linarith) (by linarith)) (by positivity)

private theorem buffered_physical_upper (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (x₀ : Space n) (R b τ : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n), 0 < R → 0 < τ →
      closure (quantitativePhysicalBall x₀ (2*R)) ×ˢ Icc b (b+τ) ⊆ U →
      _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (2*R)) b (b+τ)), 0 ≤ u z) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ t ∂volume.restrict (Ioo b (b+τ)),
        ∫⁻ y in quantitativePhysicalBall x₀ (2*R), ENNReal.ofReal (u (y,t)) ≤
          volume (quantitativePhysicalBall x₀ (2*R)) * ENNReal.ofReal M) →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) (b+τ/2) (b+τ)),
        u z ≤ C * (R ^ p.val / τ) ^ (1 / (p.val - 2)) + C * τ / R ^ p.val * M ^ (p.val - 1) := by
  obtain ⟨B,hB,hunit⟩ := exists_normalized_upper_bound n hn p hp hν hΛ
  let V : ℝ := 4^n
  let q := p.val-1
  let C := B*(1+V^q*2^q)
  have hV : 0 < V := by dsimp [V]; positivity
  have hq : 0 < q := sub_pos.mpr p.one_lt
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro A _ U x₀ R b τ u G hR hτ hbuf hu hnon M hM hmass
  let D := quantitativePhysicalBall x₀ (2*R)
  let D₀ := quantitativePhysicalBall (0 : Space n) 2
  let K := degenerateAmplitude p.val R τ
  let X := affineSpace x₀ R
  let F := affineSpaceTime x₀ b R τ
  let T := affineTime b τ
  let U₀ := F ⁻¹' U
  let A₀ := rescaledOperator p A (x₀,b) R K hR (degenerateAmplitude_pos hR hτ)
  let w := scaledValue x₀ b R τ K u
  let v : Space n × ℝ → ℝ := fun z => w z + 1
  let H := scaledGradient x₀ b R τ K G
  have hK : 0 < K := degenerateAmplitude_pos hR hτ
  let : IsPStructure p ν Λ A₀ := isPStructure_rescaledOperator p ν Λ A (x₀,b) R K hR hK
  have hclock : K^(2-p.val)*R^p.val = τ := by
    rw [degenerate_upper_coefficient hp hR hτ]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR p.val).ne'
  have hD : X ⁻¹' D = D₀ := by
    simpa only [X,D,D₀,mul_comm R, FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      affineSpace_preimage_ball x₀ hR 2
  have hI : T ⁻¹' Ioo b (b+τ) = Ioo 0 1 := by
    simpa only [T,mul_zero,add_zero,mul_one] using affineTime_preimage_Ioo b hτ 0 1
  have houter : F ⁻¹' spaceTimeCylinder D b (b+τ) = unitWindow n 1 := by
    change (X ⁻¹' D) ×ˢ (T ⁻¹' Ioo b (b+τ)) = _
    rw [hD,hI]
    norm_num [D₀,unitWindow,spaceTimeCylinder]
  have hreceiver : F ⁻¹' spaceTimeCylinder (quantitativePhysicalBall x₀ R) (b+τ/2) (b+τ) = unitWindow n 0 := by
    simpa only [F, unitWindow, zero_add, add_zero, sub_zero, mul_one, mul_one_div,
      FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      affineSpaceTime_preimage_cylinder x₀ b hR hτ 1 (1/2) 1
  have hbuf₀ : closure D₀ ×ˢ Icc (0:ℝ) 1 ⊆ U₀ := by
    have hDX : X ⁻¹' closure D = closure D₀ := by
      have hh := (affineSpaceHomeomorph x₀ hR).isOpenMap.preimage_closure_eq_closure_preimage
        (affineSpaceHomeomorph x₀ hR).continuous (s := D)
      change X ⁻¹' closure D = closure (X ⁻¹' D) at hh
      rw [hh,hD]
    have hTI : T ⁻¹' Icc b (b+τ) = Icc 0 1 := by
      have hh := (affineTimeHomeomorph b hτ).isOpenMap.preimage_closure_eq_closure_preimage
        (affineTimeHomeomorph b hτ).continuous (s := Ioo b (b+τ))
      change T ⁻¹' closure (Ioo b (b+τ)) = closure (T ⁻¹' Ioo b (b+τ)) at hh
      rw [hI,closure_Ioo (lt_add_of_pos_right _ hτ).ne,closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hh
      exact hh
    intro z hz
    refine hbuf ⟨?_,?_⟩
    · exact show z.1 ∈ X ⁻¹' closure D by rw [hDX]; exact hz.1
    · exact show z.2 ∈ T ⁻¹' Icc b (b+τ) by rw [hTI]; exact hz.2
  have hw : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A₀ U₀ w H := by
    have hh := (isWeakSubsolutionWith_rescaled_iff (p := p) (ν := ν) (Λ := Λ)
      (A := A) (f := 0) (x₀,b) hR hK).mpr hu
    dsimp only at hh
    have hzero (s : ℝ) (hs : 0 < s) : positiveAffineSource (x₀,b) R K s 0 hR hK hs = 0 := by
      funext z
      simp [positiveAffineSource, affineSource]
    rw [hzero, hclock] at hh
    exact hh
  have hnon₀ := (ae_affine_preimage_iff (x₀,b) hR hτ (spaceTimeCylinder D b (b+τ))
    (fun z => 0 ≤ u z)).mpr hnon
  change ∀ᵐ z ∂volume.restrict (F ⁻¹' spaceTimeCylinder D b (b+τ)), 0 ≤ u (F z) at hnon₀
  rw [houter] at hnon₀
  have hw0 : ∀ᵐ z ∂volume.restrict (unitWindow n 1), 0 ≤ w z :=
    hnon₀.mono fun z hz => mul_nonneg (inv_nonneg.mpr hK.le) hz
  have hv : ∀ᵐ z ∂volume.restrict (unitWindow n 1), 1 ≤ v z :=
    hw0.mono fun z hz => le_add_of_nonneg_left hz
  have hw0' : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ y ∂volume.restrict D₀, 0 ≤ w (y,t) := by
    have hh : ∀ᵐ z ∂(volume.restrict D₀).prod (volume.restrict (Ioo (0:ℝ) 1)), 0 ≤ w z := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      simpa [unitWindow,D₀,spaceTimeCylinder,show (1:ℝ)+1 = 2 by norm_num] using hw0
    exact Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (P := fun z => 0 ≤ w z) hh
  have hm₀ := (ae_affineTime_iff b hτ (Ioo b (b+τ))
    (fun t => ∫⁻ y in D, ENNReal.ofReal (u (y,t)) ≤ volume D * ENNReal.ofReal M)).mpr hmass
  rw [hI] at hm₀
  let M₀ := V*(1+K⁻¹*M)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hmass₀ : essSup (fun t => ∫⁻ y in D₀, ‖v (y,t)‖ₑ)
      (volume.restrict (Ioo (0:ℝ) 1)) ≤ ENNReal.ofReal M₀ := by
    refine essSup_le_of_ae_le _ ?_ (by isBoundedDefault)
    filter_upwards [hw0',hm₀] with t ht ht'
    have hvol : ENNReal.ofReal ((R^n)⁻¹) * volume D ≤ ENNReal.ofReal V := by
      apply (mul_le_mul' le_rfl (FunctionSpaces.Internal.volume_quantitativePhysicalBall_le x₀
        (show 0 < 2*R by positivity))).trans_eq
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [V]
      rw [show 2*(2*R) = 4*R by ring, mul_pow]
      field_simp
    have hmap := map_affineSpace_restrict x₀ hR D
    change Measure.map X (volume.restrict (X ⁻¹' D)) = _ at hmap
    rw [hD] at hmap
    have hmassX : (∫⁻ y in D₀, ENNReal.ofReal (u (X y,T t))) ≤ ENNReal.ofReal V * ENNReal.ofReal M := by
      have hh := (affineSpaceEquiv x₀ hR).measurableEmbedding.lintegral_map
        (μ := volume.restrict D₀) (f := fun y => ENNReal.ofReal (u (y,T t)))
      change (∫⁻ y, ENNReal.ofReal (u (y,T t)) ∂Measure.map X (volume.restrict D₀)) =
        (∫⁻ y in D₀, ENNReal.ofReal (u (X y,T t))) at hh
      rw [hmap,lintegral_smul_measure,smul_eq_mul] at hh
      rw [← hh]
      exact (mul_le_mul' le_rfl ht').trans (by rw [← mul_assoc]; exact mul_le_mul' hvol le_rfl)
    have hVD₀ : volume D₀ ≤ ENNReal.ofReal V := by
      simpa only [V,D₀,show (2:ℝ)*2 = 4 by norm_num] using
        FunctionSpaces.Internal.volume_quantitativePhysicalBall_le (0 : Space n) (by norm_num : (0:ℝ)<2)
    calc
      _ = ∫⁻ y in D₀, ENNReal.ofReal K⁻¹ * ENNReal.ofReal (u (X y,T t)) + 1 := by
        apply lintegral_congr_ae
        filter_upwards [ht] with y hy
        change ‖w (y,t)+1‖ₑ = ENNReal.ofReal K⁻¹ * ENNReal.ofReal (u (X y,T t)) + 1
        have hKmul : 0 ≤ K⁻¹*u (X y,T t) := hy
        rw [Real.enorm_eq_ofReal (add_nonneg hy zero_le_one),
          ENNReal.ofReal_add hy zero_le_one, ENNReal.ofReal_one,
          show w (y,t) = K⁻¹*u (X y,T t) from rfl, ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)]
      _ ≤ _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply (add_le_add (mul_le_mul' le_rfl hmassX) hVD₀).trans_eq
        dsimp only [M₀]
        rw [ENNReal.ofReal_mul hV.le, ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity)]
        ring
  have hunitBound := hunit A₀ U₀ v H hbuf₀ (hw.add_const 1) hv M₀ hM₀ hmass₀
  have hscaled : ∀ᵐ z ∂volume.restrict (unitWindow n 0),
      u (F z) ≤ K * (B*(1+M₀^q)) := by
    filter_upwards [hunitBound] with z hz
    apply (inv_mul_le_iff₀ hK).mp
    exact (le_add_of_nonneg_right zero_le_one : w z ≤ v z).trans hz
  have hraw := (ae_affine_preimage_iff (x₀,b) hR hτ
      (spaceTimeCylinder (quantitativePhysicalBall x₀ R) (b+τ/2) (b+τ)) (fun z => u z ≤ K*(B*(1+M₀^q)))).mp
    (hreceiver.symm ▸ hscaled)
  have hsep := upper_shift_power (mul_nonneg (inv_nonneg.mpr hK.le) hM) hq.le
  have hcoef : K * (K⁻¹*M)^q = τ/R^p.val*M^q := by
    rw [Real.mul_rpow (inv_nonneg.mpr hK.le) hM, Real.inv_rpow hK.le, ← mul_assoc, ← Real.rpow_neg hK.le]
    have H : K * K^(-q) = K^(2-p.val) := by
      conv_lhs => lhs; rw [← Real.rpow_one K]
      rw [← Real.rpow_add hK, show 1+(-q) = 2-p.val by dsimp [q]; ring]
    rw [H, degenerate_upper_coefficient hp hR hτ]
  filter_upwards [hraw] with z hz
  apply hz.trans
  rw [show M₀^q = V^q*(1+K⁻¹*M)^q from Real.mul_rpow hV.le (by positivity)]
  have he := mul_le_mul_of_nonneg_left hsep (show 0 ≤ K*B*V^q by positivity)
  have hextra : 0 ≤ K*B*(K⁻¹*M)^q := by positivity
  change K*(B*(1+V^q*(1+K⁻¹*M)^q)) ≤ C*K+C*τ/R^p.val*M^q
  have htransport : C*τ/R^p.val*M^q = C*(K*(K⁻¹*M)^q) := by
    rw [hcoef]
    ring
  rw [htransport]
  dsimp only [C]
  nlinarith only [he,hextra]

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal
open FunctionSpaces (quantitativePhysicalBall)

/-- The structural local boundedness estimate on the open forward cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.kpLocalBoundedness {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
       [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (x₀ : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ (2 * R)) (b) (b + T)) u G (0) →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (2 * R)) (b) (b + T)), 0 ≤ u z) →
      ∀ τ, 0 < τ → τ ≤ T →
      essSup (fun z => ENNReal.ofReal (u z))
        (volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R)) (b + τ/2) (b + τ))) ≤
        ENNReal.ofReal (C * (R ^ p.val / τ) ^ (1 / (p.val - 2))) +
        ENNReal.ofReal (C * τ / R ^ p.val) *
          (essSup (fun t => (volume (quantitativePhysicalBall x₀ (2 * R)))⁻¹ *
            ∫⁻ x in quantitativePhysicalBall x₀ (2 * R), ENNReal.ofReal (u (x,t)))
            (volume.restrict (Ioo b (b + τ)))) ^ (p.val - 1) := by
  by_cases h : 0 < ν ∧ 0 < Λ
  · obtain ⟨C₀,hC₀,hupper⟩ := buffered_physical_upper n hn p hp h.1 h.2
    let e := 1/(p.val-2)
    let q := p.val-1
    let J : ℝ := 2^n
    let C := C₀*(2^e+2^p.val*J^q)
    have he : 0 < e := one_div_pos.mpr (sub_pos.mpr hp)
    have hq : 0 < q := sub_pos.mpr p.one_lt
    have hJ : 0 < J := by dsimp [J]; positivity
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C,hC,?_⟩
    intro A _ x₀ R b T hR _ u G hu hnon τ hτ hτT
    let D := quantitativePhysicalBall x₀ (2*R)
    let U := spaceTimeCylinder D b (b+T)
    let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) (b+τ/2) (b+τ)
    let m (t : ℝ) := (volume D)⁻¹ * ∫⁻ x in D, ENNReal.ofReal (u (x,t))
    let S := essSup m (volume.restrict (Ioo b (b+τ)))
    have hu' : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A U u G := ⟨hu.1,fun φ _ => (hu.2 φ).le⟩
    change essSup (fun z => ENNReal.ofReal (u z)) (volume.restrict Q) ≤
      ENNReal.ofReal (C*(R^p.val/τ)^e) + ENNReal.ofReal (C*τ/R^p.val)*S^q
    by_cases hS : S = ⊤
    · rw [hS, ENNReal.top_rpow_of_pos hq, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]
      simp
    let M := S.toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hVD0 : volume D ≠ 0 :=
      ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measure_pos volume
        ⟨x₀,by simpa [D,quantitativePhysicalBall,Analysis.spatialLength_eq_norm] using
          (show 0 < 2*R by positivity)⟩).ne'
    have hVDt : volume D ≠ ⊤ :=
      (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).measure_lt_top.ne
    have hmass : ∀ᵐ t ∂volume.restrict (Ioo b (b+τ)),
        ∫⁻ x in D, ENNReal.ofReal (u (x,t)) ≤ volume D * ENNReal.ofReal M := by
      filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Ioo b (b+τ))) m] with t ht
      rw [ENNReal.ofReal_toReal hS]
      have hh := mul_le_mul' (show volume D ≤ volume D from le_rfl) ht
      rwa [show m t = (volume D)⁻¹ * _ from rfl, ← mul_assoc, ENNReal.mul_inv_cancel hVD0 hVDt, one_mul] at hh
    let l (j : ℕ) : ℝ := 1-1/((j:ℝ)+2)
    let R' (j : ℕ) := R*l j
    let τ' (j : ℕ) := τ*l j
    let b' (j : ℕ) := b+(τ-τ' j)/2
    let W (j : ℕ) := spaceTimeCylinder (quantitativePhysicalBall x₀ (R' j)) (b' j+τ' j/2) (b' j+τ' j)
    have hl (j : ℕ) : (1/2:ℝ) ≤ l j ∧ l j < 1 := by
      have ha : 1/((j:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) j])
      exact ⟨by dsimp [l]; linarith, sub_lt_self _ (by positivity)⟩
    have hl₀ (j : ℕ) : 0 < l j := (by norm_num : (0:ℝ)<1/2).trans_le (hl j).1
    have hR' (j : ℕ) : 0 < R' j := mul_pos hR (hl₀ j)
    have hτ' (j : ℕ) : 0 < τ' j := mul_pos hτ (hl₀ j)
    have hRR (j : ℕ) : R' j < R := mul_lt_of_lt_one_right hR (hl j).2
    have hττ (j : ℕ) : τ' j < τ := mul_lt_of_lt_one_right hτ (hl j).2
    have hRhalf (j : ℕ) : R/2 ≤ R' j := by
      simpa only [R', mul_one_div, div_one] using mul_le_mul_of_nonneg_left (hl j).1 hR.le
    have hτhalf (j : ℕ) : τ/2 ≤ τ' j := by
      simpa only [τ', mul_one_div, div_one] using mul_le_mul_of_nonneg_left (hl j).1 hτ.le
    have ht (j : ℕ) : Icc (b' j) (b' j+τ' j) ⊆ Ioo b (b+τ) := by
      intro t ht
      exact ⟨by dsimp only [b'] at ht; linarith only [ht.1,hττ j],
        by dsimp only [b'] at ht; linarith only [ht.2,hττ j]⟩
    have hbound (j : ℕ) :
        ∀ᵐ z ∂volume.restrict (W j), u z ≤ C*(R^p.val/τ)^e+C*τ/R^p.val*M^q := by
      let S' := quantitativePhysicalBall x₀ (2*R' j)
      have hball : S' ⊆ D := Propagation.quantitativePhysicalBall_mono _ (by linarith only [hRR j])
      have hQsub : spaceTimeCylinder S' (b' j) (b' j+τ' j) ⊆ U :=
        Set.prod_mono hball (Ioo_subset_Icc_self.trans ((ht j).trans (Ioo_subset_Ioo_right (by linarith))))
      have hbuf : closure S' ×ˢ Icc (b' j) (b' j+τ' j) ⊆ U :=
        Set.prod_mono (Propagation.closure_quantitativePhysicalBall_subset (by linarith only [hRR j]))
          ((ht j).trans (Ioo_subset_Ioo_right (by linarith)))
      have hhom : volume S' = ENNReal.ofReal ((l j)^n) * volume D := by
        simpa only [S', D, R', show 2*(R*l j) = l j*(2*R) by ring] using
          Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety x₀ (2*R) (l j) (hl₀ j)
      have hmJ : volume D * ENNReal.ofReal M ≤ volume S' * ENNReal.ofReal (J*M) := by
        rw [hhom, ENNReal.ofReal_mul hJ.le]
        have hh : (1:ℝ) ≤ (l j)^n*J := by
          rw [show J = (2:ℝ)^n from rfl, ← mul_pow]
          exact one_le_pow₀ (by linarith only [(hl j).1])
        calc
          _ = 1 * volume D * ENNReal.ofReal M := by rw [one_mul]
          _ ≤ ENNReal.ofReal ((l j)^n*J) * volume D * ENNReal.ofReal M := by
            exact mul_le_mul' (mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal hh) le_rfl) le_rfl
          _ = _ := by rw [ENNReal.ofReal_mul (pow_nonneg (hl₀ j).le _)]; ac_rfl
      have hm' : ∀ᵐ t ∂volume.restrict (Ioo (b' j) (b' j+τ' j)),
          ∫⁻ x in S', ENNReal.ofReal (u (x,t)) ≤ volume S' * ENNReal.ofReal (J*M) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans (ht j)) hmass]
          with t ht'
        exact (lintegral_mono_set hball).trans (ht'.trans hmJ)
      have hphys := hupper A U x₀ (R' j) (b' j) (τ' j) u G (hR' j) (hτ' j)
        hbuf hu' (ae_mono (Measure.restrict_mono hQsub le_rfl) hnon) (J*M) (by positivity) hm'
      have hRpow := Real.rpow_le_rpow (hR' j).le (hRR j).le p.pos.le
      have hA : (R' j^p.val/τ' j)^e ≤ 2^e*(R^p.val/τ)^e := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
        apply Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg (hR' j).le _) (hτ' j).le) _ he.le
        calc
          _ ≤ R^p.val/(τ/2) := div_le_div₀ (by positivity) hRpow (half_pos hτ) (hτhalf j)
          _ = _ := by ring
      have hB : τ' j / (R' j)^p.val ≤ 2^p.val * (τ/R^p.val) := by
        have hmin := Real.rpow_le_rpow (half_pos hR).le (hRhalf j) p.pos.le
        calc
          _ ≤ τ/(R/2)^p.val := div_le_div₀ hτ.le (hττ j).le (by positivity) hmin
          _ = _ := by rw [Real.div_rpow hR.le (by norm_num), div_div_eq_mul_div]; ring
      filter_upwards [hphys] with z hz
      apply hz.trans
      change C₀*(R' j^p.val/τ' j)^e + C₀*τ' j/(R' j)^p.val*(J*M)^q ≤ _
      rw [Real.mul_rpow hJ.le hM]
      have hC₁ : C₀*2^e ≤ C := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) hC₀.le
      have hC₂ : C₀*(2^p.val*J^q) ≤ C := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity)) hC₀.le
      apply add_le_add
      · calc
          _ ≤ C₀*(2^e*(R^p.val/τ)^e) := mul_le_mul_of_nonneg_left hA hC₀.le
          _ = C₀*2^e*(R^p.val/τ)^e := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (by positivity)
      · calc
          _ = (C₀*(J^q*M^q))*(τ' j/(R' j)^p.val) := by ring
          _ ≤ (C₀*(J^q*M^q))*(2^p.val*(τ/R^p.val)) :=
            mul_le_mul_of_nonneg_left hB (by positivity)
          _ = (C₀*(2^p.val*J^q))*(τ/R^p.val*M^q) := by ring
          _ ≤ C*(τ/R^p.val*M^q) := mul_le_mul_of_nonneg_right hC₂ (by positivity)
          _ = _ := by ring
    have hW (j : ℕ) : MeasurableSet (W j) :=
      ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo).measurableSet
    have hall : ∀ᵐ z ∂volume, ∀ j, z ∈ W j → u z ≤ C*(R^p.val/τ)^e+C*τ/R^p.val*M^q :=
      ae_all_iff.mpr fun j => (ae_restrict_iff' (hW j)).mp (hbound j)
    have hlL : Tendsto l atTop (𝓝 1) := by
      have hrec : Tendsto (fun j : ℕ => 1/((j:ℝ)+2)) atTop (𝓝 0) := by
        have hlarge := tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
        simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hlarge
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hrec
    have hRL : Tendsto R' atTop (𝓝 R) := by simpa only [mul_one] using hlL.const_mul R
    have hτL : Tendsto τ' atTop (𝓝 τ) := by simpa only [mul_one] using hlL.const_mul τ
    have htop : Tendsto (fun j => b' j+τ' j) atTop (𝓝 (b+τ)) := by
      simp only [b']
      simpa only [sub_self, zero_div, add_zero] using
        ((tendsto_const_nhds (x := b)).add (((tendsto_const_nhds (x := τ)).sub hτL).div_const 2)).add hτL
    have hbottom (j : ℕ) : b' j+τ' j/2 = b+τ/2 := by dsimp [b']; ring
    have hQ : MeasurableSet Q :=
      ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo).measurableSet
    have hUbound : ∀ᵐ z ∂volume.restrict Q, u z ≤ C*(R^p.val/τ)^e+C*τ/R^p.val*M^q := by
      apply (ae_restrict_iff' hQ).mpr
      filter_upwards [hall] with z hz hzQ
      have hzR : spatialLength (z.1-x₀) < R := hzQ.1
      have hzT : z.2 < b+τ := hzQ.2.2
      obtain ⟨j,hj,hjt⟩ := ((hRL.eventually (lt_mem_nhds hzR)).and
        (htop.eventually (lt_mem_nhds hzT))).exists
      exact hz j ⟨hj,by rw [hbottom]; exact hzQ.2.1,hjt⟩
    refine (essSup_le_of_ae_le (ENNReal.ofReal (C*(R^p.val/τ)^e + C*τ/R^p.val*M^q))
      (hUbound.mono fun _ hz => ENNReal.ofReal_le_ofReal hz)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := C*τ/R^p.val) (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hM hq.le, show ENNReal.ofReal M = S from ENNReal.ofReal_toReal hS]
  · refine ⟨1,one_pos,?_⟩
    intro A hA
    exact (h ⟨hA.toIsPStructure.ν_pos,hA.toIsPStructure.Λ_pos⟩).elim

/-- The KP structural upper estimate for the homogeneous lower construction. -/
theorem _root_.PParabolic.Coefficient.Internal.degenerateHomogeneousUpper {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
       [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (x₀ : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ (2 * R)) (b) (b + T)) u G (0) →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (2 * R)) (b) (b + T)), 0 ≤ u z) →
      ∀ τ, 0 < τ → τ ≤ T →
      essSup (fun z => ENNReal.ofReal (u z))
        (volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R)) (b + τ/2) (b + τ))) ≤
        ENNReal.ofReal (C * (R ^ p.val / τ) ^ (1 / (p.val - 2))) +
        ENNReal.ofReal (C * τ / R ^ p.val) *
          (essSup (fun t => (volume (quantitativePhysicalBall x₀ (2 * R)))⁻¹ *
            ∫⁻ x in quantitativePhysicalBall x₀ (2 * R), ENNReal.ofReal (u (x,t)))
            (volume.restrict (Ioo b (b + τ)))) ^ (p.val - 1) :=
  kpLocalBoundedness hn p hp ν Λ ν₁

end PParabolic.Coefficient.Internal

/-! Structural weak Harnack estimate. -/

namespace PParabolic.Coefficient.Internal

open Regularity.Internal.LocalEnergy.Hot
open Regularity.Internal.LocalEnergy.Degenerate (IsL2LebesgueSlice ae_original_l2_lebesgue_slices)

open FunctionSpaces (quantitativePhysicalBall)

private theorem spatial_ball_subset_three {n : ℕ} {x : Space n} {r : ℝ}
    (hx : x ∈ quantitativePhysicalBall 0 2) (hr : r ≤ 1) : quantitativePhysicalBall x r ⊆ PParabolic.euclideanBall 3 := by
  intro z hz
  have htri : PParabolic.spatialLength z ≤ PParabolic.spatialLength (z-x)+PParabolic.spatialLength x := by
    have hh := norm_add_le ((PParabolic.HilbertVec.ofVecL n) (z-x)) ((PParabolic.HilbertVec.ofVecL n) x)
    rw [← map_add, sub_add_cancel] at hh
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hh
  have hx' : PParabolic.spatialLength x < 2 := by simpa only [quantitativePhysicalBall, sub_zero, mem_ofPred_eq] using hx
  have hz' : PParabolic.spatialLength (z-x) < r := hz
  change PParabolic.spatialLength z < 3
  linarith only [htri, hx', hz', hr]

private theorem hot_fubini_slices {n : ℕ} (p : Exponent)
    (N δ t0 T0 F : ℝ) (hδ : 0 < δ) (hF : 0 ≤ F)
    (U : Set (Space n × ℝ))
    (hroom : quantitativePhysicalBall (0 : Space n) 8 ×ˢ Ioo t0 (t0+T0+F) ⊆ U)
    (u : Space n × ℝ → ℝ) (Good : ℝ → Prop)
    (hu : AEMeasurable u (volume.restrict U))
    (hGood : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+T0)), Good t)
    (J : ℕ) (x : Fin J → Space n) (r s : Fin J → ℝ)
    (hx : ∀ j, x j ∈ quantitativePhysicalBall 0 2) (hr : ∀ j, 0 < r j ∧ r j ≤ 1)
    (hdensity : ∀ j,
      ENNReal.ofReal δ * volume (quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
      volume ((quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (quantitativePhysicalBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∀ j,
      let I := Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)
      ∃ τ ∈ I ∩ Ioo t0 (t0+T0), Good τ ∧
        ENNReal.ofReal δ * volume (quantitativePhysicalBall (x j) (r j)) <
          volume {y ∈ quantitativePhysicalBall (x j) (r j) | N < u (y,τ)} := by
  intro j
  let B := quantitativePhysicalBall (x j) (r j)
  let Q := Ioo t0 (t0+T0)
  let I := Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)
  let S := (B ×ˢ Q) ∩ {z | N < u z}
  let m := fun t : ℝ => if t ∈ Q then (volume {y ∈ B | N < u (y,t)}).toReal else 0
  have hBo : IsOpen B := isOpen_spatialBall _ _
  have hBthree : B ⊆ PParabolic.euclideanBall 3 := spatial_ball_subset_three (hx j) (hr j).2
  have hBfin : volume B ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hBthree) (PParabolic.Analysis.isBounded_euclideanBall (n := n) 3).measure_lt_top).ne
  have hSU : S ⊆ U := by
    intro z hz
    apply hroom
    refine ⟨?_, ⟨hz.1.2.1, ?_⟩⟩
    · rw [FunctionSpaces.Internal.quantitativePhysicalBall_zero]
      exact lt_trans (show PParabolic.spatialLength z.1 < 3 from hBthree hz.1.1) (by norm_num)
    · linarith only [hz.1.2.2, hF]
  have hlevel : NullMeasurableSet {z | N < u z} (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const hu
  have hS : NullMeasurableSet S volume := by
    apply (nullMeasurableSet_restrict_of_subset hSU).mp
    exact (hBo.measurableSet.prod measurableSet_Ioo).nullMeasurableSet.inter hlevel
  have hSprod : NullMeasurableSet S ((volume : Measure (Space n)).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hS
  have hmEq : m = fun t => (volume {y | (y,t) ∈ S}).toReal := by
    funext t
    by_cases ht : t ∈ Q
    · simp only [m, S, mem_inter_iff, mem_prod, mem_ofPred_eq, ht, and_true, if_true]
    · simp only [m, S, mem_inter_iff, mem_prod, mem_ofPred_eq, ht, and_false,
        false_and, ofPred_false, measure_empty, ENNReal.toReal_zero, if_false]
  have hIfin : volume I ≠ ⊤ := (Metric.isBounded_Ioo _ _).measure_lt_top.ne
  have hprodBI : volume (B ×ˢ I) = volume B * volume I := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  obtain ⟨_, hmInt, hmMass⟩ := finite_slice_mass_real_fubini volume S hSprod B hBfin
    (fun z hz => ⟨hz.1.1, mem_univ _⟩) I measurableSet_Ioo hIfin
  rw [← hmEq] at hmInt hmMass
  have hMassfin : volume (S ∩ (univ ×ˢ I)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (show S ∩ (univ ×ˢ I) ⊆ B ×ˢ I from
      fun _ hz => ⟨hz.1.1.1, hz.2.2⟩))
    rw [hprodBI]
    exact ENNReal.mul_ne_top hBfin hIfin
  have hdens : ENNReal.ofReal δ * volume (B ×ˢ I) < volume (S ∩ (univ ×ˢ I)) :=
    (hdensity j).trans_le (measure_mono (by
      intro z hz
      exact ⟨⟨⟨hz.1.1.1, hz.1.2.2⟩, hz.2⟩, mem_univ _, hz.1.1.2⟩))
  have havg : δ * (volume B).toReal * (volume I).toReal < ∫ t in I, m t := by
    rw [hmMass, ← Measure.volume_eq_prod]
    have hd := (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [hprodBI]; exact ENNReal.mul_ne_top hBfin hIfin))
      hMassfin).mpr hdens
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, hprodBI, mul_assoc] using hd
  have hgood : ∀ᵐ t ∂volume.restrict I, t ∈ Q → Good t :=
    ae_restrict_of_ae (ae_imp_of_ae_restrict hGood)
  have hpos := positive_measure_good_strict_density measurableSet_Ioo hIfin m
    (δ*(volume B).toReal) (mul_nonneg hδ.le ENNReal.toReal_nonneg)
    Good hmInt (fun t ht => if_neg ht) hgood havg
  obtain ⟨τ, hτ⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨τ, hτ.1, hτ.2.1, ?_⟩
  have hsfin : volume {y ∈ B | N < u (y,τ)} ≠ ⊤ :=
    ne_top_of_le_ne_top hBfin (measure_mono (fun _ hy => hy.1))
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) hsfin).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, m, if_pos hτ.1.2] using hτ.2.2

private theorem raw_hot_output_boxes {n : ℕ} (p : Exponent)
    (N ϱ δ A B Cx γ t0 T0 : ℝ) (hN : 0 < N)
    (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hAB : A < B) (hCx : 1 ≤ Cx) (hγ : 0 < γ) (hγ1 : γ < 1)
    (U : Set (Space n × ℝ))
    (hroom : quantitativePhysicalBall (0 : Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ⊆ U)
    (u : Space n × ℝ → ℝ) (Good : ℝ → Prop)
    (hu : AEMeasurable u (volume.restrict U))
    (hGood : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+T0)), Good t)
    (hexpand : ∀ (x : Space n) (r τ : ℝ), x ∈ quantitativePhysicalBall 0 2 →
      0 < r → r ≤ ϱ → quantitativePhysicalBall x (Cx*r) ⊆ quantitativePhysicalBall 0 8 →
      Good τ →
      ENNReal.ofReal δ * volume (quantitativePhysicalBall x r) < volume {y ∈ quantitativePhysicalBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) →
      ∀ᵐ z ∂volume.restrict (quantitativePhysicalBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z)
    (J : ℕ) (x : Fin J → Space n) (r s : Fin J → ℝ)
    (hx : ∀ j, x j ∈ quantitativePhysicalBall 0 2) (hr : ∀ j, 0 < r j ∧ r j ≤ ϱ)
    (hsp : ∀ j, quantitativePhysicalBall (x j) (Cx*r j) ⊆ quantitativePhysicalBall 0 8)
    (hdensity : ∀ j,
      ENNReal.ofReal δ * volume (quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
      volume ((quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (quantitativePhysicalBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∃ τ : Fin J → ℝ,
      (∀ j, τ j ∈
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val) ∩
          Ioo t0 (t0+T0) ∧ Good (τ j) ∧
        ENNReal.ofReal δ * volume (quantitativePhysicalBall (x j) (r j)) <
          volume {y ∈ quantitativePhysicalBall (x j) (r j) | N < u (y,τ j)}) ∧
    ∀ j,
      let I := Ioo (τ j+A*(N^(2-p.val)*(r j)^p.val)) (τ j+B*(N^(2-p.val)*(r j)^p.val))
      I ⊆ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ∧
      (∀ᵐ z ∂volume.restrict (quantitativePhysicalBall (x j) (3*r j) ×ˢ I), γ*N < u z) ∧
      volume (((quantitativePhysicalBall (x j) (3*r j) ∩ quantitativePhysicalBall 0 2) ×ˢ I) \
        ((quantitativePhysicalBall 0 2 ×ˢ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val))) ∩ {z | γ*N < u z})) = 0 := by
  have _ := hϱ
  have _ := hCx
  have _ := hγ
  have _ := hγ1
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hNpow : 0 < N^(2-p.val) := Real.rpow_pos_of_pos hN _
  have hF : 0 ≤ B*(N^(2-p.val)*ϱ^p.val) :=
    mul_nonneg hB.le (mul_nonneg hNpow.le (Real.rpow_nonneg hϱ.le _))
  have hslices := hot_fubini_slices p N δ t0 T0 (B*(N^(2-p.val)*ϱ^p.val))
    hδ hF U hroom u Good hu hGood J x r s hx
    (fun j => ⟨(hr j).1, (hr j).2.trans hϱ1⟩) hdensity
  choose τ hτ hLeb hden using hslices
  refine ⟨τ, fun j => ⟨hτ j, hLeb j, hden j⟩, ?_⟩
  intro j
  let I := Ioo (τ j+A*(N^(2-p.val)*(r j)^p.val)) (τ j+B*(N^(2-p.val)*(r j)^p.val))
  have hq0 : 0 ≤ N^(2-p.val)*(r j)^p.val := mul_nonneg hNpow.le (Real.rpow_nonneg (hr j).1.le _)
  have hqle : N^(2-p.val)*(r j)^p.val ≤ N^(2-p.val)*ϱ^p.val :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hr j).1.le (hr j).2 p.pos.le) hNpow.le
  have hsub : I ⊆ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) := by
    intro t ht
    constructor
    · have ha := mul_nonneg hA hq0
      linarith only [(hτ j).2.1, ht.1, ha]
    · have hb := mul_le_mul_of_nonneg_left hqle hB.le
      linarith only [(hτ j).2.2, ht.2, hb]
  have horder := hexpand (x j) (r j) (τ j) (hx j) (hr j).1 (hr j).2 (hsp j)
    (hLeb j) (hden j) hsub
  refine ⟨hsub, horder, ?_⟩
  rw [measure_eq_zero_iff_ae_notMem]
  have hevent := (ae_restrict_iff' ((isOpen_spatialBall (x j) (3*r j)).measurableSet.prod
    measurableSet_Ioo)).mp horder
  filter_upwards [hevent] with z hz
  intro hbad
  apply hbad.2
  exact ⟨⟨hbad.1.1.2, hsub hbad.1.2⟩, hz ⟨hbad.1.1.1, hbad.1.2⟩⟩

private theorem hot_section_charge_source {n : ℕ} (p : Exponent)
    (N ϱ δ A B Cx γ t0 T0 : ℝ) (hN : 0 < N)
    (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hAB : A < B) (hCx : 1 ≤ Cx) (hγ : 0 < γ) (hγ1 : γ < 1)
    (U : Set (Space n × ℝ))
    (hroom : quantitativePhysicalBall (0 : Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ⊆ U)
    (u : Space n × ℝ → ℝ) (Good : ℝ → Prop)
    (hu : AEMeasurable u (volume.restrict U))
    (hGood : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+T0)), Good t)
    (hexpand : ∀ (x : Space n) (r τ : ℝ), x ∈ quantitativePhysicalBall 0 2 →
      0 < r → r ≤ ϱ → quantitativePhysicalBall x (Cx*r) ⊆ quantitativePhysicalBall 0 8 →
      Good τ →
      ENNReal.ofReal δ * volume (quantitativePhysicalBall x r) < volume {y ∈ quantitativePhysicalBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) →
      ∀ᵐ z ∂volume.restrict (quantitativePhysicalBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z)
    (J : ℕ) (x : Fin J → Space n) (r s : Fin J → ℝ)
    (hx : ∀ j, x j ∈ quantitativePhysicalBall 0 2) (hr : ∀ j, 0 < r j ∧ r j ≤ ϱ)
    (hsp : ∀ j, quantitativePhysicalBall (x j) (Cx*r j) ⊆ quantitativePhysicalBall 0 8)
    (hdensity : ∀ j,
      ENNReal.ofReal δ * volume (quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
      volume ((quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (quantitativePhysicalBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    let c := (B-A)/(2*B+4)
    let top := t0+T0+B*(N^(2-p.val)*ϱ^p.val)
    let I := fun j => Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)
    let P := fun j => quantitativePhysicalBall (x j) (r j) ×ˢ I j
    ENNReal.ofReal c*volume ((⋃ j, P j) ∩ (quantitativePhysicalBall (0 : Space n) 2 ×ˢ Set.univ)) ≤
      volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := by
  have hGeometry :
      ∀ (K : ℕ) (C D : ℝ) (hC : 0 ≤ C) (hCD : C < D)
        (a b τ : Fin K → ℝ) (hτ : ∀ j, τ j ∈ Ioo (a j) (b j)),
        let q := fun j => (b j-a j)/2
        let I := fun j => Ioo (a j) (b j)
        let O := fun j => Ioo (τ j+C*q j) (τ j+D*q j)
        ∃ m : ℕ, ∃ α β : Fin m → ℝ, ∃ assignment : Fin K → Fin m,
          (∀ ν, α ν < β ν) ∧
          Pairwise (fun ν μ => Disjoint (Ioo (α ν) (β ν)) (Ioo (α μ) (β μ))) ∧
          (⋃ j, O j) = ⋃ ν, Ioo (α ν) (β ν) ∧
          (∀ j, O j ⊆ Ioo (α (assignment j)) (β (assignment j))) ∧
          (∀ j, (D-C)*q j ≤ β (assignment j)-α (assignment j)) ∧
          (∀ j, I j ⊆ Ioo
            (α (assignment j)-(C+2)*(β (assignment j)-α (assignment j))/(D-C))
            (β (assignment j)+2*(β (assignment j)-α (assignment j))/(D-C))) ∧
          volume (⋃ j, I j) ≤ ENNReal.ofReal ((D+4)/(D-C)) * volume (⋃ j, O j) ∧
          ENNReal.ofReal ((D-C)/(D+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) ∧
          0 < (D-C)/(2*D+4) ∧
          ENNReal.ofReal ((D-C)/(2*D+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) := by
    intro K C D hC hCD a b τ hτ
    exact PParabolic.Regularity.Internal.Selection.Hot.delayed_interval_components K C D hC hCD a b τ hτ
  obtain ⟨τ, hτ, hout⟩ := raw_hot_output_boxes p N ϱ δ A B Cx γ t0 T0 hN
    hϱ hϱ1 hδ hA hAB hCx hγ hγ1 U hroom u Good hu hGood
    hexpand J x r s hx hr hsp hdensity
  let q : Fin J → ℝ := fun j => N^(2-p.val)*(r j)^p.val
  let I : Fin J → Set ℝ := fun j => Ioo (s j-q j) (s j+q j)
  let O : Fin J → Set ℝ := fun j => Ioo (τ j+A*q j) (τ j+B*q j)
  let c : ℝ := (B-A)/(2*B+4)
  let top : ℝ := t0+T0+B*(N^(2-p.val)*ϱ^p.val)
  have hB2meas : MeasurableSet (quantitativePhysicalBall (0 : Space n) 2) :=
    (isOpen_spatialBall (0 : Space n) 2).measurableSet
  have hpoint : ∀ y : Space n,
      ENNReal.ofReal c * volume (⋃ j, ⋃ (_ : y ∈ quantitativePhysicalBall (x j) (r j)), I j) ≤
        volume (⋃ j, ⋃ (_ : y ∈ quantitativePhysicalBall (x j) (r j)), O j) := by
    intro y
    classical
    by_cases hActive : ∃ j, y ∈ quantitativePhysicalBall (x j) (r j)
    · let j0 : Fin J := Classical.choose hActive
      have hj0 : y ∈ quantitativePhysicalBall (x j0) (r j0) := Classical.choose_spec hActive
      let a : Fin J → ℝ := fun j =>
        if y ∈ quantitativePhysicalBall (x j) (r j) then s j-q j else s j0-q j0
      let b : Fin J → ℝ := fun j =>
        if y ∈ quantitativePhysicalBall (x j) (r j) then s j+q j else s j0+q j0
      let τ' : Fin J → ℝ := fun j =>
        if y ∈ quantitativePhysicalBall (x j) (r j) then τ j else τ j0
      have hτ' : ∀ j, τ' j ∈ Ioo (a j) (b j) := by
        intro j
        by_cases hj : y ∈ quantitativePhysicalBall (x j) (r j)
        · simpa [τ', a, b, q, I, hj] using (hτ j).1.1
        · simpa [τ', a, b, q, I, hj] using (hτ j0).1.1
      have hgeom := hGeometry J A B hA hAB a b τ' hτ'
      rcases hgeom with ⟨m, α, β, assignment, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      have hq' (j : Fin J) : (b j-a j)/2 =
          if y ∈ quantitativePhysicalBall (x j) (r j) then q j else q j0 := by
        by_cases hj : y ∈ quantitativePhysicalBall (x j) (r j)
        · simp [a, b, q, hj]
        · simp [a, b, q, hj]
      have hIunion : (⋃ j, Ioo (a j) (b j)) =
          ⋃ j, ⋃ (_ : y ∈ quantitativePhysicalBall (x j) (r j)), I j := by
        ext t
        constructor
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          by_cases hj : y ∈ quantitativePhysicalBall (x j) (r j)
          · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, by simpa [a, b, I, q, hj] using htj⟩⟩
          · exact mem_iUnion.mpr ⟨j0, mem_iUnion.mpr ⟨hj0, by simpa [a, b, I, q, hj] using htj⟩⟩
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          rcases mem_iUnion.mp htj with ⟨hj, htj⟩
          exact mem_iUnion.mpr ⟨j, by simpa [a, b, I, q, hj] using htj⟩
      have hOunion : (⋃ j, Ioo (τ' j+A*((b j-a j)/2)) (τ' j+B*((b j-a j)/2))) =
          ⋃ j, ⋃ (_ : y ∈ quantitativePhysicalBall (x j) (r j)), O j := by
        ext t
        constructor
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          by_cases hj : y ∈ quantitativePhysicalBall (x j) (r j)
          · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, by simpa [τ', O, q, hq' j, hj] using htj⟩⟩
          · exact mem_iUnion.mpr ⟨j0, mem_iUnion.mpr ⟨hj0, by simpa [τ', O, q, hq', hj] using htj⟩⟩
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          rcases mem_iUnion.mp htj with ⟨hj, htj⟩
          exact mem_iUnion.mpr ⟨j, by simpa [τ', O, q, hq' j, hj] using htj⟩
      rw [hIunion, hOunion] at h10
      simpa [c] using h10
    · have hIempty : (⋃ j, ⋃ (_ : y ∈ quantitativePhysicalBall (x j) (r j)), I j) = ∅ := by
        ext t
        constructor
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          rcases mem_iUnion.mp htj with ⟨hj, _⟩
          exact (hActive ⟨j, hj⟩).elim
        · simp
      have hOempty : (⋃ j, ⋃ (_ : y ∈ quantitativePhysicalBall (x j) (r j)), O j) = ∅ := by
        ext t
        constructor
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          rcases mem_iUnion.mp htj with ⟨hj, _⟩
          exact (hActive ⟨j, hj⟩).elim
        · simp
      simp [hIempty, hOempty]

  let W : Set (Space n × ℝ) :=
    (⋃ j, quantitativePhysicalBall (x j) (r j) ×ˢ I j) ∩
      (quantitativePhysicalBall (0 : Space n) 2 ×ˢ Set.univ)
  let V : Set (Space n × ℝ) := ⋃ j, (quantitativePhysicalBall (x j) (r j) ∩ quantitativePhysicalBall (0 : Space n) 2) ×ˢ O j
  let L : Set (Space n × ℝ) :=
    (quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}
  have hboxNull (j : Fin J) :
      volume (((quantitativePhysicalBall (x j) (3*r j) ∩ quantitativePhysicalBall (0 : Space n) 2) ×ˢ O j) \ L) = 0 := by
    simpa only [O, top, L] using (hout j).2.2
  have hsmallNull (j : Fin J) :
      volume (((quantitativePhysicalBall (x j) (r j) ∩ quantitativePhysicalBall (0 : Space n) 2) ×ˢ O j) \ L) = 0 := by
    apply measure_mono_null ?_ (hboxNull j)
    rintro z ⟨⟨⟨hxj, hy⟩, ht⟩, hzL⟩
    exact ⟨⟨⟨spatialBall_mono (x j)
      (by nlinarith [(hr j).1] : r j ≤ 3*r j) hxj, hy⟩, ht⟩, hzL⟩
  have hVbad : volume (V \ L) = 0 := by
    apply le_antisymm
    · calc
        volume (V \ L) ≤ volume (⋃ j,
            ((quantitativePhysicalBall (x j) (r j) ∩ quantitativePhysicalBall (0 : Space n) 2) ×ˢ O j) \ L) := by
          apply measure_mono
          rintro z ⟨hzV, hzL⟩
          rcases mem_iUnion.mp hzV with ⟨j, hzj⟩
          exact mem_iUnion.mpr ⟨j, ⟨hzj, hzL⟩⟩
        _ ≤ ∑ j, volume (((quantitativePhysicalBall (x j) (r j) ∩ quantitativePhysicalBall (0 : Space n) 2) ×ˢ O j) \ L) :=
          measure_iUnion_fintype_le volume _
        _ = 0 := by simp [hsmallNull]
    · exact bot_le
  have hVae : V ≤ᵐ[volume] L := ae_le_set.2 hVbad
  have hWmeas : MeasurableSet W := by
    dsimp only [W, I]
    exact (MeasurableSet.iUnion fun j =>
        (isOpen_spatialBall (x j) (r j)).measurableSet.prod measurableSet_Ioo).inter
      (hB2meas.prod MeasurableSet.univ)
  have hVmeas : MeasurableSet V := by
    dsimp only [V, O]
    exact MeasurableSet.iUnion fun j =>
      ((isOpen_spatialBall (x j) (r j)).measurableSet.inter hB2meas).prod measurableSet_Ioo
  have hWfubini : volume W = ∫⁻ y, volume {t | (y,t) ∈ W} ∂volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_apply hWmeas
  have hVfubini : volume V = ∫⁻ y, volume {t | (y,t) ∈ V} ∂volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_apply hVmeas
  have hpointGlobal : ∀ᵐ y ∂volume,
      ENNReal.ofReal c * volume {t | (y,t) ∈ W} ≤ volume {t | (y,t) ∈ V} := by
    filter_upwards [] with y
    by_cases hy : y ∈ quantitativePhysicalBall (0 : Space n) 2
    · have hWfiber : {t | (y,t) ∈ W} =
          ⋃ j, ⋃ (_ : y ∈ quantitativePhysicalBall (x j) (r j)), I j := by
        ext t
        simp [W, hy]
      have hVfiber : {t | (y,t) ∈ V} =
          ⋃ j, ⋃ (_ : y ∈ quantitativePhysicalBall (x j) (r j)), O j := by
        ext t
        simp [V, hy]
      rw [hWfiber, hVfiber]
      exact hpoint y
    · simp [W, V, hy]
  have htotal : ENNReal.ofReal c * volume W ≤ volume L := by
    calc
      ENNReal.ofReal c * volume W =
          ∫⁻ y, ENNReal.ofReal c * volume {t | (y,t) ∈ W} ∂volume := by
        rw [hWfubini, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ y, volume {t | (y,t) ∈ V} ∂volume := lintegral_mono_ae hpointGlobal
      _ = volume V := hVfubini.symm
      _ ≤ volume L := measure_mono_ae hVae
  exact htotal

private theorem raw_hot_delayed_measure_gain {n : ℕ} (p : Exponent)
    (N ϱ δ A B Cx γ t0 T0 : ℝ) (hN : 0 < N)
    (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hAB : A < B) (hCx : 1 ≤ Cx) (hγ : 0 < γ) (hγ1 : γ < 1)
    (U : Set (Space n × ℝ))
    (hroom : quantitativePhysicalBall (0 : Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ⊆ U)
    (u : Space n × ℝ → ℝ) (Good : ℝ → Prop)
    (hu : AEMeasurable u (volume.restrict U))
    (hGood : ∀ᵐ t ∂volume.restrict (Ioo t0 (t0+T0)), Good t)
    (hexpand : ∀ (x : Space n) (r τ : ℝ), x ∈ quantitativePhysicalBall 0 2 →
      0 < r → r ≤ ϱ → quantitativePhysicalBall x (Cx*r) ⊆ quantitativePhysicalBall 0 8 →
      Good τ →
      ENNReal.ofReal δ * volume (quantitativePhysicalBall x r) < volume {y ∈ quantitativePhysicalBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) →
      ∀ᵐ z ∂volume.restrict (quantitativePhysicalBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z)
    (D : Set (Space n × ℝ)) (hD : MeasurableSet D)
    (hDQ : D ⊆ quantitativePhysicalBall 0 2 ×ˢ Ioo t0 (t0+T0))
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ (J : ℕ) (x : Fin J → Space n) (r s : Fin J → ℝ),
      (∀ j, x j ∈ quantitativePhysicalBall 0 2) ∧
      (∀ j, 0 < r j ∧ r j ≤ ϱ) ∧
      (∀ j, quantitativePhysicalBall (x j) (Cx*r j) ⊆ quantitativePhysicalBall 0 8) ∧
      (∀ j, ENNReal.ofReal δ*volume (quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
        volume ((quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (quantitativePhysicalBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) ∧
      volume (D \ (⋃ j, (quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (quantitativePhysicalBall 0 2 ×ˢ Ioo t0 (t0+T0)))) < ENNReal.ofReal ε) :
    let Q1 := quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val))
    let E := (quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z}
    let c := (B-A)/(2*B+4)
    (∀ ε : ℝ, 0 < ε → ENNReal.ofReal c*(volume D-ENNReal.ofReal ε) ≤
      volume (Q1 ∩ {z | γ*N < u z})) ∧
    ENNReal.ofReal c*volume D ≤ volume (Q1 ∩ {z | γ*N < u z}) ∧
    (ENNReal.ofReal (2/c)*volume E ≤ volume D →
      2*volume E ≤ volume (Q1 ∩ {z | γ*N < u z})) := by
  dsimp only
  let c : ℝ := (B-A)/(2*B+4)
  let top : ℝ := t0+T0+B*(N^(2-p.val)*ϱ^p.val)
  let E : Set (Space n × ℝ) :=
    (quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z}
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (by linarith) (by linarith)
  have hQ1bounded : Bornology.IsBounded (quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) := by
    rw [FunctionSpaces.Internal.quantitativePhysicalBall_zero]
    exact (PParabolic.Analysis.isBounded_euclideanBall 2).prod (Metric.isBounded_Ioo t0 top)
  have houtputFinite :
      volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) < ⊤ := by
    exact (measure_mono inter_subset_left).trans_lt hQ1bounded.measure_lt_top
  have _hDmeas : MeasurableSet D := hD
  have hfirst : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) ≤
        volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := by
    intro ε hε
    obtain ⟨J, x, r, s, hx, hr, hsp, hdensity, hres⟩ := hcover ε hε
    have hcharge :=
      hot_section_charge_source p N ϱ δ A B Cx γ t0 T0 hN hϱ hϱ1
        hδ hA hAB hCx hγ hγ1 U hroom u Good hu hGood hexpand
        J x r s hx hr hsp hdensity
    let C : Set (Space n × ℝ) :=
      ⋃ j, (quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0))
    let W : Set (Space n × ℝ) :=
      (⋃ j, quantitativePhysicalBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (quantitativePhysicalBall (0 : Space n) 2 ×ˢ Set.univ)
    have hrem : D \ W ⊆ D \ C := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      intro hzC
      rcases mem_iUnion.mp hzC with ⟨j, hj⟩
      have hzDbox := hDQ hz.1
      have hzW : z ∈ W :=
        ⟨mem_iUnion.mpr ⟨j, hj.1⟩, ⟨hzDbox.1, Set.mem_univ _⟩⟩
      exact hz.2 hzW
    have hremMeasure : volume (D \ W) < ENNReal.ofReal ε := by
      calc
        volume (D \ W) ≤ volume (D \ C) := measure_mono hrem
        _ < ENNReal.ofReal ε := by simpa only [C] using hres
    have hDle : volume D ≤ volume W + ENNReal.ofReal ε := by
      have hcoverD : D ⊆ W ∪ (D \ W) := by
        intro z hz
        by_cases hzW : z ∈ W
        · exact Or.inl hzW
        · exact Or.inr ⟨hz, hzW⟩
      calc
        volume D ≤ volume (W ∪ (D \ W)) := measure_mono hcoverD
        _ ≤ volume W + volume (D \ W) := measure_union_le _ _
        _ ≤ volume W + ENNReal.ofReal ε := add_le_add le_rfl hremMeasure.le
    have hDsubW : volume D-ENNReal.ofReal ε ≤ volume W :=
      tsub_le_iff_right.mpr hDle
    have hchargeW : ENNReal.ofReal c * volume W ≤
        volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := by
      simpa only [c, W] using hcharge
    calc
      ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) ≤ ENNReal.ofReal c * volume W :=
        mul_le_mul_right hDsubW (ENNReal.ofReal c)
      _ ≤ volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := hchargeW
  have hmain : ENNReal.ofReal c * volume D ≤
      volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro η hη hfin
    let ε : ℝ := η.toReal/(c+1)
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hεfirst := hfirst ε hε
    have herr : ENNReal.ofReal c * ENNReal.ofReal ε ≤ η := by
      have hreal : c*ε ≤ η.toReal := by
        dsimp [ε]
        have hcpos : 0 < c := hc
        have hηreal : 0 ≤ η.toReal := by positivity
        have hηmul : c*η.toReal ≤ η.toReal*(c+1) := by nlinarith
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by linarith : 0 < c+1)).2 hηmul
      calc
        ENNReal.ofReal c * ENNReal.ofReal ε = ENNReal.ofReal (c*ε) := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
        _ ≤ ENNReal.ofReal η.toReal := ENNReal.ofReal_le_ofReal hreal
        _ = (η : ENNReal) := ENNReal.ofReal_toReal ENNReal.coe_ne_top
    have hsplit : ENNReal.ofReal c * volume D ≤
        ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) +
          ENNReal.ofReal c * ENNReal.ofReal ε := by
      calc
        ENNReal.ofReal c * volume D ≤
            ENNReal.ofReal c * ((volume D-ENNReal.ofReal ε)+ENNReal.ofReal ε) :=
          mul_le_mul_right le_tsub_add (ENNReal.ofReal c)
        _ = ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) +
              ENNReal.ofReal c * ENNReal.ofReal ε := by rw [mul_add]
    calc
      ENNReal.ofReal c * volume D ≤
          ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) +
            ENNReal.ofReal c * ENNReal.ofReal ε := hsplit
      _ ≤ volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) + η :=
        add_le_add hεfirst herr
  refine ⟨hfirst, hmain, ?_⟩
  intro hE
  have hcFactor : ENNReal.ofReal c * ENNReal.ofReal (2/c) = 2 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
    have hmul : c*(2/c) = 2 := by field_simp
    rw [hmul]
    norm_num
  calc
    2*volume E =
        (ENNReal.ofReal c * ENNReal.ofReal (2/c))*volume E := by rw [hcFactor]
    _ = ENNReal.ofReal c * (ENNReal.ofReal (2/c)*volume E) := by ac_rfl
    _ ≤ ENNReal.ofReal c * volume D := mul_le_mul_right hE (ENNReal.ofReal c)
    _ ≤ volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := hmain

private theorem cube_eq_ball {n : ℕ} (hn : 1 ≤ n) (y : Space n) {r : ℝ} (hr : 0 < r) :
    Continuity.cube r y = Metric.ball y r :=
  Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr y

private theorem spatial_length_le_dimension_mul_norm {n : ℕ} (hn : 1 ≤ n) (x : Space n) :
    spatialLength x ≤ (n : ℝ)*‖x‖ := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : spatialLength x ^ 2 ≤ (n : ℝ)*‖x‖^2 := by
    rw [Analysis.spatialLength_sq]
    calc
      _ ≤ ∑ _i : Fin n, ‖x‖^2 := Finset.sum_le_sum fun i _ => by
        have hi : |x i| ≤ ‖x‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
        nlinarith only [sq_abs (x i), mul_nonneg (sub_nonneg.mpr hi)
          (add_nonneg (norm_nonneg x) (abs_nonneg (x i)))]
      _ = _ := by simp
  have hsq : spatialLength x ^ 2 ≤ ((n : ℝ)*‖x‖)^2 := by
    nlinarith only [hsum, mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg ‖x‖),
      mul_nonneg (show 0 ≤ (n : ℝ)*‖x‖^2 by positivity)
        (sub_nonneg.mpr hn')]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem cube_inner_subset_physical {n : ℕ} (hn : 1 ≤ n) (y : Space n)
    {r : ℝ} (hr : 0 < r) :
    Metric.ball y (r / (n : ℝ)) ⊆ quantitativePhysicalBall y r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  intro x hx
  have h := mul_lt_mul_of_pos_left (by simpa only [Metric.mem_ball, dist_eq_norm] using hx :
    ‖x-y‖ < r/(n:ℝ)) hn'
  rw [show (n:ℝ)*(r/(n:ℝ)) = r by field_simp [hn'.ne']] at h
  exact (spatial_length_le_dimension_mul_norm hn (x-y)).trans_lt h

private theorem cube_room_subset_physical {n : ℕ} (hn : 1 ≤ n) (y : Space n)
    {r : ℝ} (hr : 0 < r) :
    closure (Continuity.cube (16*(3*r/2)) y) ⊆ quantitativePhysicalBall y (25*(n:ℝ)*r) := by
  rw [cube_eq_ball hn y (by positivity)]
  intro x hx
  have hx' := Metric.closure_ball_subset_closedBall hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    spatialLength (x-y) ≤ (n : ℝ)*‖x-y‖ := spatial_length_le_dimension_mul_norm hn (x-y)
    _ ≤ (n : ℝ)*(16*(3*r/2)) := mul_le_mul_of_nonneg_left hx' hn'.le
    _ < 25*(n:ℝ)*r := by nlinarith only [mul_pos hn' hr]

/-- In dimension at least two and for p > 2, a nonnegative structural weak supersolution on a domain
containing the buffered cylinder has an almost-everywhere lower bound on the radius-`3*r` ball
over the final half of the intrinsic window, given a right trace on the radius-`3*r/2` cube and
an initial positive fraction on the radius-`r` ball. -/
private theorem exists_raw_physical_hot_expansion {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ α : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ B γ : ℝ, 0 < B ∧ γ ∈ Ioo 0 1 ∧
      ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
        {y : Space n} {s M r : ℝ} {U : Set (Space n × ℝ)}
        {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
        0 < M → 0 < r →
        let T := B*M^(2-p.val)*r^p.val
        quantitativePhysicalBall y (25*(n:ℝ)*r) ×ˢ Icc s (s+T) ⊆ U →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        Continuity.RightTrace (Continuity.cube (3*r/2) y) s u →
        ENNReal.ofReal α * volume (quantitativePhysicalBall y r) ≤
          volume {x ∈ quantitativePhysicalBall y r | M ≤ u (x,s)} →
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y (3*r)) (s+T/2) (s+T)),
          γ*M ≤ u z := by
  have hn₁ : 1 ≤ n := by omega
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  let β := α * (2/(3*(n:ℝ)))^n
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hβ₁ : β ≤ 1 := by
    have ht : (2:ℝ)/(3*(n:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact mul_le_one₀ hα₁ (by positivity) (pow_le_one₀ (by positivity) ht)
  obtain ⟨η,δ,ε,b,hη,hδ,_,_,hb,hExpand⟩ :=
    Continuity.exists_degeneratePositivity n hn p hp hν hΛ hβ hβ₁
  let B := b^(p.val-2)*η^(2-p.val)*δ*(3/2:ℝ)^p.val
  refine ⟨B,η,?_,hη,?_⟩
  · exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _)
      (Real.rpow_pos_of_pos hη.1 _)) hδ.1) (Real.rpow_pos_of_pos (by norm_num) _)
  intro A hA y s M r U u G hM hr T hCover hu hNon hTrace hDonor
  let E := Continuity.cube (3*r/2) y
  let D := quantitativePhysicalBall y r
  have hDE : D ⊆ E := (FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball y r).trans
    ((Metric.ball_subset_ball (by linarith : r ≤ 3*r/2)).trans (cube_eq_ball hn₁ y (by positivity)).ge)
  have hVol : ENNReal.ofReal β * volume E ≤ ENNReal.ofReal α * volume D := by
    have hVolE : volume E = ENNReal.ofReal ((3*r)^n) := by
      rw [show E = Metric.ball y (3*r/2) from cube_eq_ball hn₁ y (by positivity)]
      simpa only [Fintype.card_fin, show 2*(3*r/2)=3*r by ring] using Real.volume_pi_ball y (by positivity : 0 < 3*r/2)
    have hInner := measure_mono (μ := volume) (cube_inner_subset_physical hn₁ y hr)
    rw [Real.volume_pi_ball y (by positivity), Fintype.card_fin] at hInner
    rw [hVolE, ← ENNReal.ofReal_mul hβ.le]
    refine le_trans ?_ (show ENNReal.ofReal α * ENNReal.ofReal ((2*(r/(n:ℝ)))^n) ≤
      ENNReal.ofReal α * volume D by gcongr)
    rw [← ENNReal.ofReal_mul hα.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [β]
    rw [mul_assoc, ← mul_pow]
    have hrw : 2/(3*(n:ℝ))*(3*r) = 2*(r/(n:ℝ)) := by
      field_simp
    rw [hrw]
  have hFracENN : ENNReal.ofReal β * volume E ≤ volume (E ∩ {x | M ≤ u (x,s)}) :=
    hVol.trans (hDonor.trans (measure_mono fun x hx => ⟨hDE hx.1, hx.2⟩))
  have hEfin : volume E < ⊤ := by
    rw [show E = Metric.ball y (3*r/2) from cube_eq_ball hn₁ y (by positivity)]
    exact Metric.isBounded_ball.measure_lt_top
  have hFrac := ENNReal.toReal_mono (ne_top_of_le_ne_top hEfin.ne (measure_mono inter_subset_left))
    hFracENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le] at hFrac
  have hT : b^(p.val-2)*(η*M)^(2-p.val)*δ*(3*r/2)^p.val = T := by
    dsimp only [T, B]
    rw [Real.mul_rpow hη.1.le hM.le, show 3*r/2 = (3/2)*r by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/2) hr.le]
    ring
  have hCover' : closure (Continuity.cube (16*(3*r/2)) y) ×ˢ Icc s (s+T) ⊆ U :=
    (Set.prod_mono (cube_room_subset_physical hn₁ y hr) subset_rfl).trans hCover
  have hNon' : ∀ᵐ z ∂volume.restrict (Continuity.cube (16*(3*r/2)) y ×ˢ Ioo s (s+T)), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono
      ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hCover') le_rfl) hNon
  have hUse := hExpand A hA y s M (3*r/2) hM (by positivity) U u G hu
  dsimp only at hUse
  rw [hT] at hUse
  have hOut : quantitativePhysicalBall y (3*r) ⊆ Continuity.cube (2*(3*r/2)) y := by
    rw [cube_eq_ball hn₁ y (by positivity), show 2*(3*r/2)=3*r by ring]
    exact FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball y _
  exact ae_mono (Measure.restrict_mono (Set.prod_mono hOut subset_rfl) le_rfl)
    (hUse hCover' hNon' hTrace hFrac)

open Regularity.Internal.LocalEnergy.Degenerate (IsL2LebesgueSlice measurePreserving_right_collar)

private theorem abs_deviation_le_eLpNorm {n : ℕ} (μ : Measure (Space n))
    {f : Space n → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, |f x| ∂μ) = eLpNorm f 1 μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal hf.abs
    (Eventually.of_forall fun _ => abs_nonneg _)]
  exact lintegral_congr fun _ => (Real.enorm_eq_ofReal_abs _).symm

/-- On a finite-measure set, joint integrability and a right L² trace give a right-averaged L¹ trace
and a right-averaged trace of the mass against an almost-everywhere strongly measurable weight
with absolute value at most one. -/
private theorem right_trace_and_weighted_mass_of_l2 {n : ℕ} {D : Set (Space n)}
    (hDf : volume D ≠ ⊤) {s c : ℝ} (hsc : s < c) {u : Space n × ℝ → ℝ}
    (hu : Integrable u ((volume.restrict D).prod (volume.restrict (Ioo s c))))
    (hSlice : IsL2LebesgueSlice D u s 1) (w : Space n → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict D)) (hw₁ : ∀ x, |w x| ≤ 1) :
    Continuity.RightTrace D s u ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ a in Ioo 0 h,
        ENNReal.ofReal |(∫ x in D, u (x,s+a)*w x)-(∫ x in D, u (x,s)*w x)|)
        (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure (Space n) := volume.restrict D
  let τ : Measure ℝ := volume.restrict (Ioo s c)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  let f₀ := fun x => u (x,s)
  have hf₀ : Integrable f₀ μ := hSlice.1.integrable (by norm_num)
  let e := fun z : Space n × ℝ => u z - f₀ z.1
  have he : Integrable e (μ.prod τ) := hu.sub (hf₀.comp_fst τ)
  let F := fun t => ∫ x, |e (x,t)| ∂μ
  have hFi : Integrable F τ := he.abs.integral_prod_right
  let K := (μ univ)^((1:ℝ)/2)
  have hK : K ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have hLimit : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      (∫⁻ a in Ioo 0 h, ENNReal.ofReal (F (s+a)))) (𝓝[>] 0) (𝓝 0) := by
    have hL2 : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        (∫⁻ a in Ioo 0 h, eLpNorm (fun x => e (x,s+a)) 2 μ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [one_mul] using hSlice.2
    have hLimit' := (ENNReal.Tendsto.mul_const (b := K) hL2 (Or.inr hK))
    rw [zero_mul] at hLimit'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hLimit' (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (sub_pos.mpr hsc)).filter_mono nhdsWithin_le_nhds] with h hh hhc
    have hμ : volume.restrict (Ioo s (s+h)) ≤ τ :=
      Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith only [hhc])) le_rfl
    have hmp : MeasurePreserving (fun a : ℝ => s+a) (volume.restrict (Ioo 0 h))
        (volume.restrict (Ioo s (s+h))) := by
      simpa only [add_sub_cancel_left] using measurePreserving_right_collar s (s+h)
    have hSections := hmp.quasiMeasurePreserving.ae (ae_mono hμ he.prod_left_ae)
    rw [mul_assoc, ← lintegral_mul_const' _ _ hK]
    apply mul_le_mul' le_rfl
    apply lintegral_mono_ae
    filter_upwards [hSections] with a ha
    rw [show ENNReal.ofReal (F (s+a)) = eLpNorm (fun x => e (x,s+a)) 1 μ from
      abs_deviation_le_eLpNorm μ ha]
    simpa only [K, show (1:ℝ)/ENNReal.toReal 1-1/ENNReal.toReal 2 = (1:ℝ)/2 by norm_num] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) ha.1
  constructor
  · refine ⟨hf₀, ⟨c-s, sub_pos.mpr hsc, ?_⟩, ?_⟩
    · change Integrable e (μ.prod (volume.restrict (Ioo s (s+(c-s)))))
      rw [show s+(c-s)=c by linarith only]
      exact he
    · intro ε hε
      have hEvent := hLimit.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
      obtain ⟨d,hd,hSmall⟩ := Metric.mem_nhdsWithin_iff.mp hEvent
      refine ⟨min d (c-s), lt_min hd (sub_pos.mpr hsc), ?_⟩
      intro h hh hhD
      have hhc : h < c-s := hhD.trans_le (min_le_right _ _)
      have hd' : dist h 0 < d := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh]
        exact hhD.trans_le (min_le_left _ _)
      have hlt := hSmall ⟨hd',hh⟩
      change ENNReal.ofReal h⁻¹ * (∫⁻ a in Ioo 0 h, ENNReal.ofReal (F (s+a))) < ENNReal.ofReal ε at hlt
      have hmp : MeasurePreserving (fun a : ℝ => s+a) (volume.restrict (Ioo 0 h))
          (volume.restrict (Ioo s (s+h))) := by
        simpa only [add_sub_cancel_left] using measurePreserving_right_collar s (s+h)
      have hμ : volume.restrict (Ioo s (s+h)) ≤ τ :=
        Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith only [hhc])) le_rfl
      have hFi' : Integrable (fun a => F (s+a)) (volume.restrict (Ioo 0 h)) :=
        hmp.integrable_comp_of_integrable (hFi.mono_measure hμ)
      have hChange : (∫ a in Ioo 0 h, F (s+a)) = ∫ a in Ioo s (s+h), F a :=
        hmp.integral_comp (Homeomorph.addLeft s).measurableEmbedding F
      rw [← ofReal_integral_eq_lintegral_ofReal hFi'
        (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _),
        hChange, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)] at hlt
      have hReal := (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt
      rw [← div_eq_inv_mul, div_lt_iff₀ hh] at hReal
      exact hReal
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (sub_pos.mpr hsc)).filter_mono nhdsWithin_le_nhds] with h hh hhc
    have hμ : volume.restrict (Ioo s (s+h)) ≤ τ :=
      Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith only [hhc])) le_rfl
    have hmp : MeasurePreserving (fun a : ℝ => s+a) (volume.restrict (Ioo 0 h))
        (volume.restrict (Ioo s (s+h))) := by
      simpa only [add_sub_cancel_left] using measurePreserving_right_collar s (s+h)
    have hSections := hmp.quasiMeasurePreserving.ae (ae_mono hμ hu.prod_left_ae)
    apply mul_le_mul' le_rfl
    apply lintegral_mono_ae
    filter_upwards [hSections] with a ha
    have hWeighted {f : Space n → ℝ} (hf : Integrable f μ) :
        Integrable (fun x => f x * w x) μ := hf.norm.mono' (hf.1.mul hw) (by
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs (w x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hw₁ x))
    rw [← integral_sub (hWeighted ha) (hWeighted hf₀)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ x, ‖u (x,s+a)*w x-f₀ x*w x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ F (s+a) := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (ha.sub hf₀).abs
        filter_upwards with x
        rw [← sub_mul,norm_mul,Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hw₁ x)

private theorem hot_open_compact_core_source {n : ℕ} (D : Set (Space n × ℝ))
    (hDopen : IsOpen D) (hDfinite : volume D < ⊤) :
    ∀ ε : ℝ, 0 < ε →
      ∃ K : Set (Space n × ℝ), IsCompact K ∧ K ⊆ D ∧
        volume (D \ K) < ENNReal.ofReal ε := by
  intro ε hε
  have hεe : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  by_cases hDzero : volume D = 0
  · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
    simpa [hDzero] using hεe
  · have hDpos : 0 < volume D := pos_iff_ne_zero.mpr hDzero
    have hregular : MeasureTheory.Measure.InnerRegularWRT
        (volume : MeasureTheory.Measure (Space n × ℝ)) IsCompact IsOpen :=
      MeasureTheory.Measure.Regular.innerRegular
        (μ := (volume : MeasureTheory.Measure (Space n × ℝ)))
    have hregularD := hregular.measure_eq_iSup hDopen
    by_cases hεle : ENNReal.ofReal ε ≤ volume D
    · have hthreshold : volume D - ENNReal.ofReal ε < volume D :=
        ENNReal.sub_lt_self hDfinite.ne hDzero hεe.ne'
      rw [hregularD] at hthreshold
      rcases (lt_iSup_iff).mp hthreshold with ⟨K, hKthreshold⟩
      rcases (lt_iSup_iff).mp hKthreshold with ⟨hKD, hKthreshold⟩
      rcases (lt_iSup_iff).mp hKthreshold with ⟨hKcompact, hKmeasure⟩
      rw [← hregularD] at hKmeasure
      have hKleD : volume K ≤ volume D := measure_mono hKD
      have hKfinite : volume K ≠ ⊤ := hKcompact.measure_lt_top.ne
      have hdiff : volume (D \ K) = volume D - volume K := by
        exact measure_sdiff hKD hKcompact.measurableSet.nullMeasurableSet hKfinite
      refine ⟨K, hKcompact, hKD, ?_⟩
      rw [hdiff]
      have hnear : volume D < volume K + ENNReal.ofReal ε := by
        calc
          volume D = (volume D - ENNReal.ofReal ε) + ENNReal.ofReal ε :=
            (tsub_add_cancel_of_le hεle).symm
          _ < volume K + ENNReal.ofReal ε :=
            (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal ε)
              ENNReal.ofReal_ne_top).2 hKmeasure
      have hnear' : (volume D - volume K) + volume K <
          ENNReal.ofReal ε + volume K := by
        rw [tsub_add_cancel_of_le hKleD]
        simpa only [add_comm] using hnear
      exact (ENNReal.add_lt_add_iff_right (a := volume K) hKfinite).mp hnear'
    · have hDltε : volume D < ENNReal.ofReal ε := lt_of_not_ge hεle
      have hthreshold : (0:ENNReal) < volume D := hDpos
      rw [hregularD] at hthreshold
      rcases (lt_iSup_iff).mp hthreshold with ⟨K, hKthreshold⟩
      rcases (lt_iSup_iff).mp hKthreshold with ⟨hKD, hKthreshold⟩
      rcases (lt_iSup_iff).mp hKthreshold with ⟨hKcompact, hKmeasure⟩
      have hKleD : volume K ≤ volume D := measure_mono hKD
      have hKfinite : volume K ≠ ⊤ := hKcompact.measure_lt_top.ne
      have hdiff : volume (D \ K) = volume D - volume K := by
        exact measure_sdiff hKD hKcompact.measurableSet.nullMeasurableSet hKfinite
      refine ⟨K, hKcompact, hKD, ?_⟩
      rw [hdiff]
      calc
        volume D - volume K < volume D :=
          ENNReal.sub_lt_self hDfinite.ne hDzero hKmeasure.ne'
        _ < ENNReal.ofReal ε := hDltε

/-- A compact core reduces an open countable or uncountable box cover to a
finite delayed-gain cover with an arbitrarily small residual. -/
private theorem hot_delayed_finite_box_cover_source {n : ℕ} (p : Exponent)
    (Q D : Set (Space n × ℝ)) (hQopen : IsOpen Q) (hDopen : IsOpen D)
    (hDfinite : volume D < ⊤) (hDQ : D ⊆ Q)
    (N ϱ δ Cx : ℝ) (u : Space n × ℝ → ℝ)
    {ι : Type*} (B : ι → Set (Space n × ℝ))
    (x : ι → Space n) (r s : ι → ℝ)
    (hB : ∀ i, B i = quantitativePhysicalBall (x i) (r i) ×ˢ
      Ioo (s i-N^(2-p.val)*(r i)^p.val) (s i+N^(2-p.val)*(r i)^p.val))
    (hcover : D ⊆ ⋃ i, B i)
    (hcenter : ∀ i, x i ∈ quantitativePhysicalBall 0 2)
    (hradius : ∀ i, 0 < r i ∧ r i ≤ ϱ)
    (hspace : ∀ i, quantitativePhysicalBall (x i) (Cx*r i) ⊆ quantitativePhysicalBall 0 8)
    (hdensity : ∀ i, ENNReal.ofReal δ*volume (B i) <
      volume (B i ∩ Q ∩ {z | N < u z})) :
    ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∃ x' : Fin J → Space n, ∃ r' s' : Fin J → ℝ,
        (∀ j, x' j ∈ quantitativePhysicalBall 0 2) ∧
        (∀ j, 0 < r' j ∧ r' j ≤ ϱ) ∧
        (∀ j, quantitativePhysicalBall (x' j) (Cx*r' j) ⊆ quantitativePhysicalBall 0 8) ∧
        (∀ j, ENNReal.ofReal δ*volume (quantitativePhysicalBall (x' j) (r' j) ×ˢ
          Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
            (s' j+N^(2-p.val)*(r' j)^p.val)) <
          volume ((quantitativePhysicalBall (x' j) (r' j) ×ˢ
            Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
              (s' j+N^(2-p.val)*(r' j)^p.val)) ∩ Q ∩ {z | N < u z})) ∧
        volume (D \ (⋃ j, (quantitativePhysicalBall (x' j) (r' j) ×ˢ
          Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
            (s' j+N^(2-p.val)*(r' j)^p.val)) ∩ Q)) < ENNReal.ofReal ε := by
  classical
  intro ε hε
  obtain ⟨K,hKcompact,hKD,hKsmall⟩ :=
    hot_open_compact_core_source D hDopen hDfinite ε hε
  let U : ι → Set (Space n × ℝ) := fun i => B i ∩ Q
  have hUopen : ∀ i, IsOpen (U i) := fun i => by
    dsimp [U]
    rw [hB i]
    exact (isOpen_spatialBall _ _).prod isOpen_Ioo |>.inter hQopen
  have hKU : K ⊆ ⋃ i, U i := by
    intro z hz
    have hzD : z ∈ D := hKD hz
    have hzB : z ∈ ⋃ i, B i := hcover hzD
    rcases mem_iUnion.mp hzB with ⟨i,hi⟩
    exact mem_iUnion.mpr ⟨i,⟨hi,hDQ hzD⟩⟩
  obtain ⟨T,hKT⟩ := hKcompact.elim_finite_subcover U hUopen hKU
  let T' := {i : ι // i ∈ T}
  have hT'fintype : Fintype T' := Finset.fintypeCoeSort T
  let J : ℕ := @Fintype.card T' hT'fintype
  let e : T' ≃ Fin J := @Fintype.equivFin T' hT'fintype
  let idx : Fin J → ι := fun j => (e.symm j).val
  let x' : Fin J → Space n := fun j => x (idx j)
  let r' : Fin J → ℝ := fun j => r (idx j)
  let s' : Fin J → ℝ := fun j => s (idx j)
  have hKfinite : K ⊆ ⋃ j, U (idx j) := by
    intro z hz
    rcases mem_iUnion₂.mp (hKT hz) with ⟨i,hi,hzU⟩
    let j : Fin J := e ⟨i,hi⟩
    have hidx : idx j = i := by simp [idx,j]
    exact mem_iUnion.mpr ⟨j, by simpa only [hidx] using hzU⟩
  have hremSubset : D \ (⋃ j, U (idx j)) ⊆ D \ K := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    intro hzK
    exact hz.2 (hKfinite hzK)
  have hrem : volume (D \ (⋃ j, U (idx j))) < ENNReal.ofReal ε :=
    (measure_mono hremSubset).trans_lt hKsmall
  have hboxFin (j : Fin J) : B (idx j) =
      quantitativePhysicalBall (x' j) (r' j) ×ˢ
        Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
          (s' j+N^(2-p.val)*(r' j)^p.val) := by
    rw [hB (idx j)]
  have hunion : (⋃ j, U (idx j)) =
      ⋃ j, (quantitativePhysicalBall (x' j) (r' j) ×ˢ
        Ioo (s' j-N^(2-p.val)*(r' j)^p.val)
          (s' j+N^(2-p.val)*(r' j)^p.val)) ∩ Q := by
    apply Set.iUnion_congr
    intro j
    dsimp [U]
    rw [hboxFin j]
  refine ⟨J,x',r',s',?_,?_,?_,?_,?_⟩
  · intro j
    exact hcenter (idx j)
  · intro j
    exact hradius (idx j)
  · intro j
    exact hspace (idx j)
  · intro j
    simpa only [hboxFin j] using hdensity (idx j)
  · rw [← hunion]
    exact hrem

/-- The stopping set's expanded Whitney cylinders provide the finite box
cover required by the delayed-gain estimate. -/
private theorem hot_delayed_ball_measure_source {n : ℕ} (x : Space n)
    (r : ℝ) : volume (quantitativePhysicalBall x r) =
      volume (Metric.ball (PParabolic.HilbertVec.ofVec x) r) := by
  have hvolmap : Measure.map (PParabolic.HilbertVec.ofVec (n := n))
      (volume : Measure (Space n)) = (volume : Measure (PParabolic.HilbertVec n)) :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq
  have hm : Measurable (PParabolic.HilbertVec.ofVec (n := n)) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.measurable
  have hpre : PParabolic.HilbertVec.ofVec ⁻¹' Metric.ball (PParabolic.HilbertVec.ofVec x) r =
      quantitativePhysicalBall x r := by
    ext y
    have hsub : PParabolic.HilbertVec.ofVec y-PParabolic.HilbertVec.ofVec x =
        PParabolic.HilbertVec.ofVec (y-x) := by
      apply PiLp.ext
      intro i
      rfl
    have hdist : dist (PParabolic.HilbertVec.ofVec y) (PParabolic.HilbertVec.ofVec x) =
        PParabolic.spatialLength (y-x) := by
      rw [dist_eq_norm, hsub, ← PParabolic.Analysis.spatialLength_eq_norm]
    change dist (PParabolic.HilbertVec.ofVec y) (PParabolic.HilbertVec.ofVec x) < r ↔
      PParabolic.spatialLength (y-x) < r
    rw [hdist]
  rw [← hvolmap, Measure.map_apply hm Metric.isOpen_ball.measurableSet, hpre]

private theorem hot_delayed_box_volume_scale_source {n : ℕ} (p N : ℝ)
    (x : Space n) (s a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    volume (quantitativePhysicalBall x (a*r) ×ˢ
      Ioo (s-N^(2-p)*(a*r)^p) (s+N^(2-p)*(a*r)^p)) =
      ENNReal.ofReal (a^((n:ℝ)+p)) *
        volume (quantitativePhysicalBall x r ×ˢ
          Ioo (s-N^(2-p)*r^p) (s+N^(2-p)*r^p)) := by
  have htime : ENNReal.ofReal
      ((s+N^(2-p)*(a*r)^p)-(s-N^(2-p)*(a*r)^p)) =
      ENNReal.ofReal (a^p) * ENNReal.ofReal
        ((s+N^(2-p)*r^p)-(s-N^(2-p)*r^p)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    congr 1
    rw [Real.mul_rpow ha.le hr.le]
    ring
  have hspace : volume (quantitativePhysicalBall x (a*r)) =
      ENNReal.ofReal (a^(n:ℝ)) * volume (quantitativePhysicalBall x r) := by
    rw [hot_delayed_ball_measure_source, hot_delayed_ball_measure_source,
      Measure.addHaar_ball_mul_of_pos volume (PParabolic.HilbertVec.ofVec x) ha r,
      Measure.addHaar_ball_center volume (PParabolic.HilbertVec.ofVec x) r,
      finrank_euclideanSpace_fin]
    have hcast : (a:ℝ)^(n:ℝ) = a^n := Real.rpow_natCast a n
    rw [← hcast]
  rw [Measure.volume_eq_prod (Space n) ℝ, Measure.prod_prod,
    Measure.prod_prod, hspace, Real.volume_Ioo, Real.volume_Ioo, htime]
  rw [Real.rpow_add ha, Real.rpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg ha.le n)]
  ring

private theorem hot_stopping_finite_cover_stage_source {n : ℕ} (p : Exponent)
    (N ϱ δ t0 T0 Cx : ℝ) (hδ : 0 < δ) (u : Space n × ℝ → ℝ)
    (hspaceRaw : ∀ x ∈ quantitativePhysicalBall (0 : Space n) 2, ∀ r ∈ Ioo 0 ϱ,
      quantitativePhysicalBall x (Cx*(3*r)) ⊆ quantitativePhysicalBall 0 8) :
    ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∃ x : Fin J → Space n, ∃ r s : Fin J → ℝ,
        (∀ j, x j ∈ quantitativePhysicalBall 0 2) ∧
        (∀ j, 0 < r j ∧ r j ≤ 3*ϱ) ∧
        (∀ j, quantitativePhysicalBall (x j) (Cx*r j) ⊆ quantitativePhysicalBall 0 8) ∧
        (∀ j, ENNReal.ofReal ((3:ℝ)^(-((n:ℝ)+p.val))*δ) *
          volume (quantitativePhysicalBall (x j) (r j) ×ˢ
            Ioo (s j-N^(2-p.val)*(r j)^p.val)
              (s j+N^(2-p.val)*(r j)^p.val)) <
          volume ((quantitativePhysicalBall (x j) (r j) ×ˢ
            Ioo (s j-N^(2-p.val)*(r j)^p.val)
              (s j+N^(2-p.val)*(r j)^p.val)) ∩
            (quantitativePhysicalBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) ∧
        let Q : Set (Space n × ℝ) :=
          quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0)
        let E : Set (Space n × ℝ) := Q ∩ {z | N < u z}
        let D : Set (Space n × ℝ) := Q ∩
          ⋃ z ∈ Q, ⋃ r₀ ∈ Ioo 0 ϱ,
            ⋃ (_ : ENNReal.ofReal δ * volume
              (quantitativePhysicalBall z.1 r₀ ×ˢ Ioo
                (z.2-N^(2-p.val)*r₀^p.val) (z.2+N^(2-p.val)*r₀^p.val)) <
              volume (E ∩ (quantitativePhysicalBall z.1 (3*r₀) ×ˢ Ioo
                (z.2-N^(2-p.val)*(3*r₀)^p.val)
                (z.2+N^(2-p.val)*(3*r₀)^p.val)))),
              quantitativePhysicalBall z.1 (3*r₀) ×ˢ Ioo
                (z.2-N^(2-p.val)*(3*r₀)^p.val)
                (z.2+N^(2-p.val)*(3*r₀)^p.val)
        volume (D \
          (⋃ j, (quantitativePhysicalBall (x j) (r j) ×ˢ
            Ioo (s j-N^(2-p.val)*(r j)^p.val)
              (s j+N^(2-p.val)*(r j)^p.val)) ∩ Q)) < ENNReal.ofReal ε := by
  classical
  let Q : Set (Space n × ℝ) :=
    quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0)
  let E : Set (Space n × ℝ) := Q ∩ {z | N < u z}
  let D : Set (Space n × ℝ) := Q ∩
    ⋃ z ∈ Q, ⋃ r₀ ∈ Ioo 0 ϱ,
      ⋃ (_ : ENNReal.ofReal δ * volume (quantitativePhysicalBall z.1 r₀ ×ˢ
        Ioo (z.2-N^(2-p.val)*r₀^p.val) (z.2+N^(2-p.val)*r₀^p.val)) <
        volume (E ∩ (quantitativePhysicalBall z.1 (3*r₀) ×ˢ
          Ioo (z.2-N^(2-p.val)*(3*r₀)^p.val)
            (z.2+N^(2-p.val)*(3*r₀)^p.val)))),
        quantitativePhysicalBall z.1 (3*r₀) ×ˢ
          Ioo (z.2-N^(2-p.val)*(3*r₀)^p.val)
            (z.2+N^(2-p.val)*(3*r₀)^p.val)
  have hQopen : IsOpen Q := by
    dsimp [Q]
    exact (isOpen_spatialBall _ _).prod isOpen_Ioo
  have hDopen : IsOpen D := by
    dsimp [D]
    apply hQopen.inter
    apply isOpen_iUnion; intro z
    apply isOpen_iUnion; intro hz
    apply isOpen_iUnion; intro r
    apply isOpen_iUnion; intro hrϱ
    apply isOpen_iUnion; intro hqual
    exact (isOpen_spatialBall _ _).prod isOpen_Ioo
  have hDQ : D ⊆ Q := by
    intro z hz
    exact hz.1
  have hQbounded : Bornology.IsBounded Q := by
    dsimp [Q]
    exact (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) 2).prod
      (Metric.isBounded_Ioo t0 (t0+T0))
  have hDfinite : volume D < ⊤ :=
    (hQbounded.subset hDQ).measure_lt_top
  let ι : Type := {w : (Space n × ℝ) × ℝ //
    w.1 ∈ Q ∧ 0 < w.2 ∧ w.2 < ϱ ∧
      ENNReal.ofReal δ * volume (quantitativePhysicalBall w.1.1 w.2 ×ˢ
        Ioo (w.1.2-N^(2-p.val)*w.2^p.val)
          (w.1.2+N^(2-p.val)*w.2^p.val)) <
      volume (E ∩ (quantitativePhysicalBall w.1.1 (3*w.2) ×ˢ
        Ioo (w.1.2-N^(2-p.val)*(3*w.2)^p.val)
          (w.1.2+N^(2-p.val)*(3*w.2)^p.val)))}
  let B : ι → Set (Space n × ℝ) := fun i =>
    quantitativePhysicalBall i.val.1.1 (3*i.val.2) ×ˢ
      Ioo (i.val.1.2-N^(2-p.val)*(3*i.val.2)^p.val)
        (i.val.1.2+N^(2-p.val)*(3*i.val.2)^p.val)
  let x : ι → Space n := fun i => i.val.1.1
  let r : ι → ℝ := fun i => 3*i.val.2
  let s : ι → ℝ := fun i => i.val.1.2
  have hB (i : ι) : B i = quantitativePhysicalBall (x i) (r i) ×ˢ
      Ioo (s i-N^(2-p.val)*(r i)^p.val)
        (s i+N^(2-p.val)*(r i)^p.val) := by
    rfl
  have hcover : D ⊆ ⋃ i, B i := by
    intro z hz
    change z ∈ Q ∧ z ∈ _ at hz
    rcases hz with ⟨_, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨w, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨hwQ, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨r₀, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨hr₀, hzStop⟩
    rcases mem_iUnion.mp hzStop with ⟨hqual, hzb⟩
    have hr₀ϱ : r₀ < ϱ := hr₀.2
    have hr₀pos : 0 < r₀ := hr₀.1
    let i : ι := ⟨(w,r₀),hwQ,hr₀pos,hr₀ϱ,hqual⟩
    exact mem_iUnion.mpr ⟨i, by simpa [B,i] using hzb⟩
  have hcenter : ∀ i, x i ∈ quantitativePhysicalBall (0 : Space n) 2 := by
    intro i
    exact i.property.1.1
  have hradius : ∀ i, 0 < r i ∧ r i ≤ 3*ϱ := by
    intro i
    rcases i.property.2 with ⟨hi0,hiϱ,_⟩
    dsimp [r]
    constructor <;> linarith
  have hspace : ∀ i, quantitativePhysicalBall (x i) (Cx*r i) ⊆ quantitativePhysicalBall 0 8 := by
    intro i
    rcases i.property.2 with ⟨hi0,hiϱ,_⟩
    simpa only [x,r] using
      hspaceRaw (x i) (hcenter i) (i.val.2) ⟨hi0,hiϱ⟩
  have hscale (i : ι) :
      volume (B i) = ENNReal.ofReal ((3:ℝ)^((n:ℝ)+p.val)) *
        volume (quantitativePhysicalBall (x i) i.val.2 ×ˢ
          Ioo (s i-N^(2-p.val)*i.val.2^p.val)
            (s i+N^(2-p.val)*i.val.2^p.val)) := by
    dsimp [B,x,s]
    exact hot_delayed_box_volume_scale_source p.val N i.val.1.1 i.val.1.2
      3 i.val.2 (by norm_num) i.property.2.1
  have hdensity : ∀ i, ENNReal.ofReal
      ((3:ℝ)^(-((n:ℝ)+p.val))*δ) * volume (B i) <
        volume (B i ∩ Q ∩ {z | N < u z}) := by
    intro i
    rcases i.property.2 with ⟨_,_,hqual⟩
    have hpower : (3:ℝ)^(-((n:ℝ)+p.val)) *
        (3:ℝ)^((n:ℝ)+p.val) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
      norm_num
    have hreal : ((3:ℝ)^(-((n:ℝ)+p.val))*δ) *
        (3:ℝ)^((n:ℝ)+p.val) = δ := by
      calc
        _ = δ * ((3:ℝ)^(-((n:ℝ)+p.val)) *
            (3:ℝ)^((n:ℝ)+p.val)) := by ring
        _ = δ := by rw [hpower, mul_one]
    have hmass : ENNReal.ofReal
        ((3:ℝ)^(-((n:ℝ)+p.val))*δ) * volume (B i) =
        ENNReal.ofReal δ *
          volume (quantitativePhysicalBall (x i) i.val.2 ×ˢ
            Ioo (s i-N^(2-p.val)*i.val.2^p.val)
              (s i+N^(2-p.val)*i.val.2^p.val)) := by
      rw [hscale, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg
          (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) _) hδ.le), hreal]
    have hq : volume (E ∩ B i) = volume (B i ∩ Q ∩ {z | N < u z}) := by
      apply congrArg volume
      ext z
      simp [E, Q, B, and_assoc, and_left_comm, and_comm]
    have hineq : ENNReal.ofReal
        ((3:ℝ)^(-((n:ℝ)+p.val))*δ) * volume (B i) < volume (E ∩ B i) := by
      rw [hmass]
      exact hqual
    rw [← hq]
    exact hineq
  have hfinite := hot_delayed_finite_box_cover_source p Q D hQopen hDopen
    hDfinite hDQ N (3*ϱ) ((3:ℝ)^(-((n:ℝ)+p.val))*δ) Cx u B x r s
    hB hcover hcenter hradius hspace hdensity
  dsimp only
  intro ε hε
  obtain ⟨J,x',r',s',hx',hr',hsp',hden',hrem⟩ := hfinite ε hε
  exact ⟨J,x',r',s',hx',hr',hsp',hden',by simpa [D,Q] using hrem⟩

private theorem ball_of_mem_ball_subset {n : ℕ} {x y : Space n} {a r : ℝ}
    (hy : y ∈ quantitativePhysicalBall x a) :
    quantitativePhysicalBall y r ⊆ quantitativePhysicalBall x (a+r) := by
  intro z hz
  change spatialLength (z-y) < r at hz
  change spatialLength (y-x) < a at hy
  change spatialLength (z-x) < a+r
  have h := norm_add_le (HilbertVec.ofVecL n (z-y)) (HilbertVec.ofVecL n (y-x))
  rw [← map_add, sub_add_sub_cancel] at h
  simp only [← Analysis.spatialLength_eq_norm, HilbertVec.ofVecL_apply] at h
  exact h.trans_lt (by linarith only [hy,hz])

private theorem exists_raw_hot_expansion_long_clock {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) {ν Λ α : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ B γ : ℝ, 2 ≤ B ∧ γ ∈ Ioo 0 1 ∧
      ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
        {y : Space n} {s M r : ℝ} {U : Set (Space n × ℝ)}
        {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
        0 < M → 0 < r →
        let T := B*(M^(2-p.val)*r^p.val)
        quantitativePhysicalBall y (25*(n:ℝ)*r) ×ˢ Icc s (s+T) ⊆ U →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        Continuity.RightTrace (Continuity.cube (3*r/2) y) s u →
        ENNReal.ofReal α * volume (quantitativePhysicalBall y r) ≤
          volume {x ∈ quantitativePhysicalBall y r | M ≤ u (x,s)} →
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y (3*r)) (s+T/2) (s+T)),
          γ*M < u z := by
  obtain ⟨B₀,γ₀,hB₀,hγ₀,hExp⟩ := exists_raw_physical_hot_expansion hn p hp hν hΛ hα hα₁
  let d := min 1 (B₀/2)
  let scale : ℝ := d^(1/(p.val-2))
  let B := B₀*scale^(2-p.val)
  let γ := γ₀*scale/2
  have hd : 0 < d := lt_min one_pos (by positivity)
  have he : 0 < 1/(p.val-2) := one_div_pos.mpr (sub_pos.mpr hp)
  have hscale : 0 < scale := Real.rpow_pos_of_pos hd _
  have hscale₁ : scale ≤ 1 := Real.rpow_le_one (le_of_lt hd) (min_le_left _ _) he.le
  have hB : 2 ≤ B := by
    change 2 ≤ B₀*(d^(1/(p.val-2)))^(2-p.val)
    rw [← Real.rpow_mul hd.le, show 1/(p.val-2)*(2-p.val) = -1 by field_simp [ne_of_gt (sub_pos.mpr hp)]; ring,
      Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ hd).mpr (by linarith only [min_le_right (1:ℝ) (B₀/2)])
  have hγ : 0 < γ := half_pos (mul_pos hγ₀.1 hscale)
  have hγ₁ : γ < 1 := by
    have h := mul_le_of_le_one_right hγ₀.1.le hscale₁
    dsimp [γ]
    linarith only [h,hγ₀.2]
  refine ⟨B,γ,hB,⟨hγ,hγ₁⟩,?_⟩
  intro A hA y s M r U u G hM hr T hroom hu hnon htrace hdonor
  have hClock : B₀*(scale*M)^(2-p.val)*r^p.val = T := by
    dsimp [B,T]
    rw [Real.mul_rpow hscale.le hM.le]
    ring
  have hFrac : ENNReal.ofReal α * volume (quantitativePhysicalBall y r) ≤
      volume {x ∈ quantitativePhysicalBall y r | scale*M ≤ u (x,s)} :=
    hdonor.trans (measure_mono fun x hx =>
      ⟨hx.1,(mul_le_of_le_one_left hM.le hscale₁).trans hx.2⟩)
  have h := hExp (A := A) (y := y) (s := s) (M := scale*M) (r := r) (U := U) (u := u) (G := G)
    (mul_pos hscale hM) hr
  dsimp only at h
  rw [hClock] at h
  filter_upwards [h hroom hu hnon htrace hFrac] with z hz
  exact (show γ*M < γ₀*(scale*M) by dsimp [γ]; nlinarith only [mul_pos (mul_pos hγ₀.1 hscale) hM]).trans_le hz

/-- In dimension at least two and for p > 2, consider a nonnegative structural weak supersolution on
a domain containing the buffered cylinders. When the selected cylinders cover enough of the
tested region, the stopping step doubles the superlevel measure at a lower level over an
enlarged time window. -/
private theorem exists_raw_hot_stopping_gain {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ δ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ B γ ρmax : ℝ, 2 ≤ B ∧ γ ∈ Ioo 0 1 ∧ 0 < ρmax ∧
    ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
        {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
        (N ρ t0 T0 : ℝ), 0 < N → 0 < ρ → ρ ≤ ρmax → 0 < T0 →
      let top := t0+T0+B*(N^(2-p.val)*(3*ρ)^p.val)
      quantitativePhysicalBall (0 : Space n) 8 ×ˢ Ioo t0 top ⊆ U →
      closure (quantitativePhysicalBall (0 : Space n) 4) ×ˢ Icc t0 top ⊆ U →
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      let Q := quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0)
      let E := Q ∩ {z | N < u z}
      let P := fun (z : Space n × ℝ) r => quantitativePhysicalBall z.1 r ×ˢ
        Ioo (z.2-N^(2-p.val)*r^p.val) (z.2+N^(2-p.val)*r^p.val)
      let D := Q ∩ ⋃ z ∈ Q, ⋃ r ∈ Ioo 0 ρ,
        ⋃ (_ : ENNReal.ofReal δ*volume (P z r) < volume (E ∩ P z (3*r))), P z (3*r)
      (32:ℝ≥0∞)*volume E ≤ volume D →
      2*volume E ≤ volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ
        Ioo t0 top) ∩ {z | γ*N < u z}) := by
  let α := (3:ℝ)^(-((n:ℝ)+p.val))*δ
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := by
    dsimp [α]
    exact mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [p.pos, Nat.cast_nonneg (α := ℝ) n]))
      (by positivity) hδ₁.le
  obtain ⟨B,γ,hB,hγ,hExp⟩ := exists_raw_hot_expansion_long_clock hn p hp hν hΛ hα hα₁
  have hn₁ : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  let ρmax := 1/(100*(n:ℝ))
  refine ⟨B,γ,ρmax,hB,hγ,by dsimp [ρmax]; positivity,?_⟩
  intro A hA U u G N ρ t0 T0 hN hρ hρmax hT top hroom hbuf hu hnon Q E P D hsmall
  have hBpos : 0 < B := by linarith
  have hρ' : 0 < 3*ρ := by positivity
  have hsmallr : ∀ r, r ≤ 3*ρ → (25*(n:ℝ))*r ≤ 1 := by
    intro r hr
    have hx := (le_div_iff₀ (show 0 < 100*(n:ℝ) by positivity)).mp hρmax
    nlinarith only [hx,mul_le_mul_of_nonneg_left hr (show 0 ≤ 25*(n:ℝ) by positivity)]
  have hρ₁ : 3*ρ ≤ 1 := by
    have hx := hsmallr (3*ρ) le_rfl
    nlinarith only [hx,mul_le_mul_of_nonneg_right hn' hρ'.le]
  let F := quantitativePhysicalBall (0 : Space n) 4
  have hFopen : IsOpen F := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hFbd := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) 4
  have hFfin : volume F ≠ ⊤ := hFbd.measure_lt_top.ne
  have htTop : t0+T0 < top := lt_add_of_pos_right _
    (mul_pos hBpos (mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hρ' _)))
  have htime : t0 < top := (lt_add_of_pos_right t0 hT).trans htTop
  have hL := hu.1.rawEnergy.2.2 F hFopen hFbd.isCompact_closure t0 top htime hbuf
  let : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_restrict.mpr hFfin
  let : IsFiniteMeasure (volume.restrict (Ioo t0 top)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (Equation.LocalEnergy.Weak.cylinderMeasure F t0 top) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict F).prod (volume.restrict (Ioo t0 top))))
  have hInt : Integrable u ((volume.restrict F).prod (volume.restrict (Ioo t0 top))) :=
    hL.value_memLp.integrable p.q_one_lt.le
  have hpq : (2 : ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  let Good := fun τ => IsL2LebesgueSlice F u τ 1
  have hGood : ∀ᵐ τ ∂volume.restrict (Ioo t0 (t0+T0)), Good τ :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htTop.le)
      ((Regularity.Internal.LocalEnergy.Degenerate.ae_original_l2_lebesgue_slices
        F hFfin t0 top u (hL.value_memLp.mono_exponent hpq)).mono fun _ ht => ht.1)
  let Cx := 25*(n:ℝ)
  have hPlace (y : Space n) (hy : y ∈ quantitativePhysicalBall (0 : Space n) 2)
      (r : ℝ) (hr : r ≤ 3*ρ) : quantitativePhysicalBall y (Cx*r) ⊆ F :=
    (ball_of_mem_ball_subset hy).trans
      (Propagation.quantitativePhysicalBall_mono _ (by have := hsmallr r hr; dsimp [Cx]; linarith))
  have hSpace (y : Space n) (hy : y ∈ quantitativePhysicalBall (0 : Space n) 2)
      (r : ℝ) (hr : r ∈ Ioo 0 ρ) :
      quantitativePhysicalBall y (Cx*(3*r)) ⊆ quantitativePhysicalBall (0 : Space n) 8 :=
    (hPlace y hy (3*r) (by linarith only [hr.2])).trans
      (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
  have hCover := hot_stopping_finite_cover_stage_source p N ρ δ t0 T0 Cx hδ u hSpace
  have hDopen : IsOpen D := by
    apply ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo).inter
    apply isOpen_iUnion; intro z
    apply isOpen_iUnion; intro hz
    apply isOpen_iUnion; intro r
    apply isOpen_iUnion; intro hr
    apply isOpen_iUnion; intro hqual
    exact (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  have hExp' (y : Space n) (r τ : ℝ) (hy : y ∈ quantitativePhysicalBall 0 2)
      (hr : 0 < r) (hrρ : r ≤ 3*ρ) (_ : quantitativePhysicalBall y (Cx*r) ⊆ quantitativePhysicalBall 0 8)
      (hτ : τ ∈ Ioo t0 (t0+T0) ∧ Good τ)
      (hden : ENNReal.ofReal α * volume (quantitativePhysicalBall y r) <
        volume {x ∈ quantitativePhysicalBall y r | N < u (x,τ)})
      (_ : Ioo (τ+(B/2)*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆ Ioo t0 top) :
      ∀ᵐ z ∂volume.restrict (quantitativePhysicalBall y (3*r) ×ˢ
        Ioo (τ+(B/2)*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z := by
    let T := B*(N^(2-p.val)*r^p.val)
    have hτTop : τ < top := hτ.1.2.trans htTop
    have hTop : τ+T < top := by
      have hx := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrρ p.pos.le)
          (Real.rpow_nonneg hN.le (2-p.val))) hBpos.le
      dsimp [T,top]
      linarith only [hx,hτ.1.2]
    have hF' := hPlace y hy r hrρ
    have hRoom' : quantitativePhysicalBall y (Cx*r) ×ˢ Icc τ (τ+T) ⊆ U := by
      apply (Set.prod_mono (hF'.trans (Propagation.quantitativePhysicalBall_mono _ (by norm_num))) ?_).trans hroom
      intro t ht
      exact ⟨hτ.1.1.trans_le ht.1,ht.2.trans_lt hTop⟩
    let L := Continuity.cube (3*r/2) y
    have hLF : L ⊆ F := by
      apply subset_trans _ hF'
      apply subset_trans _ (cube_room_subset_physical hn₁ y hr)
      apply subset_trans _ subset_closure
      dsimp only [L]
      rw [cube_eq_ball hn₁ y (by positivity),cube_eq_ball hn₁ y (by positivity)]
      exact Metric.ball_subset_ball (by linarith)
    have hLfin : volume L ≠ ⊤ := ne_top_of_le_ne_top hFfin (measure_mono hLF)
    have hLI : Integrable u ((volume.restrict L).prod (volume.restrict (Ioo τ top))) :=
      hInt.mono_measure (Measure.prod_mono (Measure.restrict_mono hLF le_rfl)
        (Measure.restrict_mono (Ioo_subset_Ioo_left hτ.1.1.le) le_rfl))
    have hrtrace := (right_trace_and_weighted_mass_of_l2 hLfin hτTop hLI (hτ.2.mono hLF)
      0 aestronglyMeasurable_const (by simp)).1
    have hFloor := hExp (A := A) (y := y) (s := τ) hN hr hRoom' hu hnon hrtrace
      (hden.le.trans (measure_mono fun x hx => ⟨hx.1,hx.2.le⟩))
    rw [show τ+(B/2)*(N^(2-p.val)*r^p.val) = τ+T/2 by dsimp [T]; ring]
    exact hFloor
  have hGain := raw_hot_delayed_measure_gain p N (3*ρ) α (B/2) B Cx γ t0 T0
    hN hρ' hρ₁ hα (by positivity) (by linarith) (by dsimp [Cx]; linarith)
    hγ.1 hγ.2 U hroom u (fun τ => τ ∈ Ioo t0 (t0+T0) ∧ Good τ) hu.1.rawEnergy.1.aemeasurable
    ((ae_restrict_mem measurableSet_Ioo).and hGood) hExp' D hDopen.measurableSet inter_subset_left hCover
  apply hGain.2.2
  have hcharge : (1:ℝ)/16 ≤ (B-B/2)/(2*B+4) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hcoef : 2/((B-B/2)/(2*B+4)) ≤ (32:ℝ) := by
    apply (div_le_iff₀ ((by norm_num : (0:ℝ) < 1/16).trans_le hcharge)).mpr
    linarith
  exact (show ENNReal.ofReal (2/((B-B/2)/(2*B+4))) * volume E ≤ (32:ℝ≥0∞)*volume E from
    mul_le_mul' (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hcoef) le_rfl).trans hsmall

private theorem hot_density_trichotomy_null_source {n : ℕ} {p C0 c0 : ℝ}
    (hTri : ∀ (ζ : ℝ), 0 < ζ → ∀ (x0 : HilbertVec n) (R0 t0 T0 ρ δ : ℝ),
      0 < T0 → 0 < ρ → ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20 →
      0 < δ → δ < 1 → ∀ E : Set (HilbertVec n × ℝ), MeasurableSet E →
      E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 →
      let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
      let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
      let II := ∃ z w : HilbertVec n × ℝ, w ∈ Q ∧
        PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < 6*ρ ∧
        ENNReal.ofReal (c0*δ) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) ≤
          volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ)
      let III := D = Q ∧ ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) * volume Q ≤ volume E
      (volume E ≤ ENNReal.ofReal (C0*δ) * volume D ∨ II ∨ III) ∧
      (∀ a : ℝ, 1 ≤ a → δ ≤ (a*C0)⁻¹ → ENNReal.ofReal a * volume E ≤ volume D ∨ II ∨ III))
    (ζ ρ δ : ℝ) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hδsmall : δ ≤ (32*C0)⁻¹)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : NullMeasurableSet E volume)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
    (32:ℝ≥0∞)*volume E ≤
        volume (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) ∨
      (∃ z w : PParabolic.HilbertVec n × ℝ, w ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧
        PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < 6*ρ ∧
        ENNReal.ofReal
          (c0*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ)) ∨
      (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E =
          PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) ≤ volume E) := by
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let F := Q ∩ toMeasurable volume E
  have hQ : MeasurableSet Q := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  have hF : MeasurableSet F := hQ.inter (measurableSet_toMeasurable _ _)
  have hFQ : F ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 := inter_subset_left
  have hFE : F =ᵐ[volume] E := by
    filter_upwards [hE.toMeasurable_ae_eq] with z hz
    change (z ∈ Q ∧ z ∈ toMeasurable volume E) ↔ z ∈ E
    exact ⟨fun h => hz.mp h.2, fun he => ⟨hEQ he, hz.mpr he⟩⟩
  have hMass : volume F = volume E := measure_congr hFE
  have hMassInter (S : Set (PParabolic.HilbertVec n × ℝ)) : volume (F ∩ S) = volume (E ∩ S) := by
    exact measure_congr (ae_eq_set_inter hFE .rfl)
  have hD : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) F =
      PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E := by
    simp only [PParabolic.Regularity.Internal.Selection.Hot.stoppingSet,hMassInter]
  have htri := (hTri ζ hζ x0 R0 t0 T0 ρ δ hT hρ hρbound hδ hδ1 F hF hFQ).2
    32 (by norm_num) hδsmall
  simpa only [ENNReal.ofReal_ofNat, hMass,hMassInter,hD] using htri

private theorem exists_raw_hot_stopping_trichotomy {n : ℕ} (p : ℝ) (hp : 1 < p) :
    ∃ C0 c0 : ℝ, 0 < C0 ∧ 0 < c0 ∧
    ∀ (ζ ρ δ t0 T0 : ℝ), 0 < ζ → 0 < ρ → 0 < δ → δ < 1 → δ ≤ (32*C0)⁻¹ →
    0 < T0 → ρ ≤ min 2 (ζ^((p-2)/p)*T0^(1/p))/20 →
    ∀ E : Set (Space n × ℝ), NullMeasurableSet E volume →
    E ⊆ quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0) →
    let Q := quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0)
    let D := Q ∩ ⋃ z ∈ Q, ⋃ r ∈ Ioo 0 ρ,
      ⋃ (_ : ENNReal.ofReal δ*volume (quantitativePhysicalBall z.1 r ×ˢ
        Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p)) <
        volume (E ∩ (quantitativePhysicalBall z.1 (3*r) ×ˢ
          Ioo (z.2-ζ^(2-p)*(3*r)^p) (z.2+ζ^(2-p)*(3*r)^p)))),
        quantitativePhysicalBall z.1 (3*r) ×ˢ
          Ioo (z.2-ζ^(2-p)*(3*r)^p) (z.2+ζ^(2-p)*(3*r)^p)
    (32:ℝ≥0∞)*volume E ≤ volume D ∨
    (∃ (y : Space n) (t : ℝ) (w : Space n × ℝ), w ∈ Q ∧
      max (PParabolic.spatialLength (y-w.1)) (ζ^((p-2)/p)*|t-w.2|^(1/p)) < 6*ρ ∧
      ENNReal.ofReal
        (c0*δ)*
        volume (quantitativePhysicalBall y ρ ×ˢ Ioo (t-ζ^(2-p)*ρ^p) (t+ζ^(2-p)*ρ^p)) ≤
        volume (E ∩ (quantitativePhysicalBall y ρ ×ˢ Ioo (t-ζ^(2-p)*ρ^p) (t+ζ^(2-p)*ρ^p)))) ∨
    (D=Q ∧ ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ)*volume Q ≤ volume E) := by
  obtain ⟨C0,c0,hC0,hc0,hTri⟩ := PParabolic.Regularity.Internal.Selection.Hot.stopping_trichotomy (n := n) p hp
  refine ⟨C0,c0,hC0,hc0,?_⟩
  intro ζ ρ δ t0 T0 hζ hρ hδ hδ1 hδsmall hT hρbound E hE hEQ
  let Q := quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0)
  let P : (Space n × ℝ) → ℝ → Set (Space n × ℝ) := fun z r =>
    quantitativePhysicalBall z.1 r ×ˢ Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p)
  let D := Q ∩ ⋃ z ∈ Q, ⋃ r ∈ Ioo 0 ρ,
    ⋃ (_ : ENNReal.ofReal δ*volume (P z r) < volume (E ∩ P z (3*r))), P z (3*r)
  let inv : PParabolic.HilbertVec n × ℝ → Space n × ℝ := fun z => (z.1.toVec,z.2)
  let f : Space n × ℝ → PParabolic.HilbertVec n × ℝ := fun z => (PParabolic.HilbertVec.ofVec z.1,z.2)
  have hinvf (z : Space n × ℝ) : inv (f z)=z := by
    simp only [inv,f,PParabolic.HilbertVec.toVec_ofVec,Prod.mk.eta]
  have hInv : MeasurePreserving inv (volume : Measure (PParabolic.HilbertVec n × ℝ)) volume := by
    have hspatial : MeasurePreserving (PParabolic.HilbertVec.toVec : PParabolic.HilbertVec n → Space n) volume volume :=
      PiLp.volume_preserving_ofLp (Fin n)
    have hprod := hspatial.prod (MeasurePreserving.id (volume : Measure ℝ))
    change MeasurePreserving (Prod.map PParabolic.HilbertVec.toVec id)
      ((volume : Measure (PParabolic.HilbertVec n)).prod (volume : Measure ℝ))
      ((volume : Measure (Space n)).prod (volume : Measure ℝ))
    exact hprod
  have hdist (x y : PParabolic.HilbertVec n) : PParabolic.spatialLength (x.toVec-y.toVec)=dist x y := by
    rw [PParabolic.Analysis.spatialLength_eq_norm,dist_eq_norm]
    congr 1
  have hQpre : inv ⁻¹' Q = PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0 := by
    ext z
    change (PParabolic.spatialLength (z.1.toVec-0) < 2 ∧ z.2 ∈ Ioo t0 (t0+T0)) ↔
      (dist z.1 0 < 2 ∧ z.2 ∈ Ioo t0 (t0+T0))
    rw [show (0 : Space n)=(0 : PParabolic.HilbertVec n).toVec by rfl,hdist]
  have hPpre (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
      inv ⁻¹' P (inv z) r = PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r := by
    ext w
    change (PParabolic.spatialLength (w.1.toVec-z.1.toVec) < r ∧
      w.2 ∈ Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p)) ↔
      (dist w.1 z.1 < r ∧ w.2 ∈ Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p))
    rw [hdist]
  have hPopen (z : Space n × ℝ) (r : ℝ) : IsOpen (P z r) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
  let EH := inv ⁻¹' E
  have hEH : NullMeasurableSet EH volume := hE.preimage hInv.quasiMeasurePreserving
  have hEHQ : EH ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0 := by
    rw [← hQpre]
    exact preimage_mono hEQ
  have hMass : volume EH=volume E := hInv.measure_preimage hE
  have hMassQ : volume (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0)=volume Q := by
    rw [← hQpre]
    exact hInv.measure_preimage
      (((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo).measurableSet.nullMeasurableSet)
  have hMassP (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r)=volume (P (inv z) r) := by
    rw [← hPpre]
    exact hInv.measure_preimage (hPopen _ _).measurableSet.nullMeasurableSet
  have hMassEP (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
      volume (EH ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r)=volume (E ∩ P (inv z) r) := by
    rw [← hPpre]
    change volume (inv ⁻¹' (E ∩ P (inv z) r))=_
    exact hInv.measure_preimage (hE.inter (hPopen _ _).measurableSet.nullMeasurableSet)
  let DH := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0) EH
  have hDpre : inv ⁻¹' D = DH := by
    ext w
    change (inv w ∈ Q ∧ inv w ∈ _) ↔
      (w ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder (0 : PParabolic.HilbertVec n) 2 t0 T0 ∧ w ∈ _)
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hw,z,hz,r,hr,hqual,hwP⟩
      refine ⟨by rw [← hQpre]; exact hw,f z,?_,r,hr.1,hr.2,?_,?_⟩
      · rw [← hQpre]
        simpa only [Set.mem_preimage,hinvf] using hz
      · rw [hMassP,hMassEP,hinvf]
        exact hqual
      · rw [← hPpre]
        simpa only [Set.mem_preimage,hinvf] using hwP
    · rintro ⟨hw,z,hz,r,hr0,hrρ,hqual,hwP⟩
      refine ⟨by rw [← hQpre] at hw; exact hw,inv z,?_,r,⟨hr0,hrρ⟩,?_,?_⟩
      · rw [← hQpre] at hz
        exact hz
      · rw [hMassP,hMassEP] at hqual
        exact hqual
      · rw [← hPpre] at hwP
        exact hwP
  have hDopen : IsOpen D := by
    apply ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo).inter
    apply isOpen_iUnion; intro z
    apply isOpen_iUnion; intro hz
    apply isOpen_iUnion; intro r
    apply isOpen_iUnion; intro hr
    apply isOpen_iUnion; intro hqual
    exact hPopen _ _
  have hMassD : volume DH=volume D := by
    rw [← hDpre]
    exact hInv.measure_preimage hDopen.measurableSet.nullMeasurableSet
  have htri := hot_density_trichotomy_null_source hTri ζ ρ δ hζ hρ hδ hδ1
    hδsmall 0 2 t0 T0 hT hρbound EH hEH hEHQ
  rcases htri with hsmall | hcon | hglobal
  · have hsmall' : (32:ℝ≥0∞)*volume EH ≤ volume DH := hsmall
    rw [hMass,hMassD] at hsmall'
    exact Or.inl hsmall' 
  · right; left
    obtain ⟨z,w,hw,hd,hcharge⟩ := hcon
    refine ⟨z.1.toVec,z.2,inv w,?_,?_,?_⟩
    · rw [← hQpre] at hw
      exact hw
    · change max (PParabolic.spatialLength (z.1.toVec-w.1.toVec))
        (ζ^((p-2)/p)*|z.2-w.2|^(1/p)) < 6*ρ
      rw [hdist]
      exact hd
    · rw [hMassP,hMassEP] at hcharge
      exact hcharge
  · right; right
    have heq : inv ⁻¹' D = inv ⁻¹' Q := hDpre.trans (hglobal.1.trans hQpre.symm)
    have hDQ : D=Q := by
      ext z
      have h := congrArg (fun S => f z ∈ S) heq
      have h' : (inv (f z) ∈ D) ↔ (inv (f z) ∈ Q) := Iff.of_eq h
      simpa only [hinvf] using h'
    exact ⟨hDQ,by simpa only [hMassQ,hMass] using hglobal.2⟩

/-- One step of the hot stopping argument on the raw coefficient carrier. -/
private theorem exists_raw_hot_stopping_step {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ B γ ρmax βc βg : ℝ, 2 ≤ B ∧ γ ∈ Ioo 0 1 ∧ 0 < ρmax ∧ 0 < βc ∧ 0 < βg ∧
    ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
        {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
        (N ρ t0 T0 : ℝ), 0 < N → 0 < ρ → ρ ≤ ρmax → 0 < T0 →
      ρ ≤ min 2 (N^((p.val-2)/p.val)*T0^(1/p.val))/20 →
      let q := N^(2-p.val)*ρ^p.val
      let top := t0+T0+B*(N^(2-p.val)*(3*ρ)^p.val)
      quantitativePhysicalBall (0 : Space n) 8 ×ˢ Ioo t0 top ⊆ U →
      closure (quantitativePhysicalBall (0 : Space n) 4) ×ˢ Icc t0 top ⊆ U →
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      let Q := quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 (t0+T0)
      let E := Q ∩ {z | N < u z}
      2*volume E ≤ volume ((quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo t0 top) ∩
        {z | γ*N < u z}) ∨
      (∃ (y : Space n) (t : ℝ), y ∈ quantitativePhysicalBall (0 : Space n) 3 ∧
        let S := quantitativePhysicalBall y ρ ×ˢ Ioo (t-q) (t+q)
        ENNReal.ofReal βc * volume S ≤ volume (E ∩ S)) ∨
      ENNReal.ofReal βg * volume Q ≤ volume E := by
  obtain ⟨C0,c0,hC0,hc0,hTri⟩ := exists_raw_hot_stopping_trichotomy (n := n) p.val p.one_lt
  let δ := min (1/2) (32*C0)⁻¹
  have hδ : 0 < δ := lt_min (by norm_num) (inv_pos.mpr (mul_pos (by norm_num) hC0))
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨B,γ,cap,hB,hγ,hcap,hGain⟩ := exists_raw_hot_stopping_gain hn p hp hν hΛ hδ hδ₁
  let ρmax := min cap (1/20)
  let βc := c0*δ
  let βg := (15:ℝ)^(-((n:ℝ)+p.val))*δ
  refine ⟨B,γ,ρmax,βc,βg,hB,hγ,lt_min hcap (by norm_num),mul_pos hc0 hδ,
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hδ,?_⟩
  intro A hA U u G N ρ t0 T0 hN hρ hρmax hT htime q top hroom hbuf hu hnon Q E
  have htop : t0+T0 ≤ top := by
    change t0+T0 ≤ t0+T0+B*(N^(2-p.val)*(3*ρ)^p.val)
    have hB₀ : 0 ≤ B := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have hQU : Q ⊆ U := (Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num : (2:ℝ) ≤ 8))
    (Ioo_subset_Ioo_right htop)).trans hroom
  have hE : NullMeasurableSet E volume := by
    apply (nullMeasurableSet_restrict_of_subset (show E ⊆ U from inter_subset_left.trans hQU)).mp
    exact ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo).measurableSet.nullMeasurableSet.inter
      (nullMeasurableSet_lt aemeasurable_const hu.1.rawEnergy.1.aemeasurable)
  rcases hTri N ρ δ t0 T0 hN hρ hδ hδ₁ (min_le_right _ _) hT htime E hE inter_subset_left with
    hSmall | ⟨y,t,w,hw,hd,hMass⟩ | hGlobal
  · exact Or.inl (hGain N ρ t0 T0 hN hρ (hρmax.trans (min_le_left _ _)) hT hroom hbuf hu hnon hSmall)
  · right; left
    refine ⟨y,t,?_,?_⟩
    · have hd₁ := (le_max_left _ _).trans_lt hd
      have hw₁ : w.1 ∈ quantitativePhysicalBall (0 : Space n) 2 := hw.1
      have hy : y ∈ quantitativePhysicalBall w.1 (6*ρ) := hd₁
      exact Propagation.quantitativePhysicalBall_mono (0 : Space n)
        (by linarith only [hρmax.trans (min_le_right cap (1/20:ℝ))]) (ball_of_mem_ball_subset hw₁ hy)
    · exact hMass
  · exact Or.inr (Or.inr hGlobal.2)

/-- A positive product-density bound for a null-measurable set supported in the admissible time
strip, tested on measurable spatial and time sets of finite positive measure, gives a slice
common to both time windows satisfying the prescribed almost-everywhere condition. The slice
density exceeds half the product-density bound. -/
private theorem raw_good_slice_of_product_density {n : ℕ} (B : Set (Space n)) (I J : Set ℝ)
    (hB : MeasurableSet B) (hBpos : 0 < volume B) (hBfin : volume B ≠ ⊤)
    (hI : MeasurableSet I) (hIpos : 0 < volume I) (hIfin : volume I ≠ ⊤)
    (S : Set (Space n × ℝ)) (hS : NullMeasurableSet S volume) (hSJ : S ⊆ univ ×ˢ J)
    (Good : ℝ → Prop) (hGood : ∀ᵐ t ∂volume.restrict J, Good t)
    (α : ℝ) (hα : 0 < α)
    (hcharge : ENNReal.ofReal α * volume (B ×ˢ I) ≤ volume ((B ×ˢ I) ∩ S)) :
    ∃ t ∈ I ∩ J, Good t ∧ ENNReal.ofReal (α/2)*volume B < volume {x ∈ B | (x,t) ∈ S} := by
  let E := (B ×ˢ univ) ∩ S
  let m := fun t => (volume {x | (x,t) ∈ E}).toReal
  have hE : NullMeasurableSet E ((volume : Measure (Space n)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (hB.nullMeasurableSet.prod MeasurableSet.univ.nullMeasurableSet).inter hS
  obtain ⟨_,hmi,hm⟩ := Regularity.Internal.LocalEnergy.Hot.finite_slice_mass_real_fubini
    volume E hE B hBfin inter_subset_left I hI hIfin
  have hprod : volume (B ×ˢ I) = volume B * volume I := by rw [Measure.volume_eq_prod, Measure.prod_prod]
  have heq : E ∩ (univ ×ˢ I) = (B ×ˢ I) ∩ S := by
    ext z
    simp only [E,mem_inter_iff,mem_prod,mem_univ,and_true,true_and]
    tauto
  rw [← Measure.volume_eq_prod, heq] at hm
  have h0 : 0 < α * (volume B).toReal := mul_pos hα (ENNReal.toReal_pos hBpos.ne' hBfin)
  have hIreal : 0 < (volume I).toReal := ENNReal.toReal_pos hIpos.ne' hIfin
  have hfin : volume (B ×ˢ I) ≠ ⊤ := by rw [hprod]; exact ENNReal.mul_ne_top hBfin hIfin
  have hcharge' : α * (volume B).toReal * (volume I).toReal ≤ ∫ t in I, m t := by
    have hMass := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)) hcharge
    simpa only [m, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le, hprod, mul_assoc] using hMass
  have hcut : (α/2)*(volume B).toReal * (volume I).toReal < ∫ t in I, m t := by
    have hsplit : (α/2)*(volume B).toReal * (volume I).toReal <
        α * (volume B).toReal * (volume I).toReal := by
      exact mul_lt_mul_of_pos_right (by linarith only [h0]) hIreal
    exact hsplit.trans_le hcharge'
  have hzero : ∀ t, t ∉ J → m t = 0 := by
    intro t ht
    have hEmpty : {x | (x,t) ∈ E} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ht (hSJ hx.2).2
    simp only [m, hEmpty, measure_empty, ENNReal.toReal_zero]
  have hgood : ∀ᵐ t ∂volume.restrict I, t ∈ J → Good t :=
    ae_restrict_of_ae (ae_imp_of_ae_restrict hGood)
  have hpos := Regularity.Internal.LocalEnergy.Hot.positive_measure_good_strict_density hI hIfin m
    ((α/2)*(volume B).toReal) (by positivity) Good hmi hzero hgood hcut
  obtain ⟨t,ht⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨t,ht.1,ht.2.1,?_⟩
  have hsfin : volume {x ∈ B | (x,t) ∈ S} ≠ ⊤ := by
    exact ne_top_of_le_ne_top hBfin (measure_mono fun _ hx => hx.1)
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) hsfin).mp
  simpa only [m, E, mem_inter_iff, mem_prod, mem_univ, and_true, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (half_pos hα).le] using ht.2.2

open FunctionSpaces (quantitativePhysicalBall)
open Regularity.Internal.LocalEnergy.Degenerate (IsL2LebesgueSlice)

/-- Exact persistence-window scaling used by the hot initial seed. -/
private theorem hot_initial_seed_clock_identity_source (p k σ : ℝ) (hk : 0 < k) :
    (8*k^(1+σ))^(2-p)*(8*k^(-σ))^(p+1)*(2:ℝ)^p =
      512*(2:ℝ)^p*k^(2-p-(2*p-1)*σ) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (Real.rpow_nonneg hk.le _)]
  rw [← Real.rpow_mul hk.le]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (Real.rpow_nonneg hk.le _)]
  rw [← Real.rpow_mul hk.le]
  calc
    _ = ((8:ℝ)^(2-p)*(8:ℝ)^(p+1)) *
        (k^((1+σ)*(2-p))*k^((-σ)*(p+1))) * (2:ℝ)^p := by ring
    _ = 512*(2:ℝ)^p*k^(2-p-(2*p-1)*σ) := by
      have h8 : (8:ℝ)^(2-p)*(8:ℝ)^(p+1) = 512 := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 8)]
        have hsum : (2-p)+(p+1)=3 := by ring
        rw [hsum]
        norm_num
      have hkpow : k^((1+σ)*(2-p))*k^((-σ)*(p+1)) =
          k^(2-p-(2*p-1)*σ) := by
        rw [← Real.rpow_add hk]
        congr 1
        ring
      rw [h8,hkpow]
      ring

/-- The first hot interval uses the actual coefficient flux and averaged L²
traces at the original times. -/
private theorem exists_raw_hot_seed_interval {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C > 0, ∀ {σ k s : ℝ}, 0 < σ → (8 : ℝ)^(1/σ) ≤ k →
      ∀ {U : Set (Space n × ℝ)} {A : StructureOperator n} [IsPStructure p ν Λ A]
        {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
        let c := min 1 (512*(2:ℝ)^p.val/C)
        let L := c*k^(2-p.val-(2*p.val-1)*σ)
        let D := quantitativePhysicalBall (0 : Space n) 2
        let E := quantitativePhysicalBall (0 : Space n) 3
        (quantitativePhysicalBall (0 : Space n) 4 ×ˢ
          Ioo s (s+(8*k^(1+σ))^(2-p.val)*(8*k^(-σ))^(p.val+1)*(2:ℝ)^p.val/C)) ⊆ U →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        IsL2LebesgueSlice E u s 1 →
        (∀ᵐ t ∂volume.restrict (Ioo s (s+L)), IsL2LebesgueSlice E u t (-1)) →
        ENNReal.ofReal (8*k^(-σ))*volume D < volume {x ∈ D | 8*k^(1+σ) < u (x,s)} →
        ∀ᵐ t ∂volume.restrict (Ioo s (s+L)),
          ENNReal.ofReal (k^(-σ))*volume D ≤ volume {x ∈ D | 8*k < u (x,t)} := by
  obtain ⟨C, hC, hPersist⟩ := Harnack.exists_positive_fraction_persistence n hn p hp hν hΛ
  refine ⟨C, hC, ?_⟩
  intro σ k s hσ hk U A _ u G c L D E hRoom hu hNon hRight hLeft hSeed
  have hkpos := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 8) (1/σ)).trans_le hk
  let N := 8*k^(1+σ)
  let γ := 8*k^(-σ)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hkσ : 8 ≤ k^σ := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (8:ℝ)^(1/σ)) hk hσ.le
    rwa [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8),
      one_div_mul_cancel hσ.ne', Real.rpow_one] at hh
  have hγ₁ : γ ≤ 1 := by
    dsimp only [γ]
    rw [Real.rpow_neg hkpos.le, ← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hkpos σ)).mpr hkσ
  let L' := N^(2-p.val)*γ^(p.val+1)*(2:ℝ)^p.val/C
  have hClock : L ≤ L' := by
    dsimp only [L, L', N, γ]
    rw [hot_initial_seed_clock_identity_source p.val k σ hkpos]
    calc
      c * k^(2-p.val-(2*p.val-1)*σ) ≤
          (512*(2:ℝ)^p.val/C) * k^(2-p.val-(2*p.val-1)*σ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hkpos.le _)
      _ = _ := by ring
  have hLevel : γ*N/8 = 8*k := by
    have hPow : k^(-σ)*k^(1+σ)=k := by
      rw [← Real.rpow_add hkpos, show -σ+(1+σ)=1 by ring, Real.rpow_one]
    dsimp only [γ, N]
    calc
      (8*k^(-σ))*(8*k^(1+σ))/8 = 8*(k^(-σ)*k^(1+σ)) := by ring
      _ = 8*k := by rw [hPow]
  have hFraction : γ/8 = k^(-σ) := by dsimp only [γ]; ring
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hLeft] with t ht htLeft
  have ht' : t ∈ Ioo s (s+L') := ⟨ht.1, ht.2.trans_le (by linarith only [hClock])⟩
  have hR : IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) (3*2/2)) u s 1 := by
    norm_num
    exact hRight
  have hL : IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) (3*2/2)) u t (-1) := by
    norm_num
    exact htLeft
  have hf := hPersist 2 N γ s (0 : Space n) (by norm_num) hN hγ hγ₁ A U u G
    hu.1.isOpen (by simpa only [show (2:ℝ)*2 = 4 by norm_num] using hRoom) hu hNon
    hR hSeed.le t ht' hL
  simpa only [hFraction, hLevel] using hf

private theorem hot_iteration_data_source (p k K ρ : ℝ)
    (hp : 2 < p) (hk : 0 < k) (hK : 0 < K) (hρ : 0 < ρ) (i : ℕ) :
    hotIterationClock p k K ρ i = hotIterationClock p k K ρ 1*(2:ℝ)^(1-(i:ℝ)) := by
  simp only [hotIterationClock, hotIterationLevel, hotIterationRadius]
  have h2K : 0 < (2:ℝ)*K^(p-2) := by positivity
  have hKnonneg : 0 ≤ K := hK.le
  have hbase : 0 ≤ K^(1-(i:ℝ)) := Real.rpow_nonneg hKnonneg _
  rw [Real.mul_rpow hk.le hbase]
  rw [Real.mul_rpow hρ.le (Real.rpow_nonneg h2K.le _)]
  rw [← Real.rpow_mul hKnonneg, ← Real.rpow_mul h2K.le]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hKnonneg _)]
  rw [← Real.rpow_mul hKnonneg]
  have hKcancel : K ^ ((1-(i:ℝ))*(2-p)) * K ^ ((p-2)*(1-(i:ℝ))) = 1 := by
    rw [← Real.rpow_add hK]
    have hexp : (1-(i:ℝ))*(2-p) + (p-2)*(1-(i:ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  simp only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
  have hpowcancel : ((1-(i:ℝ))/p)*p = 1-(i:ℝ) := by
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0]
  rw [hpowcancel]
  simp only [zero_div, Real.rpow_zero, mul_one]
  calc
    _ = k^(2-p) * ρ^p * 2^(1-(i:ℝ)) *
        (K^((1-(i:ℝ))*(2-p)) * K^((p-2)*(1-(i:ℝ)))) := by ring
    _ = k^(2-p) * ρ^p * 2^(1-(i:ℝ)) := by rw [hKcancel, mul_one]

private theorem hot_iteration_schedule_source (p k K ρ C2 L s0 : ℝ)
    (hp : 2 < p) (hk : 0 < k) (hK : 2 ≤ K) (hρ : 0 < ρ) (hC2 : 0 < C2)
    (hL : 0 < L) (hL1 : L ≤ 1) (hρ1 : ρ ≤ 1/20)
    (hC2large : 2*(20:ℝ)^p ≤ C2)
    (hq1 : C2*hotIterationClock p k K ρ 1 = L)
    (hs0 : s0 ∈ Ioo (0:ℝ) ((2:ℝ)^p)) :
    C2*hotIterationClock p k K ρ 1 = L ∧
    ∀ i : ℕ, 1 ≤ i →
      hotIterationClock p k K ρ i = hotIterationClock p k K ρ 1*(2:ℝ)^(1-(i:ℝ)) ∧
      (L/2+C2*∑ j ∈ Finset.Icc 1 i, hotIterationClock p k K ρ j) =
        (L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), hotIterationClock p k K ρ j)+
          C2*hotIterationClock p k K ρ i ∧
      L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), hotIterationClock p k K ρ j < 5*(L/2) ∧
      s0+L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), hotIterationClock p k K ρ j < s0+3*L ∧
      s0+3*L ≤ (2:ℝ)^p+3 ∧
      hotIterationRadius p ρ K i ≤ 1/20 ∧
      hotIterationClock p k K ρ i ≤
        (L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), hotIterationClock p k K ρ j)/(20:ℝ)^p := by
  let q : ℕ → ℝ := hotIterationClock p k K ρ
  let rad : ℕ → ℝ := hotIterationRadius p ρ K
  let S : ℕ → ℝ := fun i => ∑ j ∈ Finset.Icc 1 (i-1), q j
  let ell : ℕ → ℝ := fun i => L/2+C2*S i
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hq1eq : q 1 = L/C2 := by
    apply (eq_div_iff hC2.ne').2
    simpa only [q,mul_comm] using hq1
  have hq1pos : 0 < q 1 := by rw [hq1eq]; exact div_pos hL hC2
  have hqpos (i : ℕ) : 0 < q i := by
    dsimp [q,hotIterationClock,hotIterationLevel,hotIterationRadius]
    positivity
  have hqi (i : ℕ) : q i = q 1*(2:ℝ)^(1-(i:ℝ)) := by
    dsimp [q]
    exact hot_iteration_data_source p k K ρ hp hk hKpos hρ i
  have hqrec (i : ℕ) (hi : 1 ≤ i) : q (i+1) = q i/2 := by
    rw [hqi (i+1), hqi i]
    have hpow : (2:ℝ)^(1-((i+1:ℕ):ℝ)) = (2:ℝ)^(1-(i:ℝ))/2 := by
      rw [Nat.cast_add, Nat.cast_one]
      rw [show 1-((i:ℝ)+1)=(1-(i:ℝ))-1 by ring]
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one]
    rw [hpow]
    ring
  have hSrec (i : ℕ) (hi : 1 ≤ i) : S (i+1) = S i+q i := by
    have hsum : (∑ j ∈ Finset.Icc 1 i, q j) =
        (∑ j ∈ Finset.Icc 1 (i-1), q j)+q i := by
      simpa only [Nat.sub_add_cancel hi] using
        (Finset.sum_Icc_succ_top (a := 1) (b := i-1) (by omega) q)
    change (∑ j ∈ Finset.Icc 1 i, q j) =
      (∑ j ∈ Finset.Icc 1 (i-1), q j)+q i
    exact hsum
  have hSnonneg (i : ℕ) : 0 ≤ S i := by
    dsimp [S]
    exact Finset.sum_nonneg fun j _ => (hqpos j).le
  have hSbound (i : ℕ) (hi : 1 ≤ i) : S i+2*q i ≤ 2*q 1 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hone : i=1
      · subst i
        have hSone : S 1=0 := by simp [S]
        rw [hSone]
        linarith
      · have hprev : 1 ≤ i-1 := by omega
        have hprevlt : i-1 < i := by omega
        have hind := ih (i-1) hprevlt hprev
        have hSi : S i = S (i-1)+q (i-1) := by
          have hh := hSrec (i-1) hprev
          rw [show (i-1)+1=i by omega] at hh
          exact hh
        have hqiPrev : q i=q (i-1)/2 := by
          have hh := hqrec (i-1) hprev
          rw [show (i-1)+1=i by omega] at hh
          exact hh
        calc
          S i+2*q i = S (i-1)+q (i-1)+2*(q (i-1)/2) := by rw [hSi,hqiPrev]
          _ = S (i-1)+2*q (i-1) := by ring
          _ ≤ 2*q 1 := hind
  have hqle (i : ℕ) (hi : 1 ≤ i) : q i ≤ q 1 := by
    rw [hqi i]
    have hii : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
    have hexp : 1-(i:ℝ) ≤ 0 := by linarith
    have hfactor : (2:ℝ)^(1-(i:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp
    calc
      q 1*(2:ℝ)^(1-(i:ℝ)) ≤ q 1*1 := mul_le_mul_of_nonneg_left hfactor hq1pos.le
      _ = q 1 := by ring
  have hbase : 1 < (2:ℝ)*K^(p-2) := by
    have hKgt : 1 < K := by linarith
    have hpminus : 0 < p-2 := by linarith
    have hpow : 1 < K^(p-2) := Real.one_lt_rpow hKgt hpminus
    nlinarith
  have hC2pow : 0 < (20:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hratio : 2/C2 ≤ 1/(20:ℝ)^p := by
    apply (div_le_div_iff₀ hC2 hC2pow).2
    nlinarith only [hC2large]
  have hEllNonneg (i : ℕ) : 0 ≤ ell i := by
    dsimp [ell]
    exact add_nonneg (by linarith [hL]) (mul_nonneg hC2.le (hSnonneg i))
  have hEllHalf (i : ℕ) : L/2 ≤ ell i := by
    dsimp [ell]
    exact le_add_of_nonneg_right (mul_nonneg hC2.le (hSnonneg i))
  have hEllRec (i : ℕ) (hi : 1 ≤ i) : ell (i+1)=ell i+C2*q i := by
    dsimp [ell]
    rw [hSrec i hi]
    ring
  have hEllGeom (i : ℕ) (hi : 1 ≤ i) : ell i < 5*(L/2) := by
    have hsumlt : S i < 2*q 1 := by
      have hh := hSbound i hi
      have hqi' := hqpos i
      linarith
    have hsumscaled : C2*S i < 2*L := by
      calc
        C2*S i < C2*(2*q 1) := mul_lt_mul_of_pos_left hsumlt hC2
        _ = 2*L := by rw [← hq1]; ring
    dsimp [ell]
    nlinarith [hsumscaled]
  have hrad (i : ℕ) (hi : 1 ≤ i) : rad i ≤ 1/20 := by
    dsimp [rad,hotIterationRadius]
    have hexp : (1-(i:ℝ))/p ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · exact sub_nonpos.mpr (by exact_mod_cast hi)
      · linarith
    have hfactor : (2*K^(p-2))^((1-(i:ℝ))/p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase.le hexp
    calc
      ρ*(2*K^(p-2))^((1-(i:ℝ))/p) ≤ ρ*1 :=
        mul_le_mul_of_nonneg_left hfactor hρ.le
      _ ≤ 1/20 := by simpa only [mul_one] using hρ1
  have hqdelay (i : ℕ) (hi : 1 ≤ i) : q i ≤ ell i/(20:ℝ)^p := by
    have hq1bound : q 1 = L/C2 := hq1eq
    have hstep : q i ≤ q 1 := hqle i hi
    have hLell : L ≤ 2*ell i := by linarith [hEllHalf i]
    calc
      q i ≤ q 1 := hstep
      _ = L/C2 := hq1bound
      _ ≤ (2*ell i)/C2 := div_le_div_of_nonneg_right hLell hC2.le
      _ = ell i*(2/C2) := by ring
      _ ≤ ell i*(1/(20:ℝ)^p) := mul_le_mul_of_nonneg_left hratio (hEllNonneg i)
      _ = ell i/(20:ℝ)^p := by ring
  have htroom : s0+3*L ≤ (2:ℝ)^p+3 := by
    have hL3 : 3*L ≤ 3 := by nlinarith
    exact le_of_lt (by nlinarith [hs0.2,hL3])
  refine ⟨hq1,?_⟩
  intro i hi
  have htime : s0+L/2+C2*S i < s0+3*L := by
    have hh := hEllGeom i hi
    dsimp [ell] at hh
    nlinarith [hL]
  exact ⟨hqi i,
    (by simpa [ell,S,q] using hEllRec i hi),
    (by simpa [ell,S,q] using hEllGeom i hi),
    (by simpa [S,q] using htime),
    htroom,
    (by simpa [rad] using hrad i hi),
    (by simpa [ell,S,q] using hqdelay i hi)⟩
private theorem hot_iteration_uniform_effective_height_source
    (p k K C2 θ C6 σ c ρ1 : ℝ) (i : ℕ)
    (hp : 2 < p) (hk : 1 < k) (hK : 2 ≤ K) (hC2 : 0 < C2)
    (hc : 0 < c) (hθ : 0 < θ) (hσpos : 0 < σ)
    (hC6 : C6 = (2*p-1+Real.log (2*K^(p-2))/Real.log 2)/p)
    (hσ : σ = 1/(2*(Real.log K/Real.log 2+θ*C6)))
    (hρ1 : ρ1 = (c/C2)^(1/p)*k^(-((2*p-1)*σ)/p))
    (hi : i ≤ Nat.ceil (σ*Real.log k/Real.log 2)) :
    (c/C2)^(θ/p)*k^(1/2:ℝ) ≤
      hotIterationLevel k K i * (hotIterationRadius p ρ1 K i)^θ ∧
    (c/C2)^(θ/p) ≤ hotIterationLevel k K i * (hotIterationRadius p ρ1 K i)^θ := by
  have hkpos : 0 < k := by linarith
  have hKpos : 0 < K := by linarith
  have hp0 : 0 < p := by linarith
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlog2ne : Real.log (2:ℝ) ≠ 0 := hlog2.ne'
  have hlogk : 0 < Real.log k := Real.log_pos hk
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  let x : ℝ := σ*Real.log k/Real.log 2
  have hx : 0 < x := div_pos (mul_pos hσpos hlogk) hlog2
  have hceil : (Nat.ceil x : ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
  have hiCast : (i:ℝ) ≤ Nat.ceil x := by
    exact_mod_cast (show i ≤ Nat.ceil x by simpa [x] using hi)
  have hiexp : -x ≤ 1-(i:ℝ) := by linarith
  have hKpow : K^(-x) ≤ K^(1-(i:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hiexp
  have hKconvert : K^(-x) = k^(-σ*Real.log K/Real.log 2) := by
    rw [Real.rpow_def_of_pos hKpos, Real.rpow_def_of_pos hkpos]
    congr 1
    dsimp [x]
    field_simp [hlog2ne]
  have hlevel : k^(1-σ*Real.log K/Real.log 2) ≤ hotIterationLevel k K i := by
    rw [hotIterationLevel]
    calc
      k^(1-σ*Real.log K/Real.log 2) = k*K^(-x) := by
        rw [show 1-σ*Real.log K/Real.log 2 = 1+(-σ*Real.log K/Real.log 2) by ring,
          Real.rpow_add hkpos, Real.rpow_one, ← hKconvert]
      _ ≤ k*K^(1-(i:ℝ)) := mul_le_mul_of_nonneg_left hKpow hkpos.le
  let a : ℝ := (c/C2)^(1/p)
  let B : ℝ := 2*K^(p-2)
  have ha : 0 < a := by
    dsimp [a]
    exact Real.rpow_pos_of_pos (div_pos hc hC2) _
  have hB : 1 < B := by
    dsimp [B]
    have hKgt : 1 < K := by linarith
    have hpow : 1 < K^(p-2) := Real.one_lt_rpow hKgt (by linarith)
    nlinarith
  have hBexp : -x/p ≤ (1-(i:ℝ))/p := by
    exact div_le_div_of_nonneg_right hiexp (le_of_lt hp0)
  have hBpow : B^(-x/p) ≤ B^((1-(i:ℝ))/p) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hBexp
  have hlogB : Real.log B = Real.log 2+(p-2)*Real.log K := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt (Real.rpow_pos_of_pos hKpos _)),
      Real.log_rpow hKpos]
  have hradconvert : k^(-σ*C6) =
      k^(-σ*(2*p-1)/p)*B^(-x/p) := by
    rw [Real.rpow_def_of_pos hkpos,
      Real.rpow_def_of_pos hkpos, Real.rpow_def_of_pos (by linarith : 0 < B),
      ← Real.exp_add]
    congr 1
    rw [hC6, hlogB]
    dsimp [x]
    field_simp [hlog2ne, hp0.ne']
    ring
  have hrad : a*k^(-σ*C6) ≤ hotIterationRadius p ρ1 K i := by
    rw [hotIterationRadius, hρ1]
    have hbaseexp : -((2*p-1)*σ)/p = -σ*(2*p-1)/p := by ring
    rw [hbaseexp]
    calc
      a*k^(-σ*C6) = a*k^(-σ*(2*p-1)/p)*B^(-x/p) := by rw [hradconvert]; ring
      _ ≤ a*k^(-σ*(2*p-1)/p)*B^((1-(i:ℝ))/p) :=
        mul_le_mul_of_nonneg_left hBpow (by positivity)
  have hradpow : (a*k^(-σ*C6))^θ ≤ (hotIterationRadius p ρ1 K i)^θ :=
    Real.rpow_le_rpow (by positivity) hrad hθ.le
  have hbasePow : a^θ = (c/C2)^(θ/p) := by
    dsimp [a]
    rw [← Real.rpow_mul (by positivity : 0 ≤ c/C2)]
    congr 1
    field_simp [hp0.ne']
  have hσden : Real.log K/Real.log 2+θ*C6 ≠ 0 := by
    intro hz
    rw [hσ, hz] at hσpos
    norm_num at hσpos
  have hσden' : Real.log K+Real.log 2*θ*C6 ≠ 0 := by
    have heq : Real.log K+Real.log 2*θ*C6 =
        Real.log 2*(Real.log K/Real.log 2+θ*C6) := by
      field_simp [hlog2ne]
    rw [heq]
    exact mul_ne_zero hlog2ne hσden
  have hσsum : σ*(Real.log K/Real.log 2+θ*C6) = (1/2:ℝ) := by
    rw [hσ]
    field_simp [hσden']
  have hexpsum : (1-σ*Real.log K/Real.log 2)+(-σ*C6)*θ = (1/2:ℝ) := by
    calc
      _ = 1-σ*(Real.log K/Real.log 2+θ*C6) := by ring
      _ = 1/2 := by linarith [hσsum]
  have hleft : k^(1-σ*Real.log K/Real.log 2)*(a*k^(-σ*C6))^θ =
      (c/C2)^(θ/p)*k^(1/2:ℝ) := by
    rw [Real.mul_rpow ha.le (Real.rpow_nonneg hkpos.le _),
      ← Real.rpow_mul hkpos.le (-σ*C6) θ]
    calc
      _ = (k^(1-σ*Real.log K/Real.log 2)*k^((-σ*C6)*θ))*a^θ := by ring
      _ = k^((1-σ*Real.log K/Real.log 2)+(-σ*C6)*θ)*a^θ := by
        rw [← Real.rpow_add hkpos]
      _ = (c/C2)^(θ/p)*k^(1/2:ℝ) := by rw [hexpsum, hbasePow]; ring
  have hlevelpos : 0 < hotIterationLevel k K i := by
    dsimp [hotIterationLevel]
    positivity
  have hprod : k^(1-σ*Real.log K/Real.log 2)*(a*k^(-σ*C6))^θ ≤
      hotIterationLevel k K i*(hotIterationRadius p ρ1 K i)^θ := by
    calc
      _ ≤ hotIterationLevel k K i*(a*k^(-σ*C6))^θ :=
        mul_le_mul_of_nonneg_right hlevel (by positivity)
      _ ≤ hotIterationLevel k K i*(hotIterationRadius p ρ1 K i)^θ :=
        mul_le_mul_of_nonneg_left hradpow hlevelpos.le
  refine ⟨?_,?_⟩
  · rw [← hleft]
    exact hprod
  · have hkhalf : 1 ≤ k^(1/2:ℝ) := by
      calc
        1 = (1:ℝ)^(1/2:ℝ) := by simp
        _ ≤ k^(1/2:ℝ) :=
          Real.rpow_le_rpow (by norm_num) hk.le (by norm_num)
    calc
      (c/C2)^(θ/p) = (c/C2)^(θ/p)*1 := by ring
      _ ≤ (c/C2)^(θ/p)*k^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hkhalf (Real.rpow_nonneg (div_nonneg hc.le hC2.le) _)
      _ = k^(1-σ*Real.log K/Real.log 2)*(a*k^(-σ*C6))^θ := hleft.symm
      _ ≤ hotIterationLevel k K i*(hotIterationRadius p ρ1 K i)^θ := hprod
private theorem hot_initial_iteration_scales_source (p k C2 σ c : ℝ)
    (hp : 2 < p) (hk : 1 < k) (hC2 : 2*(20:ℝ)^p ≤ C2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hσ : 0 < σ) :
    let L := c*k^(2-p-(2*p-1)*σ)
    let ρ := (c/C2)^(1/p)*k^(-(2*p-1)*σ/p)
    0 < L ∧ L ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1/20 ∧
      ρ^p = c/C2*k^(-(2*p-1)*σ) ∧
      C2*hotIterationClock p k 2 ρ 1 = L := by
  have hp0 : 0 < p := by linarith only [hp]
  have hkpos : 0 < k := zero_lt_one.trans hk
  have hpow20 : 0 < (20:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hC2pos : 0 < C2 := (mul_pos (by norm_num) hpow20).trans_le hC2
  have he : 2-p-(2*p-1)*σ ≤ 0 := by nlinarith only [hp,hσ]
  have hrpow : k^(-(2*p-1)*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk.le (by nlinarith only [hp,hσ])
  have hLpow : k^(2-p-(2*p-1)*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk.le he
  have hρpos : 0 < (c/C2)^(1/p)*k^(-(2*p-1)*σ/p) := by positivity
  have hρpow : ((c/C2)^(1/p)*k^(-(2*p-1)*σ/p))^p =
      c/C2*k^(-(2*p-1)*σ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hc.le hC2pos.le) _)
      (Real.rpow_nonneg hkpos.le _),
      ← Real.rpow_mul (div_nonneg hc.le hC2pos.le), ← Real.rpow_mul hkpos.le]
    rw [one_div_mul_cancel hp0.ne', div_mul_cancel₀ _ hp0.ne',Real.rpow_one]
  have hρbound : (c/C2)^(1/p)*k^(-(2*p-1)*σ/p) ≤ 1/20 := by
    apply (Real.rpow_le_rpow_iff hρpos.le (by norm_num) hp0).mp
    rw [hρpow, show (1/20:ℝ)=(20:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    calc
      c/C2*k^(-(2*p-1)*σ) ≤ c/C2*1 :=
        mul_le_mul_of_nonneg_left hrpow (div_nonneg hc.le hC2pos.le)
      _ ≤ ((20:ℝ)^p)⁻¹ := by
        simp only [mul_one]
        rw [← one_div]
        apply (div_le_div_iff₀ hC2pos hpow20).mpr
        have hcScaled : c*(20:ℝ)^p ≤ (20:ℝ)^p := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hpow20.le
        linarith only [hcScaled,hC2,hpow20]
  refine ⟨by positivity,?_,hρpos,hρbound,hρpow,?_⟩
  · exact (mul_le_mul hc1 hLpow (Real.rpow_nonneg hkpos.le _) zero_le_one).trans_eq
      (by ring)
  · simp only [hotIterationClock,hotIterationLevel,hotIterationRadius,
      Nat.cast_one,sub_self,zero_div,Real.rpow_zero,mul_one]
    rw [hρpow]
    calc
      C2*(k^(2-p)*(c/C2*k^(-(2*p-1)*σ))) =
          c*(k^(2-p)*k^(-(2*p-1)*σ)) := by field_simp
      _ = c*k^(2-p-(2*p-1)*σ) := by
        rw [← Real.rpow_add hkpos]
        congr 2
        ring

/-- Integrate an almost-everywhere slice density on an open rectangle. -/
private theorem hot_rectangle_mass_of_slice_density_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEMeasurable u (volume.restrict U))
    (B : Set (PParabolic.Space n)) (J : Set ℝ) (hB : MeasurableSet B) (hJ : MeasurableSet J)
    (hroom : B ×ˢ J ⊆ U) (N β : ℝ)
    (hseed : ∀ᵐ t ∂volume.restrict J,
      ENNReal.ofReal β*volume B ≤ volume {x ∈ B | N < u (x,t)}) :
    ENNReal.ofReal β*volume (B ×ˢ J) ≤ volume ((B ×ˢ J) ∩ {z | N < u z}) := by
  let S := (B ×ˢ J) ∩ {z | N < u z}
  have hSU : S ⊆ U := fun _ hz => hroom hz.1
  have hlevel : NullMeasurableSet {z | N < u z} (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const hu
  have hS : NullMeasurableSet S volume :=
    (nullMeasurableSet_restrict_of_subset hSU).mp
      ((hB.prod hJ).nullMeasurableSet.inter hlevel)
  have hSprod : NullMeasurableSet S
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hS
  have hF := nullMeasurable_slice_mass_fubini volume volume S hSprod
  have hlow : ∀ᵐ t ∂volume.restrict J,
      ENNReal.ofReal β*volume B ≤ volume {x | (x,t) ∈ S} := by
    filter_upwards [hseed,ae_restrict_mem hJ] with t ht htJ
    simpa only [S,Set.mem_inter_iff,Set.mem_prod,Set.mem_ofPred_eq,htJ,and_true] using ht
  calc
    ENNReal.ofReal β*volume (B ×ˢ J) =
        ∫⁻ _t in J, ENNReal.ofReal β*volume B := by
      rw [Measure.volume_eq_prod,Measure.prod_prod,lintegral_const,
        Measure.restrict_apply_univ]
      ring
    _ ≤ ∫⁻ t in J, volume {x | (x,t) ∈ S} := lintegral_mono_ae hlow
    _ ≤ ∫⁻ t, volume {x | (x,t) ∈ S} :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = volume S := by simpa only [← Measure.volume_eq_prod] using hF.2.symm

private theorem hot_finite_stopping_alternative_source (I : ℕ) (hI : 1 ≤ I)
    (C G : ℕ → Prop) (μ : ℕ → ℝ≥0∞)
    (hstep : ∀ j : ℕ, 1 ≤ j → j < I → ¬C j → ¬G j →
      2*μ j ≤ μ (j+1)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ I ∧
      (C i ∨ G i ∨ (i=I ∧ ∀ j : ℕ, 1 ≤ j → j < I → 2*μ j ≤ μ (j+1))) := by
  classical
  by_cases hearly : ∃ i : ℕ, 1 ≤ i ∧ i < I ∧ (C i ∨ G i)
  · obtain ⟨i,hi,hiI,hstop⟩ := hearly
    exact ⟨i,hi,hiI.le,hstop.imp_right Or.inl⟩
  · refine ⟨I,hI,le_rfl,Or.inr (Or.inr ⟨rfl,?_⟩)⟩
    intro j hj hjI
    apply hstep j hj hjI
    · exact fun h => hearly ⟨j,hj,hjI,Or.inl h⟩
    · exact fun h => hearly ⟨j,hj,hjI,Or.inr h⟩
private theorem hot_stopping_radius_from_clock_source (p N ρ ell : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hρ : 0 < ρ) (hell : 0 < ell)
    (hρ20 : ρ ≤ 1/20) (hclock : N^(2-p)*ρ^p ≤ ell/(20:ℝ)^p) :
    ρ ≤ min 2 (N^((p-2)/p)*ell^(1/p))/20 := by
  have hp0 : 0 < p := by linarith only [hp]
  have h20 : 0 < (20:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (N^(2-p)*ρ^p)*(20:ℝ)^p ≤ ell := (le_div_iff₀ h20).mp hclock
  have hcancel : N^(p-2)*N^(2-p)=1 := by rw [← Real.rpow_add hN]; simp
  have hpow : (20*ρ)^p ≤ (N^((p-2)/p)*ell^(1/p))^p := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤20) hρ.le,
      Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hell.le _),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hell.le,
      div_mul_cancel₀ _ hp0.ne',one_div_mul_cancel hp0.ne',Real.rpow_one]
    calc
      (20:ℝ)^p*ρ^p = N^(p-2)*((N^(2-p)*ρ^p)*(20:ℝ)^p) := by
        calc
          _ = (N^(p-2)*N^(2-p))*((20:ℝ)^p*ρ^p) := by rw [hcancel,one_mul]
          _ = _ := by ring
      _ ≤ N^(p-2)*ell := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hN.le _)
  have hroot : 20*ρ ≤ N^((p-2)/p)*ell^(1/p) :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp0).mp hpow
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<20)).mpr
  apply le_min
  · linarith only [hρ20]
  · linarith only [hroot]
private theorem hot_iteration_next_level_source (k K γ : ℝ) (i : ℕ)
    (hk : 0 < k) (hγ : 0 < γ) (hK : K=max 2 (2/γ)) :
    hotIterationLevel k K (i+1) < γ*hotIterationLevel k K i := by
  have hK2 : 2 ≤ K := by rw [hK]; exact le_max_left _ _
  have hKpos : 0 < K := by linarith only [hK2]
  have hKγ : 2/γ ≤ K := by rw [hK]; exact le_max_right _ _
  have hγK : 2 ≤ K*γ := (div_le_iff₀ hγ).mp hKγ
  have hlevel : 0 < hotIterationLevel k K i := by dsimp [hotIterationLevel]; positivity
  have hrec : hotIterationLevel k K (i+1)=hotIterationLevel k K i/K := by
    dsimp [hotIterationLevel]
    rw [Nat.cast_add,Nat.cast_one,
      show 1-((i:ℝ)+1)=(1-(i:ℝ))-1 by ring,
      Real.rpow_sub hKpos,Real.rpow_one]
    ring
  rw [hrec]
  apply (div_lt_iff₀ hKpos).mpr
  nlinarith only [hγK,hlevel]

set_option maxHeartbeats 1500000 in
/-- In dimension at least two and for p > 2, a hot initial right L² slice of the nonnegative
structural weak supersolution on the buffered cylinder yields a later right L² slice with
positive superlevel density on the radius-two ball or on a ball of radius at most the prescribed
cap. The density is fixed before the loss exponent and the radius cap. -/
private theorem exists_raw_hot_terminal_donor {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ β ∈ Ioo (0 : ℝ) 1, ∀ (loss cap : ℝ), 0 < loss → 0 < cap →
      ∃ σ a H : ℝ, 0 < σ ∧ 0 < a ∧ 0 < H ∧
        ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
          {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
          {s k : ℝ}, (8 : ℝ)^(1/σ) ≤ k →
          (quantitativePhysicalBall (0 : Space n) 8 ×ˢ Ioo s (s+H)) ⊆ U →
          (closure (quantitativePhysicalBall (0 : Space n) 4) ×ˢ Icc s (s+H)) ⊆ U →
          _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
          (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
          IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) 3) u s 1 →
          ENNReal.ofReal (8*k^(-σ))*volume (quantitativePhysicalBall (0 : Space n) 2) <
            volume {x ∈ quantitativePhysicalBall (0 : Space n) 2 | 8*k^(1+σ) < u (x,s)} →
          ∃ (y : Space n) (r τ N : ℝ), τ ∈ Ioo s (s+H) ∧ 0 < r ∧ 0 < N ∧
            IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) 4) u τ 1 ∧
            ENNReal.ofReal β * volume (quantitativePhysicalBall y r) ≤
              volume {x ∈ quantitativePhysicalBall y r | N < u (x,τ)} ∧
            ((y = 0 ∧ r = 2 ∧ a ≤ N) ∨
              (y ∈ quantitativePhysicalBall (0 : Space n) 3 ∧ r ≤ cap ∧ a ≤ N*r^loss)) := by
  obtain ⟨B,γ,ρmax,βc,βg,_hB,hγ,hρmax,hβc,hβg,hStop⟩ :=
    exists_raw_hot_stopping_step hn p hp hν hΛ
  obtain ⟨C,hC,hSeed⟩ := exists_raw_hot_seed_interval hn p hp hν hΛ
  let β := min βc (min βg (1/10))/2
  have hβ : 0 < β := half_pos (lt_min hβc (lt_min hβg (by norm_num)))
  have hβc' : β ≤ βc/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hβg' : β ≤ βg/2 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hβt' : β ≤ (1/10:ℝ)/2 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  refine ⟨β,⟨hβ,hβt'.trans_lt (by norm_num)⟩,?_⟩
  intro loss cap hω hcap
  have hP : 0 < p.val := p.pos
  let d := min ρmax (min cap (1/20))
  have hd : 0 < d := lt_min hρmax (lt_min hcap (by norm_num))
  let C₂ := max (2*(20:ℝ)^p.val) (max (B*(3:ℝ)^p.val) (d^p.val)⁻¹)
  have hC₂ : 0 < C₂ := (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).trans_le
    (le_max_left _ _)
  let c := min 1 (512*(2:ℝ)^p.val/C)
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc₁ : c ≤ 1 := min_le_left _ _
  let K := max 2 (2/γ)
  have hK : 2 ≤ K := le_max_left _ _
  have hK₁ : 1 < K := (by norm_num : (1:ℝ)<2).trans_le hK
  let D := (2*p.val-1+Real.log (2*K^(p.val-2))/Real.log 2)/p.val
  have hD : 0 < D := by
    have hpow : 1 < K^(p.val-2) := Real.one_lt_rpow hK₁ (by linarith only [hp])
    have hlog : 0 < Real.log (2*K^(p.val-2)) := Real.log_pos (by linarith only [hpow])
    exact div_pos (add_pos (by linarith only [hp]) (div_pos hlog (Real.log_pos (by norm_num)))) hP
  let σ := 1/(2*(Real.log K/Real.log 2+loss*D))
  have hσ : 0 < σ := by
    dsimp only [σ]
    exact one_div_pos.mpr (mul_pos (by norm_num)
      (add_pos (div_pos (Real.log_pos hK₁) (Real.log_pos (by norm_num))) (mul_pos hω hD)))
  let a := (c/C₂)^(loss/p.val)
  have ha : 0 < a := by dsimp only [a]; positivity
  let H := max 3 (512*(2:ℝ)^p.val/C)
  have hH : 0 < H := (by norm_num : (0:ℝ)<3).trans_le (le_max_left _ _)
  refine ⟨σ,a,H,hσ,ha,hH,?_⟩
  intro A hA U u G s k hk hroom hbuf hu hnon htrace hhot
  have hk₁ : 1 < k := (Real.one_lt_rpow (by norm_num : (1:ℝ)<8) (one_div_pos.mpr hσ)).trans_le hk
  have hk₀ := zero_lt_one.trans hk₁
  let L := c*k^(2-p.val-(2*p.val-1)*σ)
  let ρ := (c/C₂)^(1/p.val)*k^(-(2*p.val-1)*σ/p.val)
  obtain ⟨hL,hL₁,hρ,_hρ20,hρpow,hqbase⟩ :=
    hot_initial_iteration_scales_source p.val k C₂ σ c hp hk₁ (le_max_left _ _) hc hc₁ hσ
  have hρd : ρ ≤ d := by
    have hdP : 0 < d^p.val := Real.rpow_pos_of_pos hd _
    have hu : (d^p.val)⁻¹ ≤ C₂ := (le_max_right _ _).trans (le_max_right _ _)
    have hdiv : c/C₂ ≤ d^p.val := (div_le_iff₀ hC₂).2 <|
      hc₁.trans (by
        have hh := mul_le_mul_of_nonneg_left hu hdP.le
        rw [mul_inv_cancel₀ hdP.ne'] at hh
        simpa only [mul_comm] using hh)
    have hpw : k^(-(2*p.val-1)*σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk₁.le (by nlinarith only [hp,hσ])
    apply (Real.rpow_le_rpow_iff hρ.le hd.le hP).mp
    calc
      ρ^p.val = c/C₂*k^(-(2*p.val-1)*σ) := hρpow
      _ ≤ c/C₂*1 := mul_le_mul_of_nonneg_left hpw (div_nonneg hc.le hC₂.le)
      _ ≤ d^p.val := by simpa only [mul_one] using hdiv
  let N := hotIterationLevel k K
  let r := hotIterationRadius p.val ρ K
  let q := hotIterationClock p.val k K ρ
  let ℓ := fun i : ℕ => L/2+C₂*∑ j ∈ Finset.Icc 1 (i-1), q j
  have hN (i : ℕ) : 0 < N i := by dsimp only [N,hotIterationLevel]; positivity
  have hr (i : ℕ) : 0 < r i := by dsimp only [r,hotIterationRadius]; positivity
  have hq (i : ℕ) : 0 < q i := by
    change 0 < (N i)^(2-p.val)*(r i)^p.val
    exact mul_pos (Real.rpow_pos_of_pos (hN i) _) (Real.rpow_pos_of_pos (hr i) _)
  have hq₁ : C₂*q 1 = L := by
    simpa only [q, hotIterationClock, hotIterationRadius, hotIterationLevel,
      Nat.cast_one,sub_self,zero_div,Real.rpow_zero,mul_one] using hqbase
  have hρ20 : ρ ≤ 1/20 := hρd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsched := (hot_iteration_schedule_source p.val k K ρ C₂ L 1 hp hk₀ hK hρ hC₂ hL hL₁
    hρ20 (le_max_left _ _) hq₁ ⟨zero_lt_one, Real.one_lt_rpow (by norm_num) hP⟩).2
  have hℓ (i : ℕ) : 0 < ℓ i := add_pos_of_pos_of_nonneg (half_pos hL)
    (mul_nonneg hC₂.le (Finset.sum_nonneg fun j _ => (hq j).le))
  have hℓ₁ : ℓ 1 = L/2 := by simp [ℓ]
  have hℓH (i : ℕ) (hi : 1 ≤ i) : ℓ i ≤ H := by
    have hh := (hsched i hi).2.2.1
    change ℓ i < 5*(L/2) at hh
    exact (by linarith only [hh,hL₁] : ℓ i ≤ 3).trans (le_max_left _ _)
  have hrd (i : ℕ) (hi : 1 ≤ i) : r i ≤ d := by
    change ρ*(2*K^(p.val-2))^((1-(i:ℝ))/p.val) ≤ d
    have hpow : 1 < K^(p.val-2) := Real.one_lt_rpow hK₁ (by linarith only [hp])
    have hfac : (2*K^(p.val-2))^((1-(i:ℝ))/p.val) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hpow])
        (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (by exact_mod_cast hi)) hP.le)
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac hρ.le :
      ρ*(2*K^(p.val-2))^((1-(i:ℝ))/p.val) ≤ ρ).trans hρd
  let F := quantitativePhysicalBall (0 : Space n) 4
  let J := Ioo s (s+H)
  let Good := fun τ => IsL2LebesgueSlice F u τ 1
  have hFo := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) 4
  have hFbd := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) 4
  have hFLp := hu.1.rawEnergy.2.2 F hFo hFbd.isCompact_closure s (s+H)
    (lt_add_of_pos_right _ hH) hbuf
  have hpq : (2:ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  let : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_restrict.mpr hFbd.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (Equation.LocalEnergy.Weak.cylinderMeasure F s (s+H)) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict F).prod (volume.restrict J)))
  have hTrace := ae_original_l2_lebesgue_slices F hFbd.measure_lt_top.ne s (s+H) u
    (hFLp.value_memLp.mono_exponent hpq)
  have hGood : ∀ᵐ τ ∂volume.restrict J, Good τ := hTrace.mono fun _ ht => ht.1
  have hLH : L ≤ H := hL₁.trans ((by norm_num : (1:ℝ) ≤ 3).trans (le_max_left _ _))
  have hLeft : ∀ᵐ τ ∂volume.restrict (Ioo s (s+L)),
      IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) 3) u τ (-1) := by
    have hTrace' : ∀ᵐ τ ∂volume.restrict (Ioo s (s+L)),
        IsL2LebesgueSlice F u τ 1 ∧ IsL2LebesgueSlice F u τ (-1) :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (add_le_add_right hLH s)) hTrace
    filter_upwards [hTrace'] with τ ht
    exact ht.2.mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
  have hSeedRoom : (quantitativePhysicalBall (0 : Space n) 4 ×ˢ
      Ioo s (s+(8*k^(1+σ))^(2-p.val)*(8*k^(-σ))^(p.val+1)*(2:ℝ)^p.val/C)) ⊆ U := by
    apply (Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num)) ?_).trans hroom
    apply Ioo_subset_Ioo_right
    rw [hot_initial_seed_clock_identity_source p.val k σ hk₀]
    have hpow : k^(2-p.val-(2*p.val-1)*σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk₁.le (by nlinarith only [hp,hσ])
    have hclock : 512*(2:ℝ)^p.val*k^(2-p.val-(2*p.val-1)*σ)/C ≤ 512*(2:ℝ)^p.val/C := by
      have hB₀ : 0 ≤ 512*(2:ℝ)^p.val := by positivity
      have hh := mul_le_mul_of_nonneg_left hpow hB₀
      rw [mul_one] at hh
      exact div_le_div_of_nonneg_right hh hC.le
    exact add_le_add_right (hclock.trans (le_max_right _ _)) s
  have hseed := hSeed hσ hk hSeedRoom hu hnon htrace hLeft hhot
  let Q := fun i => quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo s (s+ℓ i)
  let E := fun i => Q i ∩ {z | N i < u z}
  have hQ (i : ℕ) (hi : 1 ≤ i) : Q i ⊆ U :=
    (Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num : (2:ℝ) ≤ 8))
      (Ioo_subset_Ioo_right (add_le_add_right (hℓH i hi) s))).trans hroom
  have hE (i : ℕ) (hi : 1 ≤ i) : NullMeasurableSet (E i) volume :=
    (nullMeasurableSet_restrict_of_subset (inter_subset_left.trans (hQ i hi))).mp
      (((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet.prod
        measurableSet_Ioo).nullMeasurableSet.inter
          (nullMeasurableSet_lt aemeasurable_const hu.1.rawEnergy.1.aemeasurable))
  have hN₁ : N 1 = k := by simp [N,hotIterationLevel]
  have hbase : ENNReal.ofReal (k^(-σ))*volume (Q 1) ≤ volume (E 1) := by
    apply hot_rectangle_mass_of_slice_density_source U u hu.1.rawEnergy.1.aemeasurable
      _ _ (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet
      measurableSet_Ioo (hQ 1 le_rfl)
    rw [hℓ₁]
    have hv := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (add_le_add_right (half_le_self hL.le) s)) hseed
    filter_upwards [hv] with τ hτ
    exact hτ.trans (measure_mono fun x hx => ⟨hx.1,by
      have hh : 8*k < u (x,τ) := hx.2
      rw [hN₁]
      linarith only [hk₀,hh]⟩)
  let conc := fun i => ∃ (y : Space n) (t : ℝ), y ∈ quantitativePhysicalBall (0 : Space n) 3 ∧
    let S := quantitativePhysicalBall y (r i) ×ˢ Ioo (t-q i) (t+q i)
    ENNReal.ofReal βc*volume S ≤ volume (E i ∩ S)
  let glob := fun i => ENNReal.ofReal βg*volume (Q i) ≤ volume (E i)
  let I := Nat.ceil (σ*Real.log k/Real.log 2)
  obtain ⟨hI,hcoef⟩ := hot_doubling_coefficient_source k σ hk₁ hσ
  have hstep (i : ℕ) (hi : 1 ≤ i) (_ : i < I) (hnc : ¬conc i) (hng : ¬glob i) :
      2*volume (E i) ≤ volume (E (i+1)) := by
    have hT : B*((N i)^(2-p.val)*(3*r i)^p.val) ≤ C₂*q i := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (hr i).le]
      calc
        _ = (B*(3:ℝ)^p.val)*q i := by
          change _ = _ * ((N i)^(2-p.val)*(r i)^p.val)
          ring
        _ ≤ C₂*q i := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (hq i).le
    have htop : s+ℓ i+B*((N i)^(2-p.val)*(3*r i)^p.val) ≤ s+ℓ (i+1) := by
      have heq : ℓ (i+1) = ℓ i+C₂*q i := (hsched i hi).2.1
      rw [heq]
      linarith only [hT]
    have hii : 1 ≤ i+1 := by omega
    have htop' := htop.trans (add_le_add_right (hℓH (i+1) hii) s)
    have hrad := hot_stopping_radius_from_clock_source p.val (N i) (r i) (ℓ i)
      hp (hN i) (hr i) (hℓ i) (hsched i hi).2.2.2.2.2.1 (hsched i hi).2.2.2.2.2.2
    have h := hStop (N i) (r i) s (ℓ i) (hN i) (hr i) ((hrd i hi).trans (min_le_left _ _))
      (hℓ i) hrad
      ((Set.prod_mono subset_rfl (Ioo_subset_Ioo_right htop')).trans hroom)
      ((Set.prod_mono subset_rfl (Icc_subset_Icc_right htop')).trans hbuf) hu hnon
    rcases h with hg | hc | hg
    · refine hg.trans (measure_mono fun z hz => ⟨⟨hz.1.1,hz.1.2.1,hz.1.2.2.trans_le htop⟩,?_⟩)
      exact (hot_iteration_next_level_source k K γ i hk₀ hγ.1 rfl).trans hz.2
    · exact (hnc hc).elim
    · exact (hng hg).elim
  obtain ⟨i,hi,hiI,hExit⟩ := hot_finite_stopping_alternative_source I hI conc glob
    (fun j => volume (E j)) hstep
  have heff := (hot_iteration_uniform_effective_height_source p.val k K C₂ loss D σ c ρ i
    hp hk₁ hK hC₂ hc hω hσ rfl rfl (by dsimp only [ρ]; rw [neg_mul]) hiI).2
  have hr₁ : r i ≤ 1 := (hsched i hi).2.2.2.2.2.1.trans (by norm_num)
  have heffN : a ≤ N i :=
    heff.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_one (hr i).le hr₁ hω.le) (hN i).le).trans_eq
      (mul_one _))
  have hJsub : Ioo s (s+ℓ i) ⊆ J :=
    Ioo_subset_Ioo_right (add_le_add_right (hℓH i hi) s)
  have hEJ : E i ⊆ univ ×ˢ Ioo s (s+ℓ i) := fun _ hz => ⟨mem_univ _,hz.1.2⟩
  have hGi : ∀ᵐ τ ∂volume.restrict (Ioo s (s+ℓ i)), Good τ :=
    ae_restrict_of_ae_restrict_of_subset hJsub hGood
  have hSelect (y : Space n) (r' a' b' α : ℝ) (hr' : 0 < r') (ht' : a' < b')
      (hα : 0 < α) (hβα : β ≤ α/2)
      (hmass : ENNReal.ofReal α * volume (quantitativePhysicalBall y r' ×ˢ Ioo a' b') ≤
        volume ((quantitativePhysicalBall y r' ×ˢ Ioo a' b') ∩ E i)) :
      ∃ τ ∈ J, Good τ ∧ ENNReal.ofReal β*volume (quantitativePhysicalBall y r') ≤
        volume {x ∈ quantitativePhysicalBall y r' | N i < u (x,τ)} := by
    have hBo := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r'
    have hBvol : 0 < volume (quantitativePhysicalBall y r') := hBo.measure_pos volume
      ⟨y,by simpa only [quantitativePhysicalBall,mem_ofPred_eq,sub_self,Analysis.spatialLength_eq_norm,HilbertVec.ofVec,WithLp.toLp_zero,norm_zero] using hr'⟩
    obtain ⟨τ,hτ,hGτ,hden⟩ := raw_good_slice_of_product_density (quantitativePhysicalBall y r')
      (Ioo a' b') (Ioo s (s+ℓ i)) hBo.measurableSet hBvol
      (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r').measure_lt_top.ne
      measurableSet_Ioo (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht'))
      measure_Ioo_lt_top.ne (E i) (hE i hi) hEJ Good hGi α hα hmass
    exact ⟨τ,hJsub hτ.2,hGτ,
      ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hβα) (by positivity)).trans hden.le).trans
        (measure_mono fun x hx => ⟨hx.1,hx.2.2⟩)⟩
  rcases hExit with ⟨y,t,hy,hMass⟩ | hGlob
  · obtain ⟨τ,hτ,hGτ,hden⟩ := hSelect y (r i) (t-q i) (t+q i) βc (hr i)
      (by linarith only [hq i]) hβc hβc'
      (by rw [inter_comm]; exact hMass)
    exact ⟨y,r i,τ,N i,hτ,hr i,hN i,hGτ,hden,
      Or.inr ⟨hy,(hrd i hi).trans ((min_le_right _ _).trans (min_le_left _ _)),heff⟩⟩
  · have hSelectGlobal (α : ℝ) (hα : 0 < α) (hβα : β ≤ α/2)
        (hmass : ENNReal.ofReal α*volume (Q i) ≤ volume (E i)) :
        ∃ τ ∈ J, Good τ ∧ ENNReal.ofReal β*volume (quantitativePhysicalBall (0 : Space n) 2) ≤
          volume {x ∈ quantitativePhysicalBall (0 : Space n) 2 | N i < u (x,τ)} := by
      exact hSelect 0 2 s (s+ℓ i) α (by norm_num) (lt_add_of_pos_right _ (hℓ i)) hα hβα
        (by change _ ≤ volume (Q i ∩ E i); rwa [inter_eq_right.mpr inter_subset_left])
    have hDonor :
        ∃ τ ∈ J, Good τ ∧ ENNReal.ofReal β*volume (quantitativePhysicalBall (0 : Space n) 2) ≤
          volume {x ∈ quantitativePhysicalBall (0 : Space n) 2 | N i < u (x,τ)} := by
      rcases hGlob with hg | ⟨hiEq,hd⟩
      · exact hSelectGlobal βg hβg hβg' hg
      · apply hSelectGlobal (1/10) (by norm_num) hβt'
        rw [hiEq]
        apply hot_terminal_mass_from_doubling_source I (fun j => volume (E j)) (k^(-σ))
          (volume (Q 1)) (volume (Q I)) hI hcoef hbase ?_ hd
        rw [show Q 1 = quantitativePhysicalBall (0 : Space n) 2 ×ˢ Ioo s (s+L/2) by
          dsimp only [Q]; rw [hℓ₁]]
        exact hot_rectangle_volume_ratio_source _ s (ℓ I) (L/2) (div_nonneg hL.le (by norm_num))
          (hsched I hI).2.2.1.le
    obtain ⟨τ,hτ,hGτ,hden⟩ := hDonor
    exact ⟨0,2,τ,N i,hτ,by norm_num,hN i,hGτ,hden,Or.inl ⟨rfl,rfl,heffN⟩⟩

private theorem select_trace_of_product_floor {n : ℕ} {u : Space n × ℝ → ℝ}
    {D : Set (Space n)} {s t M : ℝ} (hst : s < t)
    {Good : ℝ → Prop} (hgood : ∀ᵐ τ ∂volume.restrict (Ioo s t), Good τ)
    (hfloor : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), M ≤ u z) :
    ∃ τ ∈ Ioo s t, Good τ ∧ ∀ᵐ x ∂volume.restrict D, M ≤ u (x,τ) := by
  have hp : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo s t)), M ≤ u z := by
    rwa [Measure.prod_restrict D (Ioo s t)]
  have he : ∀ᵐ τ ∂volume.restrict (Ioo s t), τ ∈ Ioo s t ∧ Good τ ∧
      ∀ᵐ x ∂volume.restrict D, M ≤ u (x,τ) :=
    (ae_restrict_mem measurableSet_Ioo).and (hgood.and
      (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hp))
  have hν : (volume.restrict (Ioo s t) : Measure ℝ) ≠ 0 := by
    intro hz
    have hh := congrArg (fun μ : Measure ℝ => μ univ) hz
    change (volume.restrict (Ioo s t) : Measure ℝ) univ = 0 at hh
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hh
    exact (sub_pos.mpr hst).not_ge hh
  let : NeZero (volume.restrict (Ioo s t) : Measure ℝ) := ⟨hν⟩
  obtain ⟨τ,hτ⟩ := he.exists
  exact ⟨τ,hτ.1,hτ.2⟩

set_option maxHeartbeats 1000000 in
/-- In dimension at least two and for p > 2, consider a nonnegative structural weak supersolution on
the buffered radius-four cylinder. A right L² Lebesgue slice and an initial positive fraction at
height M on a ball of radius r ≤ cap give an almost-everywhere lower bound β*a on a later
cylinder of radius cap at the same center, with time budget set by 0 < a ≤ M * r ^ loss. -/
private theorem exists_raw_dyadic_expansion {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ α : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ loss cap K β : ℝ, 0 < loss ∧ 0 < cap ∧ 0 < K ∧ 0 < β ∧
      ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
        {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
        {y : Space n} {a s r M : ℝ}, y ∈ quantitativePhysicalBall (0 : Space n) 3 →
        0 < a → 0 < r → r ≤ cap → a ≤ M*r^loss →
        let H := K*a^(2-p.val)
        (closure (quantitativePhysicalBall (0 : Space n) 4) ×ˢ Icc s (s+H)) ⊆ U →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) 4) u s 1 →
        ENNReal.ofReal α * volume (quantitativePhysicalBall y r) ≤
          volume {x ∈ quantitativePhysicalBall y r | M ≤ u (x,s)} →
        ∃ s' t' : ℝ, s ≤ s' ∧ s' < t' ∧ t' ≤ s+H ∧
          ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y cap) s' t'),
            β*a ≤ u z := by
  obtain ⟨B,γ,hB,hγ,hExp⟩ := exists_raw_physical_hot_expansion hn p hp hν hΛ hα hα₁
  have hn₁ : 1 ≤ n := by omega
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  let loss := Real.log (1/γ)/Real.log 2
  have hω : 0 < loss := div_pos (Real.log_pos ((one_lt_div hγ.1).2 (by simpa using hγ.2)))
    (Real.log_pos (by norm_num))
  have hγpow : γ*2^loss = 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    have he : Real.log 2*loss = Real.log (1/γ) := by
      dsimp only [loss]
      field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num)]
    rw [he, Real.exp_log (one_div_pos.mpr hγ.1)]
    field_simp [hγ.1.ne']
  let cap := 1/(25*(n:ℝ))
  have hcap : 0 < cap := by dsimp only [cap]; positivity
  let e := p.val+loss*(p.val-2)
  have he₁ : 1 ≤ e := by dsimp only [e]; nlinarith only [hp,hω]
  let K := 2*B*cap^e
  let β := γ*cap^(-loss)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hβ : 0 < β := mul_pos hγ.1 (Real.rpow_pos_of_pos hcap _)
  refine ⟨loss,cap,K,β,hω,hcap,hK,hβ,?_⟩
  intro A hA U u G y a s r M hy ha hr hrc hM H hbuf hu hnon hs hden
  let F := quantitativePhysicalBall (0 : Space n) 4
  let J := Ioo s (s+H)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hFo := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) 4
  have hFb := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) 4
  have hFfin : volume F ≠ ⊤ := hFb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_restrict.mpr hFfin
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (Equation.LocalEnergy.Weak.cylinderMeasure F s (s+H)) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict F).prod (volume.restrict J)))
  have hLp := hu.1.rawEnergy.2.2 F hFo hFb.isCompact_closure s (s+H) (lt_add_of_pos_right _ hH) hbuf
  have hInt : Integrable u ((volume.restrict F).prod (volume.restrict J)) :=
    hLp.value_memLp.integrable p.q_one_lt.le
  have hpq : (2:ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hGood : ∀ᵐ τ ∂volume.restrict J, IsL2LebesgueSlice F u τ 1 :=
    (ae_original_l2_lebesgue_slices F hFfin s (s+H) u
      (hLp.value_memLp.mono_exponent hpq)).mono fun _ ht => ht.1
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hr).2 hrc) (by norm_num : (1:ℝ)<2)
  let d := fun i : ℕ => 2^i*r
  let m := fun i => a*(d i)^(-loss)
  let T := fun i => B*a^(2-p.val)*(d i)^e
  have hdpos (i : ℕ) : 0 < d i := by dsimp only [d]; positivity
  have hmpos (i : ℕ) : 0 < m i := by have := hdpos i; dsimp only [m]; positivity
  have hTpos (i : ℕ) : 0 < T i := by have := hdpos i; dsimp only [T]; positivity
  have hdj : d j ≤ cap := (le_div_iff₀ hr).mp hj
  have hdcap : cap < 2*d j := by
    have hh := (div_lt_iff₀ hr).mp hj'
    rw [pow_succ] at hh
    dsimp only [d]
    linarith only [hh]
  have hdsucc (i : ℕ) : d (i+1) = 2*d i := by simp only [d,pow_succ]; ring
  have hdi (i : ℕ) (hi : i ≤ j) : d i ≤ cap := by
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi) hr.le).trans hdj
  have hmi (i : ℕ) : m (i+1) = γ*m i := by
    dsimp only [m]
    rw [hdsucc, Real.mul_rpow (by norm_num : (0:ℝ)≤2) (hdpos i).le,
      Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    have heq : ((2:ℝ)^loss)⁻¹ = γ := by
      apply inv_eq_of_mul_eq_one_left
      simpa only [mul_comm] using hγpow
    rw [heq]
    ring
  have hTmul (i : ℕ) : 2*T i ≤ T (i+1) := by
    have h2 : (2:ℝ) ≤ 2^e := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he₁
    dsimp only [T]
    rw [hdsucc,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (hdpos i).le]
    calc
      _ ≤ 2^e*(B*a^(2-p.val)*(d i)^e) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have hTH (i : ℕ) (hi : i ≤ j) : 2*T i ≤ H := by
    change 2*(B*a^(2-p.val)*(d i)^e) ≤ (2*B*cap^e)*a^(2-p.val)
    calc
      _ = (2*B*a^(2-p.val))*(d i)^e := by ring
      _ ≤ (2*B*a^(2-p.val))*cap^e := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hdpos i).le (hdi i hi) ((by norm_num : (0:ℝ)≤1).trans he₁))
        (by positivity)
      _ = _ := by ring
  have hclock (i : ℕ) : B*(m i)^(2-p.val)*(d i)^p.val = T i := by
    dsimp only [m,T,e]
    rw [Real.mul_rpow ha.le (Real.rpow_nonneg (hdpos i).le _), ← Real.rpow_mul (hdpos i).le]
    calc
      _ = B*a^(2-p.val)*((d i)^(-loss*(2-p.val))*(d i)^p.val) := by ring
      _ = _ := by rw [← Real.rpow_add (hdpos i)]; congr 2; ring
  have hexpand (i : ℕ) (hi : i ≤ j) (τ : ℝ) (hτ : τ ∈ Icc s (s+T i))
      (htrace : IsL2LebesgueSlice F u τ 1)
      (hDensity : ENNReal.ofReal α*volume (quantitativePhysicalBall y (d i)) ≤
        volume {x ∈ quantitativePhysicalBall y (d i) | m i ≤ u (x,τ)}) :
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y (3*d i))
        (τ+T i/2) (τ+T i)), γ*m i ≤ u z := by
    have hτTop : τ < s+H := by linarith only [hτ.2,hTH i hi,hTpos i]
    have hEnd : τ+T i ≤ s+H := by linarith only [hτ.2,hTH i hi]
    have hspatial : quantitativePhysicalBall y (25*(n:ℝ)*d i) ⊆ F := by
      refine (ball_of_mem_ball_subset hy).trans (Propagation.quantitativePhysicalBall_mono _ ?_)
      have hh := mul_le_mul_of_nonneg_left (hdi i hi) (by positivity : 0 ≤ 25*(n:ℝ))
      have hc : 25*(n:ℝ)*cap = 1 := by dsimp only [cap]; field_simp
      rw [hc] at hh
      linarith only [hh]
    have hroom : (quantitativePhysicalBall y (25*(n:ℝ)*d i) ×ˢ Icc τ (τ+T i)) ⊆ U :=
      (Set.prod_mono (hspatial.trans subset_closure) (Icc_subset_Icc hτ.1 hEnd)).trans hbuf
    let L := Continuity.cube (3*d i/2) y
    have hLF : L ⊆ F := by
      apply subset_trans _ hspatial
      apply subset_trans _ (cube_room_subset_physical hn₁ y (hdpos i))
      apply subset_trans _ subset_closure
      dsimp only [L]
      have hd' := hdpos i
      rw [cube_eq_ball hn₁ y (by positivity),cube_eq_ball hn₁ y (by positivity)]
      exact Metric.ball_subset_ball (by linarith only [hd'])
    have hLfin : volume L ≠ ⊤ := ne_top_of_le_ne_top hFfin (measure_mono hLF)
    have hLI : Integrable u ((volume.restrict L).prod (volume.restrict (Ioo τ (s+H)))) :=
      hInt.mono_measure (Measure.prod_mono (Measure.restrict_mono hLF le_rfl)
        (Measure.restrict_mono (Ioo_subset_Ioo_left hτ.1) le_rfl))
    have hRight := (right_trace_and_weighted_mass_of_l2 hLfin hτTop hLI (htrace.mono hLF)
      0 aestronglyMeasurable_const (by simp)).1
    have h := hExp (A := A) (y := y) (s := τ) (U := U) (u := u) (G := G) (hmpos i) (hdpos i)
    dsimp only at h
    rw [hclock i] at h
    exact h hroom hu hnon hRight hDensity
  have hIter (i : ℕ) (hi : i ≤ j) :
      ∃ τ ∈ Icc s (s+T i), IsL2LebesgueSlice F u τ 1 ∧
        ENNReal.ofReal α*volume (quantitativePhysicalBall y (d i)) ≤
          volume {x ∈ quantitativePhysicalBall y (d i) | m i ≤ u (x,τ)} := by
    induction i with
    | zero =>
      refine ⟨s,⟨le_rfl, le_add_of_nonneg_right (hTpos 0).le⟩,hs,?_⟩
      have hd0 : d 0 = r := by simp [d]
      have hm0 : m 0 ≤ M := by
        dsimp only [m]
        rw [hd0,Real.rpow_neg hr.le,← div_eq_mul_inv]
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).2 hM
      rw [hd0]
      exact hden.trans (measure_mono fun x hx => ⟨hx.1,hm0.trans hx.2⟩)
    | succ i ih =>
      have hij : i ≤ j := by omega
      obtain ⟨τ,hτ,htrace,hDensity⟩ := ih hij
      have hnext : quantitativePhysicalBall y (d (i+1)) ⊆ quantitativePhysicalBall y (3*d i) := by
        apply Propagation.quantitativePhysicalBall_mono
        rw [hdsucc]
        linarith only [hdpos i]
      have hwindow : Ioo (τ+T i/2) (τ+T i) ⊆ J := by
        apply Ioo_subset_Ioo
        · linarith only [hτ.1,hTpos i]
        · linarith only [hτ.2,hTH i hij]
      have hfloor := ae_mono (Measure.restrict_mono (Set.prod_mono hnext subset_rfl) le_rfl)
        (hexpand i hij τ hτ htrace hDensity)
      obtain ⟨τ',hτ',hg,hFloor⟩ := select_trace_of_product_floor (by linarith only [hTpos i])
        (ae_restrict_of_ae_restrict_of_subset hwindow hGood) hfloor
      refine ⟨τ',⟨by linarith only [hτ.1,hτ'.1,hTpos i],
        by linarith only [hτ.2,hτ'.2,hTmul i]⟩,hg,?_⟩
      have heq : volume {x ∈ quantitativePhysicalBall y (d (i+1)) | m (i+1) ≤ u (x,τ')} =
          volume (quantitativePhysicalBall y (d (i+1))) := by
        rw [hmi,show {x ∈ quantitativePhysicalBall y (d (i+1)) | γ*m i ≤ u (x,τ')} =
          quantitativePhysicalBall y (d (i+1)) ∩ {x | γ*m i ≤ u (x,τ')} from rfl,inter_comm,
          ← Measure.restrict_apply' (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet,
          measure_congr (eventuallyEq_univ.mpr hFloor), Measure.restrict_apply_univ]
      rw [heq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((ENNReal.ofReal_le_ofReal hα₁).trans_eq ENNReal.ofReal_one) (by positivity)
  obtain ⟨τ,hτ,hTrace,hDensity⟩ := hIter j le_rfl
  refine ⟨τ+T j/2,τ+T j,by linarith only [hτ.1,hTpos j],
    by linarith only [hTpos j],by linarith only [hτ.2,hTH j le_rfl],?_⟩
  have hrecv := Propagation.quantitativePhysicalBall_mono y
    (by linarith only [hdcap,hdpos j] : cap ≤ 3*d j)
  have hlev : β*a ≤ γ*m j := by
    have hg := Real.rpow_le_rpow_of_nonpos (hdpos j) hdj (neg_nonpos.mpr hω.le)
    dsimp only [β,m]
    calc
      _ = (γ*a)*cap^(-loss) := by ring
      _ ≤ (γ*a)*(d j)^(-loss) := mul_le_mul_of_nonneg_left hg (mul_nonneg hγ.1.le ha.le)
      _ = _ := by ring
  have hFloor : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y cap)
      (τ+T j/2) (τ+T j)), γ*m j ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono hrecv subset_rfl) le_rfl)
      (hexpand j le_rfl τ hτ hTrace hDensity)
  exact hFloor.mono fun _ hz => hlev.trans hz

private theorem exists_short_spatial_walk {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ L : ℕ, 0 < L ∧ ∀ {x y : Space n},
      x ∈ quantitativePhysicalBall (0 : Space n) 5 →
      y ∈ quantitativePhysicalBall (0 : Space n) 5 →
      ∃ z : ℕ → Space n, z 0 = y ∧ z L = x ∧
        (∀ i ≤ L, z i ∈ quantitativePhysicalBall (0 : Space n) 5) ∧
        ∀ i < L, spatialLength (z (i+1)-z i) < r := by
  obtain ⟨L,hL⟩ := exists_nat_gt (10/r)
  have hL' : 0 < (L:ℝ) := (div_pos (by norm_num) hr).trans hL
  have hLn : 0 < L := by exact_mod_cast hL'
  refine ⟨L,hLn,?_⟩
  intro x y hx hy
  let c := fun i : ℕ => (i:ℝ)/L
  let z := fun i => c i • x + (1-c i) • y
  have hcs (i : ℕ) : c (i+1) = c i + 1/L := by
    simp only [c,Nat.cast_succ,add_div]
  have hx' : spatialLength x < 5 := by simpa [quantitativePhysicalBall] using hx
  have hy' : spatialLength y < 5 := by simpa [quantitativePhysicalBall] using hy
  have hxy : spatialLength (x-y) < 10 := by
    simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_sub] at hx' hy' ⊢
    exact (norm_sub_le _ _).trans_lt (by linarith only [hx',hy'])
  refine ⟨z,by simp [z,c],by simp [z,c,hL'.ne'],?_,?_⟩
  · intro i hi
    have hc : 0 ≤ c i := by dsimp only [c]; positivity
    have hc₁ : c i ≤ 1 := (div_le_one hL').2 (by exact_mod_cast hi)
    have hcv : 0 ≤ 1-c i := sub_nonneg.mpr hc₁
    change spatialLength (z i-0) < 5
    rw [sub_zero]
    simp only [z,Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_add, map_smul] at hx' hy' ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hc,Real.norm_of_nonneg hcv]
    have hA := mul_le_mul_of_nonneg_left hx'.le hc
    have hB := mul_le_mul_of_nonneg_left hy'.le hcv
    rcases hc.eq_or_lt with hc₀ | hcp
    · have hB' := mul_lt_mul_of_pos_left hy' (by linarith only [hc₀] : 0 < 1-c i)
      linarith only [hA,hB']
    · have hA' := mul_lt_mul_of_pos_left hx' hcp
      linarith only [hA',hB]
  · intro i _
    have hd : z (i+1)-z i = (1/(L:ℝ)) • (x-y) := by
      dsimp only [z]
      rw [hcs i]
      module
    rw [hd]
    simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_smul, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hL'.le)]
    calc
      _ < (1/(L:ℝ))*10 := mul_lt_mul_of_pos_left
        (by simpa only [Analysis.spatialLength_eq_norm,HilbertVec.ofVecL_apply] using hxy)
        (one_div_pos.mpr hL')
      _ < r := by
        rw [one_div_mul_eq_div]
        exact (div_lt_iff₀ hL').2 (by
          have hh := (div_lt_iff₀ hr).mp hL
          linarith only [hh])

set_option maxHeartbeats 1200000 in
/-- A fixed-radius product floor propagates along finite spatial walks and
gives a product floor on the entire buffered ball at common times. -/
private theorem exists_raw_synchronized_floor_walk {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) {r : ℝ}
    (hr : 0 < r) (hrcap : 25*(n:ℝ)*r ≤ 1) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
      ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
        {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
        {y : Space n} {m s c : ℝ}, y ∈ quantitativePhysicalBall (0 : Space n) 5 →
        0 < m → s < c →
        let H := K*m^(2-p.val)
        (closure (quantitativePhysicalBall (0 : Space n) 6) ×ˢ Icc s (s+H)) ⊆ U →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y r) s c), m ≤ u z) →
        ∃ s' t' : ℝ, s ≤ s' ∧ s' < t' ∧ t' ≤ s+H ∧
          ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 5) s' t'),
            β*m ≤ u z := by
  obtain ⟨L,hL,hWalk⟩ := exists_short_spatial_walk (n := n) hr
  obtain ⟨B,γ,hB,hγ,hExp⟩ := exists_raw_physical_hot_expansion hn p hp hν hΛ
    (α := 1) one_pos le_rfl
  have hn₁ : 1 ≤ n := by omega
  have hγ₀ := hγ.1
  let β := γ^L
  let K := ((L:ℝ)+2)*B*β^(2-p.val)*r^p.val
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,β,hK,hβ,?_⟩
  intro A hA U u G y m s c hy hm hsc H hbuf hu hnon hfloor
  have hH : 0 < H := by dsimp only [H]; positivity
  let F := quantitativePhysicalBall (0 : Space n) 6
  let J := Ioo s (s+H)
  have hFo := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) 6
  have hFb := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) 6
  have hFfin : volume F ≠ ⊤ := hFb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_restrict.mpr hFfin
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (Equation.LocalEnergy.Weak.cylinderMeasure F s (s+H)) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict F).prod (volume.restrict J)))
  have hLp := hu.1.rawEnergy.2.2 F hFo hFb.isCompact_closure s (s+H) (lt_add_of_pos_right _ hH) hbuf
  have hInt : Integrable u ((volume.restrict F).prod (volume.restrict J)) :=
    hLp.value_memLp.integrable p.q_one_lt.le
  have hpq : (2:ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hGood : ∀ᵐ τ ∂volume.restrict J, IsL2LebesgueSlice F u τ 1 :=
    (ae_original_l2_lebesgue_slices F hFfin s (s+H) u
      (hLp.value_memLp.mono_exponent hpq)).mono fun _ ht => ht.1
  let M := fun i : ℕ => γ^i*m
  let T := fun i => B*(M i)^(2-p.val)*r^p.val
  have hM (i : ℕ) : 0 < M i := by dsimp only [M]; positivity
  have hT (i : ℕ) : 0 < T i :=
    mul_pos (mul_pos hB (Real.rpow_pos_of_pos (hM i) _)) (Real.rpow_pos_of_pos hr _)
  have hTL (i : ℕ) (hi : i ≤ L) : T i ≤ T L := by
    have hMM : M L ≤ M i := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hγ.1.le hγ.2.le hi) hm.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hM L) hMM (by linarith only [hp])) hB.le)
      (Real.rpow_nonneg hr.le _)
  have hHT : H = ((L:ℝ)+2)*T L := by
    dsimp only [H,K,β,T,M]
    rw [Real.mul_rpow (pow_nonneg hγ.1.le _) hm.le]
    ring
  let l := fun i : ℕ => s+(3/4)*∑ j ∈ Finset.range i, T j
  let v : ℕ → ℝ := fun i => match i with
    | 0 => min c (s+H)
    | i+1 => l i+T i
  have hl₀ : l 0 = s := by simp [l]
  have hv₀ : v 0 = min c (s+H) := rfl
  have hls (i : ℕ) : s ≤ l i := by
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ => (hT j).le))
  have hl_succ (i : ℕ) : l (i+1) = l i+(3/4)*T i := by
    simp only [l,Finset.sum_range_succ]
    ring
  have hWin (i : ℕ) : l i < v i := by
    cases i with
    | zero => rw [hl₀,hv₀]; exact lt_min hsc (lt_add_of_pos_right _ hH)
    | succ i =>
      change l (i+1) < l i+T i
      rw [hl_succ]
      linarith only [hT i]
  have hlbound (i : ℕ) (hi : i ≤ L) : l i ≤ s+(i:ℝ)*T L := by
    have hsum : (∑ j ∈ Finset.range i, T j) ≤ (i:ℝ)*T L := by
      calc
        _ ≤ ∑ _j ∈ Finset.range i, T L :=
          Finset.sum_le_sum fun j hj => hTL j ((Finset.mem_range.mp hj).le.trans hi)
        _ = _ := by simp
    have hsum₀ : 0 ≤ ∑ j ∈ Finset.range i, T j :=
      Finset.sum_nonneg fun j _ => (hT j).le
    dsimp only [l]
    linarith only [hsum,hsum₀]
  have hvbound (i : ℕ) (hi : i ≤ L) : v i ≤ s+H := by
    cases i with
    | zero => exact min_le_right _ _
    | succ i =>
      change l i+T i ≤ s+H
      rw [hHT]
      have hile : i ≤ L := by omega
      have hh : (i:ℝ)*T L ≤ (L:ℝ)*T L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hile) (hT L).le
      linarith only [hlbound i hile,hTL i hile,hh,hT L]
  have hAt (x : Space n) (hx : x ∈ quantitativePhysicalBall (0 : Space n) 5) :
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x r) (l L) (v L)),
        β*m ≤ u z := by
    obtain ⟨z,hz₀,hzL,hz₅,hstep⟩ := hWalk hx hy
    have hIter (i : ℕ) (hi : i ≤ L) :
        ∀ᵐ ξ ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (z i) r) (l i) (v i)),
          M i ≤ u ξ := by
      induction i with
      | zero =>
        rw [hz₀,hl₀,hv₀,show M 0 = m by simp [M]]
        exact ae_mono (Measure.restrict_mono
          (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (min_le_left _ _))) le_rfl) hfloor
      | succ i ih =>
        have hi' : i ≤ L := by omega
        let e := min (v i) (l i+T i/4)
        have he : l i < e := lt_min (hWin i) (lt_add_of_pos_right _ (by have := hT i; positivity))
        have hSmall : Ioo (l i) e ⊆ J := Ioo_subset_Ioo (hls i)
          ((min_le_left _ _).trans (hvbound i hi'))
        have hsFloor : ∀ᵐ ξ ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (z i) r)
            (l i) e), M i ≤ u ξ :=
          ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl
            (Ioo_subset_Ioo_right (min_le_left _ _))) le_rfl) (ih hi')
        obtain ⟨τ,hτ,htrace,hDonor⟩ := select_trace_of_product_floor he
          (ae_restrict_of_ae_restrict_of_subset hSmall hGood) hsFloor
        have hτlo : s ≤ τ := (hls i).trans hτ.1.le
        have hτquarter : τ < l i+T i/4 := hτ.2.trans_le (min_le_right _ _)
        have hτtop : τ+T i ≤ s+H := by
          rw [hHT]
          have hh : (i:ℝ)*T L ≤ (L:ℝ)*T L :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (hT L).le
          linarith only [hτquarter,hlbound i hi',hTL i hi',hh,hT L]
        have hSpace : quantitativePhysicalBall (z i) (25*(n:ℝ)*r) ⊆ F :=
          (ball_of_mem_ball_subset (hz₅ i hi')).trans
            (Propagation.quantitativePhysicalBall_mono _ (by linarith only [hrcap]))
        have hRoom : (quantitativePhysicalBall (z i) (25*(n:ℝ)*r) ×ˢ Icc τ (τ+T i)) ⊆ U :=
          (Set.prod_mono (hSpace.trans subset_closure) (Icc_subset_Icc hτlo hτtop)).trans hbuf
        let D := Continuity.cube (3*r/2) (z i)
        have hDF : D ⊆ F := by
          apply subset_trans _ hSpace
          apply subset_trans _ (cube_room_subset_physical hn₁ (z i) hr)
          apply subset_trans _ subset_closure
          dsimp only [D]
          rw [cube_eq_ball hn₁ (z i) (by positivity),cube_eq_ball hn₁ (z i) (by positivity)]
          exact Metric.ball_subset_ball (by linarith only [hr])
        have hDfin : volume D ≠ ⊤ := ne_top_of_le_ne_top hFfin (measure_mono hDF)
        have hDI : Integrable u ((volume.restrict D).prod (volume.restrict (Ioo τ (s+H)))) :=
          hInt.mono_measure (Measure.prod_mono (Measure.restrict_mono hDF le_rfl)
            (Measure.restrict_mono (Ioo_subset_Ioo_left hτlo) le_rfl))
        have hRight := (right_trace_and_weighted_mass_of_l2 hDfin
          (by linarith only [hτtop,hT i]) hDI (htrace.mono hDF)
          0 aestronglyMeasurable_const (by simp)).1
        have hFrac : ENNReal.ofReal 1*volume (quantitativePhysicalBall (z i) r) ≤
            volume {x ∈ quantitativePhysicalBall (z i) r | M i ≤ u (x,τ)} := by
          rw [ENNReal.ofReal_one,one_mul,
            show {x ∈ quantitativePhysicalBall (z i) r | M i ≤ u (x,τ)} =
              quantitativePhysicalBall (z i) r ∩ {x | M i ≤ u (x,τ)} from rfl,inter_comm,
            ← Measure.restrict_apply' (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet,
            measure_congr (eventuallyEq_univ.mpr hDonor), Measure.restrict_apply_univ]
        have hNew := hExp (y := z i) (s := τ) (M := M i) (r := r)
          (hM i) hr hRoom hu hnon hRight hFrac
        have hPlace : quantitativePhysicalBall (z (i+1)) r ⊆ quantitativePhysicalBall (z i) (3*r) := by
          have hCenter : z (i+1) ∈ quantitativePhysicalBall (z i) r := hstep i (by omega)
          exact (ball_of_mem_ball_subset hCenter).trans
            (Propagation.quantitativePhysicalBall_mono _ (by linarith only [hr]))
        have hTime : Ioo (l (i+1)) (v (i+1)) ⊆ Ioo (τ+T i/2) (τ+T i) := by
          apply Ioo_subset_Ioo
          · rw [hl_succ]
            linarith only [hτquarter]
          · change l i+T i ≤ τ+T i
            exact add_le_add_left hτ.1.le _
        have hzNew : ∀ᵐ ξ ∂volume.restrict
            (spaceTimeCylinder (quantitativePhysicalBall (z (i+1)) r) (l (i+1)) (v (i+1))),
            γ*M i ≤ u ξ :=
          ae_mono (Measure.restrict_mono (Set.prod_mono hPlace hTime) le_rfl) hNew
        simpa only [M,pow_succ,mul_left_comm,mul_comm,mul_assoc] using hzNew
    simpa only [hzL,M,β] using hIter L le_rfl
  let D := quantitativePhysicalBall (0 : Space n) 5
  let Q := spaceTimeCylinder D (l L) (v L)
  let V := fun x : D => spaceTimeCylinder (quantitativePhysicalBall x.val r) (l L) (v L)
  have hOpen (x : D) : IsOpen (V x) :=
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  have hCover : Q ⊆ ⋃ x, V x := by
    intro z hz
    refine mem_iUnion.mpr ⟨⟨z.1,hz.1⟩, ?_, hz.2⟩
    change spatialLength (z.1-z.1) < r
    simpa [Analysis.spatialLength_eq_norm] using hr
  obtain ⟨I,hI,hCov⟩ := (HereditarilyLindelofSpace.isLindelof Q).elim_countable_subcover V hOpen hCover
  refine ⟨l L,v L,hls L,hWin L,hvbound L le_rfl,?_⟩
  exact ae_mono (Measure.restrict_mono hCov le_rfl)
    ((ae_restrict_biUnion_iff (μ := volume) V hI (fun z => β*m ≤ u z)).mpr fun x _ => hAt x x.property)

open FunctionSpaces (quantitativePhysicalBall)

private theorem ball_of_mem_ball_subset_for_donor {n : ℕ} {x y : Space n} {a r : ℝ}
    (hy : y ∈ quantitativePhysicalBall x a) :
    quantitativePhysicalBall y r ⊆ quantitativePhysicalBall x (a+r) := by
  intro z hz
  have htri : spatialLength (z-x) ≤ spatialLength (z-y)+spatialLength (y-x) := by
    have hh := norm_add_le ((HilbertVec.ofVecL n) (z-y)) ((HilbertVec.ofVecL n) (y-x))
    rw [← map_add, sub_add_sub_cancel] at hh
    simpa only [Analysis.spatialLength_eq_norm,HilbertVec.ofVecL_apply] using hh
  exact htri.trans_lt (by
    have hz' : spatialLength (z-y) < r := hz
    have hy' : spatialLength (y-x) < a := hy
    linarith only [hz',hy'])

/-- At a prescribed small radius, a fixed fraction in a centered donor of
radius between one and two yields a fixed fraction in one small ball. -/
private theorem exists_raw_localized_donor {n : ℕ} {d α : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hα : 0 < α) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ {R : ℝ} (_hR : R ∈ Icc (1 : ℝ) 2)
        (E : Set (Space n)),
      ENNReal.ofReal α * volume (quantitativePhysicalBall (0 : Space n) R) ≤
        volume (quantitativePhysicalBall (0 : Space n) R ∩ E) →
      ∃ y ∈ quantitativePhysicalBall (0 : Space n) 3,
        ENNReal.ofReal δ * volume (quantitativePhysicalBall y d) ≤
          volume (quantitativePhysicalBall y d ∩ E) := by
  classical
  let D := quantitativePhysicalBall (0 : Space n) 2
  let F := quantitativePhysicalBall (0 : Space n) 4
  let W := fun x : closure D => quantitativePhysicalBall x.val d
  have center_mem (x : Space n) {r : ℝ} (hr : 0 < r) : x ∈ quantitativePhysicalBall x r := by
    simpa [quantitativePhysicalBall,Analysis.spatialLength_eq_norm] using hr
  have hW (x : closure D) : IsOpen (W x) :=
    FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hCover : closure D ⊆ ⋃ x, W x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,center_mem x hd⟩
  have hComp : IsCompact (closure D) :=
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).isCompact_closure
  obtain ⟨I,hI⟩ := hComp.elim_finite_subcover W hW hCover
  have hW₃ (x : closure D) : x.val ∈ quantitativePhysicalBall (0 : Space n) 3 :=
    Propagation.closure_quantitativePhysicalBall_subset (by norm_num : (2:ℝ)<3) x.property
  have hW₄ (x : closure D) : W x ⊆ F :=
    (ball_of_mem_ball_subset_for_donor (hW₃ x)).trans
      (Propagation.quantitativePhysicalBall_mono _ (by linarith only [hd₁]))
  have hV : 0 < (volume F).toReal := ENNReal.toReal_pos
    ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measure_pos volume
      ⟨0,center_mem _ (by norm_num)⟩).ne'
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).measure_lt_top.ne
  let B₁ := quantitativePhysicalBall (0 : Space n) 1
  have hV₁ : 0 < (volume B₁).toReal := ENNReal.toReal_pos
    ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measure_pos volume
      ⟨0,center_mem _ (by norm_num)⟩).ne'
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).measure_lt_top.ne
  let δ := min (1/2) (α*(volume B₁).toReal/(2*((I.card:ℝ)+1)*(volume F).toReal))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ,⟨hδ,hδ₁⟩,?_⟩
  intro R hR E hMass
  by_contra! hnone
  have hLower : ENNReal.ofReal α * volume B₁ ≤
      volume (quantitativePhysicalBall (0 : Space n) R ∩ E) :=
    (mul_le_mul' le_rfl (measure_mono (Propagation.quantitativePhysicalBall_mono _ hR.1))).trans hMass
  have hE : quantitativePhysicalBall (0 : Space n) R ∩ E ⊆ ⋃ x ∈ I, W x ∩ E := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hI (subset_closure (Propagation.quantitativePhysicalBall_mono _ hR.2 hx.1)))
    obtain ⟨hyI,hyW⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hyI,hyW,hx.2⟩⟩
  have hUpper : volume (quantitativePhysicalBall (0 : Space n) R ∩ E) ≤
      (I.card:ℝ≥0∞) * (ENNReal.ofReal δ*volume F) := by
    calc
      _ ≤ ∑ x ∈ I, volume (W x ∩ E) := (measure_mono hE).trans (measure_biUnion_finset_le I _)
      _ ≤ ∑ _x ∈ I, ENNReal.ofReal δ*volume F := Finset.sum_le_sum fun x _ =>
        (hnone x.val (hW₃ x)).le.trans (mul_le_mul' le_rfl (measure_mono (hW₄ x)))
      _ = _ := by simp [nsmul_eq_mul]
  have hFfin : volume F ≠ ⊤ :=
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).measure_lt_top.ne
  have hcompare := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFfin))
    (hLower.trans hUpper)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hα.le,
    ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ.le] at hcompare
  have hδbound :
      δ*(2*((I.card:ℝ)+1)*(volume F).toReal) ≤ α*(volume B₁).toReal :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hless : (I.card:ℝ)*(δ*(volume F).toReal) <
      δ*(2*((I.card:ℝ)+1)*(volume F).toReal) := by
    have hh := mul_pos hδ hV
    have hc : 0 ≤ (I.card:ℝ) := by positivity
    have hh' := mul_nonneg hc hh.le
    nlinarith only [hh,hh']
  exact (hless.trans_le hδbound).not_ge hcompare

open FunctionSpaces (quantitativePhysicalBall)
open Equation.LocalEnergy.Weak (initialTraceFilter)

private theorem zero_deficit_trace_of_product_floor {n : ℕ} {D : Set (Space n)}
    {s c T b : ℝ} {u : Space n × ℝ → ℝ} (hD : 0 < (volume : Measure (Space n)) D)
    (hsc : s < c) (hsT : s < T)
    (hfloor : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s c), b ≤ u z) :
    Propagation.HasZeroInitialTrace D s T (Propagation.deficit b u) := by
  refine ⟨hD, hsT, ?_⟩
  have hP : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo s c)), b ≤ u z := by
    rwa [Measure.prod_restrict D (Ioo s c)]
  have hSlices := (ae_restrict_iff' measurableSet_Ioo).mp
    (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hP)
  have hWindow : Ioo s c ∈ 𝓝[Ioo s T] s := by
    filter_upwards [self_mem_nhdsWithin (a := s) (s := Ioo s T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsc)] with t ht ht'
    exact ⟨ht.1, ht'⟩
  have hEq : (fun t => eLpNorm (fun x => Propagation.deficit b u (x,t)) 2
      (volume.restrict D)) =ᶠ[initialTraceFilter s T] (fun _ => 0) := by
    filter_upwards [Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s T hSlices,
      Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s T hWindow] with t ht htI
    rw [← eLpNorm_zero' (μ := volume.restrict D) (p := 2) (ε := ℝ)]
    apply eLpNorm_congr_ae
    exact (ht htI).mono fun x hx => max_eq_right (sub_nonpos.mpr hx)
  exact tendsto_const_nhds.congr' hEq.symm

/-- An almost-everywhere product floor initializes finite propagation at
the bottom of its time window. -/
private theorem exists_persistence_of_product_floor {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ > 0, ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
      {x₀ : Space n} {R b s c T : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
      0 < R → 0 < b → s < c → s < T →
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ u z) →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s c), b ≤ u z) →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R/2)) s
        (min T (s + κ*b^(2-p.val)*R^p.val))), b ≤ u z := by
  obtain ⟨κ,hκ,hProp⟩ := Propagation.exists_finitePropagationAt n hn p hp hν hΛ
  refine ⟨κ,hκ,?_⟩
  intro A _ x₀ R b s c T u G hR hb hsc hsT hu hnon hfloor
  have hSub := Harnack.deficit_isWeakSubsolutionWith hn hp (ν := ν) (Λ := Λ)
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R) hsT hu b
  have hZero : ∀ r, 0 < r → r < R →
      Propagation.HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T
        (Propagation.deficit b u) := by
    intro r hr hrR
    have hpos : 0 < (volume : Measure (Space n)) (quantitativePhysicalBall x₀ r) :=
      (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ r).measure_pos volume
        ⟨x₀, by simpa [quantitativePhysicalBall, Analysis.spatialLength_eq_norm] using hr⟩
    exact zero_deficit_trace_of_product_floor hpos hsc hsT
      (ae_mono (Measure.restrict_mono
        (Set.prod_mono (Propagation.quantitativePhysicalBall_mono x₀ hrR.le) subset_rfl) le_rfl) hfloor)
  exact (hProp A x₀ R b s T (Propagation.deficit b u) (Propagation.deficitGradient b u G)
    hR hb hsT hSub (hnon.mono fun _ hz => Propagation.deficit_bounds hb.le hz) hZero).mono
      fun z hz => sub_nonpos.mp ((le_max_left (b - u z) 0).trans_eq hz)

private theorem unit_ball_subset_five {n : ℕ} (y : Space n)
    (hy : y ∈ quantitativePhysicalBall (0 : Space n) 4) :
    quantitativePhysicalBall y 1 ⊆ quantitativePhysicalBall (0 : Space n) 5 := by
  intro x hx
  have hx' : spatialLength (x-y) < 1 := hx
  have hy' : spatialLength y < 4 := by simpa only [quantitativePhysicalBall, mem_ofPred_eq, sub_zero] using hy
  have hlen : spatialLength x ≤ spatialLength (x-y)+spatialLength y := by
    simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_sub]
    exact norm_le_norm_sub_add _ _
  change spatialLength (x-0) < 5
  rw [sub_zero]
  linarith only [hlen,hx',hy']

/-- A buffered product floor before the midpoint persists on the whole
physical radius-four receiver for a common later window. -/
private theorem exists_forward_floor_of_buffered_product_floor {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ > 0, ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
      {b s c H : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
      0 < b → s < c → s ≤ H/2 → H/2 < H → H ≤ s+κ*b^(2-p.val) →
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) s H) u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) s H), 0 ≤ u z) →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 5) s c), b ≤ u z) →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) (H/2) H), b ≤ u z := by
  obtain ⟨κ,hκ,hPersist⟩ := exists_persistence_of_product_floor hn p hp hν hΛ
  refine ⟨κ,hκ,?_⟩
  intro A _ b s c H u G hb hsc hs hH hClock hu hNon hFloor
  let D := quantitativePhysicalBall (0 : Space n) 4
  let Q := spaceTimeCylinder D (H/2) H
  let V (y : D) := spaceTimeCylinder (quantitativePhysicalBall y.val (1/2)) (H/2) H
  have hOpen (y : D) : IsOpen (V y) :=
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  have hCover : Q ⊆ ⋃ y, V y := by
    intro z hz
    refine mem_iUnion.mpr ⟨⟨z.1,hz.1⟩, ?_, hz.2⟩
    change spatialLength (z.1-z.1) < (1:ℝ)/2
    norm_num [Analysis.spatialLength_eq_norm]
  obtain ⟨I,hI,hCov⟩ := (HereditarilyLindelofSpace.isLindelof Q).elim_countable_subcover V hOpen hCover
  refine ae_mono (Measure.restrict_mono hCov le_rfl)
    ((ae_restrict_biUnion_iff (μ := volume) V hI (fun z => b ≤ u z)).mpr ?_)
  intro y _
  have hSub₅ := unit_ball_subset_five y.val y.property
  have hSub₈ := hSub₅.trans (Propagation.quantitativePhysicalBall_mono (0 : Space n) (by norm_num : (5:ℝ) ≤ 8))
  have hSub := Set.prod_mono hSub₈ (Subset.rfl (s := Ioo s H))
  have hP := hPersist (A := A) (x₀ := y.val) (R := 1) (b := b) (s := s) (c := c) (T := H)
    (by norm_num) hb hsc (hs.trans_lt hH)
    (hu.restrict ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo) hSub)
    (ae_mono (Measure.restrict_mono hSub le_rfl) hNon)
    (ae_mono (Measure.restrict_mono (Set.prod_mono hSub₅ subset_rfl) le_rfl) hFloor)
  rw [Real.one_rpow, mul_one, min_eq_left hClock] at hP
  exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo hs le_rfl)) le_rfl) hP

open Equation.Internal.LocalEnergy.Weak
  (cappedEnergyTimeWindow cappedEnergyTimeWindow_admissible cappedEnergyTimeWindow_contDiff
    integral_cappedEnergyTimeWindow_deriv)
open Regularity.Internal.LocalEnergy.Degenerate (tendsto_source_endpoint_kernels)

/-- The cutoff mass comparison uses averaged endpoint traces of the scalar
mass and the actual flux on the open time window. -/
private theorem mass_comparison_of_averaged_traces {s t : ℝ} (hst : s < t)
    {M F : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hM : IntegrableOn M (Ioo s t)) (hF : IntegrableOn F (Ioo s t))
    (hBottom : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |M (s+a)-M₀|) (𝓝[>] 0) (𝓝 0))
    (hTop : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, ENNReal.ofReal |M (t-a)-M₁|) (𝓝[>] 0) (𝓝 0))
    (hSign : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo s t →
      (∀ a, 0 ≤ θ a) →
      (∫ a in Ioo s t, M a * deriv θ a) ≤ ∫ a in Ioo s t, F a * θ a) :
    M₀ - (∫ a in Ioo s t, F a) ≤ M₁ := by
  let θ (e : ℝ) := cappedEnergyTimeWindow s (t-2*e) e
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 ((t-s)/4) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (sub_pos.mpr hst) (by norm_num : (0:ℝ) < 4)))]
      with e he₀ he₁
    exact ⟨he₀, he₁⟩
  have hθ (e : ℝ) (he : e ∈ Ioo 0 ((t-s)/4)) :
      HasCompactSupport (θ e) ∧ tsupport (θ e) ⊆ Ioo s t ∧
        ∀ a, 0 ≤ θ e a ∧ θ e a ≤ 1 := by
    obtain ⟨_, hc, hs, hb⟩ := cappedEnergyTimeWindow_admissible (a := s) (b := t)
      (τ := t-2*e) he.1 (by linarith only [he.2, he.1]) (by linarith only [he.1])
    exact ⟨hc, hs, hb⟩
  have hbulk : Tendsto (fun e : ℝ => ∫ a in Ioo s t, F a * θ e a)
      (𝓝[>] 0) (𝓝 (∫ a in Ioo s t, F a)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun a => ‖F a‖)
    · exact Eventually.of_forall fun e => hF.1.mul
        (cappedEnergyTimeWindow_contDiff s (t-2*e) e).continuous.aestronglyMeasurable
    · filter_upwards [he] with e he
      exact Eventually.of_forall fun a => by
        rw [norm_mul, Real.norm_of_nonneg ((hθ e he).2.2 a).1]
        exact mul_le_of_le_one_right (norm_nonneg _) ((hθ e he).2.2 a).2
    · exact hF.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
      apply tendsto_const_nhds.congr'
      have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < min ((a-s)/2) ((t-a)/2) :=
        nhdsWithin_le_nhds (Iio_mem_nhds
          (lt_min (half_pos (sub_pos.mpr ha.1)) (half_pos (sub_pos.mpr ha.2))))
      filter_upwards [hsmall, self_mem_nhdsWithin] with e hsmall he
      have he₀ : 0 < e := he
      have hleft : e < (a-s)/2 := hsmall.trans_le (min_le_left _ _)
      have hright : e < (t-a)/2 := hsmall.trans_le (min_le_right _ _)
      have hfirst : 1 ≤ 1+(t-2*e-a)/e :=
        le_add_of_nonneg_right (div_nonneg (by linarith only [hright]) he₀.le)
      have hsecond : 1+(s+e-a)/e ≤ 0 := by
        have h := (div_le_iff₀ he₀).mpr (show s+e-a ≤ -1*e by linarith only [hleft])
        linarith only [h]
      simp only [θ, cappedEnergyTimeWindow, Real.smoothTransition.one_of_one_le hfirst,
        Real.smoothTransition.zero_of_nonpos hsecond, sub_zero, mul_one]
  obtain ⟨hleft, hright⟩ := tendsto_source_endpoint_kernels hst M hM hBottom hTop
  have hfinal := le_of_tendsto_of_tendsto (hleft.sub hright) hbulk (by
    filter_upwards [he] with e he
    obtain ⟨hc, hs, hnon⟩ := hθ e he
    have h := hSign (cappedEnergyTimeWindow_contDiff s (t-2*e) e) hc hs (fun a => (hnon a).1)
    rw [(integral_cappedEnergyTimeWindow_deriv (τ := t-2*e) he.1 hM).2.2] at h
    exact h)
  linarith only [hfinal]

open Regularity.Internal.LocalEnergy.Degenerate
  (measurePreserving_left_collar)

/-- For an integrable scalar mass, the original slices satisfy the left
averaged trace at almost every terminal time. -/
private theorem ae_mass_left_averaged_trace {s S : ℝ} {M : ℝ → ℝ}
    (hM : IntegrableOn M (Ioo s S)) :
    ∀ᵐ t ∂volume.restrict (Ioo s S),
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, ENNReal.ofReal |M (t-a)-M t|) (𝓝[>] 0) (𝓝 0) := by
  let m := (Ioo s S).indicator M
  have hm : Integrable m volume := (integrable_indicator_iff measurableSet_Ioo).2 hM
  have hd := (IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_lintegral_enorm_sub_div_of_integrable hm
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hto : Tendsto (fun h : ℝ => t-h) (𝓝[>] 0) (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hi
  have hwithin : Tendsto (fun h : ℝ => t-h) (𝓝[>] 0) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact sub_lt_self t hh
  have hlim := ht.comp ((Real.tendsto_Icc_vitaliFamily_left t).comp hwithin)
  apply hlim.congr'
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < t-s := nhdsWithin_le_nhds
    (Iio_mem_nhds (sub_pos.mpr htI.1))
  filter_upwards [hsmall, self_mem_nhdsWithin] with h hsmall hh
  have hh₀ : 0 < h := hh
  change (∫⁻ a in Icc (t-h) t, ‖m a - m t‖ₑ) / volume (Icc (t-h) t) = _
  rw [← restrict_Ioo_eq_restrict_Icc, Real.volume_Icc, show t-(t-h) = h by ring,
    div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hh₀, mul_comm]
  congr 1
  have heq : (∫⁻ a in Ioo (t-h) t, ‖m a-m t‖ₑ) =
      ∫⁻ a in Ioo (t-h) t, ENNReal.ofReal |M a-M t| := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro a ha
    have haI : a ∈ Ioo s S :=
      ⟨by linarith only [ha.1, hsmall], ha.2.trans htI.2⟩
    change ‖m a - m t‖ₑ = ENNReal.ofReal |M a - M t|
    rw [show m a = M a from indicator_of_mem haI M,
      show m t = M t from indicator_of_mem htI M]
    simpa only [Real.norm_eq_abs] using (ofReal_norm (M a-M t)).symm
  rw [heq]
  have hmap := (measurePreserving_left_collar (t-h) t).lintegral_comp_emb
    (Homeomorph.subLeft t).measurableEmbedding (fun a => ENNReal.ofReal |M a-M t|)
  rw [show t-(t-h) = h by ring] at hmap
  exact hmap.symm

/-- For a structural weak supersolution on a buffered cylinder with a bounded open base, take a
nonnegative smooth compactly supported spatial cutoff. A scalar right-averaged trace of the
cutoff mass gives an almost-everywhere lower bound on the later mass after subtracting the
integrated flux contribution. -/
private theorem cold_mass_ae_lower_of_averaged_trace {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)}
    {D : Set (Space n)} {s S : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hsS : s < S) (hQ : closure D ×ˢ Icc s S ⊆ U)
    {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ D) (hη₀ : ∀ x, 0 ≤ η x) {M₀ : ℝ}
    (hBottom : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ a in Ioo 0 h,
      ENNReal.ofReal |(∫ x in D, u (x,s+a) * η x)-M₀|) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ t ∂volume.restrict (Ioo s S),
      M₀ - (∫ z in spaceTimeCylinder D s t,
        inner ℝ (A z (G z)) (FunctionSpaces.smoothSpatialGradient η z.1)) ≤
      ∫ x in D, u (x,t) * η x := by
  let μx := (volume : Measure (Space n)).restrict D
  let μt := (volume : Measure ℝ).restrict (Ioo s S)
  let M := fun a => ∫ x, u (x,a) * η x ∂μx
  let F := fun z : Space n × ℝ => inner ℝ (A z (G z))
    (FunctionSpaces.smoothSpatialGradient η z.1)
  let f := fun a => ∫ x, F (x,a) ∂μx
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (μx.prod μt) := inferInstance
  have hμ : μx.prod μt = volume.restrict (spaceTimeCylinder D s S) :=
    Measure.prod_restrict D (Ioo s S)
  have hE := hu.1.rawEnergy.2.2 D hD hDb.isCompact_closure s S hsS hQ
  have hηm : MemLp (fun z : Space n × ℝ => η z.1) ⊤ (μx.prod μt) :=
    (hη.continuous.memLp_of_hasCompactSupport hcη : MemLp η ⊤ μx).comp_fst μt
  have hgrad : MemLp (fun z : Space n × ℝ => FunctionSpaces.smoothSpatialGradient η z.1)
      p.q (μx.prod μt) :=
    ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hη.of_le (by simp))).memLp_of_hasCompactSupport
        (FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcη) :
        MemLp (FunctionSpaces.smoothSpatialGradient η) ⊤ μx).comp_fst μt |>.mono_exponent le_top
  have huLp : MemLp u p.q (μx.prod μt) := hE.value_memLp
  have hU := (huLp.integrable p.q_one_lt.le).mul_of_top_left hηm
  have hFlux : Integrable F (μx.prod μt) := Analysis.Internal.integrable_dual_inner p
    (memLp_flux p (ν := ν) (Λ := Λ) A (hμ.trans_le Measure.restrict_le_self) hE.gradient_memLp)
    hgrad
  have hM : IntegrableOn M (Ioo s S) := hU.integral_prod_right
  have hf : IntegrableOn f (Ioo s S) := hFlux.integral_prod_right
  filter_upwards [ae_mass_left_averaged_trace hM, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hsub : Ioo s t ⊆ Ioo s S := Ioo_subset_Ioo_right htI.2.le
  have hroom : closure D ×ˢ Icc s t ⊆ U :=
    (Set.prod_mono subset_rfl (Icc_subset_Icc_right htI.2.le)).trans hQ
  have hmass := mass_comparison_of_averaged_traces htI.1 (hM.mono_set hsub)
    (hf.mono_set hsub) hBottom ht
    (fun hθ hcθ hsθ hθ₀ => Harnack.cold_mass_distribution
      (ν := ν) (Λ := Λ) hu hD hDb htI.1 hroom hη hcη hsη hη₀ hθ hcθ hsθ hθ₀)
  change M₀ - (∫ z, F z ∂volume.restrict (spaceTimeCylinder D s t)) ≤ M t
  rw [← (show μx.prod (volume.restrict (Ioo s t)) =
    volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict D (Ioo s t))]
  rw [integral_prod_symm F
    (hFlux.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)))]
  exact hmass

/-- The right averaged trace follows by reflecting the same scalar mass. -/
private theorem ae_mass_right_averaged_trace {s S : ℝ} {M : ℝ → ℝ}
    (hM : IntegrableOn M (Ioo s S)) :
    ∀ᵐ t ∂volume.restrict (Ioo s S),
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, ENNReal.ofReal |M (t+a)-M t|) (𝓝[>] 0) (𝓝 0) := by
  let m := fun a => M (-a)
  have measurePreserving_neg_Ioo (a b : ℝ) :
      MeasurePreserving (fun t : ℝ => -t) (volume.restrict (Ioo a b))
        (volume.restrict (Ioo (-b) (-a))) := by
    have hpre : (fun t : ℝ => -t) ⁻¹' Ioo (-b) (-a) = Ioo a b := by
      ext t
      simp only [mem_preimage, mem_Ioo, neg_lt_neg_iff, and_comm]
    simpa only [zero_sub, hpre] using
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0).restrict_preimage
        (s := Ioo (-b) (-a)) measurableSet_Ioo
  have hm : IntegrableOn m (Ioo (-S) (-s)) := by
    apply (measurePreserving_neg_Ioo (-S) (-s)).integrable_comp_of_integrable
    simpa only [neg_neg, IntegrableOn] using hM
  have h := (measurePreserving_neg_Ioo s S).quasiMeasurePreserving.ae
    (ae_mass_left_averaged_trace hm)
  simpa only [m, neg_sub, sub_neg_eq_add, add_comm, neg_neg] using h

open FunctionSpaces (spatialMeasure)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak.Renormalized (nonlinearGradient)
open Harnack (renormalized_pairings_integrable)

private theorem temporal_mul_cutoff_derivatives {n : ℕ} {η : Space n × ℝ → ℝ}
    {θ : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hθ : ContDiff ℝ ∞ θ) (z : Space n × ℝ) :
    testTimeDerivative (fun w => θ w.2 * η w) z =
        deriv θ z.2 * η z + θ z.2 * testTimeDerivative η z ∧
      testSpatialGradient (fun w => θ w.2 * η w) z = θ z.2 • testSpatialGradient η z := by
  have ht := ((hθ.differentiable (by simp) z.2).hasDerivAt).comp_hasFDerivAt z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hd := (ht.mul (hη.differentiable (by simp) z).hasFDerivAt).fderiv
  constructor
  · have he := congrArg (fun L : (Space n × ℝ) →L[ℝ] ℝ => L (0, 1)) hd
    change testTimeDerivative (fun w => θ w.2 * η w) z =
      θ z.2 * testTimeDerivative η z + η z * (deriv θ z.2 * 1) at he
    rw [he, mul_one, mul_comm (η z), add_comm]
  · apply PiLp.ext
    intro i
    have he := congrArg (fun L : (Space n × ℝ) →L[ℝ] ℝ =>
      L (FunctionSpaces.Internal.basisVec i, 0)) hd
    change testSpatialGradient (fun w => θ w.2 * η w) z i =
      θ z.2 * testSpatialGradient η z i + η z * (deriv θ z.2 * 0) at he
    simpa only [mul_zero, add_zero, PiLp.smul_apply, smul_eq_mul] using he

set_option maxHeartbeats 600000 in
private theorem renormalized_averaged_endpoints {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {U : Set (Space n × ℝ)} (hQ : closure D ×ˢ Icc a c ⊆ U)
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G)
    {η : Space n × ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη0 : ∀ z, 0 ≤ η z)
    (hsη : ∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
      ∀ r ∈ Icc a c, tsupport (fun x => η (x,r)) ⊆ K)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r)
    {M L : ℝ} (hNM : ∀ r, N r ≤ M) (hL : ∀ r, |deriv N r| ≤ L)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htc : t < c)
    {E₀ E₁ : ℝ}
    (hR : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ b in Ioo 0 h,
      ENNReal.ofReal |(∫ x in D, η (x,s+b) * J (u (x,s+b)))-E₀|)
      (𝓝[>] 0) (𝓝 0))
    (hL' : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ b in Ioo 0 h,
      ENNReal.ofReal |(∫ x in D, η (x,t-b) * J (u (x,t-b)))-E₁|)
      (𝓝[>] 0) (𝓝 0)) :
    let μ := cylinderMeasure D s t
    let T := fun z => J (u z) * testTimeDerivative η z
    let F := fun z => inner ℝ (A z (G z)) (nonlinearGradient η N u G z)
    Integrable T μ ∧ Integrable F μ ∧
      E₀ ≤ E₁ - (∫ z, T z ∂μ) + (∫ z, F z ∂μ) := by
  intro μ T F
  have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac hQ
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  have hE' : HasEnergyOn p D s t u G := HasEnergyOn.Internal.restrict hE
    subset_rfl (Ioo_subset_Ioo has htc.le)
  have hMb (r : ℝ) : |N r| ≤ M := by rw [abs_of_nonneg (hN0 r)]; exact hNM r
  have hJb (r : ℝ) : |deriv J r| ≤ M := by rw [(hder r).deriv]; exact hMb r
  obtain ⟨K, hcK, hKD, hK⟩ := hsη
  have hcomp : IsCompact (closure D ×ˢ Icc a c) :=
    hb.isCompact_closure.prod isCompact_Icc
  obtain ⟨r, hr, hball⟩ := hcomp.isBounded.subset_ball_lt 0 (0 : Space n × ℝ)
  let χ : ContDiffBump (0 : Space n × ℝ) := ⟨r, r+1, hr, lt_add_one _⟩
  let η₀ := fun z => χ z * η z
  have hη₀ : ContDiff ℝ 1 η₀ := χ.contDiff.mul hη
  have hcη₀ : HasCompactSupport η₀ := χ.hasCompactSupport.mul_right
  have hηeq (z : Space n × ℝ) (hz : z ∈ closure D ×ˢ Icc a c) : η₀ z = η z := by
    change χ z * η z = η z
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hball hz)), one_mul]
  have hEq (z : Space n × ℝ) (hz : z ∈ spaceTimeCylinder D s t) :
      η₀ z = η z ∧ fderiv ℝ η₀ z = fderiv ℝ η z := by
    have hz' : z ∈ closure D ×ˢ Icc a c :=
      ⟨subset_closure hz.1, has.trans hz.2.1.le, hz.2.2.le.trans htc.le⟩
    refine ⟨hηeq z hz', ?_⟩
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(ho.prod isOpen_Ioo).mem_nhds hz] with y hy
    exact hηeq y ⟨subset_closure hy.1, has.trans hy.2.1.le,
      hy.2.2.le.trans htc.le⟩
  have hμ : μ = volume.restrict (spaceTimeCylinder D s t) :=
    Measure.prod_restrict D (Ioo s t)
  have hAe : ∀ᵐ z ∂μ, z ∈ spaceTimeCylinder D s t := by
    rw [hμ]
    exact ae_restrict_mem (ho.measurableSet.prod measurableSet_Ioo)
  obtain ⟨hTi, hFi⟩ := renormalized_pairings_integrable (ν := ν) (Λ := Λ)
    (A := A) hb hE'.value_memLp hE'.gradient_memLp hη₀ hcη₀ hN hJ hder hMb hL
  have hT : Integrable T μ := hTi.congr (hAe.mono fun z hz => by
    simp only [T, testTimeDerivative, (hEq z hz).2])
  have hF : Integrable F μ := hFi.congr (hAe.mono fun z hz => by
    simp only [F, nonlinearGradient, testSpatialGradient, (hEq z hz).1, (hEq z hz).2])
  have hηm : MemLp η ⊤ μ := (hη₀.continuous.memLp_of_hasCompactSupport hcη₀).ae_eq
    (hAe.mono fun z hz => (hEq z hz).1)
  let W := fun z : Space n × ℝ => η z * J (u z)
  have hW : Integrable W μ := by
    apply ((FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp
      hE'.value_memLp hJ hJb).integrable p.q_one_lt.le).mul_of_top_left hηm |>.congr
    exact Eventually.of_forall fun z => mul_comm _ _
  let Y := fun z => F z - T z
  have hY : Integrable Y μ := hF.sub hT
  refine ⟨hT, hF, ?_⟩
  let V := fun b => ∫ x, W (x,b) ∂μx
  let B := fun b => ∫ x, Y (x,b) ∂μx
  have hend := mass_comparison_of_averaged_traces (M := V) (F := B)
    hst hW.integral_prod_right hY.integral_prod_right hR hL' ?_
  · change E₀ - (∫ b, (∫ x, Y (x,b) ∂μx) ∂μt) ≤ E₁ at hend
    rw [← integral_prod_symm _ hY] at hend
    change E₀ - (∫ z, Y z ∂μ) ≤ E₁ at hend
    dsimp only [Y] at hend
    rw [integral_sub hF hT] at hend
    linarith only [hend]
  · intro θ hθ hcθ hsθ hθ0
    let φ := fun z : Space n × ℝ => θ z.2 * η z
    have hφ : ContDiff ℝ 1 φ := ((hθ.of_le (by simp)).comp contDiff_snd).mul hη
    have hsup : tsupport φ ⊆ K ×ˢ tsupport θ := by
      apply closure_minimal _ (hcK.isClosed.prod (isClosed_tsupport θ))
      intro z hz
      have hzθ := subset_tsupport θ (mul_ne_zero_iff.mp hz).1
      exact ⟨hK z.2 (Ioo_subset_Icc_self (Ioo_subset_Ioo has htc.le
        (hsθ hzθ))) (subset_tsupport _ (mul_ne_zero_iff.mp hz).2), hzθ⟩
    have hcφ : HasCompactSupport φ :=
      (hcK.prod hcθ.isCompact).of_isClosed_subset (isClosed_tsupport φ) hsup
    have hsφ : tsupport φ ⊆ spaceTimeCylinder D s t :=
      hsup.trans (Set.prod_mono hKD hsθ)
    let C := max 1 M
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let N' := fun r => C⁻¹ * N r
    let J' := fun r => C⁻¹ * J r
    have hN' : ContDiff ℝ 1 N' := contDiff_const.mul hN
    have hJ' : ContDiff ℝ 1 J' := contDiff_const.mul hJ
    have hN'd (r : ℝ) : deriv N' r = C⁻¹ * deriv N r :=
      (((hN.differentiable (by simp) r).hasDerivAt).const_mul C⁻¹).deriv
    have hsign := Harnack.source_le_renormalized_super (ν := ν) (Λ := Λ) hn hp ho hb
      has hst htc hQ hu hφ hcφ hsφ (fun z => mul_nonneg (hθ0 _) (hη0 _))
      hN' hJ' (fun r => (hder r).const_mul C⁻¹) (fun r => mul_nonneg (inv_nonneg.mpr hC.le) (hN0 r))
      (fun r => by
        change C⁻¹ * N r ≤ 1
        rw [← div_eq_inv_mul]
        exact (div_le_one hC).mpr ((hNM r).trans (le_max_right _ _)))
      (L := C⁻¹ * L) (fun r => by
        rw [hN'd, abs_mul, abs_of_nonneg (inv_nonneg.mpr hC.le)]
        exact mul_le_mul_of_nonneg_left (hL r) (inv_nonneg.mpr hC.le))
    have hnorm (z : Space n × ℝ) :
        nonlinearGradient φ N' u G z = C⁻¹ • nonlinearGradient φ N u G z := by
      simp only [nonlinearGradient, hN'd, N', smul_add, smul_smul]
      rw [mul_left_comm (φ z)]
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hsign
    simp_rw [hnorm, real_inner_smul_right, J'] at hsign
    have h₁ (z : Space n × ℝ) :
        C⁻¹ * J (u z) * testTimeDerivative φ z =
          C⁻¹ * (W z * deriv θ z.2 + T z * θ z.2) := by
      rw [(temporal_mul_cutoff_derivatives hη hθ z).1]
      simp only [W, T]
      ring
    have h₂ (z : Space n × ℝ) : inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) = F z * θ z.2 := by
      simp only [nonlinearGradient, (temporal_mul_cutoff_derivatives hη hθ z).2,
        F, φ, inner_add_right, real_inner_smul_right, smul_smul]
      ring
    simp_rw [h₁, h₂, integral_const_mul, ← neg_mul] at hsign
    have hsign' : 0 ≤
        -(∫ z, W z * deriv θ z.2 + T z * θ z.2 ∂μ) + (∫ z, F z * θ z.2 ∂μ) :=
      nonneg_of_mul_nonneg_right (by rw [mul_add, mul_neg, ← neg_mul]; exact hsign) (inv_pos.mpr hC)
    have hθm : MemLp θ ⊤ μt := hθ.continuous.memLp_of_hasCompactSupport hcθ
    have hθd : MemLp (deriv θ) ⊤ μt :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have hθi (Z : Space n × ℝ → ℝ) (hZ : Integrable Z μ) :
        Integrable (fun z => Z z * θ z.2) μ := hZ.mul_of_top_left (hθm.comp_snd μx)
    have hWd : Integrable (fun z => W z * deriv θ z.2) μ :=
      hW.mul_of_top_left (hθd.comp_snd μx)
    rw [integral_add hWd (hθi T hT)] at hsign'
    have hprodW : (∫ z, W z * deriv θ z.2 ∂μ) = ∫ b, V b * deriv θ b ∂μt := by
      change (∫ z, W z * deriv θ z.2 ∂μx.prod μt) = _
      rw [integral_prod_symm _ hWd]
      simp_rw [integral_mul_const]
      rfl
    have hprodY : (∫ z, Y z * θ z.2 ∂μ) = ∫ b, B b * θ b ∂μt := by
      change (∫ z, Y z * θ z.2 ∂μx.prod μt) = _
      rw [integral_prod_symm _ (hθi Y hY)]
      simp_rw [integral_mul_const]
      rfl
    rw [← hprodW, ← hprodY]
    simp only [Y, sub_mul]
    rw [integral_sub (hθi F hF) (hθi T hT)]
    linarith only [hsign']

open Equation.Internal.LocalEnergy.Weak.Renormalized (continuous_testSpatialGradient_C1)
open Harnack (ae_flux_bounds)
open Harnack (exists_negative_power_test exists_cold_flux_upper_constant)

set_option maxHeartbeats 600000 in
/-- The buffered cold negative-power estimate on original good slices. -/
private theorem exists_raw_cold_negative_power_energy (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D)
      (a t c : ℝ), a < t → t < c →
      ∀ (U : Set (Space n × ℝ)), closure D ×ˢ Icc a c ⊆ U →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v G →
      (∃ K : ℝ, ∀ᵐ z ∂cylinderMeasure D a t, 1 ≤ v z ∧ v z ≤ K) →
      ∀ (e : ℝ), -1 < e → e < 0 →
      ∀ (φ : Space n × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
      (∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ r ∈ Icc a c, tsupport (fun x => φ (x,r)) ⊆ K) →
      (∃ d, d < t ∧ ∀ r ∈ Ioo d t, ∀ x ∈ D, φ (x,r) = 0) →
      let μ := cylinderMeasure D a t
      let W := fun z => v z^(e-1)*‖G z‖^p.val*φ z^p.val
      let B := fun z => v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val
      let T := fun z => v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|
      Integrable W μ ∧ Integrable B μ ∧ Integrable T μ ∧
        ∀ᵐ s ∂volume.restrict (Ioo a t),
          let μ' := cylinderMeasure D s t
          (∫ x in D, v (x,s)^(1+e)*φ (x,s)^p.val/(1+e)) +
            (ν/2) * |e| * (∫ z, W z ∂μ') ≤
            C * |e| ^ (1-p.val)*(∫ z, B z ∂μ') + (p.val/(1+e))*(∫ z, T z ∂μ') := by
  obtain ⟨C, hC, hbound⟩ := exists_cold_flux_upper_constant p hν hΛ
  refine ⟨C,hC,?_⟩
  intro A _ D ho hb a t c hat htc U hQ v G hv hvr e he₀ he₁ φ hφ hcφ hφb hsφ htop μ W B T
  have hac := hat.trans htc
  have hE := hv.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac hQ
  have he : 0 < 1+e := by linarith
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right htc.le) le_rfl)
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a t) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo a t))))
  obtain ⟨K, hrange⟩ := hvr
  have hValue := hE.value_memLp.mono_measure hsub
  have hvmeas := hValue.aestronglyMeasurable
  have hG := hE.gradient_memLp.mono_measure hsub
  let η := fun z => φ z^p.val
  have hη : ContDiff ℝ 1 η := hφ.rpow_const_of_le (by simpa using p.one_lt.le)
  have hcη : HasCompactSupport η := by
    apply HasCompactSupport.of_support_subset_isCompact hcφ.isCompact
    intro z hz
    exact subset_tsupport φ (fun h => hz (by simp [η,h,Real.zero_rpow p.pos.ne']))
  obtain ⟨B₀, hBK, hBD, hB₀⟩ := hsφ
  have hsη : ∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
      ∀ r ∈ Icc a c, tsupport (fun x => η (x,r)) ⊆ K := by
    refine ⟨B₀, hBK, hBD, fun r hr => ?_⟩
    apply (closure_minimal _ (isClosed_tsupport (fun x => φ (x,r)))).trans (hB₀ r hr)
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (by simp only [η, hz, Real.zero_rpow p.pos.ne'])
  obtain ⟨N, J, M, L, hN, hJ, hder, hNM, hNJ⟩ := exists_negative_power_test he₀ he₁
  have hdη (z : Space n × ℝ) :
      testTimeDerivative η z =
        (p.val*φ z^(p.val-1))*testTimeDerivative φ z ∧
      testSpatialGradient η z = (p.val*φ z^(p.val-1)) • testSpatialGradient φ z := by
    have h := (hφ.differentiable (by simp) z).hasFDerivAt.rpow_const
      (p := p.val) (Or.inr p.one_lt.le)
    constructor
    · simp only [testTimeDerivative, h.fderiv, smul_apply, smul_eq_mul, η]
    · apply PiLp.ext
      intro i
      simp only [testSpatialGradient, h.fderiv, smul_apply, smul_eq_mul,
        HilbertVec.ofVec, PiLp.toLp_apply, PiLp.smul_apply, η]
  have hpow (d : ℝ) : MemLp (fun z => v z^d) ⊤ μ := by
    refine MemLp.of_bound (hvmeas.aemeasurable.pow_const d).aestronglyMeasurable (max 1 (K^d)) ?_
    filter_upwards [hrange] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)]
    rcases le_or_gt 0 d with hd | hd
    · exact (Real.rpow_le_rpow (zero_le_one.trans hz.1) hz.2 hd).trans (le_max_right _ _)
    · apply le_trans _ (le_max_left _ _)
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos one_pos hz.1 hd.le
  have hφm (d : ℝ) (hd : 0 ≤ d) : MemLp (fun z => φ z^d) ⊤ μ :=
    MemLp.of_bound (hφ.continuous.aemeasurable.pow_const d).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hφb z).1 _)]
        exact Real.rpow_le_one (hφb z).1 (hφb z).2 hd)
  have hGp : Integrable (fun z => ‖G z‖^p.val) μ := by
    simpa only [p.q_toReal] using hG.integrable_norm_rpow (by
      exact (ENNReal.ofReal_pos.mpr p.pos).ne') ENNReal.ofReal_ne_top
  have hW : Integrable W μ := by
    exact (hGp.mul_of_top_left (hpow (e-1))).mul_of_top_left (hφm p.val p.pos.le) |>.congr
      (Eventually.of_forall fun z => by simp only [W, Pi.mul_apply]; ring)
  have hDφ' : MemLp (testSpatialGradient φ) p.q μ :=
    (continuous_testSpatialGradient_C1 hφ).memLp_of_hasCompactSupport
      (Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ)
  have hDφp : Integrable (fun z => ‖testSpatialGradient φ z‖^p.val) μ := by
    simpa only [p.q_toReal] using hDφ'.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hB : Integrable B μ := (hDφp.mul_of_top_left (hpow _)).congr
    (Eventually.of_forall fun z => by simp only [B, Pi.mul_apply]; ring)
  have htφ : MemLp (testTimeDerivative φ) ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have hT : Integrable T μ := by
    apply ((htφ.norm.integrable le_top).mul_of_top_left (hpow (1+e))).mul_of_top_left
      (hφm (p.val-1) (sub_nonneg.mpr p.one_lt.le)) |>.congr
    exact Eventually.of_forall fun z => by simp only [T, Real.norm_eq_abs, Pi.mul_apply]; ring
  have hm : μ ≤ volume := by
    change cylinderMeasure D a t ≤ volume
    rw [show cylinderMeasure D a t = volume.restrict (spaceTimeCylinder D a t)
      from Measure.prod_restrict D (Ioo a t)]
    exact Measure.restrict_le_self
  have hFle : ∀ᵐ z ∂μ,
      inner ℝ (A z (G z)) (nonlinearGradient η N v G z) ≤
        (-(ν/2)*|e|)*W z + (C * |e| ^ (1-p.val))*B z := by
    filter_upwards [hrange, ae_flux_bounds p (ν := ν) (Λ := Λ) A hm] with z hz hA
    have h := hNJ (v z) hz.1
    rw [nonlinearGradient, h.1, h.2.1, (hdη z).2, smul_smul]
    have h₁ : η z * (e * v z^(e-1)) = e * v z^(e-1) * φ z^p.val := by
      dsimp only [η]; ring
    rw [h₁, mul_left_comm (v z^e), ← mul_assoc]
    obtain ⟨hcoer, hgrowth⟩ := hA (G z) (testSpatialGradient φ z)
    exact hbound (A z (G z)) (G z) (testSpatialGradient φ z) e (v z) (φ z)
      he₁ (zero_lt_one.trans_le hz.1) (hφb z).1 hcoer hgrowth
  have hTle : ∀ᵐ z ∂μ,
      -(J (v z) * testTimeDerivative η z) ≤ (p.val/(1+e))*T z := by
    filter_upwards [hrange] with z hz
    rw [(hNJ (v z) hz.1).2.2, (hdη z).1]
    have heq : -(v z^(1+e)/(1+e) *
        (p.val*φ z^(p.val-1)*testTimeDerivative φ z)) =
        (p.val/(1+e)*v z^(1+e)*φ z^(p.val-1)) * (-testTimeDerivative φ z) := by ring
    rw [heq]
    change _ ≤ (p.val/(1+e))*(v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _)
      (mul_nonneg (mul_nonneg (div_nonneg p.pos.le he.le)
        (Real.rpow_nonneg (zero_le_one.trans hz.1) _)) (Real.rpow_nonneg (hφb z).1 _))
  let V := fun r => ∫ x in D, η (x,r) * J (v (x,r))
  let μx := spatialMeasure D
  have hηm : MemLp η ⊤ μ := hη.continuous.memLp_of_hasCompactSupport hcη
  have hJb (r : ℝ) : |deriv J r| ≤ M := by
    rw [(hder r).deriv, abs_of_nonneg (hNM r).1]
    exact (hNM r).2.1
  have hV : IntegrableOn V (Ioo a t) := by
    have hJv := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hValue hJ hJb
    exact ((hJv.integrable p.q_one_lt.le).mul_of_top_left hηm |>.congr
      (Eventually.of_forall fun z => mul_comm _ _)).integral_prod_right
  have hTop : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ b in Ioo 0 h,
      ENNReal.ofReal |V (t-b)-0|) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨d, hdt, hzero⟩ := htop
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hdt))] with h hh
    have hint : (∫⁻ b in Ioo 0 h, ENNReal.ofReal |V (t-b)-0|) = 0 := by
      calc
        _ = ∫⁻ _ in Ioo 0 h, (0 : ℝ≥0∞) := by
          apply setLIntegral_congr_fun measurableSet_Ioo
          intro b hb'
          have hV0 : V (t-b) = 0 := by
            apply setIntegral_eq_zero_of_forall_eq_zero
            intro x hx
            simp only [η, hzero (t-b) ⟨by linarith only [hb'.2, (show h < t-d from hh)], sub_lt_self _ hb'.1⟩ x hx,
              Real.zero_rpow p.pos.ne', zero_mul]
          simp [hV0]
        _ = 0 := lintegral_zero
    change 0 = ENNReal.ofReal h⁻¹ * (∫⁻ b in Ioo 0 h, ENNReal.ofReal |V (t-b)-0|)
    rw [hint, mul_zero]
  refine ⟨hW,hB,hT,?_⟩
  filter_upwards [ae_mass_right_averaged_trace hV, Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hrange,
    ae_restrict_mem (μ := volume) (s := Ioo a t) measurableSet_Ioo] with s hBottom hvs hs
  let μ' := cylinderMeasure D s t
  have hSub : μ' ≤ μ :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1.le) le_rfl)
  obtain ⟨hTi, hFi, hsign⟩ := renormalized_averaged_endpoints (ν := ν) (Λ := Λ)
    hn hp ho hb hac hQ hv hη (fun z => Real.rpow_nonneg (hφb z).1 _) hsη hN hJ hder
    (fun r => (hNM r).1) (fun r => (hNM r).2.1) (fun r => (hNM r).2.2)
    hs.1.le hs.2 htc hBottom hTop
  change V s ≤ 0 - (∫ z, J (v z) * testTimeDerivative η z ∂μ') +
    ∫ z, inner ℝ (A z (G z)) (nonlinearGradient η N v G z) ∂μ' at hsign
  have hstart : V s = ∫ x in D, v (x,s)^(1+e)*φ (x,s)^p.val/(1+e) := by
    apply integral_congr_ae
    filter_upwards [hvs] with x hx
    rw [(hNJ (v (x,s)) hx.1).2.2]
    simp only [η]
    ring
  have hf := integral_mono_ae hFi
    (((hW.const_mul (-(ν/2)*|e|)).add (hB.const_mul (C * |e| ^ (1-p.val)))).mono_measure hSub)
    (ae_mono hSub hFle)
  have ht := integral_mono_ae hTi.neg ((hT.const_mul (p.val/(1+e))).mono_measure hSub)
    (ae_mono hSub hTle)
  simp only [Pi.add_apply] at hf
  rw [integral_add ((hW.const_mul (-(ν/2)*|e|)).mono_measure hSub)
    ((hB.const_mul (C * |e| ^ (1-p.val))).mono_measure hSub),
    integral_const_mul, integral_const_mul] at hf
  change (∫ z, -(J (v z) * testTimeDerivative η z) ∂μ') ≤
    ∫ z, (p.val/(1+e))*T z ∂μ' at ht
  rw [integral_neg, integral_const_mul] at ht
  rw [hstart] at hsign
  linarith only [hsign, hf, ht]

set_option maxHeartbeats 600000 in
/-- The buffered energy budget over the entire open time interval. -/
private theorem exists_raw_cold_energy_window (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (e : ℝ) (he₀ : -1 < e) (he₁ : e < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ a t c : ℝ, a < t → t < c →
      ∀ (U : Set (Space n × ℝ)), closure D ×ˢ Icc a c ⊆ U →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v G →
      (∃ K : ℝ, ∀ᵐ z ∂cylinderMeasure D a t, 1 ≤ v z ∧ v z ≤ K) →
      ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
      (∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ r ∈ Icc a c, tsupport (fun x => φ (x,r)) ⊆ K) →
      (∃ d, d < t ∧ ∀ r ∈ Ioo d t, ∀ x ∈ D, φ (x,r) = 0) →
      let μ := cylinderMeasure D a t
      let S := essSup (fun τ => ∫⁻ x in D,
        ENNReal.ofReal (v (x,τ)^(1+e)*φ (x,τ)^p.val)) (volume.restrict (Ioo a t))
      let W := ∫⁻ z, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val) ∂μ
      let B := ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val) ∂μ
      let T := ∫⁻ z, ENNReal.ofReal (v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|) ∂μ
      B ≠ ⊤ ∧ T ≠ ⊤ ∧ W ≤ ENNReal.ofReal C * (B+T) ∧ S ≤ ENNReal.ofReal C * (B+T) := by
  obtain ⟨C, hC, hEnergy⟩ := exists_raw_cold_negative_power_energy n hn p hp hν hΛ
  let cG := (ν/2)*|e|
  let cB := C*|e|^(1-p.val)
  let cT := p.val/(1+e)
  have he : 0 < 1+e := by linarith
  have hcG : 0 < cG := mul_pos (by positivity) (abs_pos.mpr he₁.ne)
  have hcB : 0 < cB := mul_pos hC (Real.rpow_pos_of_pos (abs_pos.mpr he₁.ne) _)
  have hcT : 0 < cT := div_pos p.pos he
  let L := (cB+cT)*(cG⁻¹ + 1+e)
  have hL : 0 < L := mul_pos (add_pos hcB hcT) (by linarith [inv_pos.mpr hcG])
  refine ⟨L, hL, ?_⟩
  intro A _ D ho hb a t c hat htc U hQ v G hv hvr φ hφ hcφ hφb hsφ htop μ S W B T
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo a t)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let w := fun z => v z^(e-1)*‖G z‖^p.val*φ z^p.val
  let b := fun z => v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val
  let q := fun z => v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|
  let E := fun s => ∫ x in D, v (x,s)^(1+e)*φ (x,s)^p.val/(1+e)
  obtain ⟨K, hK⟩ := hvr
  have hwpos : ∀ᵐ z ∂μ, 0 ≤ w z := hK.mono fun z hz => by
    dsimp only [w]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hφb z).1 _)
  have hbpos : ∀ᵐ z ∂μ, 0 ≤ b z := hK.mono fun z hz =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hqpos : ∀ᵐ z ∂μ, 0 ≤ q z := hK.mono fun z hz => by
    dsimp only [q]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
      (Real.rpow_nonneg (hφb z).1 _)) (abs_nonneg _)
  obtain ⟨hwi, hbi, hqi, hbound⟩ :=
    hEnergy A D ho hb a t c hat htc U hQ v G hv ⟨K,hK⟩ e he₀ he₁ φ hφ hcφ hφb hsφ htop
  have hB : ENNReal.ofReal (∫ z, b z ∂μ) = B := ofReal_integral_eq_lintegral_ofReal hbi hbpos
  have hT : ENNReal.ofReal (∫ z, q z ∂μ) = T := ofReal_integral_eq_lintegral_ofReal hqi hqpos
  have hB₀ := integral_nonneg_of_ae hbpos
  have hT₀ := integral_nonneg_of_ae hqpos
  let R := (∫ z, b z ∂μ) + ∫ z, q z ∂μ
  have hR : 0 ≤ R := add_nonneg hB₀ hT₀
  have hRe : ENNReal.ofReal R = B+T := by
    dsimp only [R]
    rw [ENNReal.ofReal_add hB₀ hT₀, hB, hT]
  have hcost : cB*(∫ z, b z ∂μ) + cT*(∫ z, q z ∂μ) ≤ (cB+cT)*R := by
    dsimp only [R]
    linarith only [mul_nonneg hcB.le hT₀, mul_nonneg hcT.le hB₀]
  have hGandE : ∀ᵐ s ∂μt,
      E s ≤ (cB+cT)*R ∧ ∫⁻ z, ENNReal.ofReal (w z) ∂cylinderMeasure D s t ≤ ENNReal.ofReal L * (B+T) := by
    filter_upwards [hbound, Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hK,
      ae_restrict_mem (μ := volume) (s := Ioo a t) measurableSet_Ioo] with s h hvs hs
    let μ' := cylinderMeasure D s t
    have hsub : μ' ≤ μ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1.le) le_rfl)
    have hb' : (∫ z, b z ∂μ') ≤ ∫ z, b z ∂μ := integral_mono_measure hsub hbpos hbi
    have ht' : (∫ z, q z ∂μ') ≤ ∫ z, q z ∂μ := integral_mono_measure hsub hqpos hqi
    have hW' : 0 ≤ ∫ z, w z ∂μ' := integral_nonneg_of_ae (ae_mono hsub hwpos)
    have hE₀ : 0 ≤ E s := by
      apply integral_nonneg_of_ae
      filter_upwards [hvs] with x hx
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.1) _)
        (Real.rpow_nonneg (hφb _).1 _)) he.le
    change E s + cG*(∫ z, w z ∂μ') ≤ cB*(∫ z, b z ∂μ') + cT*(∫ z, q z ∂μ') at h
    have hfull := h.trans ((add_le_add (mul_le_mul_of_nonneg_left hb' hcB.le)
      (mul_le_mul_of_nonneg_left ht' hcT.le)).trans hcost)
    refine ⟨(le_add_of_nonneg_right (mul_nonneg hcG.le hW')).trans hfull, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (hwi.mono_measure hsub) (ae_mono hsub hwpos),
      ← hRe, ← ENNReal.ofReal_mul hL.le]
    apply ENNReal.ofReal_le_ofReal
    have hG := (le_add_of_nonneg_left hE₀).trans hfull
    have h := (le_div_iff₀ hcG).mpr ((mul_comm cG _).symm ▸ hG)
    refine h.trans ?_
    dsimp only [L]
    rw [div_eq_mul_inv]
    linarith only [mul_nonneg (mul_nonneg (add_nonneg hcB.le hcT.le) he.le) hR]
  refine ⟨hB.symm ▸ ENNReal.ofReal_ne_top, hT.symm ▸ ENNReal.ofReal_ne_top, ?_, ?_⟩
  · let r (j : ℕ) := a + (t-a)/((j : ℝ)+2)
    have hr (j : ℕ) : r j ∈ Ioo a t := by
      have hd : 1 < (j : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      exact ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr hat) (zero_lt_one.trans hd)),
        by dsimp only [r]; linarith only [div_lt_self (sub_pos.mpr hat) hd]⟩
    have hrAnti : Antitone r := by
      intro i j hij
      change a + (t-a)/((j : ℝ)+2) ≤ a + (t-a)/((i : ℝ)+2)
      have hden : (i : ℝ)+2 ≤ (j : ℝ)+2 := add_le_add (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) le_rfl
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr hat.le)
        (show 0 < (i : ℝ)+2 by positivity) hden)
    have hrLim : Tendsto r atTop (𝓝 a) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h' := (tendsto_const_nhds (x := a)).add (h.const_mul (t-a))
      simpa only [r, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc,
        show (1+1 : ℝ)=2 by norm_num, mul_one_div, mul_zero, add_zero] using h'
    let Q (j : ℕ) := spaceTimeCylinder D (r j) t
    have hdir : Directed (· ⊆ ·) Q := fun i j =>
      ⟨max i j, Set.prod_mono subset_rfl (Ioo_subset_Ioo_left (hrAnti (le_max_left i j))),
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_left (hrAnti (le_max_right i j)))⟩
    have hUnion : (⋃ j, Q j) = spaceTimeCylinder D a t := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        exact ⟨hj.1,(hr j).1.trans hj.2.1,hj.2.2⟩
      · intro hz
        obtain ⟨j,hj⟩ := (hrLim.eventually (gt_mem_nhds hz.2.1)).exists
        exact mem_iUnion.mpr ⟨j,hz.1,hj,hz.2.2⟩
    change (∫⁻ z, ENNReal.ofReal (w z) ∂μ) ≤ _
    rw [show μ = volume.restrict (spaceTimeCylinder D a t) from Measure.prod_restrict _ _,
      ← hUnion, setLIntegral_iUnion_of_directed _ hdir]
    apply iSup_le
    intro j
    have hsub : Ioo a (r j) ⊆ Ioo a t := Ioo_subset_Ioo_right (hr j).2.le
    have hgood := ae_restrict_of_ae_restrict_of_subset hsub hGandE
    let : (ae (volume.restrict (Ioo a (r j)) : Measure ℝ)).NeBot :=
      ae_neBot.mpr (by
        simp only [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hr j).1)).ne')
    obtain ⟨s,hs,hj⟩ := ((ae_restrict_mem measurableSet_Ioo).and hgood).exists
    have hm : volume.restrict (Q j) ≤ cylinderMeasure D s t := by
      rw [show cylinderMeasure D s t = volume.restrict (spaceTimeCylinder D s t)
        from Measure.prod_restrict _ _]
      exact Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left hs.2.le)) le_rfl
    exact (lintegral_mono' hm le_rfl).trans hj.2
  · have hE := hv.1.rawEnergy.2.2 D ho hb.isCompact_closure a c (hat.trans htc) hQ
    have hsub : μ ≤ cylinderMeasure D a c :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right htc.le) le_rfl)
    let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
    have hvi := ((hE.value_memLp.mono_measure hsub).integrable p.q_one_lt.le).prod_left_ae
    apply essSup_le_of_ae_le _
    filter_upwards [hGandE, Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hK, hvi]
      with s hs hvs hvi
    let f := fun x => v (x,s)^(1+e)*φ (x,s)^p.val
    have hfi : Integrable f μx := by
      have hfm : AEStronglyMeasurable f μx :=
        ((hvi.1.aemeasurable.pow_const _).aestronglyMeasurable).mul
          ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).rpow_const
            (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
      apply (integrable_const ((max K 1)^(1+e))).mono' hfm
      filter_upwards [hvs] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.1) _)
        (Real.rpow_nonneg (hφb _).1 _))]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hx.1) _)
        (Real.rpow_le_one (hφb _).1 (hφb _).2 p.pos.le)).trans
        (Real.rpow_le_rpow (zero_le_one.trans hx.1) (hx.2.trans (le_max_left _ _)) he.le)
    have heq : E s = (∫ x, f x ∂μx)/(1+e) := integral_div (1+e) f
    have hM : (∫ x, f x ∂μx) ≤ L*R := by
      have h := (div_le_iff₀ he).mp (heq ▸ hs.1)
      dsimp only [L]
      linarith only [h, mul_nonneg (mul_nonneg (add_nonneg hcB.le hcT.le)
        (inv_nonneg.mpr hcG.le)) hR]
    rw [← hRe, ← ENNReal.ofReal_mul hL.le]
    change (∫⁻ x, ENNReal.ofReal (f x) ∂μx) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hfi]
    · exact ENNReal.ofReal_le_ofReal hM
    · filter_upwards [hvs] with x hx
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.1) _) (Real.rpow_nonneg (hφb _).1 _)

open FunctionSpaces (quantitativePhysicalBall smoothSpatialGradient)
open Equation.Internal.LocalEnergy.Weak.Trace (productTest contDiff_productTest
  hasCompactSupport_productTest productTest_spatialGradient productTest_timeDerivative)
open Harnack (exists_cold_moment_gain)

set_option maxHeartbeats 600000 in
private theorem exists_raw_cold_reverse_holder_step (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (e : ℝ) (he₀ : -1 < e) (he₁ : e < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ a c c' : ℝ, a < c → c < c' →
      ∀ (U : Set (Space n × ℝ)), closure D ×ˢ Icc a c' ⊆ U →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v G →
      (∃ K : ℝ, ∀ᵐ z ∂cylinderMeasure D a c, 1 ≤ v z ∧ v z ≤ K) →
      ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
      (∃ K : Set (Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ r ∈ Icc a c', tsupport (fun x => φ (x,r)) ⊆ K) →
      (∃ d, d < c ∧ ∀ r ∈ Ioo d c, ∀ x ∈ D, φ (x,r) = 0) →
      ∀ Kx Kt : ℝ, 0 ≤ Kx → 0 ≤ Kt →
      (∀ z, ‖testSpatialGradient φ z‖ ≤ Kx ∧ |testTimeDerivative φ z| ≤ Kt) →
      ∀ (D' : Set (Space n)) (s t : ℝ), MeasurableSet D' → D' ⊆ D → a ≤ s → t ≤ c →
      (∀ z ∈ spaceTimeCylinder D' s t, φ z = 1) →
      let μ := cylinderMeasure D a c
      let S := essSup (fun τ => ∫⁻ x in D,
        ENNReal.ofReal (v (x,τ)^(1+e)*φ (x,τ)^p.val)) (volume.restrict (Ioo a c))
      let J := ENNReal.ofReal (Kx^p.val+Kt) * ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)) ∂μ
      let I := ∫⁻ z in spaceTimeCylinder D' s t,
        ENNReal.ofReal (v z^(p.val-1+p.val/n+(1+p.val/n)*e))
      (∫⁻ z in spaceTimeCylinder D' s t, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)) ≤
        ENNReal.ofReal C * J ∧ S ≤ ENNReal.ofReal C * J ∧ I ≤ ENNReal.ofReal C * J * S^(p.val/(n:ℝ)) ∧
        I ≤ (ENNReal.ofReal C * J)^(1+p.val/(n:ℝ)) := by
  obtain ⟨CE, hCE, hEn⟩ := exists_raw_cold_energy_window n hn p hp hν hΛ e he₀ he₁
  obtain ⟨CS, hCS, hGain⟩ := exists_cold_moment_gain n hn p hp e he₀ he₁
  let C := CE+CS*(CE+1)
  have hC : 0 < C := by positivity
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨C, hC, ?_⟩
  intro A _ D ho hb a c c' hac hcc U hQ v G hv hvr φ hφ hcφ hφb hsφ htop Kx Kt hKx hKt hgrad
    D' s t hmD' hD' has htc hone μ S J I
  have hE := hv.1.rawEnergy.2.2 D ho hb.isCompact_closure a c hac
    ((Set.prod_mono subset_rfl (Icc_subset_Icc_right hcc.le)).trans hQ)
  let B := fun z => v z^(p.val-1+e)*‖testSpatialGradient φ z‖^p.val
  let T := fun z => v z^(1+e)*φ z^(p.val-1)*|testTimeDerivative φ z|
  let R := ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)) ∂μ
  obtain ⟨_, _, hW, hS⟩ := hEn A D ho hb a c c' hac hcc U hQ v G hv hvr φ hφ hcφ hφb hsφ htop
  let W := ∫⁻ z, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val) ∂μ
  obtain ⟨L, hL⟩ := hvr
  have hRm : AEMeasurable (fun z => ENNReal.ofReal (v z^(p.val-1+e))) μ :=
    (hE.value_memLp.aestronglyMeasurable.aemeasurable.pow_const _).ennreal_ofReal
  have hB : (∫⁻ z, ENNReal.ofReal (B z) ∂μ) ≤ ENNReal.ofReal (Kx^p.val)*R := by
    rw [← lintegral_const_mul'' _ hRm]
    apply lintegral_mono_ae
    filter_upwards [hL] with z hz
    dsimp only [B]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hKx _), mul_comm (Kx^p.val)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hgrad z).1 p.pos.le)
      (Real.rpow_nonneg (zero_le_one.trans hz.1) _))
  have hT : (∫⁻ z, ENNReal.ofReal (T z) ∂μ) ≤ ENNReal.ofReal Kt*R := by
    rw [← lintegral_const_mul'' _ hRm]
    apply lintegral_mono_ae
    filter_upwards [hL] with z hz
    dsimp only [T]
    rw [← ENNReal.ofReal_mul hKt, mul_comm Kt]
    apply ENNReal.ofReal_le_ofReal
    have H := Real.rpow_le_rpow_of_exponent_le hz.1 (show 1+e ≤ p.val-1+e by linarith)
    exact mul_le_mul ((mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
      (Real.rpow_le_one (hφb z).1 (hφb z).2 (sub_nonneg.mpr p.one_lt.le))).trans H)
      (hgrad z).2 (abs_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
  have hR : (∫⁻ z, ENNReal.ofReal (B z) ∂μ) + (∫⁻ z, ENNReal.ofReal (T z) ∂μ) ≤ J := by
    apply (add_le_add hB hT).trans_eq
    change ENNReal.ofReal (Kx^p.val)*R + ENNReal.ofReal Kt*R =
      ENNReal.ofReal (Kx^p.val+Kt)*R
    rw [← add_mul, ← ENNReal.ofReal_add (Real.rpow_nonneg hKx _) hKt]
  have hS' : S ≤ ENNReal.ofReal C*J := hS.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) hR)
  have hG := hGain D ho hb a c hac v G hE ⟨L,hL⟩ φ hφ hφb
    (by obtain ⟨K,hK,hKD,hKs⟩ := hsφ; exact ⟨K,hK,hKD,fun r hr => hKs r ((Icc_subset_Icc_right hcc.le) (Ioo_subset_Icc_self hr))⟩)
    D' s t hmD' hD' has htc hone
  have hW' : W+(∫⁻ z, ENNReal.ofReal (B z) ∂μ) ≤ ENNReal.ofReal (CE+1)*J := by
    have hl := add_le_add (hW.trans (mul_le_mul' le_rfl hR)) (le_self_add.trans hR)
    apply hl.trans_eq
    rw [ENNReal.ofReal_add hCE.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
  have hI : I ≤ ENNReal.ofReal C * J * S^(p.val/(n:ℝ)) := by
    apply hG.trans
    have H := mul_le_mul' (mul_le_mul' (le_rfl (a := ENNReal.ofReal CS)) hW')
      (le_rfl (a := S^(p.val/(n:ℝ))))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hCS.le] at H
    exact H.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left hCE.le)) le_rfl) le_rfl)
  have hsub : volume.restrict (spaceTimeCylinder D' s t) ≤ μ := by
    change _ ≤ cylinderMeasure D a c
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict _ _]
    exact Measure.restrict_mono (Set.prod_mono hD' (Ioo_subset_Ioo has htc)) le_rfl
  have hW'' : (∫⁻ z in spaceTimeCylinder D' s t, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)) ≤ W := by
    calc
      _ = ∫⁻ z in spaceTimeCylinder D' s t, ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val*φ z^p.val) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hmD'.prod measurableSet_Ioo)] with z hz
        rw [hone z hz, Real.one_rpow, mul_one]
      _ ≤ _ := lintegral_mono' hsub le_rfl
  have hw : (∫⁻ z in spaceTimeCylinder D' s t,
      ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)) ≤ ENNReal.ofReal C * J :=
    hW''.trans (hW.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (show CE ≤ C from le_add_of_nonneg_right (by positivity))) hR))
  refine ⟨hw, hS', hI, hI.trans ?_⟩
  have hP₀ : (0 : ℝ) ≤ p.val/(n:ℝ) := by positivity
  rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hP₀, ENNReal.rpow_one]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS' hP₀)

private theorem exists_raw_cold_nested_cutoffs :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (r R s t : ℝ), 0 < r → r < R → 0 < s → s < t →
      ∃ (K : Set (Space n)) (φ : Space n × ℝ → ℝ),
        IsCompact K ∧ K ⊆ quantitativePhysicalBall (0 : Space n) R ∧
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
        (∀ τ, tsupport (fun x => φ (x,τ)) ⊆ K) ∧
        (∀ z ∈ quantitativePhysicalBall (0 : Space n) r ×ˢ Icc 0 s, φ z = 1) ∧
        (∀ τ, t ≤ τ → ∀ x, φ (x,τ) = 0) ∧
        (∀ z, ‖testSpatialGradient φ z‖ ≤ C/(R-r) ∧
          |testTimeDerivative φ z| ≤ C*(1+(t-s)⁻¹)) := by
  obtain ⟨C, hC, hcut⟩ := Propagation.exists_nested_ball_cutoffs
  obtain ⟨B, hB, hB'⟩ := Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  let L := C+B+1
  have hL : 0 < L := by linarith
  refine ⟨L, hL, ?_⟩
  intro n r R s t hr hrR hs hst
  obtain ⟨η, hη, hcη, hsη, hη01, hη1, hgrad⟩ := hcut (0 : Space n) hr hrR
  let a := fun x : ℝ => Real.smoothTransition (x+1)
  let b := fun x : ℝ => 1-Real.smoothTransition ((x-s)/(t-s))
  let θ := fun x => a x*b x
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hb : ContDiff ℝ ∞ b := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hθ : ContDiff ℝ ∞ θ := ha.mul hb
  have ha₀ (x : ℝ) : 0 ≤ a x ∧ a x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb₀ (x : ℝ) : 0 ≤ b x ∧ b x ≤ 1 := ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hθ₀ (x : ℝ) : 0 ≤ θ x ∧ θ x ≤ 1 :=
    ⟨mul_nonneg (ha₀ x).1 (hb₀ x).1, mul_le_one₀ (ha₀ x).2 (hb₀ x).1 (hb₀ x).2⟩
  have hθ₁ (x : ℝ) (hx : x ∈ Icc 0 s) : θ x = 1 := by
    have H₁ : a x = 1 := Real.smoothTransition.one_of_one_le (by linarith [hx.1])
    have H₂ : b x = 1 := sub_eq_self.mpr <| Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr hst.le))
    change a x * b x = 1
    rw [H₁, H₂, mul_one]
  have htop (x : ℝ) (hx : t ≤ x) : θ x = 0 := by
    have H : b x = 0 := sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hst)).mpr (by linarith))).symm
    change a x * b x = 0
    rw [H, mul_zero]
  have hcθ : HasCompactSupport θ := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-1:ℝ) t) isCompact_Icc
    intro x hx
    refine ⟨?_, le_of_not_gt (fun h => hx (htop x h.le))⟩
    by_contra! h
    exact hx (show a x * b x = 0 by
      rw [show a x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  let φ := productTest η θ
  have hφ := contDiff_productTest hη hθ
  have hcφ := hasCompactSupport_productTest hcη hcθ
  refine ⟨tsupport η, φ, hcη.isCompact, hsη, hφ, hcφ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨mul_nonneg (hη01 _).1 (hθ₀ _).1, mul_le_one₀ (hη01 _).2 (hθ₀ _).1 (hθ₀ _).2⟩
  · intro τ
    apply closure_minimal _ (isClosed_tsupport η)
    intro x hx
    exact subset_tsupport η (mul_ne_zero_iff.mp hx).1
  · intro z hz
    change η z.1 * θ z.2 = 1
    rw [hη1 _ hz.1, hθ₁ _ hz.2, mul_one]
  · intro τ hτ x
    change η x * θ τ = 0
    rw [htop _ hτ, mul_zero]
  · intro z
    constructor
    · rw [productTest_spatialGradient hη hθ, norm_smul, Real.norm_of_nonneg (hθ₀ _).1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hθ₀ _).2).trans (hgrad z.1)).trans
        (div_le_div_of_nonneg_right (by dsimp only [L]; linarith) (sub_nonneg.mpr hrR.le))
    · have hda (x : ℝ) : |deriv a x| ≤ B := by
        have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (x+1)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const 1)
        have he : deriv a x = deriv Real.smoothTransition (x+1) := by
          simpa only [a, Function.comp_def, mul_one, id_eq] using h.deriv
        rw [he]
        exact hB' _
      have hdb (x : ℝ) : |deriv b x| ≤ B*(t-s)⁻¹ := by
        have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) ((x-s)/(t-s))).hasDerivAt.comp x
          (((hasDerivAt_id x).sub_const s).div_const (t-s))
        have he : deriv b x = -(deriv Real.smoothTransition ((x-s)/(t-s))*(t-s)⁻¹) := by
          simpa only [b, Function.comp_apply, one_div, id_eq] using (h.const_sub 1).deriv
        rw [he, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hst.le))]
        exact mul_le_mul_of_nonneg_right (hB' _) (by positivity)
      have hdθ (x : ℝ) : |deriv θ x| ≤ B*(1+(t-s)⁻¹) := by
        have h := ((ha.differentiable (by simp) x).hasDerivAt.mul
          (hb.differentiable (by simp) x).hasDerivAt).deriv
        change deriv θ x = _ at h
        rw [h]
        apply (abs_add_le ..).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (ha₀ _).1, abs_of_nonneg (hb₀ _).1, mul_add, mul_one]
        exact add_le_add
          ((mul_le_of_le_one_right (abs_nonneg _) (hb₀ x).2).trans (hda x))
          ((mul_le_of_le_one_left (abs_nonneg _) (ha₀ x).2).trans (hdb x))
      rw [productTest_timeDerivative hη hθ, abs_mul, abs_of_nonneg (hη01 _).1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (hη01 _).2).trans (hdθ _)).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (by positivity))

set_option maxHeartbeats 600000 in
private theorem exists_raw_cold_nested_window_step (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (e : ℝ) (he₀ : -1 < e) (he₁ : e < 0) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v G →
      (∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L) →
      ∀ r R s t : ℝ, 0 < r → r < R → R ≤ 2 → 0 < s → s < t → t < (2:ℝ)^p.val →
      let S := essSup (fun τ => ∫⁻ x in quantitativePhysicalBall (0 : Space n) R,
        ENNReal.ofReal (v (x,τ)^(1+e))) (volume.restrict (Ioo 0 t))
      let J := ENNReal.ofReal ((K/(R-r))^p.val+K*(1+(t-s)⁻¹)) *
        ∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) R) 0 t, ENNReal.ofReal (v z^(p.val-1+e))
      let I := ∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) r) 0 s,
        ENNReal.ofReal (v z^(p.val-1+p.val/n+(1+p.val/n)*e))
      (∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) r) 0 s,
        ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)) ≤ ENNReal.ofReal C * J ∧
        I ≤ ENNReal.ofReal C * J * S^(p.val/(n:ℝ)) ∧
        I ≤ (ENNReal.ofReal C * J)^(1+p.val/(n:ℝ)) := by
  obtain ⟨C, hC, hstep⟩ := exists_raw_cold_reverse_holder_step n hn p hp hν hΛ e he₀ he₁
  obtain ⟨K₀', hK₀', hcut⟩ := exists_raw_cold_nested_cutoffs
  let K := 2*K₀'
  have hK : 0 < K := by positivity
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨C, K, hC, hK, ?_⟩
  intro A _ v G U hv hvr r R s t hr hrR hR hs hst ht S J I
  let D := quantitativePhysicalBall (0 : Space n) R
  let D' := quantitativePhysicalBall (0 : Space n) r
  have hD := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) R
  have hD' := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) r
  have hbD := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) R
  have hDD : D' ⊆ D := Propagation.quantitativePhysicalBall_mono _ hrR.le
  let Kx := K/(R-r)
  let Kt := K*(1+(t-s)⁻¹)
  have hKx : 0 ≤ Kx := by dsimp only [Kx]; positivity
  have hKt : 0 ≤ Kt := by dsimp only [Kt]; positivity
  let d := (s+t)/2
  have hsd : s < d := by dsimp [d]; linarith
  have hdt : d < t := by dsimp [d]; linarith
  obtain ⟨K₀, φ, hcK, hKD, hφ, hcφ, hφb, hsφ, hone, htop, hdφ⟩ :=
    hcut (n := n) r R s d hr hrR hs hsd
  have hdφ' (z : Space n × ℝ) :
      ‖testSpatialGradient φ z‖ ≤ Kx ∧ |testTimeDerivative φ z| ≤ Kt := by
    refine ⟨(hdφ z).1.trans (div_le_div_of_nonneg_right (by dsimp only [K]; linarith) (sub_nonneg.mpr hrR.le)),
      (hdφ z).2.trans ?_⟩
    have heq : d-s=(t-s)/2 := by dsimp [d]; ring
    have hinv : (d-s)⁻¹ = 2*(t-s)⁻¹ := by rw [heq, inv_div, div_eq_mul_inv]
    rw [hinv]
    dsimp [Kt,K]
    linarith only [hK₀']
  obtain ⟨L, hL⟩ := hvr
  let f := fun z : Space n × ℝ => ENNReal.ofReal (v z^(p.val-1+p.val/n+(1+p.val/n)*e))
  let g := fun z : Space n × ℝ => ENNReal.ofReal (v z^(e-1)*‖G z‖^p.val)
  have hrad : R < 8 := hR.trans_lt (by norm_num)
  let c := (t+(2:ℝ)^p.val)/2
  have htc : t < c := by dsimp [c]; linarith
  have hc : c < (2:ℝ)^p.val := by dsimp [c]; linarith
  have hQ (a : ℝ) (ha : 0 < a) : closure D ×ˢ Icc a c ⊆ U :=
    fun z hz => ⟨Propagation.closure_quantitativePhysicalBall_subset hrad hz.1,
      ha.trans_le hz.2.1, hz.2.2.trans_lt hc⟩
  have hlocal (a : ℝ) (ha : 0 < a) (has : a < s) :
      (∫⁻ z in spaceTimeCylinder D' a s, g z) ≤ ENNReal.ofReal C * J ∧
      (∫⁻ z in spaceTimeCylinder D' a s, f z) ≤ ENNReal.ofReal C * J * S^(p.val/(n:ℝ)) ∧
      (∫⁻ z in spaceTimeCylinder D' a s, f z) ≤ (ENNReal.ofReal C * J)^(1+p.val/(n:ℝ)) := by
    have hat := has.trans hst
    have hm : spaceTimeCylinder D a t ⊆ U :=
      fun z hz => hQ a ha ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le.trans htc.le⟩
    have hL' : ∀ᵐ z ∂cylinderMeasure D a t, 1 ≤ v z ∧ v z ≤ L := by
      rw [show cylinderMeasure D a t = volume.restrict (spaceTimeCylinder D a t)
        from Measure.prod_restrict _ _]
      exact ae_mono (Measure.restrict_mono hm le_rfl) hL
    have HH := hstep A D hD hbD a t c hat htc U (hQ a ha) v G hv ⟨L,hL'⟩ φ
      (hφ.of_le (by simp)) hcφ hφb ⟨K₀,hcK,hKD,fun r _ => hsφ r⟩
      ⟨d,hdt,fun r hr x _ => htop r hr.1.le x⟩ Kx Kt hKx hKt hdφ'  D' a s hD'.measurableSet hDD le_rfl hst.le
      (fun z hz => hone z ⟨hz.1, ha.le.trans hz.2.1.le, hz.2.2.le⟩)
    let S' := essSup (fun τ => ∫⁻ x in D,
      ENNReal.ofReal (v (x,τ)^(1+e)*φ (x,τ)^p.val)) (volume.restrict (Ioo a t))
    let J' := ENNReal.ofReal (Kx^p.val+Kt) *
      ∫⁻ z, ENNReal.ofReal (v z^(p.val-1+e)) ∂cylinderMeasure D a t
    have hJ' : J' ≤ J := by
      apply mul_le_mul' le_rfl
      rw [show cylinderMeasure D a t = volume.restrict (spaceTimeCylinder D a t)
        from Measure.prod_restrict _ _]
      exact lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left ha.le))
    have hS' : S' ≤ S := by
      have hm' : (volume.restrict (Ioo a t) : Measure ℝ) ≤ volume.restrict (Ioo 0 t) :=
        Measure.restrict_mono (Ioo_subset_Ioo_left ha.le) le_rfl
      apply le_trans (b := essSup (fun τ => ∫⁻ x in D,
        ENNReal.ofReal (v (x,τ)^(1+e))) (volume.restrict (Ioo a t)))
      swap
      · exact essSup_mono_measure' hm'
      refine essSup_mono_ae ?_
      filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hL'] with τ hτ
      apply lintegral_mono_ae
      filter_upwards [hτ] with x hx
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
        (Real.rpow_nonneg (zero_le_one.trans hx.1) _)
        (Real.rpow_le_one (hφb (x,τ)).1 (hφb (x,τ)).2 p.pos.le))
    exact ⟨HH.1.trans (mul_le_mul' le_rfl hJ'),
      HH.2.2.1.trans (mul_le_mul' (mul_le_mul' le_rfl hJ') (ENNReal.rpow_le_rpow hS' (by positivity))),
      HH.2.2.2.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hJ') (by positivity))⟩
  let a (j : ℕ) := s / ((j : ℝ)+2)
  have ha (j : ℕ) : 0 < a j := by dsimp only [a]; positivity
  have ha' (j : ℕ) : a j < s := div_lt_self hs (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have halim : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [a, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1+1 : ℝ) = 2 by norm_num, mul_one_div, mul_zero] using h.const_mul s
  have hAnti : Antitone a := fun i j hij =>
    div_le_div_of_nonneg_left hs.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have hdir : Directed (· ⊆ ·) (fun j => spaceTimeCylinder D' (a j) s) := fun i j =>
    ⟨max i j,
      Set.prod_mono subset_rfl (Ioo_subset_Ioo_left (hAnti (le_max_left i j))),
      Set.prod_mono subset_rfl (Ioo_subset_Ioo_left (hAnti (le_max_right i j)))⟩
  have he : (⋃ j, spaceTimeCylinder D' (a j) s) = spaceTimeCylinder D' 0 s := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact ⟨hj.1, (ha j).trans hj.2.1, hj.2.2⟩
    · intro hz
      obtain ⟨j,hj⟩ := (halim.eventually (gt_mem_nhds hz.2.1)).exists
      exact mem_iUnion.mpr ⟨j, hz.1, hj, hz.2.2⟩
  change (∫⁻ z in spaceTimeCylinder D' 0 s, g z) ≤ _ ∧
    (∫⁻ z in spaceTimeCylinder D' 0 s, f z) ≤ _ ∧ (∫⁻ z in spaceTimeCylinder D' 0 s, f z) ≤ _
  rw [← he, setLIntegral_iUnion_of_directed g hdir, setLIntegral_iUnion_of_directed f hdir]
  exact ⟨iSup_le (fun j => (hlocal _ (ha j) (ha' j)).1),
    iSup_le (fun j => (hlocal _ (ha j) (ha' j)).2.1),
    iSup_le (fun j => (hlocal _ (ha j) (ha' j)).2.2)⟩

open Regularity.Internal.LocalEnergy.Degenerate (coldTail)
open Harnack (cold_factor_exponents exists_cold_tail_moment_bound)

private def coldCylinder (n : ℕ) (r : ℝ) : Set (Space n × ℝ) :=
  spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) r) 0 (2*r-1)

/-- The set inclusion used in the cold moment iteration in `eq:weak-harnack`. -/
private theorem cold_cylinder_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    coldCylinder n r ⊆ coldCylinder n R :=
  Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ h) (Ioo_subset_Ioo_right (by linarith))

/-- The gauge cylinder stays inside the equation domain in `eq:weak-harnack`. -/
private theorem cold_cylinder_subset {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {r : ℝ} (hr : r ≤ 2) :
    coldCylinder n r ⊆ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val) := by
  have h4 : (4 : ℝ) ≤ (2:ℝ)^p.val := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
    simpa only [Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
  exact Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (hr.trans (by norm_num)))
    (Ioo_subset_Ioo_right (by linarith))

/-- Power integrals are finite on bounded windows for the bounded state of `eq:weak-harnack`. -/
private theorem bounded_cold_power {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {v : X → ℝ} (hv : AEMeasurable v μ) {L : ℝ}
    (hL : ∀ᵐ z ∂μ, 1 ≤ v z ∧ v z ≤ L) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun z => v z^q) μ := by
  refine (integrable_const ((max L 1)^q)).mono' (hv.pow_const q).aestronglyMeasurable ?_
  filter_upwards [hL] with z hz
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hz.1) _)]
  exact Real.rpow_le_rpow (zero_le_one.trans hz.1) (hz.2.trans (le_max_left _ _)) hq

/-- Absorption of an interpolated radius inequality for the seed of `eq:weak-harnack`. -/
private theorem exists_cold_seed_radius_bound {p α A : ℝ} (hp : 0 < p) (hα : 0 < α)
    (hα' : α < 1) (hA : 0 < A) :
    ∃ B > 0, ∀ X : ℝ → ℝ, (∀ r, 0 ≤ X r) →
      (∃ L, ∀ r ∈ Ico (7/4:ℝ) 2, X r ≤ L) →
      (∀ r R : ℝ, 7/4 ≤ r → r < R → R < 2 →
        X r ≤ A*(R-r)^(-p)*(X R)^α) → X (7/4) ≤ B := by
  let β := 1-α
  have hβ : 0 < β := sub_pos.mpr hα'
  let b := p/β
  have hb : 0 < b := div_pos hp hβ
  have hc : α⁻¹.HolderConjugate β⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hα).mpr hα', by simp [β]⟩
  let D := ((α⁻¹*(1/2:ℝ))^(-β⁻¹/α⁻¹)/β⁻¹)*A^β⁻¹
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨l, hl, hl', hsmall⟩ :=
    Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio
      (theta := (1/2:ℝ)) (by norm_num) (by norm_num) hb
  refine ⟨D*(2-(7/4:ℝ))^(-b)*(1-l)^(-b)/(1-(1/2:ℝ)*l^(-b)),
    div_pos (by positivity) (sub_pos.mpr hsmall), ?_⟩
  intro X hx hB hstep
  obtain ⟨L,hL⟩ := hB
  apply Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling
    (by norm_num) (by norm_num) (by norm_num) hl hl' hsmall hL
  intro r R hr hrR hR
  have hg := sub_pos.mpr hrR
  have hy := Analysis.Internal.young_epsilon_reciprocal_power α⁻¹ β⁻¹ (1/2)
    ((X R)^α) (A*(R-r)^(-p)) hc (by norm_num)
    (Real.rpow_nonneg (hx _) _) (by positivity)
  rw [← Real.rpow_mul (hx _), mul_inv_cancel₀ hα.ne', Real.rpow_one,
    Real.mul_rpow hA.le (Real.rpow_nonneg hg.le _), ← Real.rpow_mul hg.le] at hy
  calc
    X r ≤ A*(R-r)^(-p)*(X R)^α := hstep _ _ hr hrR hR
    _ ≤ (1/2:ℝ)*X R+D*(R-r)^(-b) := by
      simpa only [D, b, neg_div, div_eq_mul_inv, neg_mul, mul_assoc, mul_comm, mul_left_comm] using hy

/-- A single bound on the unweighted slices supplies the seed power in
`eq:weak-harnack`. The bound is uniform over bounded coefficient supersolutions. -/
private theorem exists_raw_cold_seed_moment (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (δ M : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hM : 0 < M) :
    ∃ B > 0, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v G →
      (∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L) →
      (∀ᵐ τ ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
        (∫⁻ x in quantitativePhysicalBall (0 : Space n) 2, ENNReal.ofReal (v (x,τ)^δ)) ≤ ENNReal.ofReal M) →
      (∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (7/4)) 0 (5/2),
        ENNReal.ofReal (v z^(p.val-2+(1+p.val/n)*δ))) ≤ ENNReal.ofReal B := by
  let q := p.val-2+δ
  let Q := p.val-2+(1+p.val/n)*δ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < q := by dsimp only [q]; linarith
  have hqQ : q < Q := by
    have h := mul_pos (div_pos p.pos hnR) hδ
    dsimp only [q, Q]
    nlinarith only [h]
  let α := q/Q
  have hQ : 0 < Q := hq.trans hqQ
  have hα : 0 < α := div_pos hq hQ
  have hα' : α < 1 := (div_lt_one hQ).mpr hqQ
  have hαeq : q / α = Q := by dsimp only [α]; field_simp
  have he : -1 < δ-1 := by linarith
  obtain ⟨C,K,hC,hK,hstep⟩ := exists_raw_cold_nested_window_step n hn p hp hν hΛ
    (δ-1) he (by linarith)
  let μr (r : ℝ) := volume.restrict (coldCylinder n r)
  have hm (r : ℝ) : IsFiniteMeasure (μr r) := isFiniteMeasure_restrict.mpr
    (((FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) r).prod
      (Metric.isBounded_Ioo (0:ℝ) (2*r-1))).measure_lt_top.ne)
  let V := (volume (coldCylinder n 2)).toReal
  let D := C*(K^p.val+2*K)*M^(p.val/n)*(V+1)^(1-α)
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨B,hB,hAbs⟩ := exists_cold_seed_radius_bound p.pos hα hα' hD
  refine ⟨B,hB,?_⟩
  intro A _ v G U hv hvr hSlices
  obtain ⟨L,hL⟩ := hvr
  have hUm := hv.1.rawEnergy.1
  have hloc (r : ℝ) (hr : r ≤ 2) : μr r ≤ volume.restrict U :=
    Measure.restrict_mono (cold_cylinder_subset p hp hr) le_rfl
  have hInt (r e : ℝ) (hr : r ≤ 2) (he : 0 ≤ e) : Integrable (fun z => v z^e) (μr r) :=
    @bounded_cold_power _ _ _ (hm r) v (hUm.aemeasurable.mono_measure (hloc r hr)) L
      (ae_mono (hloc r hr) hL) e he
  let X (r : ℝ) := (∫⁻ z, ENNReal.ofReal (v z^Q) ∂μr r).toReal
  have hx (r : ℝ) (hr : r ≤ 2) :
      (∫⁻ z, ENNReal.ofReal (v z^Q) ∂μr r) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hInt r Q hr hQ.le).2).ne
  have hy (r : ℝ) (hr : r ≤ 2) :
      (∫⁻ z, ENNReal.ofReal (v z^q) ∂μr r) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hInt r q hr hq.le).2).ne
  have hX : X (7/4) ≤ B := by
    apply hAbs X (fun _ => ENNReal.toReal_nonneg)
    · refine ⟨X 2, fun r hr => (ENNReal.toReal_le_toReal (hx r hr.2.le) (hx 2 le_rfl)).mpr ?_⟩
      exact lintegral_mono_set (cold_cylinder_mono hr.2.le)
    intro r R hr hrR hR
    have h4 : (4:ℝ) ≤ (2:ℝ)^p.val := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
      simpa only [Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
    have hT : 2*R-1 < (2:ℝ)^p.val := (show 2*R-1 < 4 by linarith).trans_le h4
    have hS : essSup (fun τ => ∫⁻ x in quantitativePhysicalBall (0 : Space n) R,
        ENNReal.ofReal (v (x,τ)^δ)) (volume.restrict (Ioo 0 (2*R-1))) ≤ ENNReal.ofReal M := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hT.le) hSlices]
        with τ hτ
      exact (lintegral_mono_set (Propagation.quantitativePhysicalBall_mono _ hR.le)).trans hτ
    have he₁ : 1+(δ-1)=δ := by ring
    have he₂ : p.val-1+(δ-1)=q := by dsimp only [q]; ring
    have he₃ : p.val-1+p.val/n+(1+p.val/n)*(δ-1)=Q := by dsimp only [Q]; ring
    have H := (hstep A v G hv ⟨L,hL⟩ r R (2*r-1) (2*R-1) (by linarith) hrR hR.le
      (by linarith) (by linarith) hT).2.1
    rw [he₁,he₂,he₃] at H
    let J := (K/(R-r))^p.val+K*(1+(2*R-1-(2*r-1))⁻¹)
    have hgap := sub_pos.mpr hrR
    have hgap' : 0 < 2*R-1-(2*r-1) := by linarith
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have H' := H.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS (by positivity)))
    have hfin : ENNReal.ofReal C * (ENNReal.ofReal J *
        ∫⁻ z, ENNReal.ofReal (v z^q) ∂μr R) * (ENNReal.ofReal M)^(p.val/n) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hy R hR.le)))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    have Hreal := (ENNReal.toReal_le_toReal (hx r (hrR.le.trans hR.le)) hfin).mpr H'
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
      ENNReal.toReal_ofReal hJ, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM.le] at Hreal
    let d := R-r
    have hd : 0 < d := sub_pos.mpr hrR
    have hd' : d ≤ 1 := by dsimp only [d]; linarith
    have hdp : d^(-p.val) ≥ 1 := by
      rw [← Real.one_rpow (-p.val)]
      exact Real.rpow_le_rpow_of_nonpos hd hd' (by linarith [p.pos])
    have hd1 : (2*d)⁻¹ ≤ d^(-p.val) := calc
      _ ≤ d⁻¹ := inv_anti₀ hd (by linarith)
      _ = d^(-1:ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith)
    have hJb : J ≤ (K^p.val+2*K)*d^(-p.val) := by
      dsimp only [J]
      rw [show 2*R-1-(2*r-1)=2*d by dsimp only [d]; ring,
        Real.div_rpow hK.le hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hdp hd1) hK.le]
    have hvrR : ∀ᵐ z ∂μr R, 1 ≤ v z :=
      (hL.filter_mono (ae_mono (hloc R hR.le))).mono fun _ hz => hz.1
    have hrepr (a : ℝ) (ha : 0 ≤ a) : (fun z => (ENNReal.ofReal (v z))^a) =ᵐ[μr R]
        (fun z => ENNReal.ofReal (v z^a)) := by
      filter_upwards [hvrR] with z hz
      exact ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hz) ha
    have hY := Propagation.power_moment_le_higher_moment (μr R) hα hα'
      (hUm.aemeasurable.mono_measure (hloc R hR.le)).ennreal_ofReal q
    rw [hαeq, lintegral_congr_ae (hrepr q hq.le), lintegral_congr_ae (hrepr Q hQ.le)] at hY
    have hvol : μr R univ ≤ volume (coldCylinder n 2) := by
      rw [Measure.restrict_apply_univ]
      exact measure_mono (cold_cylinder_mono hR.le)
    have hvol₂ : volume (coldCylinder n 2) ≠ ⊤ := by
      simpa only [μr, Measure.restrict_apply_univ] using (hm 2).measure_univ_lt_top.ne
    have hvol' : μr R univ ≠ ⊤ := ne_top_of_le_ne_top hvol₂ hvol
    have hYreal := (ENNReal.toReal_le_toReal (hy R hR.le)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα.le (hx R hR.le))
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hα'.le) hvol'))).mpr hY
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hYreal
    have hV : (μr R univ).toReal ≤ V+1 :=
      ((ENNReal.toReal_le_toReal hvol' hvol₂).mpr hvol).trans
        (le_add_of_nonneg_right zero_le_one)
    calc
      X r ≤ C*(J*(∫⁻ z, ENNReal.ofReal (v z^q) ∂μr R).toReal)*M^(p.val/n) := Hreal
      _ ≤ C*(((K^p.val+2*K)*d^(-p.val))*(X R^α*(V+1)^(1-α)))*M^(p.val/n) := by
        gcongr
        exact hYreal.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hV (sub_nonneg.mpr hα'.le)) (by positivity))
      _ = D*(R-r)^(-p.val)*X R^α := by dsimp only [D,d]; ring
  have h := (ENNReal.toReal_le_toReal (hx (7/4) (by norm_num)) ENNReal.ofReal_ne_top).mp
    (hX.trans_eq (ENNReal.toReal_ofReal hB.le).symm)
  simpa only [μr, coldCylinder, show 2*(7/4:ℝ)-1=5/2 by norm_num] using h

/-- Finite reverse Hölder iteration from the seed to the higher power
in `eq:weak-harnack`. Every radius remains above the inner radius. -/
private theorem exists_raw_cold_high_moment (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (q q₀ B₀ : ℝ) (hq : p.val-2 < q) (hq' : q < p.val-1+p.val/n)
    (hq₀ : p.val-2 < q₀) (hB₀ : 0 < B₀) :
    ∃ B > 0, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v G →
      (∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L) →
      (∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (7/4)) 0 (5/2),
        ENNReal.ofReal (v z^q₀)) ≤ ENNReal.ofReal B₀ →
      (∫⁻ z in spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (3/2)) 0 2,
        ENNReal.ofReal (v z^q)) ≤ ENNReal.ofReal B := by
  let γ := 1+p.val/n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hγ : 1 < γ := by dsimp only [γ]; linarith [div_pos p.pos hnR]
  have hlim : Tendsto (fun m : ℕ => γ^(-(m:ℝ)-1)*(q-p.val+2)) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hγ).comp
      (tendsto_add_atTop_nat 1))).mul_const (q-p.val+2)
    simp only [Function.comp_apply, zero_mul] at H
    convert H using 1
    ext m
    rw [show -(m:ℝ)-1 = -((m:ℝ)+1) by ring, Real.rpow_neg (zero_le_one.trans hγ.le),
      ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  obtain ⟨M,hM⟩ := (hlim.eventually (gt_mem_nhds (show 0 < q₀-(p.val-2) by linarith))).exists
  let e (j : ℕ) := γ^j*((-1+γ^(-(M:ℝ)-1)*(q-p.val+2))+1)-1
  obtain ⟨h0,hN,_,hExp,_,_⟩ :=
    Regularity.Internal.LocalEnergy.Degenerate.cold_reverse_holder_exponent_identities n hn p hp q hq hq' M
  have he0 : p.val-1+e 0 ≤ q₀ := by
    change p.val-1+e 0 = p.val-2+γ^(-(M:ℝ)-1)*(q-p.val+2) at h0
    rw [h0]
    change γ^(-(M:ℝ)-1)*(q-p.val+2) < q₀-(p.val-2) at hM
    linarith
  let r (j : ℕ) : ℝ := 7/4-(j:ℝ)/(4*((M:ℝ)+1))
  have hr₀ : r 0 = 7/4 := by simp [r]
  have hrN : r (M+1) = 3/2 := by dsimp only [r]; push_cast; field_simp; norm_num
  have hD : 0 < 4*((M:ℝ)+1) := by positivity
  have hr (j : ℕ) (hj : j ≤ M+1) : 3/2 ≤ r j := by
    change (3:ℝ)/2 ≤ 7/4-(j:ℝ)/(4*((M:ℝ)+1))
    have hj' : (j:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hj
    have H := (div_le_iff₀ hD).mpr (show (j:ℝ) ≤ (1/4:ℝ)*(4*((M:ℝ)+1)) by linarith)
    linarith
  have hr' (j : ℕ) : r j ≤ 7/4 := sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hD.le)
  have hshr (j : ℕ) : r (j+1) < r j := by
    dsimp only [r]
    push_cast
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) hD) _
  let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
  have h4 : (4 : ℝ) ≤ (2:ℝ)^p.val := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
    simpa only [Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
  let Seed (v : Space n × ℝ → ℝ) :=
    (∫⁻ z in coldCylinder n (7/4), ENNReal.ofReal (v z^q₀)) ≤ ENNReal.ofReal B₀
  let Stage (j : ℕ) := ∃ B > 0, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U v G →
    (∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L) → Seed v →
    (∫⁻ z in coldCylinder n (r j), ENNReal.ofReal (v z^(p.val-1+e j))) ≤ ENNReal.ofReal B
  have hGood (j : ℕ) (hj : j ≤ M+1) : Stage j := by
    induction j with
    | zero =>
      refine ⟨B₀,hB₀,?_⟩
      intro A _ v G _ hv hSeed
      rw [hr₀]
      apply le_trans _ hSeed
      obtain ⟨L,hL⟩ := hv
      apply lintegral_mono_ae
      filter_upwards [ae_mono (Measure.restrict_mono
        (cold_cylinder_subset (n := n) p hp (show (7/4:ℝ) ≤ 2 by norm_num)) le_rfl) hL] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hz.1 he0)
    | succ j ih =>
      obtain ⟨B,hB,hB'⟩ := ih (by omega)
      have H := hExp j (by omega)
      change -1 < e j ∧ e j < 0 ∧ p.val-1+p.val/n+γ*e j = p.val-1+e (j+1) ∧ _ at H
      obtain ⟨C,K,hC,hK,hstep⟩ := exists_raw_cold_nested_window_step n hn p hp hν hΛ _ H.1 H.2.1
      let J := (K/(r j-r (j+1)))^p.val+K*(1+(2*r j-1-(2*r (j+1)-1))⁻¹)
      have hgap := sub_pos.mpr (hshr j)
      have hgap' : 0 < 2*r j-1-(2*r (j+1)-1) := by linarith [hshr j]
      have hJ : 0 < J := by dsimp only [J]; positivity
      refine ⟨(C*(J*B))^γ, by positivity, ?_⟩
      intro A _ v G hv hvr hSeed
      have hrj := hr j (by omega)
      have hrj' := hr (j+1) hj
      have hrjU := hr' j
      have hs := hshr j
      have ht : 2*r j-1 < (2:ℝ)^p.val := (show 2*r j-1 < 4 by linarith).trans_le h4
      have h := (hstep A v G hv hvr (r (j+1)) (r j) (2*r (j+1)-1) (2*r j-1) (by linarith)
        hs (by linarith) (by linarith) (by linarith) ht).2.2
      rw [show p.val-1+p.val/n+(1+p.val/n)*e j = p.val-1+e (j+1) from H.2.2.1] at h
      refine h.trans ((ENNReal.rpow_le_rpow
        (mul_le_mul' le_rfl (mul_le_mul' (le_rfl (a := ENNReal.ofReal J))
          (hB' A v G hv hvr hSeed))) (zero_le_one.trans hγ.le)).trans_eq ?_)
      rw [← ENNReal.ofReal_mul hJ.le, ← ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_le_one.trans hγ.le)]
  obtain ⟨B,hB,hB'⟩ := hGood (M+1) le_rfl
  refine ⟨B,hB,?_⟩
  intro A _ v G _ hv hvr hSeed
  have H := hB' A v G hv hvr (by simpa only [Seed, coldCylinder, show 2*(7/4:ℝ)-1=5/2 by norm_num] using hSeed)
  change p.val-1+e (M+1)=q at hN
  rw [hrN,hN] at H
  simpa only [coldCylinder, show 2*(3/2:ℝ)-1=2 by norm_num] using H

set_option maxHeartbeats 600000 in
private theorem raw_cold_moments_at {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ σ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hσ : 0 < σ) :
  ∃ C : ℝ, 0 < C ∧
    ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let T := (2 : ℝ)^p.val
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∃ M, ∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
      coldTail p.val σ u →
      let q := p.val-1+p.val/(2*n)
      let e := p.val/(2*(n : ℝ)*(p.val-1))
      let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (5/4)) 0 1
      let Qm := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (3/2)) 0 2
      let V := fun z => u z + 1
      IntegrableOn (fun z => (V z)^q) Qm ∧
      (∫ z in Qm, (V z)^q) ≤ C ∧
      IntegrableOn (fun z => ‖G z‖^p.val * (V z)^(-1-e)) Q ∧
      (∫ z in Q, ‖G z‖^p.val * (V z)^(-1-e)) ≤ C := by
  let d := σ/(2+2*σ)
  let q := p.val-1+p.val/(2*n)
  let e := p.val/(2*(n : ℝ)*(p.val-1))
  let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (5/4)) 0 1
  let Qm := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (3/2)) 0 2
  let T := (2:ℝ)^p.val
  let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd' : d < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4 : (4 : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
    simpa only [T, Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
  obtain ⟨he, he', _, _, hq'⟩ := cold_factor_exponents n hn p hp
  change 0 < e at he
  change e < 1 at he'
  change q < p.val-1+p.val/n at hq'
  have hei : -1 < -e := by linarith
  have heineg : -e < 0 := neg_neg_of_pos he
  obtain ⟨M,hM,hTail⟩ := exists_cold_tail_moment_bound n p.val hσ
  obtain ⟨B₀,hB₀,hSeed⟩ := exists_raw_cold_seed_moment n hn p hp hν hΛ d M hd hd' hM
  have hg : 0 < (1+p.val/n)*d := by positivity
  have hqlo : p.val-2 < q := by dsimp only [q]; linarith [div_pos p.pos (show 0 < 2*(n:ℝ) by positivity)]
  obtain ⟨B,hB,hHigh⟩ := exists_raw_cold_high_moment n hn p hp hν hΛ q
    (p.val-2+(1+p.val/n)*d) B₀ hqlo hq' (by linarith) hB₀
  obtain ⟨CG,KG,hCG,hKG,hGrad⟩ := exists_raw_cold_nested_window_step n hn p hp hν hΛ (-e) hei heineg
  let J := (KG/((3:ℝ)/2-5/4))^p.val+KG*(1+((2:ℝ)-1)⁻¹)
  have hJ : 0 < J := by dsimp only [J]; positivity
  let C := B+CG*(J*B)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBC : B ≤ C := le_add_of_nonneg_right (by positivity)
  have hWC : CG*(J*B) ≤ C := le_add_of_nonneg_left hB.le
  refine ⟨C,hC,?_⟩
  intro A _ u G _ _ hu hRange ht
  let v := fun z => u z+1
  let μ := volume.restrict Q
  let μm := volume.restrict Qm
  let Q₂ := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 2) 0 T
  have h₂ : Q₂ ⊆ U := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num)) subset_rfl
  have hqm₂ : Qm ⊆ Q₂ := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
    (Ioo_subset_Ioo_right (by linarith))
  have hqmq : Q ⊆ Qm := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
    (Ioo_subset_Ioo_right (by norm_num))
  have hsub : μ ≤ μm := Measure.restrict_mono hqmq le_rfl
  have hmu : μm ≤ volume.restrict U := Measure.restrict_mono (hqm₂.trans h₂) le_rfl
  have hsup := hu.add_const 1
  obtain ⟨L₀,hL₀⟩ := hRange
  have hv : ∃ L, ∀ᵐ z ∂volume.restrict U, 1 ≤ v z ∧ v z ≤ L :=
    ⟨L₀+1,hL₀.mono fun _ hz => ⟨by dsimp only [v]; linarith [hz.1], add_le_add hz.2 le_rfl⟩⟩
  have hu₂' : ∀ᵐ z ∂volume.restrict Q₂, 0 ≤ u z :=
    (hL₀.filter_mono (ae_mono (Measure.restrict_mono h₂ le_rfl))).mono fun _ hz => hz.1
  have hQ₂ : cylinderMeasure (quantitativePhysicalBall (0 : Space n) 2) 0 T = volume.restrict Q₂ :=
    Measure.prod_restrict _ _
  have hm := hu.1.rawEnergy.1.mono_measure (Measure.restrict_mono h₂ le_rfl)
  rw [← hQ₂] at hm hu₂'
  have hn₂ := Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hu₂'
  have hb₂ := FunctionSpaces.Internal.quantitativePhysicalBall_zero (n := n) (2 : ℝ)
  have hs := hTail u (by simpa only [hb₂] using hm.prodMk_right.and hn₂) ht
  have hs₂ : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      (∫⁻ x in quantitativePhysicalBall (0 : Space n) 2, ENNReal.ofReal (v (x,τ)^d)) ≤ ENNReal.ofReal M := by
    rw [hb₂] at hn₂ ⊢
    filter_upwards [hs, hn₂] with τ hτ hnτ
    rw [← ofReal_integral_eq_lintegral_ofReal hτ.2.1]
    · exact ENNReal.ofReal_le_ofReal hτ.2.2.2
    · exact hnτ.mono fun _ hx => Real.rpow_nonneg (by linarith) _
  have hHigh' := hHigh A v G hsup hv (hSeed A v G hsup hv hs₂)
  obtain ⟨L₁,hL₁⟩ := hv
  have hvm : ∀ᵐ z ∂μm, 1 ≤ v z ∧ v z ≤ L₁ := ae_mono hmu hL₁
  have hVnon : ∀ᵐ z ∂μm, 0 ≤ v z^q :=
    hvm.mono fun _ hz => Real.rpow_nonneg (zero_le_one.trans hz.1) _
  have hVm := hsup.1.rawEnergy.1.mono_measure hmu
  have hVI : IntegrableOn (fun z => v z^q) Qm :=
    (lintegral_ofReal_ne_top_iff_integrable (hVm.aemeasurable.pow_const q).aestronglyMeasurable hVnon).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHigh')
  have hVB : (∫ z in Qm, v z^q) ≤ B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hVI hVnon] at hHigh'
    exact (ENNReal.ofReal_le_ofReal_iff hB.le).mp hHigh'
  have hPow : p.val-1+-e ≤ q := by
    dsimp only [q]
    linarith [div_pos p.pos (show 0 < 2*(n:ℝ) by positivity)]
  have hI : (∫⁻ z, ENNReal.ofReal (v z^(p.val-1+-e)) ∂μm) ≤ ENNReal.ofReal B := by
    apply le_trans _ hHigh'
    apply lintegral_mono_ae
    filter_upwards [hvm] with z hz
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hz.1 hPow)
  let W z := ‖G z‖^p.val * (v z)^(-1-e)
  have hW : (∫⁻ z, ENNReal.ofReal (W z) ∂μ) ≤ ENNReal.ofReal (CG*(J*B)) := by
    have H₀ := (hGrad A v G hsup ⟨L₁,hL₁⟩ (5/4) (3/2) 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)).1
    rw [show -e-1 = -1-e by ring] at H₀
    calc
      _ = ∫⁻ z, ENNReal.ofReal (v z^(-1-e)*‖G z‖^p.val) ∂μ :=
        lintegral_congr_ae (Eventually.of_forall fun z => congrArg ENNReal.ofReal (mul_comm _ _))
      _ ≤ _ := H₀
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hCG.le, ENNReal.ofReal_mul hJ.le]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hI)
  have hGm := hu.1.rawEnergy.2.1.mono_measure (hsub.trans hmu)
  have hWm : AEStronglyMeasurable W μ :=
    ((hGm.aemeasurable.norm.pow_const _).mul ((hVm.mono_measure hsub).aemeasurable.pow_const _)).aestronglyMeasurable
  have hvrQ := hvm.filter_mono (ae_mono hsub)
  have hWnon : ∀ᵐ z ∂μ, 0 ≤ W z := hvrQ.mono fun _ hz =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (zero_le_one.trans hz.1) _)
  have hWI : Integrable W μ := (lintegral_ofReal_ne_top_iff_integrable hWm hWnon).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW)
  have hWB : (∫ z, W z ∂μ) ≤ CG*(J*B) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hWI hWnon] at hW
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hW
  exact ⟨hVI,hVB.trans hBC,hWI,hWB.trans hWC⟩

private theorem coefficient_mass_flux_bound {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    (e : ℝ) (v : Space n × ℝ → ℝ) (G D : Space n × ℝ → HilbertVec n)
    (hG : AEStronglyMeasurable G μ) (hD : AEStronglyMeasurable D μ)
    (hv : ∀ᵐ z ∂μ, 1 ≤ v z)
    (hW : Integrable (fun z => ‖G z‖^p.val * (v z)^(-1-e)) μ)
    (hV : Integrable (fun z => (v z)^((1+e)*(p.val-1))) μ)
    {L : ℝ} (hL : 0 ≤ L) (hDb : ∀ᵐ z ∂μ, ‖D z‖ ≤ L)
    {μ' : Measure (Space n × ℝ)} (hμ' : μ' ≤ μ) :
    let F := fun z => inner ℝ (A z (G z)) (D z)
    Integrable F μ ∧
      |∫ z, F z ∂μ'| ≤ Λ * L *
        (∫ z, ‖G z‖^p.val * (v z)^(-1-e) ∂μ)^((p.val-1)/p.val) *
        (∫ z, (v z)^((1+e)*(p.val-1)) ∂μ)^(1/p.val) := by
  dsimp only
  obtain ⟨hGi, hGb⟩ := Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_gradient_holder
    p hp e v G μ hv hW hV
  let F := fun z => inner ℝ (A z (G z)) (D z)
  let bound := fun z => (Λ * L) * ‖G z‖^(p.val-1)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hbound0 : 0 ≤ᵐ[μ] bound := Eventually.of_forall fun z =>
    mul_nonneg (mul_nonneg hΛ.le hL) (Real.rpow_nonneg (norm_nonneg _) _)
  have hbound : ∀ᵐ z ∂μ, ‖F z‖ ≤ bound z := by
    filter_upwards [ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)), hDb]
      with z hg hd
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖A z (G z)‖ * ‖D z‖ := abs_real_inner_le_norm _ _
      _ ≤ (Λ * ‖G z‖^(p.val-1)) * L :=
        mul_le_mul (hg _) hd (norm_nonneg _) (mul_nonneg hΛ.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = bound z := by dsimp only [bound]; ring
  have hboundI : Integrable bound μ := hGi.const_mul _
  have hF : Integrable F μ :=
    hboundI.mono' ((aestronglyMeasurable_flux (p := p) (ν := ν) (Λ := Λ) (A := A) hμ hG).inner hD)
      hbound
  refine ⟨hF, ?_⟩
  calc
    |∫ z, F z ∂μ'| ≤ ∫ z, ‖F z‖ ∂μ' := norm_integral_le_integral_norm F
    _ ≤ ∫ z, bound z ∂μ' :=
      integral_mono_ae (hF.mono_measure hμ').norm (hboundI.mono_measure hμ') (ae_mono hμ' hbound)
    _ ≤ ∫ z, bound z ∂μ := integral_mono_measure hμ' hbound0 hboundI
    _ = (Λ * L) * ∫ z, ‖G z‖^(p.val-1) ∂μ := integral_const_mul _ _
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGb (mul_nonneg hΛ.le hL)

set_option maxHeartbeats 600000 in
/-- The normalized raw cold alternative controls the actual cutoff flux and the later mass. -/
private theorem raw_cold_mass_at {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ σ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hσ : 0 < σ) :
    ∃ (C K : ℝ) (η : Space n → ℝ), 0 < C ∧ 0 < K ∧
      let D := quantitativePhysicalBall (0 : Space n) (5/4)
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ D ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ quantitativePhysicalBall (0 : Space n) 1, η x = 1) ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let T := (2 : ℝ)^p.val
        let Q := spaceTimeCylinder D 0 1
        let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T
        let F := fun z => inner ℝ (A z (G z)) (smoothSpatialGradient η z.1)
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∃ M, ∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
        coldTail p.val σ u →
        IntegrableOn F Q ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, |∫ z in spaceTimeCylinder D 0 t, F z| ≤ K) ∧
        (∫ z in Q, (u z)^(p.val-1+p.val/(2*n))) ≤ C ∧
        ∀ {U' : Set (Space n × ℝ)}, closure D ×ˢ Icc (0 : ℝ) 1 ⊆ U' →
          _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U' u G →
          ∀ M₀ : ℝ, Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ a in Ioo 0 h,
            ENNReal.ofReal |(∫ x in D, u (x,a) * η x)-M₀|) (𝓝[>] 0) (𝓝 0) →
          ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), M₀ - K ≤ ∫ x in D, u (x,t) := by
  obtain ⟨C,hC,hMoments⟩ := raw_cold_moments_at hn p hp hν hΛ hσ
  obtain ⟨L,hL,hcut⟩ := Propagation.exists_nested_ball_cutoffs
  obtain ⟨η,hη,hcη,hsη,hη01,hη1,hηgrad⟩ := hcut (0 : Space n)
    (r := 1) (R := 5/4) (by norm_num) (by norm_num)
  let D := quantitativePhysicalBall (0 : Space n) (5/4)
  let H := L/(5/4-1)
  let K := 1+Λ*H*C^((p.val-1)/p.val)*C^(1/p.val)
  have hH : 0 < H := div_pos hL (by norm_num)
  have hK : 0 < K := by positivity
  have hDb := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) (5/4)
  have hDo := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) (5/4)
  let q := p.val-1+p.val/(2*n)
  let e := p.val/(2*(n : ℝ)*(p.val-1))
  obtain ⟨_,_,hq,heq,_⟩ := cold_factor_exponents n hn p hp
  change (1+e)*(p.val-1)=q at heq
  change 1 < q at hq
  refine ⟨C,K,η,hC,hK,hη,hcη,hsη,hη01,hη1,?_⟩
  intro A _ u G T Q U F hu hvr ht
  let v := fun z => u z+1
  let Qm := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (3/2)) 0 2
  let μ := volume.restrict Q
  have h4 : (4 : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
    simpa only [T, Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using h
  have hsub : Q ⊆ Qm := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
    (Ioo_subset_Ioo_right (by norm_num))
  have hsub' : Qm ⊆ U := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
    (Ioo_subset_Ioo_right (by linarith))
  obtain ⟨hVi, hVB, hWi, hWB⟩ := hMoments A u G hu hvr ht
  obtain ⟨M,hM⟩ := hvr
  have hM' : ∀ᵐ z ∂μ, 0 ≤ u z ∧ u z ≤ M :=
    ae_mono (Measure.restrict_mono (hsub.trans hsub') le_rfl) hM
  have hnon : ∀ᵐ z ∂μ, 0 ≤ u z := hM'.mono fun _ hz => hz.1
  have hnonV : ∀ᵐ z ∂volume.restrict Qm, 0 ≤ v z^q := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub' le_rfl) hM] with z hz
    exact Real.rpow_nonneg (by dsimp only [v]; linarith only [hz.1]) _
  have hVb : (∫ z, v z^q ∂μ) ≤ C :=
    (integral_mono_measure (Measure.restrict_mono hsub le_rfl) hnonV hVi).trans hVB
  have hV : Integrable (fun z => v z^q) μ := Integrable.mono_measure hVi (Measure.restrict_mono hsub le_rfl)
  have hGm := hu.1.rawEnergy.2.1.mono_measure (Measure.restrict_mono (hsub.trans hsub') le_rfl)
  have hηm : AEStronglyMeasurable (fun z : Space n × ℝ => smoothSpatialGradient η z.1) μ :=
    ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable
  have hv : ∀ᵐ z ∂μ, 1 ≤ v z := hnon.mono fun z hz => by dsimp only [v]; linarith
  have hFlux (μ' : Measure (Space n × ℝ)) (hμ' : μ' ≤ μ) :
      Integrable F μ ∧ |∫ z, F z ∂μ'| ≤ K := by
    obtain ⟨hF,hFb⟩ := coefficient_mass_flux_bound p hp (ν := ν) (Λ := Λ) A
      (show μ ≤ volume from Measure.restrict_le_self)
      e v G (fun z => smoothSpatialGradient η z.1) hGm hηm hv hWi
      (by rw [heq]; exact hV) hH.le (Eventually.of_forall fun z => hηgrad z.1) hμ'
    rw [heq] at hFb
    refine ⟨hF,hFb.trans ?_⟩
    have hW₀ := integral_nonneg_of_ae (hv.mono fun z hz =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg (G z)) p.val)
        (Real.rpow_nonneg (zero_le_one.trans hz) (-1-e)))
    have hV₀ := integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hnonV)
    have hP₀ : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
    have hP₁ : 0 ≤ 1/p.val := by positivity
    have hF₀ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hW₀ hWB hP₀) (mul_nonneg hΛ.le hH.le)
    have hF₁ := Real.rpow_le_rpow hV₀ hVb hP₁
    exact (mul_le_mul hF₀ hF₁ (Real.rpow_nonneg hV₀ _)
      (mul_nonneg (mul_nonneg hΛ.le hH.le) (Real.rpow_nonneg hC.le _))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hF (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : |∫ z in spaceTimeCylinder D 0 t, F z| ≤ K :=
    (hFlux _ (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2.le)) le_rfl)).2
  have hVm := hu.1.rawEnergy.1.mono_measure (Measure.restrict_mono (hsub.trans hsub') le_rfl)
  have hUi : Integrable (fun z => (u z)^q) μ := by
    refine hV.mono' (hVm.aemeasurable.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hnon] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz _)]
    exact Real.rpow_le_rpow hz (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hq.le)
  have hUb : (∫ z in Q, (u z)^q) ≤ C := by
    refine (integral_mono_ae hUi hV ?_).trans hVb
    filter_upwards [hnon] with z hz
    exact Real.rpow_le_rpow hz (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hq.le)
  refine ⟨(hFlux μ le_rfl).1,hF,hUb,?_⟩
  intro U' hQ hu' M₀ hBottom
  have hmass := cold_mass_ae_lower_of_averaged_trace (ν := ν) (Λ := Λ) hu' hDo hDb
    (show (0:ℝ)<1 by norm_num) hQ hη hcη hsη (fun x => (hη01 x).1) (by simpa only [zero_add] using hBottom)
  have hQprod : μ = (spatialMeasure D).prod (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Measure.prod_restrict _ _).symm
  have hnon' := Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (hQprod ▸ hnon)
  have hI : Integrable u μ := by
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (hDb.prod (Metric.isBounded_Ioo (0 : ℝ) 1)).measure_lt_top.ne
    exact (memLp_of_bounded (a := 0) (b := M) hM' hVm (1 : ℝ≥0∞)).integrable le_rfl
  have hS := (hQprod ▸ hI).prod_left_ae
  filter_upwards [hmass, hnon', hS, ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo]
    with t ht ht₀ htI htR
  have hηm' : MemLp η ⊤ (spatialMeasure D) := hη.continuous.memLp_of_hasCompactSupport hcη
  have hcut : (∫ x in D, u (x,t)*η x) ≤ ∫ x in D, u (x,t) := by
    apply integral_mono_ae (htI.mul_of_top_left hηm') htI
    filter_upwards [ht₀] with x hx
    exact mul_le_of_le_one_right hx (hη01 x).2
  exact (sub_le_sub_left ((le_abs_self _).trans (hF t htR)) M₀).trans (ht.trans hcut)

open Regularity.Internal.LocalEnergy.Degenerate
  (IsL2LebesgueSlice ae_original_l2_lebesgue_slices)
open Harnack (cold_ae_value_good_times)

private theorem exists_cold_density_fraction {q K C V : ℝ}
    (hq : 1 < q) (hK : 0 < K) (hC : 0 < C) (hV : 0 < V) :
    ∃ δ : ℝ, δ ∈ Ioo 0 1 ∧
      ∀ m : ℝ, 0 ≤ m → K/2 ≤ C^(1/q) * m^(1-1/q) → δ * V < m := by
  have hq0 := zero_lt_one.trans hq
  let α := 1 - 1/q
  have hα : 0 < α := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  have hCq : 0 < C^(1/q) := Real.rpow_pos_of_pos hC _
  let ρ := ((K/2)/C^(1/q))^(1/α)
  have hBase : 0 < (K/2)/C^(1/q) := div_pos (by positivity) hCq
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hBase _
  let δ := min (1/2) (ρ/(2*V))
  refine ⟨δ, ⟨lt_min (by norm_num) (div_pos hρ (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro m hm hHolder
  have hDiv : (K/2)/C^(1/q) ≤ m^α := (div_le_iff₀ hCq).mpr (by
    rw [mul_comm]; exact hHolder)
  have hρm := Real.rpow_le_rpow hBase.le hDiv (one_div_nonneg.mpr hα.le)
  have hInv : α * (1/α) = 1 := by field_simp
  rw [← Real.rpow_mul hm, hInv, Real.rpow_one] at hρm
  have hδV : δ*V ≤ ρ/2 := by
    calc
      _ ≤ (ρ/(2*V))*V := mul_le_mul_of_nonneg_right (min_le_right _ _) hV.le
      _ = _ := by field_simp
  exact (hδV.trans_lt (by linarith only [hρ])).trans_le hρm

/-- Positive excess of the mean slice density gives one time from any
prescribed conull good set. This is the final Fubini step of MassAndSlice. (`eq:weak-harnack`). -/
private theorem exists_good_donor_of_integrated_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {m : X → ℝ} {a : ℝ} {P : X → Prop}
    (hm : Integrable m μ) (hP : ∀ᵐ t ∂μ, P t)
    (hMass : a * (μ univ).toReal < ∫ t, m t ∂μ) :
    ∃ t, P t ∧ a < m t := by
  by_contra! h
  have ha : m ≤ᵐ[μ] (fun _ => a) := hP.mono h
  have hle := integral_mono_ae hm (integrable_const a) ha
  have heq : (∫ _ : X, a ∂μ) = a * (μ univ).toReal := by
    simp [Measure.real, smul_eq_mul, mul_comm]
  exact hMass.not_ge (hle.trans_eq heq)

/-- A strict product-density bound for a null-measurable subset of a finite spatial carrier times a
finite measurable time window gives a slice with the strict density bound satisfying the
prescribed almost-everywhere condition. -/
private theorem exists_good_donor_of_product_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {B : Set X} {I : Set ℝ} (hB : μ B ≠ (⊤ : ℝ≥0∞))
    (hI : MeasurableSet I) (hIfin : volume I ≠ (⊤ : ℝ≥0∞)) {E : Set (X × ℝ)}
    (hE : NullMeasurableSet E (μ.prod volume)) (hSub : E ⊆ B ×ˢ I)
    {δ : ℝ} (hδ : 0 ≤ δ) {GoodTime : ℝ → Prop}
    (hGood : ∀ᵐ t ∂volume.restrict I, GoodTime t)
    (hMass : δ * (μ B).toReal * (volume I).toReal < ((μ.prod volume) E).toReal) :
    ∃ t ∈ I, GoodTime t ∧ ENNReal.ofReal δ * μ B < μ {x | (x,t) ∈ E} := by
  let m := fun t : ℝ => (μ {x | (x,t) ∈ E}).toReal
  obtain ⟨_, hm, hF⟩ :=
    Regularity.Internal.LocalEnergy.Hot.finite_slice_mass_real_fubini μ E hE B hB
      (hSub.trans (Set.prod_mono subset_rfl (subset_univ I))) I hI hIfin
  have heq : E ∩ (univ ×ˢ I) = E :=
    Set.inter_eq_left.mpr (hSub.trans (Set.prod_mono (subset_univ B) subset_rfl))
  rw [heq] at hF
  let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hIfin
  have hGood' := hGood.and (ae_restrict_mem (μ := volume) hI)
  obtain ⟨t, ⟨htGood, htI⟩, ht⟩ := exists_good_donor_of_integrated_density
    (volume.restrict I) hm hGood' (a := δ*(μ B).toReal) (by
      rw [Measure.restrict_apply_univ, hF]
      exact hMass)
  have htFin : μ {x | (x,t) ∈ E} ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hB (measure_mono (fun x hx => (hSub hx).1))
  refine ⟨t, htI, htGood, ?_⟩
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) htFin).mp
  simpa only [m, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ] using ht

private theorem superlevel_measure_of_mass_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {u : X → ℝ} {K N C q : ℝ} (hq : 1 < q)
    (hu : MemLp u (ENNReal.ofReal q) μ) (hu0 : ∀ᵐ z ∂μ, 0 ≤ u z)
    (hN0 : 0 ≤ N) (hMass : K ≤ ∫ z, u z ∂μ) (hN : N * (μ univ).toReal = K/2)
    (hMoment : (∫ z, (u z)^q ∂μ) ≤ C) :
    K/2 ≤ C^(1/q) * (μ {z | N < u z}).toReal^(1-1/q) := by
  let E := {z | N < u z}
  let μE := μ.restrict E
  let r := 1/(1-1/q)
  let : IsFiniteMeasure μE := isFiniteMeasure_restrict.mpr (measure_ne_top μ E)
  have hE : NullMeasurableSet E μ :=
    hu.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hinv : 0 < 1 / q := one_div_pos.mpr hq0
  have hinv₁ : 1 / q < 1 := (div_lt_one hq0).mpr hq
  have hconj : q.HolderConjugate r := by
    simpa only [r, one_div, inv_inv] using Real.HolderConjugate.inv_one_sub_inv hinv hinv₁
  have hInt : Integrable u μ := hu.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have hIE : Integrable (E.indicator u) μ :=
    hInt.indicator₀ hE
  have hLe : (∫ z, u z ∂μ) ≤ ∫ z, N + E.indicator u z ∂μ := by
    apply integral_mono_ae hInt ((integrable_const N).add hIE)
    filter_upwards with z
    by_cases hz : N < u z
    · simp [E, hz, hN0]
    · simpa [E, hz] using le_of_not_gt hz
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μE) hconj
    (ae_mono Measure.restrict_le_self hu0) (Eventually.of_forall fun _ => zero_le_one)
    (hu.mono_measure Measure.restrict_le_self) (memLp_const (1 : ℝ))
  have hPower : Integrable (fun z => (u z)^q) μ := by
    have hi := hu.norm_rpow ((ENNReal.ofReal_pos.mpr hq0).ne') ENNReal.ofReal_ne_top
    have hi' := memLp_one_iff_integrable.mp (by simpa only [ENNReal.toReal_ofReal hq0.le] using hi)
    apply hi'.congr
    filter_upwards [hu0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hPowerNonneg : 0 ≤ᵐ[μ] (fun z => (u z)^q) :=
    hu0.mono fun _ hz => Real.rpow_nonneg hz _
  have hPowE : (∫ z, (u z)^q ∂μE) ≤ C :=
    (integral_mono_measure Measure.restrict_le_self hPowerNonneg hPower).trans hMoment
  have hPow0 : 0 ≤ ∫ z, (u z)^q ∂μE :=
    integral_nonneg_of_ae (ae_mono Measure.restrict_le_self hPowerNonneg)
  have hInv : 1/r = 1-1/q := by
    dsimp only [r]
    rw [one_div_div, div_one]
  simp only [mul_one, Real.one_rpow, integral_const, Measure.real, smul_eq_mul, hInv] at hm
  rw [show μE univ = μ E from Measure.restrict_apply_univ E] at hm
  rw [integral_add (integrable_const N) hIE, integral_const, Measure.real, smul_eq_mul,
    mul_comm (μ univ).toReal N, hN, integral_indicator₀ hE] at hLe
  have hh : K/2 ≤ ∫ z, u z ∂μE := by linarith only [hMass, hLe]
  exact hh.trans (hm.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hPow0 hPowE hinv.le) (Real.rpow_nonneg ENNReal.toReal_nonneg _)))

/-- For a weak supersolution bounded and nonnegative on the tested cylinder, the L^q cold moment
bound with q > 1 and the almost-everywhere mass lower bound give a slice with a positive
superlevel fraction, both one-sided L² traces, and the prescribed almost-everywhere time
condition. -/
private theorem exists_raw_cold_donor_of_mass_moment {n : ℕ} (p : Exponent) {K C q : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hq : 1 < q) :
    let D := quantitativePhysicalBall (0 : Space n) (5/4)
    let N := K / (2 * (volume D).toReal)
    let Q := spaceTimeCylinder D 0 1
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ {A : StructureOperator n} {u : Space n × ℝ → ℝ}
      {G : Space n × ℝ → HilbertVec n},
      let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 ((2:ℝ)^p.val)
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M) →
      MemLp u (ENNReal.ofReal q) (volume.restrict Q) →
      (∫ z in Q, (u z)^q) ≤ C →
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), K ≤ ∫ x in D, u (x,t)) →
      ∀ Good : ℝ → Prop, (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Good t) →
      ∃ t ∈ Ioo (0 : ℝ) 1, Good t ∧ Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
        IsL2LebesgueSlice D u t 1 ∧ IsL2LebesgueSlice D u t (-1) ∧
        ENNReal.ofReal δ * volume D ≤ volume {x ∈ D | N < u (x,t)} := by
  intro D N Q
  let I := Ioo (0 : ℝ) 1
  let μ := volume.restrict Q
  have hDb := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) (5/4)
  have hDfin : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hDo := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) (5/4)
  have hDpos : 0 < volume D := by
    simpa only [D, FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (n := n) (by norm_num : (0 : ℝ) < 5/4)
  have hDV := ENNReal.toReal_pos hDpos.ne' hDfin
  have hN0 : 0 ≤ N := by dsimp only [N]; positivity
  obtain ⟨δ, hδ, hselect⟩ := exists_cold_density_fraction hq hK hC hDV
  refine ⟨δ, hδ, ?_⟩
  intro A u G U hu hBounds huLp hmoment hmass Good hGood
  have hTop : (1 : ℝ) < (2 : ℝ)^p.val := by
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2) p.pos
  obtain ⟨M, hM⟩ := hBounds
  have hnon : ∀ᵐ z ∂μ, 0 ≤ u z := hM.mono fun _ hz => hz.1
  have hQm : MeasurableSet Q := hDo.measurableSet.prod measurableSet_Ioo
  have hμ : μ = (volume.restrict D).prod (volume.restrict I) :=
    (Measure.prod_restrict D I).symm
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hDb.prod (Metric.isBounded_Ioo _ _)).measure_lt_top.ne
  have hI : volume I = 1 := by simp [I, Real.volume_Ioo]
  have hV : μ univ = volume D := by
    rw [hμ, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      hI, mul_one]
  have hint : Integrable u μ := huLp.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have hmass' : K ≤ ∫ z, u z ∂μ := by
    have hint' := hμ ▸ hint
    rw [hμ, integral_prod_symm u hint']
    simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, hI, ENNReal.toReal_one, one_smul] using
      (integral_mono_ae (integrable_const K) hint'.integral_prod_right hmass)
  have hN : N * (μ univ).toReal = K/2 := by rw [hV]; dsimp only [N]; field_simp
  have hH := superlevel_measure_of_mass_moment μ hq huLp hnon hN0 hmass' hN hmoment
  let E := Q ∩ {z | N < u z}
  have hEm : NullMeasurableSet E volume :=
    by
      change NullMeasurableSet (Q ∩ {z | N < u z}) volume
      rw [inter_comm]
      exact (nullMeasurableSet_restrict hQm.nullMeasurableSet).mp
        (huLp.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
  have hMeasure : μ {z | N < u z} = volume E := by
    rw [Measure.restrict_apply' hQm, inter_comm]
  rw [hMeasure] at hH
  have hlower := hselect ((volume E).toReal) ENNReal.toReal_nonneg hH
  have hlp₂ : MemLp u 2 (cylinderMeasure D 0 1) := by
    rw [show cylinderMeasure D 0 1 = μ from Measure.prod_restrict _ _]
    exact memLp_of_bounded (a := 0) (b := M) hM huLp.aestronglyMeasurable 2
  have hgood := (cold_ae_value_good_times hu.1.rawEnergy
      (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hTop.le))).and
    (ae_original_l2_lebesgue_slices D hDfin 0 1 u hlp₂)
  obtain ⟨t, ht, hgood, hd⟩ := exists_good_donor_of_product_density volume (I := I) hDfin measurableSet_Ioo
    measure_Ioo_lt_top.ne (by simpa only [← Measure.volume_eq_prod] using hEm)
    (show E ⊆ D ×ˢ I from inter_subset_left) hδ.1.le (hGood.and hgood)
    (by simpa only [hI, ENNReal.toReal_one, mul_one, ← Measure.volume_eq_prod] using hlower)
  refine ⟨t, ht, hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2, ?_⟩
  exact hd.le.trans (measure_mono fun _ hx => ⟨hx.1.1, hx.2⟩)

set_option maxHeartbeats 600000 in
/-- In dimension at least two and for p > 2, the cold-tail bound and sufficient initial cutoff mass
for the nonnegative structural weak supersolution yield a time slice with a positive superlevel
fraction, both averaged L² traces, and the prescribed almost-everywhere time condition. -/
private theorem raw_cold_donor_at {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ σ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hσ : 0 < σ) :
    ∃ (K δ : ℝ) (η : Space n → ℝ), 0 < K ∧ δ ∈ Ioo 0 1 ∧
      let D := quantitativePhysicalBall (0 : Space n) (5/4)
      let N := K / (2 * (volume D).toReal)
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ D ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ quantitativePhysicalBall (0 : Space n) 1, η x = 1) ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let T := (2 : ℝ)^p.val
        let U := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 T
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∃ M, ∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
        coldTail p.val σ u →
        ∀ {U' : Set (Space n × ℝ)}, closure D ×ˢ Icc (0 : ℝ) 1 ⊆ U' →
          _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U' u G →
          ∀ M₀ : ℝ, 2*K ≤ M₀ →
            Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ a in Ioo 0 h,
              ENNReal.ofReal |(∫ x in D, u (x,a) * η x)-M₀|) (𝓝[>] 0) (𝓝 0) →
            ∀ Good : ℝ → Prop, (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Good t) →
      ∃ t ∈ Ioo (0 : ℝ) 1, Good t ∧ Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧
              IsL2LebesgueSlice D u t 1 ∧ IsL2LebesgueSlice D u t (-1) ∧
              ENNReal.ofReal δ * volume D ≤ volume {x ∈ D | N < u (x,t)} := by
  obtain ⟨C,K,η,hC,hK,hη,hcη,hsη,hη01,hη1,hMass⟩ := raw_cold_mass_at hn p hp hν hΛ hσ
  let q := p.val-1+p.val/(2*n)
  obtain ⟨_,_,hq,_,_⟩ := cold_factor_exponents n hn p hp
  change 1 < q at hq
  obtain ⟨δ,hδ,hDonor⟩ := exists_raw_cold_donor_of_mass_moment p hK hC hq
  refine ⟨K,δ,η,hK,hδ,hη,hcη,hsη,hη01,hη1,?_⟩
  intro A _ u G T U hu hvr ht U' hQ hu' M₀ hM₀ hBottom Good hGood
  obtain ⟨_,_,hUb,hM⟩ := hMass A u G hu hvr ht
  let D := quantitativePhysicalBall (0 : Space n) (5/4)
  let Q := spaceTimeCylinder D 0 1
  let μ := volume.restrict Q
  have hTop : (1:ℝ) < T := by
    simpa only [T, Real.one_rpow] using
      Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2) p.pos
  have hsub : Q ⊆ U := Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
    (Ioo_subset_Ioo_right hTop.le)
  have hsub' : μ ≤ volume.restrict U := Measure.restrict_mono hsub le_rfl
  obtain ⟨M,hM'⟩ := hvr
  have hRange : ∀ᵐ z ∂μ, 0 ≤ u z ∧ u z ≤ M := ae_mono hsub' hM'
  have hDb := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) (5/4)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hDb.prod (Metric.isBounded_Ioo (0 : ℝ) 1)).measure_lt_top.ne
  have huLp : MemLp u (ENNReal.ofReal q) μ :=
    memLp_of_bounded (a := 0) (b := M) hRange (hu.1.rawEnergy.1.mono_measure hsub') _
  have hmass : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), K ≤ ∫ x in D, u (x,t) := by
    filter_upwards [hM hQ hu' M₀ hBottom] with t ht
    exact (by linarith only [hM₀] : K ≤ M₀-K).trans ht
  exact hDonor hu ⟨M,hRange⟩ huLp hUb hmass Good hGood

set_option maxHeartbeats 2400000 in
/-- The structural hot and cold alternatives yield a common forward floor
after a fixed normalized initial mass threshold. -/
private theorem exists_raw_normalized_harnack_floor {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ B H f : ℝ, 0 < B ∧ 0 < H ∧ 0 < f ∧
      ∀ {A : StructureOperator n} [IsPStructure p ν Λ A]
        {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
        (quantitativePhysicalBall (0 : Space n) 8 ×ˢ Ioo 0 H) ⊆ U →
        (closure (quantitativePhysicalBall (0 : Space n) 6) ×ˢ Icc 0 H) ⊆ U →
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∃ M, ∀ᵐ z ∂volume.restrict U, 0 ≤ u z ∧ u z ≤ M) →
        IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) 6) u 0 1 →
        (∀ᵐ x ∂volume.restrict (quantitativePhysicalBall (0 : Space n) 6), 0 ≤ u (x,0)) →
        B ≤ ∫ x in quantitativePhysicalBall (0 : Space n) 1, u (x,0) →
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4)
          (H/2) H), f ≤ u z := by
  obtain ⟨α,hα,hHot⟩ := exists_raw_hot_terminal_donor hn p hp hν hΛ
  obtain ⟨loss,cap,Kd,δd,hω,hcap,hKd,hδd,hDyadic⟩ :=
    exists_raw_dyadic_expansion hn p hp hν hΛ hα.1 hα.2.le
  let r := min cap (1/(25*(n:ℝ)))
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := lt_min hcap (by positivity)
  have hrCap : r ≤ cap := min_le_left _ _
  have hrroom : 25*(n:ℝ)*r ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right cap (1/(25*(n:ℝ)))) (by positivity : 0 ≤ 25*(n:ℝ))
    have he : 25*(n:ℝ)*(1/(25*(n:ℝ))) = 1 := by field_simp
    rwa [he] at hh
  have hr₁ : r ≤ 1 := by
    have hp := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 25*(n:ℝ) by
      have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith only [hh]) hr.le
    simpa only [one_mul] using hp.trans hrroom
  obtain ⟨σ,a,Hh,hσ,ha,hHh,hHotStep⟩ := hHot loss r hω hr
  obtain ⟨Kc,δc,η,hKc,hδc,hη,hηcmp,hηsupp,hη01,hηone,hColdDonor⟩ :=
    raw_cold_donor_at hn p hp hν hΛ hσ
  let F := quantitativePhysicalBall (0 : Space n) 6
  let D := quantitativePhysicalBall (0 : Space n) (5/4)
  have hDfin : volume D ≠ ⊤ :=
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).measure_lt_top.ne
  have hDpos : 0 < volume D := by
    simpa only [D,FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (n := n) (by norm_num : (0:ℝ)<5/4)
  let N := Kc/(2*(volume D).toReal)
  have hN : 0 < N := div_pos hKc (mul_pos (by norm_num) (ENNReal.toReal_pos hDpos.ne' hDfin))
  let m := min a N
  have hm : 0 < m := lt_min ha hN
  let α' := min α δc
  have hα' : 0 < α' := lt_min hα.1 hδc.1
  obtain ⟨δ,hδ,hLocalize⟩ := exists_raw_localized_donor (n := n) hr hr₁ hα'
  obtain ⟨Bℓ,γ,hBℓ,hγ,hExp⟩ := exists_raw_physical_hot_expansion hn p hp hν hΛ hδ.1 hδ.2.le
  obtain ⟨Kw,β,hKw,hβ,hWalk⟩ := exists_raw_synchronized_floor_walk hn p hp hν hΛ hr hrroom
  obtain ⟨κ,hκ,hPersist⟩ := exists_forward_floor_of_buffered_product_floor hn p hp hν hΛ
  let S := (2:ℝ)^p.val
  have hS : 1 < S := by dsimp only [S]; exact Real.one_lt_rpow (by norm_num) p.pos
  let Tℓ := Bℓ*m^(2-p.val)*r^p.val
  have hTℓ : 0 < Tℓ := by dsimp only [Tℓ]; positivity
  let Td := Kd*a^(2-p.val)
  have hTd : 0 < Td := by dsimp only [Td]; positivity
  let m₀ := min (δd*a) (γ*m)
  have hm₀ : 0 < m₀ := lt_min (mul_pos hδd ha) (mul_pos hγ.1 hm)
  let Tw := Kw*m₀^(2-p.val)
  have hTw : 0 < Tw := by dsimp only [Tw]; positivity
  let H := 2*(S+Hh+Tℓ+Td+Tw+1)
  have hH : 0 < H := by dsimp only [H]; linarith only [hS,hHh,hTℓ,hTd,hTw]
  let f := min (β*m₀) ((κ/H)^(1/(p.val-2)))
  have hf : 0 < f := lt_min (mul_pos hβ hm₀) (Real.rpow_pos_of_pos (div_pos hκ hH) _)
  have hClock : H ≤ κ*f^(2-p.val) := by
    have hbase := Real.rpow_pos_of_pos (div_pos hκ hH) (1/(p.val-2))
    have hh := Real.rpow_le_rpow_of_nonpos hf (min_le_right (β*m₀) _) (by linarith only [hp] : 2-p.val ≤ 0)
    have hPow : ((κ/H)^(1/(p.val-2)))^(2-p.val) = H/κ := by
      rw [← Real.rpow_mul (div_nonneg hκ.le hH.le)]
      have he : 1/(p.val-2)*(2-p.val) = -1 := by
        field_simp [ne_of_gt (sub_pos.mpr hp)]
        ring
      rw [he, Real.rpow_neg_one, inv_div]
    rw [hPow] at hh
    exact (by field_simp : κ*(H/κ) = H) ▸ mul_le_mul_of_nonneg_left hh hκ.le
  refine ⟨2*Kc,H,f,by positivity,hH,hf,?_⟩
  intro A hA U u G hroom hbuf hu hbounded htrace hnon₀ hMass
  obtain ⟨M,hM⟩ := hbounded
  have hnon := hM.mono fun _ hz => hz.1
  let J := Ioo (0:ℝ) H
  have hFopen := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) 6
  have hFbd := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall (0 : Space n) 6
  have hFfin : volume F ≠ ⊤ := hFbd.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_restrict.mpr hFfin
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (Equation.LocalEnergy.Weak.cylinderMeasure F 0 H) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict F).prod (volume.restrict J)))
  have hLp := hu.1.rawEnergy.2.2 F hFopen hFbd.isCompact_closure 0 H hH hbuf
  have hInt : Integrable u ((volume.restrict F).prod (volume.restrict J)) :=
    hLp.value_memLp.integrable p.q_one_lt.le
  have hpq : (2:ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  let Good := fun τ => IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) 4) u τ 1
  have hGood : ∀ᵐ τ ∂volume.restrict J, Good τ :=
    (ae_original_l2_lebesgue_slices F hFfin 0 H u
      (hLp.value_memLp.mono_exponent hpq)).mono fun _ ht =>
      ht.1.mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
  have hSH : S < H := by dsimp only [H]; linarith only [hS,hHh,hTℓ,hTd,hTw]
  let stage := S+Hh+Td+Tℓ
  have hstage : stage+Tw ≤ H/2 := by dsimp only [stage,H]; linarith
  have hStageFloor :
      ∃ (y : Space n) (b c : ℝ), y ∈ quantitativePhysicalBall (0 : Space n) 3 ∧
        0 ≤ b ∧ b < c ∧ c ≤ stage ∧
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y r) b c),
          m₀ ≤ u z := by
    have hFixed {y : Space n} {t : ℝ} (hy : y ∈ quantitativePhysicalBall (0 : Space n) 3)
        (ht : t ∈ Ioo (0:ℝ) (S+Hh)) (htGood : Good t)
        (hden : ENNReal.ofReal δ*volume (quantitativePhysicalBall y r) ≤
          volume {x ∈ quantitativePhysicalBall y r | m ≤ u (x,t)}) :
        ∃ (b c : ℝ), 0 ≤ b ∧ b < c ∧ c ≤ stage ∧
          ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y r) b c),
            m₀ ≤ u z := by
      have hEnd : t+Tℓ ≤ H := by dsimp only [H]; linarith only [ht.2,hS,hHh,hTℓ,hTd,hTw]
      have hSpace : quantitativePhysicalBall y (25*(n:ℝ)*r) ⊆ F :=
        (ball_of_mem_ball_subset hy).trans
          (Propagation.quantitativePhysicalBall_mono _ (by linarith only [hrroom]))
      have hRoom : (quantitativePhysicalBall y (25*(n:ℝ)*r) ×ˢ Icc t (t+Tℓ)) ⊆ U :=
        (Set.prod_mono (hSpace.trans subset_closure) (Icc_subset_Icc ht.1.le hEnd)).trans hbuf
      let L := Continuity.cube (3*r/2) y
      have hL₄ : L ⊆ quantitativePhysicalBall (0 : Space n) 4 := by
        have hSpace₄ := (ball_of_mem_ball_subset hy).trans
          (Propagation.quantitativePhysicalBall_mono _ (by linarith only [hrroom] :
            3+25*(n:ℝ)*r ≤ 4))
        apply subset_trans _ hSpace₄
        apply subset_trans _ (cube_room_subset_physical (by omega) y hr)
        apply subset_trans _ subset_closure
        dsimp only [L]
        rw [cube_eq_ball (by omega) y (by positivity),cube_eq_ball (by omega) y (by positivity)]
        exact Metric.ball_subset_ball (by linarith only [hr])
      have hLF : L ⊆ F := hL₄.trans (Propagation.quantitativePhysicalBall_mono _ (by norm_num))
      have hLfin : volume L ≠ ⊤ := ne_top_of_le_ne_top hFfin (measure_mono hLF)
      have hLI : Integrable u ((volume.restrict L).prod (volume.restrict (Ioo t H))) :=
        hInt.mono_measure (Measure.prod_mono (Measure.restrict_mono hLF le_rfl)
          (Measure.restrict_mono (Ioo_subset_Ioo_left ht.1.le) le_rfl))
      have hRight := (right_trace_and_weighted_mass_of_l2 hLfin (by linarith only [hEnd,hTℓ])
        hLI (htGood.mono hL₄) 0 aestronglyMeasurable_const (by simp)).1
      have hfloor := hExp (y := y) (s := t) (M := m) (r := r) hm hr hRoom hu hnon hRight hden
      refine ⟨t+Tℓ/2,t+Tℓ,by linarith only [ht.1,hTℓ],by linarith only [hTℓ],
        by dsimp only [stage]; linarith only [ht.2,hTd],?_⟩
      have hf' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y r)
          (t+Tℓ/2) (t+Tℓ)), γ*m ≤ u z :=
        ae_mono (Measure.restrict_mono (Set.prod_mono (Propagation.quantitativePhysicalBall_mono _
          (by linarith only [hr] : r ≤ 3*r)) subset_rfl) le_rfl) hfloor
      exact hf'.mono fun _ hz => (min_le_right _ _).trans hz
    by_cases hCold : coldTail p.val σ u
    · let U₀ := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) 0 S
      have hU₀ : U₀ ⊆ U := (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hSH.le)).trans hroom
      have hD₆ : D ⊆ F := Propagation.quantitativePhysicalBall_mono _ (by norm_num)
      have hDto1 : closure D ×ˢ Icc (0:ℝ) 1 ⊆ U :=
        (Set.prod_mono (closure_mono hD₆) (Icc_subset_Icc_right (hS.le.trans hSH.le))).trans hbuf
      have hIntD : Integrable u ((volume.restrict D).prod (volume.restrict (Ioo (0:ℝ) H))) :=
        hInt.mono_measure (Measure.prod_mono (Measure.restrict_mono hD₆ le_rfl) le_rfl)
      have hBottom := (right_trace_and_weighted_mass_of_l2 hDfin hH hIntD (htrace.mono hD₆) η
        hη.continuous.aestronglyMeasurable (fun x => by
          rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2)).2
      simp only [zero_add] at hBottom
      have hDμ : volume.restrict D ≤ volume.restrict F := Measure.restrict_mono hD₆ le_rfl
      let v₀ := fun x : Space n => u (x,0)*η x
      let B₁ := quantitativePhysicalBall (0 : Space n) 1
      have hBD : B₁ ⊆ D := Propagation.quantitativePhysicalBall_mono _ (by norm_num)
      let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDfin
      have hv : IntegrableOn v₀ D := Integrable.mul_bdd
        (((htrace.mono hD₆).1).integrable (by norm_num)) hη.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => show ‖η x‖ ≤ 1 by
          rw [Real.norm_of_nonneg (hη01 x).1]; exact (hη01 x).2)
      have hnD : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,0) := ae_mono hDμ hnon₀
      have hv0 : 0 ≤ᵐ[volume.restrict D] v₀ := hnD.mono fun x hx =>
        mul_nonneg hx (hη01 x).1
      have hMassη : 2*Kc ≤ ∫ x in D, u (x,0)*η x := by
        refine hMass.trans ?_
        calc
          _ = ∫ x in B₁, v₀ x := setIntegral_congr_fun
            (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet
            (fun x hx => by dsimp only [v₀]; rw [hηone x hx,mul_one])
          _ ≤ _ := setIntegral_mono_set hv hv0 (Eventually.of_forall hBD)
      have hu₀ := hu.restrict
        ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo) hU₀
      obtain ⟨t,ht,htG,_hl,_hr,_hLeft,hden⟩ := hColdDonor A u G hu₀
        ⟨M,ae_mono (Measure.restrict_mono hU₀ le_rfl) hM⟩ hCold hDto1 hu
        _ hMassη hBottom Good
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (hS.le.trans hSH.le)) hGood)
      have hden' : ENNReal.ofReal α' * volume D ≤ volume (D ∩ {x | N < u (x,t)}) :=
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl).trans hden
      obtain ⟨y,hy,hsmall⟩ := hLocalize (R := 5/4) (by constructor <;> norm_num) _ hden'
      obtain ⟨b,c,hb,hbc,hcs,hf⟩ := hFixed hy ⟨ht.1,by linarith only [ht.2,hS,hHh]⟩ htG
        (hsmall.trans (measure_mono fun x hx => ⟨hx.1,(min_le_right a N).trans hx.2.le⟩))
      exact ⟨y,b,c,hy,hb,hbc,hcs,hf⟩
    · have hExists : ∃ k : ℝ, (8:ℝ)^(1/σ) ≤ k ∧ ∃ t ∈ Ioo (0:ℝ) S, Good t ∧
          ENNReal.ofReal (8*k^(-σ))*volume (quantitativePhysicalBall (0 : Space n) 2) <
            volume {x ∈ quantitativePhysicalBall (0 : Space n) 2 | 8*k^(1+σ) < u (x,t)} := by
        by_contra! hAbsent
        apply hCold
        intro k hk
        have hg := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hSH.le) hGood
        filter_upwards [hg,ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) S) measurableSet_Ioo]
          with t ht htI
        simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hAbsent k hk t htI ht
      obtain ⟨k,hk,t,ht,htG,hhot⟩ := hExists
      have hhEnd : t+Hh ≤ H := by dsimp only [H]; linarith only [ht.2,hS,hHh,hTd,hTℓ,hTw]
      have hHotRoom : (quantitativePhysicalBall (0 : Space n) 8 ×ˢ Ioo t (t+Hh)) ⊆ U :=
        (Set.prod_mono subset_rfl (Ioo_subset_Ioo ht.1.le hhEnd)).trans hroom
      have hHotBuf : (closure (quantitativePhysicalBall (0 : Space n) 4) ×ˢ Icc t (t+Hh)) ⊆ U :=
        (Set.prod_mono (closure_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num)))
          (Icc_subset_Icc ht.1.le hhEnd)).trans hbuf
      obtain ⟨y,d,τ,L,hτ,hd,hL,hτG,hden,hcase⟩ := hHotStep hk hHotRoom hHotBuf hu hnon
        (htG.mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num))) hhot
      have hτ' : τ ∈ Ioo (0:ℝ) (S+Hh) := ⟨ht.1.trans hτ.1, by linarith only [hτ.2,ht.2]⟩
      rcases hcase with ⟨rfl,rfl,haL⟩ | ⟨hy,hdcap,heff⟩
      · have hden' : ENNReal.ofReal α' * volume (quantitativePhysicalBall (0 : Space n) 2) ≤
            volume (quantitativePhysicalBall (0 : Space n) 2 ∩ {x | L < u (x,τ)}) :=
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl).trans hden
        obtain ⟨x,hx,hsmall⟩ := hLocalize (R := 2) (by constructor <;> norm_num) _ hden'
        obtain ⟨b,c,hb,hbc,hcs,hf⟩ := hFixed hx hτ' hτG
          (hsmall.trans (measure_mono fun x hx => ⟨hx.1,
            ((min_le_left a N).trans haL).trans hx.2.le⟩))
        exact ⟨x,b,c,hx,hb,hbc,hcs,hf⟩
      · have hDyEnd : τ+Td ≤ H := by dsimp only [H]; linarith only [hτ'.2,hS,hHh,hTd,hTℓ,hTw]
        have hDyBuf : (closure (quantitativePhysicalBall (0 : Space n) 4) ×ˢ Icc τ (τ+Td)) ⊆ U :=
          (Set.prod_mono (closure_mono (Propagation.quantitativePhysicalBall_mono _ (by norm_num)))
            (Icc_subset_Icc hτ'.1.le hDyEnd)).trans hbuf
        obtain ⟨b,c,hb,hbc,hc,hFloor⟩ := hDyadic hy ha hd (hdcap.trans hrCap) heff hDyBuf hu hnon hτG
          (hden.trans (measure_mono fun x hx => ⟨hx.1,hx.2.le⟩))
        refine ⟨y,b,c,hy,hτ'.1.le.trans hb,hbc,by dsimp only [stage]; linarith only [hc,hτ'.2,hTℓ],?_⟩
        have hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y r) b c),
            δd*a ≤ u z :=
          ae_mono (Measure.restrict_mono (Set.prod_mono (Propagation.quantitativePhysicalBall_mono _
            hrCap) subset_rfl) le_rfl) hFloor
        exact hf.mono fun _ hz => (min_le_left _ _).trans hz
  obtain ⟨y,b,c,hy,hb,hbc,hc,hFloor⟩ := hStageFloor
  have hWalkBuf : closure F ×ˢ Icc b (b+Tw) ⊆ U :=
    (Set.prod_mono subset_rfl (Icc_subset_Icc hb (by linarith only [hbc,hc,hstage,hH]))).trans hbuf
  obtain ⟨s',t',hs',hst,hTop,hWfloor⟩ := hWalk
    (Propagation.quantitativePhysicalBall_mono _ (by norm_num : (3:ℝ)≤5) hy)
    hm₀ hbc hWalkBuf hu hnon hFloor
  have hs₀ : 0 ≤ s' := hb.trans hs'
  have hsHalf : s' ≤ H/2 := by linarith only [hst,hTop,hbc,hc,hstage]
  have hWeakRoom : spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 8) s' H ⊆ U :=
    (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left hs₀)).trans hroom
  exact hPersist hf hst hsHalf (by linarith only [hH]) (by linarith only [hs₀,hClock])
    (hu.restrict ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo) hWeakRoom)
    (ae_mono (Measure.restrict_mono hWeakRoom le_rfl) hnon)
    (hWfloor.mono fun _ hz => (min_le_left _ _).trans hz)

private theorem harnack_short_time {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (x₀ : Space n) {R b T t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo b (b + T))
    (u : Space n × ℝ → ℝ)
    (hnon : ∀ᵐ z ∂volume.restrict
      (spaceTimeCylinder (quantitativePhysicalBall x₀ (8 * R)) b (b + T)), 0 ≤ u z) :
    let h := sliceAverage (quantitativePhysicalBall x₀ R) u t
    0 < h → b + T - t ≤ C₁ * R ^ p.val * h ^ (2 - p.val) →
    let θ := min (b + T - t) (C₁ * R ^ p.val * h ^ (2 - p.val))
    (h : EReal) ≤ (((C₁ * R ^ p.val / (b + T - t)) ^ (1 / (p.val - 2))) : ℝ) +
      (C₂ : EReal) * essInf (fun z => (u z : EReal))
        (volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (4 * R)) (t + θ / 2) (t + θ))) := by
  intro h hh hshort θ
  let S := b + T - t
  let P := C₁ * R ^ p.val
  have hS : 0 < S := sub_pos.mpr ht.2
  have hP : 0 < P := mul_pos hC₁ (Real.rpow_pos_of_pos hR _)
  have he : 0 < p.val-2 := sub_pos.mpr hp
  have hθ : θ = S := min_eq_left hshort
  have hsub : spaceTimeCylinder (quantitativePhysicalBall x₀ (4 * R)) (t + θ / 2) (t + θ) ⊆
      spaceTimeCylinder (quantitativePhysicalBall x₀ (8 * R)) b (b+T) := by
    refine Set.prod_mono (Propagation.quantitativePhysicalBall_mono _ (by linarith)) ?_
    intro z hz
    rw [hθ] at hz
    exact ⟨ht.1.trans ((lt_add_of_pos_right _ (half_pos hS)).trans hz.1),
      hz.2.trans_eq (by dsimp only [S]; ring)⟩
  have hnon' : ∀ᵐ z ∂volume.restrict
      (spaceTimeCylinder (quantitativePhysicalBall x₀ (4 * R)) (t + θ / 2) (t + θ)), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hnon
  have hi : (0 : EReal) ≤ essInf (fun z => (u z : EReal)) (volume.restrict
      (spaceTimeCylinder (quantitativePhysicalBall x₀ (4 * R)) (t + θ / 2) (t + θ))) :=
    le_essInf_of_ae_le 0 (hnon'.mono fun _ hz => EReal.coe_nonneg.mpr hz)
  have hpow : h ^ (p.val-2) ≤ P/S := by
    change S ≤ P * h^(2-p.val) at hshort
    rw [show 2-p.val = -(p.val-2) by ring, Real.rpow_neg hh.le, ← div_eq_mul_inv] at hshort
    exact (le_div_iff₀ hS).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hh _)).mp hshort)
  have hreal : h ≤ (P/S)^(1/(p.val-2)) := by
    have H := Real.rpow_le_rpow (Real.rpow_nonneg hh.le _) hpow (inv_nonneg.mpr he.le)
    rw [← Real.rpow_mul hh.le, mul_inv_cancel₀ he.ne', Real.rpow_one] at H
    simpa only [one_div] using H
  exact (EReal.coe_le_coe_iff.mpr hreal).trans
    (le_add_of_nonneg_right (EReal.mul_nonneg (EReal.coe_nonneg.mpr hC₂) hi))

open Equation.LocalEnergy.Scaling
open Equation.Internal.LocalEnergy.Scaling
open Regularity.Internal.LocalEnergy.Scaling (l2_lebesgue_slice_scaled)

/-- For p > 2, the nonnegative weak supersolution has a right L² Lebesgue slice and an
almost-everywhere nonnegative spatial slice at almost every time in the original interval,
before amplitude normalization. -/
private theorem ae_harnack_donor_trace {n : ℕ} {p : Exponent} (hp : 2 < p.val)
    {A : StructureOperator n} {x₀ : Space n} {R b T : ℝ} (hR : 0 < R)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A
      (spaceTimeCylinder (quantitativePhysicalBall x₀ (8*R)) b (b+T)) u G)
    (hnon : ∀ᵐ z ∂volume.restrict
      (spaceTimeCylinder (quantitativePhysicalBall x₀ (8*R)) b (b+T)), 0 ≤ u z) :
    ∀ᵐ t ∂volume.restrict (Ioo b (b+T)),
      IsL2LebesgueSlice (quantitativePhysicalBall x₀ (6*R)) u t 1 ∧
        ∀ᵐ x ∂volume.restrict (quantitativePhysicalBall x₀ (6*R)), 0 ≤ u (x,t) := by
  let D := quantitativePhysicalBall x₀ (6*R)
  let U := spaceTimeCylinder (quantitativePhysicalBall x₀ (8*R)) b (b+T)
  let I := {r : ℚ × ℚ // b < (r.1 : ℝ) ∧ (r.1 : ℝ) < r.2 ∧ (r.2 : ℝ) < b+T}
  let J (r : I) := Ioo (r.val.1 : ℝ) (r.val.2 : ℝ)
  let P (t : ℝ) := IsL2LebesgueSlice D u t 1 ∧ ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t)
  have ho : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _
  have hD : closure D ⊆ quantitativePhysicalBall x₀ (8*R) :=
    Propagation.closure_quantitativePhysicalBall_subset (by linarith only [hR])
  have hpq : (2:ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hinner (r : I) : ∀ᵐ t ∂volume.restrict (J r), P t := by
    have hQ : closure D ×ˢ Icc (r.val.1 : ℝ) (r.val.2 : ℝ) ⊆ U :=
      fun z hz => ⟨hD hz.1,r.property.1.trans_le hz.2.1,hz.2.2.trans_lt r.property.2.2⟩
    have hsub : spaceTimeCylinder D (r.val.1 : ℝ) (r.val.2 : ℝ) ⊆ U :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ
    have hnonProd : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (J r)), 0 ≤ u z := by
      rw [Measure.prod_restrict]
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hnon
    have hE := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure _ _ r.property.2.1 hQ
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (J r)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (Equation.LocalEnergy.Weak.cylinderMeasure D (r.val.1 : ℝ) (r.val.2 : ℝ)) :=
      inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (J r))))
    exact ((ae_original_l2_lebesgue_slices D hb.measure_lt_top.ne _ _ u
      (hE.value_memLp.mono_exponent hpq)).mono fun _ ht => ht.1).and
      (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hnonProd)
  have hcover : Ioo b (b+T) ⊆ ⋃ r, J r := by
    intro t ht
    obtain ⟨a,ha,hat⟩ := exists_rat_btwn ht.1
    obtain ⟨c,htc,hc⟩ := exists_rat_btwn ht.2
    exact mem_iUnion.mpr ⟨⟨(a,c),ha,hat.trans htc,hc⟩,hat,htc⟩
  have hall : ∀ᵐ t ∂volume, ∀ r, t ∈ J r → P t :=
    ae_all_iff.mpr fun r => (ae_restrict_iff' measurableSet_Ioo).mp (hinner r)
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hall] with t ht htI
  obtain ⟨r,hr⟩ := mem_iUnion.mp (hcover htI)
  exact ht r hr

set_option maxHeartbeats 1300000 in
/-- In dimension at least two and for p > 2, the weak Harnack estimate for bounded nonnegative
structural supersolutions on the buffered cylinder holds for almost every initial time with
positive spatial average. -/
private theorem exists_raw_bounded_kuusi {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (x₀ : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A
        (spaceTimeCylinder (quantitativePhysicalBall x₀ (8*R)) b (b+T)) u G →
      (∃ M, ∀ᵐ z ∂volume.restrict
        (spaceTimeCylinder (quantitativePhysicalBall x₀ (8*R)) b (b+T)), 0 ≤ u z ∧ u z ≤ M) →
      ∀ᵐ t ∂volume.restrict (Ioo b (b+T)),
        let h := sliceAverage (quantitativePhysicalBall x₀ R) u t
        0 < h →
        let θ := min (b+T-t) (C₁*R^p.val*h^(2-p.val))
        (h : EReal) ≤ (((C₁*R^p.val/(b+T-t))^(1/(p.val-2))) : ℝ) +
          (C₂ : EReal) * essInf (fun z => (u z : EReal))
            (volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (4*R))
              (t+θ/2) (t+θ))) := by
  obtain ⟨B,H,f,hB,hH,hf,hNorm⟩ := exists_raw_normalized_harnack_floor hn p hp hν hΛ
  let D₀ := quantitativePhysicalBall (0 : Space n) 1
  let V := (volume D₀).toReal
  have hV : 0 < V := by
    apply ENNReal.toReal_pos _ (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).measure_lt_top.ne
    have h := Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (n := n) (by norm_num : (0:ℝ)<1)
    simpa only [D₀,FunctionSpaces.Internal.quantitativePhysicalBall_zero] using h.ne'
  let a := V/B
  have ha : 0 < a := div_pos hV hB
  let C₁ := H*a^(2-p.val)
  let C₂ := (a*f)⁻¹
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro A hA x₀ R b T hR _ u G hu hbounded
  obtain ⟨M,hM⟩ := hbounded
  have hnon := hM.mono fun _ hz => hz.1
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo b (b+T)) measurableSet_Ioo,
    ae_harnack_donor_trace hp hR hu hnon] with t ht hTrace
  intro h hh θ
  by_cases hshort : b+T-t ≤ C₁*R^p.val*h^(2-p.val)
  · exact harnack_short_time p hp hC₁ hC₂.le x₀ hR ht u hnon hh hshort
  have hlong := lt_of_not_ge hshort
  have hθ : θ = C₁*R^p.val*h^(2-p.val) := min_eq_right hlong.le
  let q := a*h
  have hq : 0 < q := mul_pos ha hh
  let τ := q^(2-p.val)*R^p.val
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hθτ : θ = τ*H := by
    rw [hθ]
    dsimp only [τ,C₁,q]
    rw [Real.mul_rpow ha.le hh.le]
    ring
  have htop : t+τ*H < b+T := by rw [← hθτ,hθ]; linarith only [hlong]
  let U := spaceTimeCylinder (quantitativePhysicalBall x₀ (8*R)) b (b+T)
  let X := affineSpace x₀ R
  let Φ := affineSpaceTime x₀ t R τ
  let U₀ := Φ ⁻¹' U
  let A₀ := rescaledOperator p A (x₀,t) R q hR hq
  let w := scaledValue x₀ t R τ q u
  let W := scaledGradient x₀ t R τ q G
  let : IsPStructure p ν Λ A₀ := isPStructure_rescaledOperator p ν Λ A (x₀,t) R q hR hq
  have hw : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A₀ U₀ w W := by
    have h := (isWeakSupersolutionWith_rescaled_iff (p := p) (ν := ν) (Λ := Λ)
      (A := A) (f := 0) (x₀,t) hR hq).mpr hu
    dsimp only at h
    have hzero (c : ℝ) (hc : 0 < c) : positiveAffineSource (x₀,t) R q c 0 hR hq hc = 0 := by
      funext z
      simp [positiveAffineSource, affineSource]
    rw [hzero] at h
    exact h
  have hRange : ∃ M', ∀ᵐ z ∂volume.restrict U₀, 0 ≤ w z ∧ w z ≤ M' := by
    refine ⟨q⁻¹*M,?_⟩
    have h := (ae_affine_preimage_iff (x₀,t) hR hτ U
      (fun z => 0 ≤ u z ∧ u z ≤ M)).mpr hM
    exact h.mono fun z hz => ⟨mul_nonneg (inv_nonneg.mpr hq.le) hz.1,
      mul_le_mul_of_nonneg_left hz.2 (inv_nonneg.mpr hq.le)⟩
  have hBall (r : ℝ) : X ⁻¹' quantitativePhysicalBall x₀ (r*R) =
      quantitativePhysicalBall (0 : Space n) r := by
    simpa only [X,mul_comm R,FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      affineSpace_preimage_ball x₀ hR r
  have hroom : (quantitativePhysicalBall (0 : Space n) 8 ×ˢ Ioo 0 H) ⊆ U₀ := by
    intro z hz
    refine ⟨?_,?_,?_⟩
    · exact show z.1 ∈ X ⁻¹' quantitativePhysicalBall x₀ (8*R) by rw [hBall]; exact hz.1
    · change b < t+τ*z.2
      have hh := mul_pos hτ hz.2.1
      linarith only [hh,ht.1]
    · change t+τ*z.2 < b+T
      exact (add_lt_add_right (mul_lt_mul_of_pos_left hz.2.2 hτ) t).trans htop
  have hbuf : (closure (quantitativePhysicalBall (0 : Space n) 6) ×ˢ Icc 0 H) ⊆ U₀ := by
    have hX : X ⁻¹' closure (quantitativePhysicalBall x₀ (6*R)) =
        closure (quantitativePhysicalBall (0 : Space n) 6) := by
      have hh := (affineSpaceHomeomorph x₀ hR).isOpenMap.preimage_closure_eq_closure_preimage
        (affineSpaceHomeomorph x₀ hR).continuous (s := quantitativePhysicalBall x₀ (6*R))
      change X ⁻¹' closure (quantitativePhysicalBall x₀ (6*R)) =
        closure (X ⁻¹' quantitativePhysicalBall x₀ (6*R)) at hh
      rw [hh,hBall]
    intro z hz
    refine ⟨?_,?_,?_⟩
    · have hF : X z.1 ∈ closure (quantitativePhysicalBall x₀ (6*R)) :=
        show z.1 ∈ X ⁻¹' closure (quantitativePhysicalBall x₀ (6*R)) by rw [hX]; exact hz.1
      exact Propagation.closure_quantitativePhysicalBall_subset (by linarith only [hR]) hF
    · change b < t+τ*z.2
      have hh := mul_nonneg hτ.le hz.2.1
      linarith only [hh,ht.1]
    · change t+τ*z.2 < b+T
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hz.2.2 hτ.le) t).trans_lt htop
  have hTrace₀ : IsL2LebesgueSlice (quantitativePhysicalBall (0 : Space n) 6) w 0 1 := by
    have h := l2_lebesgue_slice_scaled x₀ t hR hτ q 0 1
      (quantitativePhysicalBall x₀ (6*R)) u (by simpa only [mul_zero,add_zero] using hTrace.1)
    rwa [show affineSpace x₀ R ⁻¹' quantitativePhysicalBall x₀ (6*R) =
      quantitativePhysicalBall (0 : Space n) 6 from hBall 6] at h
  have hn₀ : ∀ᵐ x ∂volume.restrict (quantitativePhysicalBall (0 : Space n) 6), 0 ≤ w (x,0) := by
    have h := (ae_affineSpace_iff x₀ hR (quantitativePhysicalBall x₀ (6*R))
      (fun x => 0 ≤ u (x,t))).mpr hTrace.2
    rw [show affineSpace x₀ R ⁻¹' quantitativePhysicalBall x₀ (6*R) =
      quantitativePhysicalBall (0 : Space n) 6 from hBall 6] at h
    filter_upwards [h] with x hx
    simpa only [w,scaledValue,affineSpaceTime,affineSpace,mul_zero,add_zero] using
      mul_nonneg (inv_nonneg.mpr hq.le) hx
  have hMass : B ≤ ∫ x in D₀, w (x,0) := by
    have he : V⁻¹ * (∫ x in D₀, w (x,0)) = q⁻¹*h := by
      simpa only [V,D₀,w,scaledValue,affineSpaceTime,affineSpace,mul_zero,add_zero,
        FunctionSpaces.Internal.quantitativePhysicalBall_zero,mul_one,h,sliceAverage] using
        spatial_average_affine_mul x₀ hR 1 q⁻¹ (fun x => u (x,t))
    have hq' : q⁻¹*h = V⁻¹*B := by dsimp only [q,a]; field_simp [hB.ne',hV.ne',hh.ne']
    rw [hq'] at he
    exact (mul_left_cancel₀ (inv_ne_zero hV.ne') he).ge
  have hFloor := hNorm hroom hbuf hw hRange hTrace₀ hn₀ hMass
  let Rec := spaceTimeCylinder (quantitativePhysicalBall x₀ (4*R)) (t+θ/2) (t+θ)
  have hRec : Φ ⁻¹' Rec = spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) (H/2) H := by
    simpa only [Φ,Rec,hθτ,mul_div_assoc,mul_comm R,
      FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      affineSpaceTime_preimage_cylinder x₀ t hR hτ 4 (H/2) H
  have hPhysical : ∀ᵐ z ∂volume.restrict Rec, q*f ≤ u z := by
    apply (ae_affine_preimage_iff (x₀,t) hR hτ Rec (fun z => q*f ≤ u z)).mp
    change ∀ᵐ z ∂volume.restrict (Φ ⁻¹' Rec), q*f ≤ u (Φ z)
    rw [hRec]
    exact hFloor.mono fun z hz => (le_inv_mul_iff₀ hq).mp hz
  have hInf : ((q*f : ℝ) : EReal) ≤ essInf (fun z => (u z : EReal)) (volume.restrict Rec) :=
    le_essInf_of_ae_le _ (hPhysical.mono fun _ hz => EReal.coe_le_coe_iff.mpr hz)
  have hhq : h = C₂*(q*f) := by
    dsimp only [C₂,q]
    rw [show (a*h)*f = (a*f)*h by ring,← mul_assoc,inv_mul_cancel₀ (mul_pos ha hf).ne',one_mul]
  have hmain : (h : EReal) ≤ (C₂ : EReal) * essInf (fun z => (u z : EReal)) (volume.restrict Rec) :=
    (show (h : EReal) = (C₂ : EReal)*((q*f : ℝ) : EReal) by exact_mod_cast hhq).le.trans
      (mul_le_mul_of_nonneg_left hInf (EReal.coe_nonneg.mpr hC₂.le))
  refine hmain.trans (le_add_of_nonneg_left ?_)
  exact EReal.coe_nonneg.mpr (Real.rpow_nonneg
    (div_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg hR.le _)) (sub_pos.mpr ht.2).le) _)

/-- Pass a weak Harnack estimate with fixed correction through a sequence of
moving open receivers, after forming a common exceptional set. -/
private theorem weak_harnack_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W : ℕ → Set X} {W₀ : Set X} (hW : ∀ i, MeasurableSet (W i))
    (hW₀ : MeasurableSet W₀) {u : X → ℝ} {v : ℕ → X → ℝ}
    (hv : ∀ i z, v i z ≤ u z) {m : ℕ → ℝ} {m₀ H C : ℝ} (hC : 0 < C)
    (hm : Tendsto m atTop (𝓝 m₀))
    (hineq : ∀ᶠ i in atTop,
      (m i : EReal) ≤ (H : EReal) + (C : EReal) *
        essInf (fun z => (v i z : EReal)) (μ.restrict (W i)))
    (hmem : ∀ z ∈ W₀, ∀ᶠ i in atTop, z ∈ W i) :
    (m₀ : EReal) ≤ (H : EReal) + (C : EReal) *
      essInf (fun z => (u z : EReal)) (μ.restrict W₀) := by
  have hall : ∀ᵐ z ∂μ, ∀ i, z ∈ W i →
      essInf (fun y => (v i y : EReal)) (μ.restrict (W i)) ≤ (v i z : EReal) := by
    refine ae_all_iff.mpr fun i => (ae_restrict_iff' (hW i)).mp ?_
    exact ae_essInf_le
  have hfloor : ∀ᵐ z ∂μ.restrict W₀, (m₀ - H) / C ≤ u z := by
    apply (ae_restrict_iff' hW₀).mpr
    filter_upwards [hall] with z hz hz₀
    rw [div_le_iff₀ hC, sub_le_iff_le_add, add_comm]
    apply le_of_tendsto hm
    filter_upwards [hineq, hmem z hz₀] with i hi hzi
    have hpoint : (m i : EReal) ≤ (H : EReal) + (C : EReal) * (u z : EReal) :=
      hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        ((hz i hzi).trans (EReal.coe_le_coe_iff.mpr (hv i z)))
        (EReal.coe_nonneg.mpr hC.le)) _)
    have hreal : m i ≤ H + C * u z := by exact_mod_cast hpoint
    simpa only [mul_comm C] using hreal
  have hInf : (((m₀ - H) / C : ℝ) : EReal) ≤
      essInf (fun z => (u z : EReal)) (μ.restrict W₀) :=
    le_essInf_of_ae_le _ (hfloor.mono fun _ hz => EReal.coe_le_coe_iff.mpr hz)
  have heq : H + C * ((m₀ - H) / C) = m₀ := by
    rw [mul_div_cancel₀ _ hC.ne']
    ring
  calc
    (m₀ : EReal) = (H : EReal) + (C : EReal) * (((m₀ - H) / C : ℝ) : EReal) := by
      exact_mod_cast heq.symm
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hInf (EReal.coe_nonneg.mpr hC.le)) _

/-- The nonnegative slice mean is the limit of its integer upper truncations. -/
private theorem tendsto_truncated_slice_average {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) (h0 : 0 ≤ᵐ[μ] f) (V : ℝ) :
    Tendsto (fun j : ℕ => V * ∫ x, min (f x) (j : ℝ) ∂μ) atTop
      (𝓝 (V * ∫ x, f x ∂μ)) := by
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Eventually.of_forall fun _ => ((continuous_id.min continuous_const).comp_aestronglyMeasurable hf.1)
  · apply Eventually.of_forall
    intro j
    filter_upwards [h0] with x hx
    rw [Real.norm_of_nonneg (le_min hx (Nat.cast_nonneg _)), Real.norm_of_nonneg hx]
    exact min_le_left _ _
  · exact hf.norm
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨j, hj⟩ := exists_nat_ge (f x)
    exact (eventually_ge_atTop j).mono (fun i hi => (min_eq_left (hj.trans (by exact_mod_cast hi))).symm)

/-- Strict membership in an open forward receiver persists under convergence
of its waiting clock. -/
private theorem eventually_mem_intrinsic_receiver {m : ℕ → ℝ} {M t S K e s : ℝ}
    (hm : Tendsto m atTop (𝓝 M)) (hM : 0 < M) :
    let θ := min S (K * M ^ e)
    t + θ / 2 < s → s < t + θ →
    ∀ᶠ i in atTop, t + min S (K * m i ^ e) / 2 < s ∧ s < t + min S (K * m i ^ e) := by
  intro θ hs htop
  have hp := (Real.continuousAt_rpow_const M e (Or.inl hM.ne')).tendsto.comp hm
  have hθ : Tendsto (fun i => min S (K * m i ^ e)) atTop (𝓝 θ) :=
    tendsto_const_nhds.min (hp.const_mul K)
  exact ((tendsto_const_nhds.add (hθ.div_const 2)).eventually (eventually_lt_nhds hs)).and
    ((tendsto_const_nhds.add hθ).eventually (eventually_gt_nhds htop))

/-- The measure-theoretic passage from bounded upper truncations to the original
a.e. statement preserves the time interval, geometry, and constants. -/
private theorem ae_weak_harnack_of_truncated_slices {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {μt : Measure ℝ} {μz : Measure (X × ℝ)}
    {D : Set X} (hD : MeasurableSet D)
    (u : X × ℝ → ℝ) (V K e C : ℝ) (hC : 0 < C) (S H : ℝ → ℝ)
    (hslice : ∀ᵐ t ∂μt, Integrable (fun x => u (x,t)) μ ∧ (∀ᵐ x ∂μ, 0 ≤ u (x,t)))
    (hbounded : ∀ j : ℕ, ∀ᵐ t ∂μt,
      let m := V * ∫ x, min (u (x,t)) (j : ℝ) ∂μ
      0 < m →
      let θ := min (S t) (K * m ^ e)
      (m : EReal) ≤ (H t : EReal) + (C : EReal) *
        essInf (fun z => (min (u z) (j : ℝ) : EReal))
          (μz.restrict (D ×ˢ Ioo (t + θ / 2) (t + θ)))) :
    ∀ᵐ t ∂μt,
      let m := V * ∫ x, u (x,t) ∂μ
      0 < m →
      let θ := min (S t) (K * m ^ e)
      (m : EReal) ≤ (H t : EReal) + (C : EReal) *
        essInf (fun z => (u z : EReal)) (μz.restrict (D ×ˢ Ioo (t + θ / 2) (t + θ))) := by
  filter_upwards [hslice, ae_all_iff.mpr hbounded] with t ht hb
  intro m hm θ
  let mSeq (j : ℕ) := V * ∫ x, min (u (x,t)) (j : ℝ) ∂μ
  let θSeq (j : ℕ) := min (S t) (K * mSeq j ^ e)
  have hlim : Tendsto mSeq atTop (𝓝 m) := tendsto_truncated_slice_average ht.1 ht.2 V
  have hpos : ∀ᶠ j in atTop, 0 < mSeq j := hlim.eventually (eventually_gt_nhds hm)
  apply weak_harnack_limit (W := fun j => D ×ˢ Ioo (t + θSeq j / 2) (t + θSeq j))
    (fun _ => hD.prod measurableSet_Ioo) (hD.prod measurableSet_Ioo)
    (v := fun j z => min (u z) (j : ℝ)) (fun _ _ => min_le_left _ _) hC hlim
  · exact hpos.mono (fun j hj => hb j hj)
  · intro z hz
    exact (eventually_mem_intrinsic_receiver (K := K) (S := S t) (e := e) hlim hm
      hz.2.1 hz.2.2).mono fun _ hj => ⟨hz.1, hj⟩

/-- Kuusi's weak Harnack estimate for the actual coefficient flux, at
almost every time of the original cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.kuusiWeakHarnack {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (x₀ : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A
        (spaceTimeCylinder (quantitativePhysicalBall x₀ (8 * R)) (b) (b + T)) u G →
      (∀ᵐ z ∂volume.restrict
        (spaceTimeCylinder (quantitativePhysicalBall x₀ (8 * R)) (b) (b + T)), 0 ≤ u z) →
      ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
        let h := sliceAverage (quantitativePhysicalBall x₀ R) u t
        0 < h →
        let θ := min (b + T - t) (C₁ * R ^ p.val * h ^ (2 - p.val))
        (h : EReal) ≤ (((C₁ * R ^ p.val / (b + T - t)) ^ (1 / (p.val - 2))) : ℝ) +
          (C₂ : EReal) * essInf (fun z => (u z : EReal))
            (volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (4 * R))
              (t + θ / 2) (t + θ))) := by
  by_cases h : 0 < ν ∧ 0 < Λ
  · obtain ⟨C₁,C₂,hC₁,hC₂,hBounded⟩ := exists_raw_bounded_kuusi hn p hp h.1 h.2
    refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
    intro A hA x₀ R b T hR hT u G hu hnon
    let U := spaceTimeCylinder (quantitativePhysicalBall x₀ (8*R)) b (b+T)
    let D := quantitativePhysicalBall x₀ R
    let D' := quantitativePhysicalBall x₀ (4*R)
    have hStruct : ∀ᵐ z ∂volume.restrict U, Continuous (A z) ∧ A z 0 = 0 ∧ ∀ ξ,
        ν * ‖ξ‖^p.val ≤ inner ℝ (A z ξ) ξ ∧ ‖A z ξ‖ ≤ Λ * ‖ξ‖^(p.val-1) := by
      apply ae_mono Measure.restrict_le_self
      filter_upwards [ae_field_properties p (ν := ν) (Λ := Λ) A,
        ae_flux_zero p (ν := ν) (Λ := Λ) A] with z hz hz₀
      exact ⟨hz.1,hz₀,fun ξ => ⟨hz.2.1 ξ,hz.2.2.1 ξ⟩⟩
    have hTrace := ae_harnack_donor_trace hp hR hu hnon
    have hsub : D ⊆ quantitativePhysicalBall x₀ (6*R) :=
      Propagation.quantitativePhysicalBall_mono _ (by linarith only [hR])
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
      (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).measure_lt_top.ne
    have hslices : ∀ᵐ t ∂volume.restrict (Ioo b (b+T)),
        Integrable (fun x => u (x,t)) (volume.restrict D) ∧
          ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t) := hTrace.mono fun _ ht =>
      ⟨(ht.1.mono hsub).1.integrable (by norm_num),
        ae_mono (Measure.restrict_mono hsub le_rfl) ht.2⟩
    have htrunc (j : ℕ) := hBounded A x₀ R b T hR hT (fun z => min (u z) (j:ℝ))
      (fun z => if u z < (j:ℝ) then G z else 0)
      (weakTruncation p ν Λ A U hu.1.isOpen h.1 h.2 hStruct u G j hu).1
      ⟨j, hnon.mono fun _ hz => ⟨le_min hz (Nat.cast_nonneg _),min_le_right _ _⟩⟩
    exact ae_weak_harnack_of_truncated_slices
      (D := D') (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet
      u (volume D).toReal⁻¹ (C₁*R^p.val) (2-p.val) C₂ hC₂
      (fun t => b+T-t) (fun t => (C₁*R^p.val/(b+T-t))^(1/(p.val-2))) hslices htrunc
  · refine ⟨1,1,one_pos,one_pos,?_⟩
    intro A hA
    exact (h ⟨hA.toIsPStructure.ν_pos,hA.toIsPStructure.Λ_pos⟩).elim

/-- In dimension at least two, for `p > 2` and the stated bounds on the field, the weak Harnack
estimate `eq:weak-harnack` holds for nonnegative weak supersolutions at almost every time with
positive spatial average. -/
theorem _root_.PParabolic.Coefficient.Internal.weakHarnackEstimate {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (x₀ : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A
        (spaceTimeCylinder (quantitativePhysicalBall x₀ (8 * R)) (b) (b + T)) u G →
      (∀ᵐ z ∂volume.restrict
        (spaceTimeCylinder (quantitativePhysicalBall x₀ (8 * R)) (b) (b + T)), 0 ≤ u z) →
      ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
        let h := sliceAverage (quantitativePhysicalBall x₀ R) u t
        0 < h →
        let θ := min (b + T - t) (C₁ * R ^ p.val * h ^ (2 - p.val))
        (h : EReal) ≤ (((C₁ * R ^ p.val / (b + T - t)) ^ (1 / (p.val - 2))) : ℝ) +
          (C₂ : EReal) * essInf (fun z => (u z : EReal))
            (volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (4 * R))
              (t + θ / 2) (t + θ))) := kuusiWeakHarnack hn p hp ν Λ ν₁

open FunctionSpaces.Evolution (ClosedTime HPath)

/-- Continuity on a buffered cylinder gives the identified L² sections used by DGV. -/
private theorem has_local_l2_path_of_continuousOn {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} (hu : ContinuousOn u U) : Internal.HasLocalL2Path U u := by
  intro D hD hcompact a c _ hsub
  let μ := volume.restrict D
  have hDfin := (hcompact.isBounded.subset subset_closure).measure_lt_top (μ := volume)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDfin.ne
  have hcont := hu.mono hsub
  obtain ⟨M, hM⟩ := (hcompact.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  let v (t : ClosedTime a c) (x : Space n) := u (x,t.val)
  have hvBound (t : ClosedTime a c) : ∀ᵐ x ∂μ, ‖v t x‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) hD.measurableSet] with x hx
    exact (hM (x,t.val) ⟨subset_closure hx,t.property⟩).trans (le_max_left _ _)
  have hvLp (t : ClosedTime a c) : MemLp (v t) 2 μ := by
    have hs : ContinuousOn (v t) D := hcont.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨subset_closure hx,t.property⟩)
    exact MemLp.of_bound (hs.aestronglyMeasurable hD.measurableSet) _ (hvBound t)
  have hLp : Continuous (fun t => (hvLp t).toLp (v t)) := by
    apply continuous_iff_seqContinuous.mpr
    intro f t hft
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => v (f j)) (fun j => hvLp (f j))
      (v t) (hvLp t)).mpr
    let p₂ : Exponent := ⟨2, by norm_num⟩
    have hb (j : ℕ) : ∀ᵐ x ∂μ, ‖v (f j) x - v t x‖ ≤ 2 * max M 0 := by
      filter_upwards [hvBound (f j), hvBound t] with x hj ht
      exact (norm_sub_le _ _).trans (by linarith only [hj,ht])
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => v (f j) x - v t x) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem (μ := volume) hD.measurableSet] with x hx
      have hc : Continuous (fun τ : ClosedTime a c => v τ x) :=
        hcont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
          (fun τ => ⟨subset_closure hx,τ.property⟩)
      simpa only [Function.comp_def, sub_self] using ((hc.tendsto t).comp hft).sub_const (v t x)
    simpa only [Pi.sub_apply, p₂, Exponent.q, ENNReal.ofReal_ofNat] using
      Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero p₂
        (fun j => v (f j) - v t) (fun j => ((hvLp (f j)).sub (hvLp t)).aestronglyMeasurable)
        (2 * max M 0) (by positivity) hb hlim
  let P : HPath D a c := ⟨fun t => (hvLp t).toLp (v t), hLp⟩
  exact ⟨P, fun t => (hvLp t).coeFn_toLp.symm⟩

/-- The doubled DGV cube has a strict Euclidean buffer inside the physical ball. -/
private theorem closure_dgv_cube_subset_physical_ball {n : ℕ} (hn : 2 ≤ n)
    {x₀ x : Space n} {θ R : ℝ} (hθ₁ : θ < 1) (hR : 0 < R)
    (hx : x ∈ quantitativePhysicalBall x₀ (θ * R)) :
    closure (Metric.ball x (2 * ((1 - θ) * R / (4 * Real.sqrt n)))) ⊆
      quantitativePhysicalBall x₀ R := by
  let N := Real.sqrt (n : ℝ)
  have hN : 0 < N := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  intro y hy
  have hd := Metric.closure_ball_subset_closedBall hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hd
  have hnorm : spatialLength (y-x) ≤ N * ‖y-x‖ := by
    have hsum : (∑ i : Fin n, ((y-x) i)^2) ≤ (n : ℝ) * ‖y-x‖^2 := by
      calc
        _ ≤ ∑ _i : Fin n, ‖y-x‖^2 := Finset.sum_le_sum fun i _ => by
          have hi := norm_le_pi_norm (y-x) i
          simpa only [Real.norm_eq_abs, sq_abs] using
            (sq_le_sq₀ (norm_nonneg ((y-x) i)) (norm_nonneg (y-x))).2 hi
        _ = _ := by simp
    rw [spatialLength]
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)])
  have htri : spatialLength (y-x₀) ≤ spatialLength (y-x) + spatialLength (x-x₀) := by
    rw [← sub_add_sub_cancel y x x₀]
    simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_add]
    exact norm_add_le _ _
  have hdist : spatialLength (y-x) ≤ (1-θ)*R/2 := by
    refine hnorm.trans ((mul_le_mul_of_nonneg_left hd hN.le).trans_eq ?_)
    change N * (2 * ((1-θ)*R/(4*N))) = (1-θ)*R/2
    field_simp [hN.ne']
    ring
  change spatialLength (x-x₀) < θ * R at hx
  change spatialLength (y-x₀) < R
  linarith only [htri,hdist,hx,mul_pos (sub_pos.mpr hθ₁) hR]

set_option linter.unusedVariables false in
/-- The singular local smoothing estimate `s:BIV-upper`, including the fitted
DGV cube and its mass comparison with the attained initial slice. -/
theorem _root_.PParabolic.Coefficient.Internal.singularUpperInitialTrace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (x₀ : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (u₀ : Space n → ℝ),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T)) u G 0 →
      (∀ z ∈ spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T), 0 ≤ u z) →
      ContinuousOn u (spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T)) →
      MemLp u₀ 1 (volume.restrict (quantitativePhysicalBall x₀ R)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t) - u₀ x) 1
        (volume.restrict (quantitativePhysicalBall x₀ R))) (𝓝[Ioo b (b + T)] b) (𝓝 0) →
      let lambdaP := p.val - (n : ℝ) * (2 - p.val)
      let ρ := (1 - θ) * R / (4 * Real.sqrt n)
      ∀ x ∈ quantitativePhysicalBall x₀ (θ * R),
      Tendsto (fun t => u (x,t)) (𝓝[Ioo b (b + T)] (b + T)) (𝓝 (u (x,b + T))) →
      u (x,b + T) ≤ C * (T ^ (-(n : ℝ) / lambdaP) *
        (∫ y in quantitativePhysicalBall x₀ R, u₀ y) ^ (p.val / lambdaP) +
          (T / R ^ p.val) ^ (1 / (2 - p.val))) ∧
      (∀ b' T' : ℝ, b < b' → b' ≤ T' → T' < b + T →
        closure (Metric.ball x (2 * ρ)) ×ˢ Icc b' T' ⊆
          spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T)) ∧
      sInf ((fun τ => ∫ y in Metric.ball x (2 * ρ), u (y,τ)) '' Ioo b (b + T)) ≤
        ∫ y in quantitativePhysicalBall x₀ R, u₀ y := by
  have hpW : IsWienerExponent n p := (isWienerExponent_iff n p).mpr (Or.inl hp)
  obtain ⟨γ,hγ,hDGV⟩ := Internal.dgv_local_upper hn p hpW hp.2 ν Λ
  let lam := p.val - (n : ℝ) * (2 - p.val)
  let α := -(n : ℝ) / lam
  let β := p.val / lam
  let δ := 1 / (2 - p.val)
  let a := (1 - θ) / (4 * Real.sqrt (n : ℝ))
  have ha : 0 < a := div_pos (sub_pos.mpr hθ₁)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))))
  have hlam : 0 < lam := by
    have hh := (div_lt_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hp.1
    dsimp only [lam]
    linarith only [hh]
  have hβ : 0 ≤ β := (div_pos p.pos hlam).le
  have hδ : 0 ≤ δ := (one_div_pos.mpr (sub_pos.mpr hp.2)).le
  let timeFactor := (1/2 : ℝ)^α
  let radiusFactor := ((1/2 : ℝ) / a^p.val)^δ
  let C := γ * max timeFactor radiusFactor
  have htimeFactor : 0 < timeFactor := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := mul_pos hγ (htimeFactor.trans_le (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro A hA x₀ R b T hR hT u G u₀ hu hnon hcont hu₀ htrace
  dsimp only
  intro x hx hterminal
  let c := b+T
  let D := quantitativePhysicalBall x₀ R
  let U := spaceTimeCylinder D b c
  let ρ := (1-θ)*R/(4*Real.sqrt (n : ℝ))
  let K := Metric.ball x (2*ρ)
  let mass (s : ℝ) := ∫ y in K, u (y,s)
  let m := ∫ y in K, u₀ y
  let M := ∫ y in D, u₀ y
  have hr : ρ = a*R := by dsimp only [ρ,a]; ring
  have hρ : 0 < ρ := hr ▸ mul_pos ha hR
  have hc : b < c := lt_add_of_pos_right _ hT
  have hK : closure K ⊆ D := closure_dgv_cube_subset_physical_ball hn hθ₁ hR hx
  have hKD : K ⊆ D := subset_closure.trans hK
  have hroom (d t : ℝ) (hd : b < d) (ht : t < c) : closure K ×ˢ Icc d t ⊆ U :=
    fun _ hz => ⟨hK hz.1,hd.trans_le hz.2.1,hz.2.2.trans_lt ht⟩
  have hnonAE : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z := by
    filter_upwards [ae_restrict_mem (μ := volume) hu.1.isOpen.measurableSet] with z hz
    exact hnon z hz
  have hL2 := has_local_l2_path_of_continuousOn hcont
  have hweak : _root_.PParabolic.Coefficient.IsWeakSolution p A U u := ⟨G,hu⟩
  have hpar : _root_.PParabolic.Coefficient.IsParabolic p A U u := ⟨hcont,hweak⟩
  have htrunc := Internal.dgv_structural_truncations hn p hpW hp.2 ν Λ A U u hweak hnonAE hL2
  have hnonMass (s : ℝ) (hs : s ∈ Ioo b c) : 0 ≤ mass s :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun y hy => hnon (y,s) ⟨hKD hy,hs⟩)
  have : (𝓝[Ioo b c] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hc.ne]; exact left_mem_Icc.mpr hc.le)
  have hmem : ∀ᶠ s in 𝓝[Ioo b c] b, s ∈ Ioo b c := self_mem_nhdsWithin
  have hdMeas := (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R).measurableSet
  have hsMeas : ∀ᶠ s in 𝓝[Ioo b c] b,
      AEStronglyMeasurable (fun y => u (y,s)) (volume.restrict D) := by
    filter_upwards [hmem] with s hs
    exact (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy => ⟨hy,hs⟩)).aestronglyMeasurable hdMeas
  have hI₀ := memLp_one_iff_integrable.mp hu₀
  have hsInt :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.eventually_integrable_of_L1
      hsMeas hI₀ htrace
  have hM : Tendsto (fun s => ∫ y in D, u (y,s)) (𝓝[Ioo b c] b) (𝓝 M) :=
    tendsto_integral_of_L1' u₀ hsInt htrace
  have hμ : volume.restrict K ≤ volume.restrict D := Measure.restrict_mono hKD le_rfl
  have htraceK : Tendsto (fun s => eLpNorm (fun y => u (y,s) - u₀ y) 1 (volume.restrict K))
      (𝓝[Ioo b c] b) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htrace
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have hm : Tendsto mass (𝓝[Ioo b c] b) (𝓝 m) :=
    tendsto_integral_of_L1' u₀
      (hsInt.mono fun _ hs => hs.mono_measure hμ) htraceK
  have hm₀ : 0 ≤ m := ge_of_tendsto hm (hmem.mono hnonMass)
  have hmM : m ≤ M := by
    apply le_of_tendsto_of_tendsto hm hM
    filter_upwards [hmem, hsInt] with s hs hi
    refine integral_mono_measure hμ ?_ hi
    filter_upwards [ae_restrict_mem (μ := volume) hdMeas] with y hy
    exact hnon (y,s) ⟨hy,hs⟩
  have hmassBound (J : Set ℝ) (hJ : J ⊆ Ioo b c) (τ : ℝ) (hτ : τ ∈ J) :
      0 ≤ sInf (mass '' J) ∧ sInf (mass '' J) ≤ mass τ := by
    have hnonJ : ∀ m' ∈ mass '' J, 0 ≤ m' := by
      rintro _ ⟨s,hs,rfl⟩
      exact hnonMass s (hJ hs)
    exact ⟨le_csInf ⟨mass τ,mem_image_of_mem _ hτ⟩ hnonJ,
      csInf_le ⟨0,hnonJ⟩ (mem_image_of_mem _ hτ)⟩
  have hmInf : sInf (mass '' Ioo b c) ≤ M :=
    (ge_of_tendsto hm (hmem.mono fun τ hτ => (hmassBound _ subset_rfl τ hτ).2)).trans hmM
  refine ⟨?_,fun d t hd _ ht => hroom d t hd ht,hmInf⟩
  -- At fixed `t`, put the cylinder bottom halfway from `b` to the slice used for the mass bound.
  have hlameq : (n : ℝ)*(p.val-2)+p.val = lam := by dsimp only [lam]; ring
  have htbound (t : ℝ) (ht : t ∈ Ioo b c) :
      u (x,t) ≤ γ * (((t-b)/2)^α * m^β + (((t-b)/2)/ρ^p.val)^δ) := by
    let d (τ : ℝ) := (b+τ)/2
    let w (τ : ℝ) := (t-d τ)/2
    have hid : Tendsto (fun τ : ℝ => τ) (𝓝[Ioo b c] b) (𝓝 b) := nhdsWithin_le_nhds
    have hdlim : Tendsto d (𝓝[Ioo b c] b) (𝓝 b) := by
      simpa only [d,add_self_div_two] using ((tendsto_const_nhds (x := b)).add hid).div_const 2
    have hw : Tendsto w (𝓝[Ioo b c] b) (𝓝 ((t-b)/2)) :=
      (tendsto_const_nhds.sub hdlim).div_const 2
    apply ge_of_tendsto (tendsto_const_nhds.mul
      (((hw.rpow_const (Or.inl (half_pos (sub_pos.mpr ht.1)).ne')).mul
        (hm.rpow_const (Or.inr hβ))).add ((hw.div_const _).rpow_const (Or.inr hδ))))
    filter_upwards [hmem,hid.eventually (eventually_lt_nhds ht.1)] with τ hτ hτt
    let s := (d τ+t)/2
    have hbd : b < d τ := by dsimp only [d]; linarith only [hτ.1]
    have hdτ : d τ < τ := by dsimp only [d]; linarith only [hτ.1]
    have hst : s < t := by dsimp only [s]; linarith only [hdτ,hτt]
    have hbottom : 2*s-t = d τ := by dsimp only [s]; ring
    have hwEq : t-s = w τ := by dsimp only [s,w]; ring
    have hfit : closure K ×ˢ Icc (2*s-t) t ⊆ U := by rw [hbottom]; exact hroom _ _ hbd ht.2
    have hest := hDGV A U u hpar hnon hL2 htrunc ρ hρ x s t hst hfit
      (x,t) ⟨Metric.mem_ball_self hρ,right_mem_Icc.mpr hst.le⟩
    dsimp only [Internal.realSliceMass] at hest
    rw [hlameq,hbottom,hwEq] at hest
    obtain ⟨h0,hle⟩ := hmassBound (Ioo (d τ) t) (fun _ hs =>
      ⟨hbd.trans hs.1,hs.2.trans ht.2⟩) τ ⟨hdτ,hτt⟩
    change u (x,t) ≤ γ * (w τ ^ α * mass τ ^ β + ((w τ)/ρ^p.val)^δ)
    rw [mul_add, ← mul_assoc]
    apply hest.trans
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h0 hle hβ) (mul_nonneg hγ.le
        (Real.rpow_nonneg (hwEq ▸ (sub_pos.mpr hst).le) _))) le_rfl
  -- Send the interior top to the prescribed terminal slice.
  have : (𝓝[Ioo b c] c).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hc.ne]; exact right_mem_Icc.mpr hc.le)
  have hwtop : Tendsto (fun t : ℝ => (t-b)/2) (𝓝[Ioo b c] c) (𝓝 (T/2)) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[Ioo b c] c) (𝓝 c) := nhdsWithin_le_nhds
    simpa only [c,add_sub_cancel_left] using (hid.sub_const b).div_const 2
  have htop : u (x,c) ≤ γ * ((T/2)^α * m^β + ((T/2)/ρ^p.val)^δ) :=
    le_of_tendsto_of_tendsto hterminal (tendsto_const_nhds.mul
      (((hwtop.rpow_const (Or.inl (half_pos hT).ne')).mul tendsto_const_nhds).add
        ((hwtop.div_const _).rpow_const (Or.inr hδ))))
      ((show ∀ᶠ t in 𝓝[Ioo b c] c, t ∈ Ioo b c from self_mem_nhdsWithin).mono htbound)
  have he₁ : (T/2)^α = timeFactor * T^α := by
    rw [show T/2 = (1/2:ℝ)*T by ring,Real.mul_rpow (by norm_num) hT.le]
  have he₂ : ((T/2)/ρ^p.val)^δ = radiusFactor * (T/R^p.val)^δ := by
    rw [hr, Real.mul_rpow ha.le hR.le]
    rw [show (T/2)/(a^p.val*R^p.val) = ((1/2:ℝ)/a^p.val)*(T/R^p.val) by ring]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [he₁,he₂] at htop
  apply htop.trans
  change _ ≤ (γ * max timeFactor radiusFactor) *
    (T^α * M^β + (T/R^p.val)^δ)
  rw [mul_assoc γ]
  apply mul_le_mul_of_nonneg_left _ hγ.le
  rw [mul_add, mul_assoc timeFactor]
  exact add_le_add
    (mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hm₀ hmM hβ) (Real.rpow_nonneg hT.le _))
      (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hm₀ _))
      (htimeFactor.le.trans (le_max_left _ _)))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

/-- The final-slice bound in the singular local smoothing estimate `s:BIV-upper`. -/
theorem _root_.PParabolic.Coefficient.Internal.singularUpper {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (x₀ : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (u₀ : Space n → ℝ),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T)) u G 0 →
      (∀ z ∈ spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T), 0 ≤ u z) →
      ContinuousOn u (spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T)) →
      MemLp u₀ 1 (volume.restrict (quantitativePhysicalBall x₀ R)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t) - u₀ x) 1
        (volume.restrict (quantitativePhysicalBall x₀ R))) (𝓝[Ioo b (b + T)] b) (𝓝 0) →
      let lambdaP := p.val - (n : ℝ) * (2 - p.val)
      ∀ x ∈ quantitativePhysicalBall x₀ (θ * R),
      Tendsto (fun t => u (x,t)) (𝓝[Ioo b (b + T)] (b + T)) (𝓝 (u (x,b + T))) →
      u (x,b + T) ≤ C * (T ^ (-(n : ℝ) / lambdaP) *
        (∫ y in quantitativePhysicalBall x₀ R, u₀ y) ^ (p.val / lambdaP) +
          (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  obtain ⟨C, hC, hupper⟩ := singularUpperInitialTrace hn p hp ν Λ ν₁ θ hθ₀ hθ₁
  refine ⟨C, hC, ?_⟩
  intro A _ x₀ R b T hR hT u G u₀ hu hnon hcont hu₀ htrace
  dsimp only
  intro x hx hterminal
  exact (hupper A x₀ R b T hR hT u G u₀ hu hnon hcont hu₀ htrace x hx hterminal).1

/-- In dimension at least two and the singular Wiener range, the attained L¹ initial trace of a
continuous nonnegative homogeneous structural solution gives an upper bound on the final slice
of the smaller ball, at each point where the final value is attained as the limit from earlier
times. -/
theorem _root_.PParabolic.Coefficient.Internal.structuralDgvUpper {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (x₀ : Space n) (R b T : ℝ), 0 < R → 0 < T →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (u₀ : Space n → ℝ),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T)) u G 0 →
      (∀ z ∈ spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T), 0 ≤ u z) →
      ContinuousOn u (spaceTimeCylinder (quantitativePhysicalBall x₀ R) b (b + T)) →
      MemLp u₀ 1 (volume.restrict (quantitativePhysicalBall x₀ R)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t) - u₀ x) 1
        (volume.restrict (quantitativePhysicalBall x₀ R))) (𝓝[Ioo b (b + T)] b) (𝓝 0) →
      let lambdaP := p.val - (n : ℝ) * (2 - p.val)
      ∀ x ∈ quantitativePhysicalBall x₀ (θ * R),
      Tendsto (fun t => u (x,t)) (𝓝[Ioo b (b + T)] (b + T)) (𝓝 (u (x,b + T))) →
      u (x,b + T) ≤ C * (T ^ (-(n : ℝ) / lambdaP) *
        (∫ y in quantitativePhysicalBall x₀ R, u₀ y) ^ (p.val / lambdaP) +
          (T / R ^ p.val) ^ (1 / (2 - p.val))) := by
  obtain ⟨C, hC, hupper⟩ := singularUpperInitialTrace hn p hp ν Λ ν₁ θ hθ₀ hθ₁
  refine ⟨C, hC, ?_⟩
  intro A _ x₀ R b T hR hT u G u₀ hu hnon hcont hu₀ htrace
  dsimp only
  intro x hx hterminal
  exact (hupper A x₀ R b T hR hT u G u₀ hu hnon hcont hu₀ htrace x hx hterminal).1

end PParabolic.Coefficient.Internal
