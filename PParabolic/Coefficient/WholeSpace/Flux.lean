/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Regularity.LocalEstimates
public import PParabolic.Boundary.Coefficient.Necessity.Interpolation
public import PParabolic.Analysis.TestFunctions.TimeCutoff
public import PParabolic.Regularity.Degenerate.ForcedFlux.BandOptimization
public import PParabolic.Analysis.Cutoff.SpatialDilation
public import PParabolic.Coefficient.Equation.SlabEnergy
public import PParabolic.Coefficient.Equation.SourceRestriction
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointMemLpFromSections
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.DualPairing
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PositiveGraphDensity
public import PParabolic.Coefficient.Equation.Evolution
public import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore
public import PParabolic.Equation.Weak.OpenDomain.Locality
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Coefficient.Penalty.Basic

@[expose] public section

/-! Cutoff balance, reference-slab energy, and comparison tools for the forced-flux estimate. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Equation.LocalEnergy.Weak (testTimeDerivative testSpatialGradient)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

namespace PParabolic.Coefficient.Internal

set_option linter.unusedVariables false in
/-- Subtracting the forced lift gives the shifted flux and the negative source
in the homogeneous same-data comparison. -/
theorem sameDataShift {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f)
    (w : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A
      (spaceTimeCylinder (euclideanBall (4 * R)) b c) (v + w) (G + H) 0) ↔
    (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A G)
      (spaceTimeCylinder (euclideanBall (4 * R)) b c) w H (-f)) := by
  let Q := spaceTimeCylinder (euclideanBall (n := n) (4 * R)) b c
  have he (φ : Analysis.smoothTestSubmodule Q) :
      weakIntegrand (shiftedField A G) w H φ =
        weakIntegrand A (v + w) (G + H) φ - weakIntegrand A v G φ := by
    funext z
    simp only [weakIntegrand, shiftedField, Pi.sub_apply, Pi.add_apply, inner_sub_left]
    ring
  have hsource (φ : Analysis.smoothTestSubmodule Q) :
      (∫ z in Q, (-f) z * φ.val z) = -(∫ z in Q, f z * φ.val z) := by
    simp only [Pi.neg_apply, neg_mul, integral_neg]
  constructor
  · intro h
    have hr : HasEnergyOnOpen p Q w H := by
      have hw : (v + w) - v = w := by ext z; simp
      have hH : (G + H) - G = H := by funext z; simp
      refine ⟨?_, ?_, ?_⟩
      · rw [← hw]
        exact h.1.rawEnergy.1.sub hv.1.rawEnergy.1
      · rw [← hH]
        exact h.1.rawEnergy.2.1.sub hv.1.rawEnergy.2.1
      · intro D hD hDc a t hat hsub
        have hE := h.1.rawEnergy.2.2 D hD hDc a t hat hsub
        have hV := hv.1.rawEnergy.2.2 D hD hDc a t hat hsub
        have hh := Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD
          (hDc.isBounded.subset subset_closure) hE hV
        simpa only [Pi.add_apply, add_sub_cancel_left] using hh
    refine ⟨⟨hv.1.isOpen, hr.localBochnerSobolev, hr.coherent, ?_, hv.1.source_memLp.neg⟩, ?_⟩
    · intro φ
      rw [he φ]
      exact (h.1.integrableTests φ).sub (hv.1.integrableTests φ)
    · intro φ
      change (∫ z in Q, weakIntegrand (shiftedField A G) w H φ z) =
        ∫ z in Q, (-f) z * φ.val z
      rw [he φ]
      simp only [Pi.sub_apply]
      rw [integral_sub (h.1.integrableTests φ) (hv.1.integrableTests φ), hsource φ]
      have hzero := h.2 φ
      simp only [Pi.zero_apply, zero_mul, integral_zero] at hzero
      rw [hzero, hv.2 φ, zero_sub]
  · intro h
    have hr : HasEnergyOnOpen p Q (v + w) (G + H) := by
      refine ⟨hv.1.rawEnergy.1.add h.1.rawEnergy.1, hv.1.rawEnergy.2.1.add h.1.rawEnergy.2.1, ?_⟩
      intro D hD hDc a t hat hsub
      exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_raw hD
        (hDc.isBounded.subset subset_closure)
        (hv.1.rawEnergy.2.2 D hD hDc a t hat hsub) (h.1.rawEnergy.2.2 D hD hDc a t hat hsub)
    have hsum (φ : Analysis.smoothTestSubmodule Q) :
        weakIntegrand A (v + w) (G + H) φ =
          weakIntegrand (shiftedField A G) w H φ + weakIntegrand A v G φ := by
      rw [he φ, sub_add_cancel]
    refine ⟨⟨hv.1.isOpen, hr.localBochnerSobolev, hr.coherent, ?_, MemLp.zero⟩, ?_⟩
    · intro φ
      rw [hsum φ]
      exact (h.1.integrableTests φ).add (hv.1.integrableTests φ)
    · intro φ
      change (∫ z in Q, weakIntegrand A (v + w) (G + H) φ z) =
        ∫ z in Q, (0 : Space n × ℝ → ℝ) z * φ.val z
      rw [hsum φ]
      simp only [Pi.add_apply]
      rw [integral_add (h.1.integrableTests φ) (hv.1.integrableTests φ),
        h.2 φ, hv.2 φ, hsource φ, neg_add_cancel]
      simp only [Pi.zero_apply, zero_mul, integral_zero]

open PParabolic.Coefficient.Continuity (ballAt)

private theorem isOpen_ball_at {n : ℕ} (x : Space n) (r : ℝ) :
    IsOpen (ballAt x r) :=
  isOpen_lt (Analysis.continuous_spatialLength.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem exists_ball_at_closure_subset {n : ℕ} {D : Set (Space n)}
    (hD : IsOpen D) {x : Space n} (hx : x ∈ D) :
    ∃ r : ℝ, 0 < r ∧ closure (ballAt x r) ⊆ D := by
  let e := HilbertVec.continuousLinearEquivVec n
  have he : IsOpen (e ⁻¹' D) := hD.preimage e.continuous
  have hx' : HilbertVec.ofVec x ∈ e ⁻¹' D := by
    change (HilbertVec.ofVec x).toVec ∈ D
    simpa only [HilbertVec.toVec_ofVec] using hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp he _ hx'
  refine ⟨ρ / 2, by positivity, ?_⟩
  have hclosed : IsClosed {y : Space n | spatialLength (y - x) ≤ ρ / 2} :=
    isClosed_le (Analysis.continuous_spatialLength.comp (continuous_id.sub continuous_const))
      continuous_const
  intro y hy
  have hy' := closure_minimal (fun a ha => (show spatialLength (a - x) < ρ / 2 from ha).le)
    hclosed hy
  have hyball : HilbertVec.ofVec y ∈ Metric.ball (HilbertVec.ofVec x) ρ := by
    rw [Metric.mem_ball, Analysis.dist_ofVec_eq_spatialLength]
    exact lt_of_le_of_lt (show spatialLength (y - x) ≤ ρ / 2 from hy') (by linarith)
  have hyD : (HilbertVec.ofVec y).toVec ∈ D := hsub hyball
  simpa only [HilbertVec.toVec_ofVec] using hyD

set_option linter.unusedVariables false in
/-- The structural intrinsic oscillation iteration gives a continuous
representative of the bounded homogeneous solution in the open cylinder. -/
theorem exists_continuousHomogeneousRepresentative {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (hD : IsOpen D) (b c : ℝ) (hbc : b < c)
    (u : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder D b c) u J 0) →
      MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c)) →
      ∃ u₀ : Space n × ℝ → ℝ, ContinuousOn u₀ (spaceTimeCylinder D b c) ∧
        u₀ =ᵐ[volume.restrict (spaceTimeCylinder D b c)] u := by
  classical
  intro hu hbounded
  let Q := spaceTimeCylinder D b c
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hA : IsPStructure p ν Λ A := inferInstance
  obtain ⟨_, β, θ, σ, _, K, ⟨_, _, hθ, _, _⟩, ⟨hK, _, hσ, _, _, hscale, _, _, hiter⟩⟩ :=
    PParabolic.Coefficient.Continuity.exists_degenerate_iteration n hn p h₂
      hA.ν_pos hA.Λ_pos
  let M := lpNorm u ∞ (volume.restrict Q)
  let ω₀ := 2 * M + 1
  have hω : 0 < ω₀ := by
    have hM : 0 ≤ M := lpNorm_nonneg
    dsimp [ω₀]
    linarith
  have hbound : ∀ᵐ z ∂volume.restrict Q, -M ≤ u z ∧ u z ≤ -M + ω₀ := by
    filter_upwards [ae_le_lpNorm_exponent_top hbounded] with z hz
    have hz' : |u z| ≤ M := by simpa only [Real.norm_eq_abs] using hz
    have h := abs_le.mp hz'
    exact ⟨h.1, by dsimp [ω₀]; linarith [h.2]⟩
  let H₀ (r : ℝ) := K * ω₀ ^ (2 - p.val) * r ^ p.val
  have hH₀ : Continuous H₀ := (Real.continuous_rpow_const p.pos.le).const_mul _
  have hH₀zero : H₀ 0 = 0 := by
    simp [H₀, Real.zero_rpow p.pos.ne']
  have hroom (y : Q) : ∃ r : ℝ, 0 < r ∧
      closure (ballAt y.val.1 (8 * r)) ⊆ D ∧
      H₀ r < min (y.val.2 - b) (c - y.val.2) := by
    obtain ⟨ρ, hρ, hDρ⟩ := exists_ball_at_closure_subset hD y.property.1
    have hm : 0 < min (y.val.2 - b) (c - y.val.2) :=
      lt_min (sub_pos.mpr y.property.2.1) (sub_pos.mpr y.property.2.2)
    have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), H₀ r < min (y.val.2 - b) (c - y.val.2) :=
      hH₀.continuousAt (gt_mem_nhds (by simpa only [hH₀zero] using hm))
    obtain ⟨δ, hδ, hδroom⟩ := Metric.eventually_nhds_iff.mp hnear
    let r := min (ρ / 8) δ / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hrρ : 8 * r ≤ ρ := by
      have h := min_le_left (ρ / 8) δ
      dsimp [r]
      linarith
    have hrδ : r < δ := by
      have h := min_le_right (ρ / 8) δ
      dsimp [r]
      linarith
    refine ⟨r, hr, (closure_mono ?_).trans hDρ, hδroom ?_⟩
    · exact fun a ha => (show spatialLength (a - y.val.1) < 8 * r from ha).trans_le hrρ
    · simpa [Real.dist_eq, abs_of_pos hr] using hrδ
  choose r hr hrD hrt using hroom
  let ω (j : ℕ) := θ ^ j * ω₀
  let H (y : Q) (j : ℕ) := K * (ω j) ^ (2 - p.val) * (σ ^ j * r y) ^ p.val
  have hHpos (y : Q) (j : ℕ) : 0 < H y j := by
    dsimp [H, ω]
    have := hθ.1
    have := hr y
    positivity
  have hHle (y : Q) (j : ℕ) : H y j ≤ H₀ (r y) := by
    have hid : H y j = H₀ (r y) * (θ ^ (2 - p.val) * σ ^ p.val) ^ j := by
      simpa only [H, H₀, ω, pow_zero, one_mul] using
        ((hiter (r y) ω₀ y.val.2 y.val.1 (hr y) hω).1 j).1
    have hratio : θ ^ (2 - p.val) * σ ^ p.val ≤ 1 :=
      ((hscale.trans_le (min_le_right _ _)).trans (by norm_num)).le
    rw [hid]
    conv_rhs => rw [← mul_one (H₀ (r y))]
    have hratioNonneg : 0 ≤ θ ^ (2 - p.val) * σ ^ p.val :=
      mul_nonneg (Real.rpow_nonneg hθ.1.le _) (Real.rpow_nonneg hσ.le _)
    exact mul_le_mul_of_nonneg_left (pow_le_one₀ hratioNonneg hratio) (by
      dsimp [H₀]
      have := hr y
      positivity)
  let top (y : Q) (j : ℕ) := y.val.2 + H y j / 2
  let N (y : Q) (j : ℕ) :=
    ballAt y.val.1 (8 * (σ ^ j * r y)) ×ˢ Ioo (top y j - H y j) (top y j)
  have hopen (y : Q) (j : ℕ) : IsOpen (N y j) := (isOpen_ball_at _ _).prod isOpen_Ioo
  have hcenter (y : Q) (j : ℕ) : y.val ∈ N y j := by
    have hrad : 0 < 8 * (σ ^ j * r y) := by
      have := hr y
      positivity
    refine ⟨?_, ?_⟩
    · change spatialLength (y.val.1 - y.val.1) < _
      simpa [Analysis.spatialLength_eq_norm] using hrad
    · change top y j - H y j < y.val.2 ∧ y.val.2 < top y j
      dsimp [top]
      have := hHpos y j
      constructor <;> linarith
  have hωlim : Tendsto ω atTop (𝓝 0) := by
    simpa only [ω, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const ω₀
  refine PParabolic.Regularity.exists_continuous_representative_of_ae_interval_bounds
    Q hQ N hopen hcenter (fun _ => ω) (fun _ => hωlim) u ?_
  intro y j
  have hsub : closure (ballAt y.val.1 (8 * r y)) ×ˢ
      Icc (top y j - H₀ (r y)) (top y j) ⊆ Q := by
    intro z hz
    have hlow := (hrt y).trans_le (min_le_left _ _)
    have hhigh := (hrt y).trans_le (min_le_right _ _)
    have hle := hHle y j
    have hpos := hHpos y j
    refine ⟨hrD y hz.1, ?_⟩
    change b < z.2 ∧ z.2 < c
    have hz₁ := hz.2.1
    have hz₂ := hz.2.2
    dsimp [top] at hz₁ hz₂
    constructor <;> linarith
  have hsubOpen : ballAt y.val.1 (8 * r y) ×ˢ
      Ioo (top y j - H₀ (r y)) (top y j) ⊆ Q :=
    fun z hz => hsub ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
  obtain ⟨low, _, bad, hbad, hgood⟩ :=
    (hiter (r y) ω₀ (top y j) y.val.1 (hr y) hω).2.2.2
      A hA Q u J hu
      (by simpa only [H₀, pow_zero, one_mul] using hsub) (-M)
      (by
        refine ae_mono (Measure.restrict_mono ?_ le_rfl) hbound
        simpa only [H₀, pow_zero, one_mul] using hsubOpen)
  refine ⟨low j, low j + ω j, add_sub_cancel_left _ _, ?_⟩
  have hae : ∀ᵐ z ∂volume, z ∉ bad := ae_iff.mpr (by simpa using hbad)
  filter_upwards [ae_mono Measure.restrict_le_self hae,
    ae_restrict_mem (hopen y j).measurableSet] with z hz hmem
  exact (hgood z hz j).1 hmem

open FunctionSpaces FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion)
open FunctionSpaces.Internal.Evolution (closedTime_path_eq_of_ae_eq
  exists_continuous_representative_of_weak_derivative
  integral_timeSliceMeasure_comp integrable_timeMeasure_of_continuous_closed)
open Equation.LocalEnergy.Weak (cylinderMeasure HasEnergyOn)
open Equation.Internal.LocalEnergy.Weak (memLp_spaceTimeMeasure_iff)
open Dirichlet.Internal.Resolutivity.Dirichlet (dd36_joint_memLp_of_time_sections)

private theorem cylinder_measure_eq {n : ℕ} (D : Set (Space n)) (b c : ℝ) :
    cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
  rw [cylinderMeasure, Measure.prod_restrict]
  rfl

/-- A full Sobolev profile yields integrability of its identified raw gradient. -/
private theorem slabGradient_memLp {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} {b c : ℝ} {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {Z : Time b c → Sobolev p hD} (hZ : IsSlabSobolevProfile p hD v G Z)
    (hG : AEStronglyMeasurable G (cylinderMeasure D b c)) :
    MemLp G p.q (cylinderMeasure D b c) := by
  let proj : Sobolev p hD →L[ℝ] GradientLp p D :=
    (WithLp.sndL p.q ℝ _ _).comp (Sobolev p hD).subtypeL
  let incl := Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := c)
  have hmap : MeasurePreserving incl (spaceTimeMeasure D b c) (cylinderMeasure D b c) :=
    ⟨(Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b c).measurable,
      Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b c⟩
  apply memLp_spaceTimeMeasure_iff.mp
  exact dd36_joint_memLp_of_time_sections D b c p.q p.q_lt_top.ne _
    (hG.comp_measurePreserving hmap) (fun t => proj (Z t)) (proj.comp_memLp' hZ.1)
    (hZ.2.mono fun _ ht => ht.2.symm)

/-- Scalar weak differentiation gives increments of the specified closed path. -/
private theorem scalar_path_increment {b c : ℝ} (hbc : b < c) (P : C(ClosedTime b c, ℝ))
    {g : Time b c → ℝ} (hg : Integrable g (timeMeasure b c))
    (hweak : ∀ (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo b c →
      (∫ τ, P (Time.toClosed τ) * deriv η τ.val ∂timeMeasure b c) =
        -(∫ τ, g τ * η τ.val ∂timeMeasure b c)) (t : ClosedTime b c) :
    P t - P (initialTime hbc) = ∫ τ, g τ ∂timeSliceMeasure (initialTime hbc) t := by
  have hw : ∀ (L : StrongDual ℝ ℝ) (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η →
      HasCompactSupport η → tsupport η ⊆ Ioo b c →
      (∫ τ, L (P (Time.toClosed τ)) * deriv η τ.val ∂timeMeasure b c) =
        -(∫ τ, L (g τ) * η τ.val ∂timeMeasure b c) := by
    intro L η hη hc hs
    have hL (x : ℝ) : L x = L 1 * x := by
      simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul x 1
    calc
      _ = L 1 * (∫ τ, P (Time.toClosed τ) * deriv η τ.val ∂timeMeasure b c) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun τ => by
          dsimp only
          rw [hL (P (Time.toClosed τ)), mul_assoc])
      _ = _ := by
        rw [hweak η hη hc hs, mul_neg, ← integral_const_mul]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun τ => by
          dsimp only
          rw [hL (g τ), mul_assoc])
  obtain ⟨Q, hQ, hinc⟩ := exists_continuous_representative_of_weak_derivative hbc
    (integrable_timeMeasure_of_continuous_closed _ P.continuous) hg hw
  have hPQ := closedTime_path_eq_of_ae_eq hbc P Q hQ
  rw [hPQ]
  exact hinc (initialTime hbc) t t.property.1

/-- Fubini for the bottom-to-slice increment with the null terminal singleton removed. -/
private theorem integral_time_slice_eq_cylinder {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (hbc : b < c) (t : ClosedTime b c) {F : Space n × ℝ → ℝ}
    (hF : Integrable F (cylinderMeasure D b c)) :
    (∫ τ, (∫ x in D, F (x, τ.val)) ∂timeSliceMeasure (initialTime hbc) t) =
      ∫ z in spaceTimeCylinder D b t.val, F z := by
  have hFt : Integrable F (cylinderMeasure D b t.val) := by
    rw [cylinder_measure_eq] at hF ⊢
    exact hF.mono_measure (Measure.restrict_mono
      (prod_mono subset_rfl (Ioo_subset_Ioo_right t.property.2)) le_rfl)
  rw [integral_timeSliceMeasure_comp (initialTime hbc) t t.property.1
    (fun τ => ∫ x in D, F (x, τ))]
  change (∫ τ in b..t.val, ∫ x in D, F (x, τ)) = _
  rw [intervalIntegral.integral_of_le t.property.1, ← cylinder_measure_eq]
  rw [cylinderMeasure, integral_prod_symm _ hFt]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc.symm

set_option linter.unusedVariables false in
/-- Testing with the fixed spatial cutoff gives its balance on every closed slice. -/
theorem forcedCutoffBalance {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (hD : IsOpen D) (b c : ℝ) (hbc : b < c)
    (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder D b c) v G f)
    (U : HPath D b c) (Z : Time b c → Sobolev p hD) (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (he : IsSlabEnergyPath p hD v G U Z d) (R : ℝ) (hR : 0 < R) (hsub : euclideanBall (2 * R) ⊆ D)
    (χ : Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : tsupport χ ⊆ euclideanBall (2 * R))
    (hχ01 : ∀ x, χ x ∈ Icc 0 1) (hone : ∀ x ∈ euclideanBall R, χ x = 1)
    (Cd : ℝ) (hCd : ∀ x, ‖smoothSpatialGradient χ x‖ ≤ Cd / R)
    (t : ClosedTime b c) :
    (∫ x in D, (U t : Space n → ℝ) x * χ x) -
        (∫ x in D, (U (initialTime hbc) : Space n → ℝ) x * χ x) =
      (∫ z in spaceTimeCylinder D b t.val, f z * χ z.1) -
        ∫ z in spaceTimeCylinder D b t.val, inner ℝ (A z (G z)) (smoothSpatialGradient χ z.1) := by
  have hcχ : HasCompactSupport χ :=
    (Analysis.isBounded_euclideanBall (2 * R)).isCompact_closure.of_isClosed_subset
      isClosed_closure (hs.trans subset_closure)
  have hsD := hs.trans hsub
  let mχ : ValueLp D := ((hχ.continuous.memLp_of_hasCompactSupport hcχ).restrict D).toLp χ
  have hmχ : (mχ : Space n → ℝ) =ᵐ[spatialMeasure D] χ := MemLp.coeFn_toLp _
  let P : C(ClosedTime b c, ℝ) :=
    ⟨fun τ => inner ℝ (U τ) mχ, U.continuous.inner continuous_const⟩
  have hP (τ : ClosedTime b c) : P τ = ∫ x in D, (U τ : Space n → ℝ) x * χ x := by
    change inner ℝ (U τ) mχ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmχ] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  let F : Space n × ℝ → ℝ := fun z => f z * χ z.1
  let B : Space n × ℝ → ℝ :=
    fun z => inner ℝ (A z (G z)) (smoothSpatialGradient χ z.1)
  let μ := cylinderMeasure D b c
  have hμ : μ = volume.restrict (spaceTimeCylinder D b c) := cylinder_measure_eq D b c
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hF : Integrable F μ := by
    have hf : MemLp f ∞ μ := hμ.symm ▸ hv.1.source_memLp
    have hχ1 : MemLp χ 1 (spatialMeasure D) :=
      memLp_one_iff_integrable.mpr
        ((hχ.continuous.integrable_of_hasCompactSupport (μ := volume) hcχ).mono_measure
          Measure.restrict_le_self)
    exact hf.integrable_mul (hχ1.comp_fst (volume.restrict (Ioo b c)))
  have hB : Integrable B μ := by
    have hGm : AEStronglyMeasurable G (cylinderMeasure D b c) := by
      rw [cylinder_measure_eq]
      exact hv.1.rawEnergy.2.1
    have hle : cylinderMeasure D b c ≤ volume := by
      rw [cylinder_measure_eq]
      exact Measure.restrict_le_self
    have hA := memLp_flux p (ν := ν) (Λ := Λ) A hle (slabGradient_memLp he.1 hGm)
    exact Analysis.Internal.integrable_dual_inner p hA
      ((FunctionSpaces.Internal.memLp_smoothSpatialGradient (D := D) p hχ hcχ).comp_fst
        (volume.restrict (Ioo b c)))
  let g (τ : ℝ) : ℝ := (∫ x in D, F (x, τ)) - ∫ x in D, B (x, τ)
  have htμ := Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving b c
  have hg : Integrable (fun τ : Time b c => g τ.val) (timeMeasure b c) :=
    htμ.integrable_comp_of_integrable (hF.integral_prod_right.sub hB.integral_prod_right)
  have hweak (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
      (hsη : tsupport η ⊆ Ioo b c) :
      (∫ τ, P (Time.toClosed τ) * deriv η τ.val ∂timeMeasure b c) =
        -(∫ τ : Time b c, g τ.val * η τ.val ∂timeMeasure b c) := by
    rw [← hv.integral_tensor_identity (ν := ν) (Λ := Λ) χ hχ hcχ hsD η hη hcη hsη]
    apply integral_congr_ae
    filter_upwards [he.2.2.2] with τ hτ
    rw [hP]
    congr 1
    apply integral_congr_ae
    exact hτ.symm.mono fun x hx => congrArg (· * χ x) hx
  have hi := scalar_path_increment hbc P hg hweak t
  rw [hP, hP] at hi
  rw [hi]
  change (∫ τ : Time b c, ((∫ x in D, F (x, τ.val)) - ∫ x in D, B (x, τ.val))
      ∂timeSliceMeasure (initialTime hbc) t) = _
  have hslice {K : Space n × ℝ → ℝ} (hK : Integrable K μ) :
      Integrable (fun τ : Time b c => ∫ x in D, K (x, τ.val))
        (timeSliceMeasure (initialTime hbc) t) :=
    (htμ.integrable_comp_of_integrable hK.integral_prod_right).integrableOn
  rw [integral_sub (hslice hF) (hslice hB), integral_time_slice_eq_cylinder hbc t hF,
    integral_time_slice_eq_cylinder hbc t hB]

/-- Restrict dual functionals along a fixed continuous linear inclusion. -/
private def restrictDual {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (K : V →L[ℝ] W) :
    StrongDual ℝ W →L[ℝ] StrongDual ℝ V :=
  (ContinuousLinearMap.compL ℝ V W ℝ).flip K

set_option linter.unusedVariables false in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The full reference-slab membership gives the same-data lift with its closed
Hilbert path and original gradient. -/
theorem exists_forcedLiftEnergy {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (v f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) →
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) →
    (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) →
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) →
    HasSlabEnergyMembership p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) b c v G →
    ∃ (U : HPath (euclideanBall (4 * R)) b c)
      (Z : Time b c → Sobolev p (Analysis.isOpen_euclideanBall (n := n) (4 * R)))
      (d : Time b c → StrongDual ℝ (MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R)))),
      IsSlabEnergyPath p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) v G U Z d := by
  intro hv hv₀ hvBound hf₀ hmem
  let D := euclideanBall (n := n) (4 * R)
  have ho : IsOpen D := Analysis.isOpen_euclideanBall _
  have hb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall _
  let M := lpNorm v ∞ (volume.restrict (spaceTimeCylinder D b c)) + 1
  have hM : 0 < M := by
    exact add_pos_of_nonneg_of_pos lpNorm_nonneg zero_lt_one
  have hvM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), v z ∈ Icc 0 M := by
    filter_upwards [hv₀, ae_le_lpNorm_exponent_top hvBound] with z hz hz'
    exact ⟨hz, (le_abs_self (v z)).trans (by
      rw [← Real.norm_eq_abs]
      exact hz'.trans (le_add_of_nonneg_right zero_le_one))⟩
  let Q : ReferenceCylinder n := ⟨ReferenceDomain.ofBall (4 * R) (by positivity), b, c, hbc⟩
  let datum : PParabolic.Coefficient.CapacityDatum n :=
    ⟨Q, M, ∅, hM, isCompact_empty, empty_subset _⟩
  obtain ⟨_, Z, _, hZ, _⟩ := hmem
  have henergy : HasEnergyOn p D b c v G := by
    let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (cylinderMeasure D b c) :=
      inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
    have hvp : MemLp v p.q (cylinderMeasure D b c) :=
      ((cylinder_measure_eq D b c).symm ▸ hvBound : MemLp v ∞ (cylinderMeasure D b c)).mono_exponent le_top
    have hGm : AEStronglyMeasurable G (cylinderMeasure D b c) := by
      rw [cylinder_measure_eq]
      exact hv.1.rawEnergy.2.1
    refine ⟨hvp, slabGradient_memLp hZ hGm, ?_⟩
    exact (ae_restrict_iff_subtype measurableSet_Ioo).mpr (hZ.2.mono fun t ht =>
      HasWeakGradientOn.Internal.congr_ae ht.1
        (fun i => ht.2.fun_comp (fun ξ : HilbertVec n => ξ.ofLp i)) (Z t).property)
  have hpath : ∃ (P : HPath D b c) (Y : Time b c → Sobolev p ho)
      (e : Time b c → DirichletDual hn p ho hb) (hpE : IsEnergyExponent n p),
      IsFullEnergyOn hn p ho hb hpE v G P Y e := by
    obtain ⟨P, Y, e, hpE, hP, _, _⟩ := Internal.restricted_comparison_carrier hn p
      (Or.inr h₂) ν Λ ν₁ A M hM Q v f G hv hvM hf₀ datum rfl subset_rfl henergy
    exact ⟨P, Y, e, hpE, hP⟩
  obtain ⟨P, _, e, hpE, hP⟩ := hpath
  let K : MixedGraph p ho →L[ℝ] DirichletSpace hn p ho hb :=
    DirichletSpace.classContinuousLinearEquiv.symm.toContinuousLinearMap.comp
      ((WithLp.fstL 1 ℝ _ _).comp (MixedGraph p ho).subtypeL)
  let Tadj := restrictDual K
  let d (t : Time b c) : StrongDual ℝ (MixedGraph p ho) := Tadj (e t)
  have he : MemLp e p.dual.q (timeMeasure b c) := by
    rw [Exponent.dual_q]
    exact hP.full.2.1
  refine ⟨P, Z, d, hZ, Tadj.comp_memLp' he, ?_, hP.slices.mono fun _ ht => ht.1⟩
  intro w η hη hcη hsη
  have hK : FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        ((isEnergyExponent_iff n p).mp hpE) (K w) = sourceMixedInclusion p ho w := by
    apply Lp.ext
    exact (DirichletSpace.toValueLp_ae ((isEnergyExponent_iff n p).mp hpE) (K w)).trans
      w.property
  have hder := hP.full.2.2.2 (K w) η hη hcη hsη
  change (∫ τ : Time b c, inner ℝ (P.interior τ)
      (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        ((isEnergyExponent_iff n p).mp hpE) (K w)) * deriv η τ.val ∂timeMeasure b c) =
    -(∫ τ : Time b c, d τ w * η τ.val ∂timeMeasure b c) at hder
  simp only [hK] at hder
  exact hder

/-- Positivity of the identified interior slices extends to both endpoints of
the closed Hilbert path used in the cutoff and difference tests. -/
private theorem h_path_nonnegative_of_ae {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (hbc : b < c) (U : HPath D b c)
    (hu : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ U (Time.toClosed t) x) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ U t x := by
  let P : HPath D b c := ⟨fun t => Lp.posPart (U t), Lp.continuous_posPart.comp U.continuous⟩
  have hP : P = U := closedTime_path_eq_of_ae_eq hbc P U (by
    filter_upwards [hu] with t ht
    apply Lp.ext
    filter_upwards [ht, Lp.coeFn_posPart (U (Time.toClosed t))] with x hx hx'
    exact hx'.trans (max_eq_left hx))
  intro t
  have hPt : Lp.posPart (U t) = U t := congrArg (fun Q : HPath D b c => Q t) hP
  filter_upwards [Lp.coeFn_posPart (U t)] with x hx
  rw [hPt] at hx
  exact hx.symm ▸ le_max_right _ _

/-- Slices of a nonnegative raw profile give a nonnegative closed energy path
in the cutoff balance. -/
private theorem identified_path_nonnegative {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (hbc : b < c) (U : HPath D b c) {v : Space n × ℝ → ℝ}
    (hv : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), 0 ≤ v z)
    (hU : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice v U (Time.toClosed t)) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ U t x := by
  refine h_path_nonnegative_of_ae hbc U ?_
  rw [← cylinder_measure_eq] at hv
  have ht := Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hv)
  filter_upwards [ht, hU] with t hp hi
  filter_upwards [hp, hi] with x hx hx'
  exact hx' ▸ hx

/-- The spatial gradient of the cutoff vanishes outside its topological
support, as required to localize the flux term in the cutoff balance. -/
private theorem cutoff_gradient_eq_zero {n : ℕ} (χ : Space n → ℝ) {x : Space n}
    (hx : x ∉ tsupport χ) : smoothSpatialGradient χ x = 0 := by
  have hf : fderiv ℝ χ x = 0 := Function.notMem_support.mp (fun h => hx (support_fderiv_subset ℝ h))
  ext i
  change fderiv ℝ χ x (FunctionSpaces.Internal.basisVec i) = 0
  rw [hf, zero_apply]

/-- A ball cylinder has finite measure, including an empty time interval. -/
private theorem ball_cylinder_finite {n : ℕ} (R b c : ℝ) :
    IsFiniteMeasure (volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) b c)) :=
  isFiniteMeasure_restrict.mpr
    ((Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Ioo b c)).measure_lt_top.ne

set_option linter.unusedVariables false in
/-- Nonnegative data and structural flux growth bound the spatial mass in the
cutoff balance (`eq:cutoff-growth`). -/
theorem exists_forcedCutoffGrowth {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (D : Set (Space n)) (hD : IsOpen D) (b c : ℝ) (hbc : b < c)
      (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (U : HPath D b c) (Z : Time b c → Sobolev p hD)
      (d : Time b c → StrongDual ℝ (MixedGraph p hD))
      (R : ℝ) (hR : 0 < R) (hsub : euclideanBall (2 * R) ⊆ D) (t : ClosedTime b c),
      (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder D b c) v G f) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ v z) →
      (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
      IsSlabEnergyPath p hD v G U Z d →
      sliceMass (euclideanBall R) (fun z => (U t : Space n → ℝ) z.1) t.val ≤
        sliceMass (euclideanBall (2 * R)) (fun z => (U (initialTime hbc) : Space n → ℝ) z.1) b +
        sourceMass (spaceTimeCylinder (euclideanBall (2 * R)) b t.val) f +
        ENNReal.ofReal (C / R) *
          gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b t.val) G (p.val - 1) := by
  obtain ⟨K, hK, hcut⟩ := Analysis.Internal.scaled_ball_cutoff_spec (n := n)
  let C := (max 1 Λ) * (K + 1)
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro A hA D hD b c hbc v f G U Z d R hR hsub t hv hv₀ _ hf₀ he
  let χ := Analysis.Internal.scaledBallCutoff (n := n) R
  obtain ⟨hχ, hcχ, hs, hχ01, hone, _, hgrad⟩ := hcut R hR
  have hχone (x : Space n) (hx : x ∈ euclideanBall R) : χ x = 1 :=
    hone x (show spatialLength x < R from hx).le
  have hχzero {x : Space n} (hx : x ∉ euclideanBall (2 * R)) : χ x = 0 :=
    Function.notMem_support.mp (fun hx' => hx (hs (subset_tsupport _ hx')))
  have hbalance := forcedCutoffBalance hn p h₂ ν Λ ν₁ A D hD b c hbc v f G hv U Z d he
    R hR hsub χ hχ hs hχ01 hχone K hgrad t
  have hnon := identified_path_nonnegative hbc U hv₀ he.2.2.2
  let D₁ := euclideanBall (n := n) R
  let D₂ := euclideanBall (n := n) (2 * R)
  have h₁₂ : D₁ ⊆ D₂ := fun x hx => (show spatialLength x < R from hx).trans (by linarith)
  have hm₁ : MeasurableSet D₁ := (Analysis.isOpen_euclideanBall R).measurableSet
  have hχint (τ : ClosedTime b c) : IntegrableOn (fun x => U τ x * χ x) D₂ := by
    let : IsFiniteMeasure (volume.restrict D₂) := isFiniteMeasure_restrict.mpr
      (Analysis.isBounded_euclideanBall (n := n) (2 * R)).measure_lt_top.ne
    have hu₂ : MemLp (U τ : Space n → ℝ) 2 (volume.restrict D₂) :=
      (Lp.memLp (U τ)).mono_measure (Measure.restrict_mono hsub le_rfl)
    exact (hu₂.integrable (by norm_num)).mul_bdd hχ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (hχ01 x).1).trans_le (hχ01 x).2)
  have hnon₂ (τ : ClosedTime b c) : ∀ᵐ x ∂volume.restrict D₂, 0 ≤ U τ x :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (hnon τ)
  have hrestrict (τ : ClosedTime b c) :
      (∫ x in D, U τ x * χ x) = ∫ x in D₂, U τ x * χ x := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hsub
      (fun x hx => by rw [hχzero hx.2, mul_zero])
  have htop : (∫ x in D₁, U t x) ≤ ∫ x in D₂, U t x * χ x := by
    calc
      _ = ∫ x in D₁, U t x * χ x := by
        apply setIntegral_congr_fun hm₁
        intro x hx
        change U t x = U t x * χ x
        rw [hχone x hx, mul_one]
      _ ≤ _ := setIntegral_mono_set (hχint t)
        ((hnon₂ t).mono
          fun x hx => mul_nonneg hx (hχ01 x).1) (Eventually.of_forall h₁₂)
  let t₀ := initialTime hbc
  let Q := spaceTimeCylinder D₂ b t.val
  let μ := volume.restrict Q
  let μ₀ := volume.restrict (spaceTimeCylinder D b c)
  have hQ : Q ⊆ spaceTimeCylinder D b t.val := prod_mono hsub subset_rfl
  have hQt : spaceTimeCylinder D b t.val ⊆ spaceTimeCylinder D b c :=
    prod_mono subset_rfl (Ioo_subset_Ioo_right t.property.2)
  have hμ : μ ≤ μ₀ := Measure.restrict_mono (hQ.trans hQt) le_rfl
  let : IsFiniteMeasure μ := ball_cylinder_finite (2 * R) b t.val
  let a := fun z : Space n × ℝ => inner ℝ (A z (G z)) (smoothSpatialGradient χ z.1)
  let q := fun z : Space n × ℝ => ‖G z‖ ^ (p.val - 1)
  have hG₀ : AEStronglyMeasurable G (cylinderMeasure D b c) :=
    (cylinder_measure_eq D b c).symm ▸ hv.1.rawEnergy.2.1
  have hG' : MemLp G p.q μ₀ := by
    change MemLp G p.q (volume.restrict (spaceTimeCylinder D b c))
    rw [← cylinder_measure_eq]
    exact slabGradient_memLp he.1 hG₀
  have hG : MemLp G p.q μ := hG'.mono_measure hμ
  have hgi : Integrable q μ := by
    exact integrable_norm_rpow_of_le hG.aestronglyMeasurable (p := p.val - 1) (q := p.val)
      (by linarith) p.pos.le (by linarith)
      (by simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne)
  have habound : ∀ᵐ z ∂μ, ‖a z‖ ≤ C / R * q z := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s := Q)) hA.growth] with z hz
    have hcoef : Λ * (K / R) ≤ C / R := by
      have hK' : K ≤ K + 1 := by linarith
      have hC' : Λ * K ≤ C := mul_le_mul (le_max_right _ _) hK' hK
        (zero_le_one.trans (le_max_left _ _))
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hC' hR.le
    calc
      ‖a z‖ ≤ ‖A z (G z)‖ * ‖smoothSpatialGradient χ z.1‖ := norm_inner_le_norm _ _
      _ ≤ (Λ * q z) * (K / R) :=
        mul_le_mul (hz _) (hgrad _) (norm_nonneg _) (mul_nonneg hA.Λ_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = (Λ * (K / R)) * q z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (norm_nonneg _) _)
  have hgχ : AEStronglyMeasurable (fun z : Space n × ℝ => smoothSpatialGradient χ z.1) μ := by
    apply AEStronglyMeasurable.mono_measure _ hμ
    change AEStronglyMeasurable _ (volume.restrict (spaceTimeCylinder D b c))
    rw [← cylinder_measure_eq]
    exact ((FunctionSpaces.Internal.memLp_smoothSpatialGradient (D := D) p hχ hcχ).comp_fst
      (volume.restrict (Ioo b c))).aestronglyMeasurable
  have hai : Integrable a μ :=
    (hgi.const_mul (C / R)).mono'
      ((aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hG.aestronglyMeasurable).inner hgχ)
      habound
  have htransport : -(∫ z in Q, a z) ≤ C / R * ∫ z in Q, q z := by
    rw [← integral_neg, ← integral_const_mul]
    apply integral_mono_ae hai.neg (hgi.const_mul _)
    exact habound.mono fun z hz => (neg_le_abs (a z)).trans (by simpa only [Real.norm_eq_abs] using hz)
  have hfi : Integrable f μ := (hv.1.source_memLp.mono_measure hμ).integrable le_top
  have hfQ : ∀ᵐ z ∂μ, 0 ≤ f z := ae_mono hμ hf₀
  have hsource : (∫ z in Q, f z * χ z.1) ≤ ∫ z in Q, f z := by
    apply integral_mono_ae (hfi.mul_bdd (hχ.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hχ01 z.1).1).trans_le (hχ01 z.1).2)) hfi
    exact hfQ.mono fun z hz => mul_le_of_le_one_right hz (hχ01 z.1).2
  have hbottom : (∫ x in D₂, U t₀ x * χ x) ≤ ∫ x in D₂, U t₀ x := by
    let : IsFiniteMeasure (volume.restrict D₂) := isFiniteMeasure_restrict.mpr
      (Analysis.isBounded_euclideanBall (n := n) (2 * R)).measure_lt_top.ne
    apply integral_mono_ae (hχint t₀)
      (((Lp.memLp (U t₀)).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num))
    exact (hnon₂ t₀).mono
      fun x hx => mul_le_of_le_one_right hx (hχ01 x).2
  have hQmeas : MeasurableSet (spaceTimeCylinder D b t.val) := hD.measurableSet.prod measurableSet_Ioo
  rw [hrestrict t, hrestrict t₀] at hbalance
  have hfEq : (∫ z in spaceTimeCylinder D b t.val, f z * χ z.1) =
      ∫ z in Q, f z * χ z.1 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQmeas hQ (fun z hz => by
      have hx : z.1 ∉ D₂ := fun hx => hz.2 ⟨hx, hz.1.2⟩
      change f z * χ z.1 = 0
      rw [hχzero hx, mul_zero])
  have haEq : (∫ z in spaceTimeCylinder D b t.val, a z) = ∫ z in Q, a z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQmeas hQ (fun z hz => by
      have hx : z.1 ∉ D₂ := fun hx => hz.2 ⟨hx, hz.1.2⟩
      simp only [a, cutoff_gradient_eq_zero χ (fun hm => hx (hs hm)), inner_zero_right])
  change _ = (∫ z in spaceTimeCylinder D b t.val, f z * χ z.1) -
    ∫ z in spaceTimeCylinder D b t.val, a z at hbalance
  rw [hfEq, haEq] at hbalance
  have hreal : (∫ x in D₁, U t x) ≤
      (∫ x in D₂, U t₀ x) + (∫ z in Q, f z) + (C / R) * ∫ z in Q, q z := by
    linarith only [htop, hbalance, htransport, hsource, hbottom]
  have hslice (r : ℝ) (hr : euclideanBall (n := n) r ⊆ D) (τ : ClosedTime b c) :
      ∫⁻ x in euclideanBall r, ENNReal.ofReal (U τ x) =
        ENNReal.ofReal (∫ x in euclideanBall r, U τ x) := by
    let : IsFiniteMeasure (volume.restrict (euclideanBall (n := n) r)) :=
      isFiniteMeasure_restrict.mpr (Analysis.isBounded_euclideanBall (n := n) r).measure_lt_top.ne
    exact (ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp (U τ)).mono_measure (Measure.restrict_mono hr le_rfl)).integrable (by norm_num))
      (ae_mono (Measure.restrict_mono hr le_rfl) (hnon τ))).symm
  have hq₀ : 0 ≤ᵐ[μ] q := ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hb₀ : 0 ≤ ∫ x in D₂, U t₀ x :=
    integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl) (hnon t₀))
  change (∫⁻ x in D₁, ENNReal.ofReal (U t x)) ≤
    (∫⁻ x in D₂, ENNReal.ofReal (U t₀ x)) + sourceMass Q f +
      ENNReal.ofReal (C / R) * gradientMoment Q G (p.val - 1)
  rw [hslice R (h₁₂.trans hsub) t, hslice (2 * R) hsub t₀]
  change _ ≤ _ + (∫⁻ z in Q, ENNReal.ofReal (f z)) +
    ENNReal.ofReal (C / R) * (∫⁻ z in Q, ENNReal.ofReal (q z))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hfQ, ← ofReal_integral_eq_lintegral_ofReal hgi hq₀,
    ← ENNReal.ofReal_mul (div_nonneg hC.le hR.le), ← ENNReal.ofReal_add hb₀ (integral_nonneg_of_ae hfQ),
    ← ENNReal.ofReal_add (add_nonneg hb₀ (integral_nonneg_of_ae hfQ))
      (mul_nonneg (div_nonneg hC.le hR.le) (integral_nonneg_of_ae hq₀))]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The two-term growth bound for the translated flux, as used in the shifted
equation of the forced-flux lemma. -/
private theorem shifted_field_growth_bound {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {a : HilbertVec n} (F : HilbertVec n → HilbertVec n)
    (hF : ∀ ξ, ‖F ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)) (ξ : HilbertVec n) :
    ‖F (a + ξ) - F a‖ ≤
      (max 1 Λ * (2 ^ (p.val - 2) + 1)) *
        (‖ξ‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1)) := by
  have hadd :
      (‖a‖ + ‖ξ‖) ^ (p.val - 1) ≤
        (2 : ℝ) ^ (p.val - 2) * (‖a‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1)) := by
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖a‖₊ ‖ξ‖₊
      (p := p.val - 1) (by linarith)
    have hexp : p.val - 1 - 1 = p.val - 2 := by ring
    exact_mod_cast hexp ▸ h
  have ha := Real.rpow_nonneg (norm_nonneg a) (p.val - 1)
  have hξ := Real.rpow_nonneg (norm_nonneg ξ) (p.val - 1)
  calc
    ‖F (a + ξ) - F a‖ ≤ ‖F (a + ξ)‖ + ‖F a‖ := norm_sub_le _ _
    _ ≤ Λ * ‖a + ξ‖ ^ (p.val - 1) + Λ * ‖a‖ ^ (p.val - 1) :=
      add_le_add (hF _) (hF _)
    _ ≤ Λ * ((2 : ℝ) ^ (p.val - 2) * (‖a‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1))) +
        Λ * ‖a‖ ^ (p.val - 1) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a ξ) (by linarith)).trans hadd) hΛ) _
    _ ≤ Λ * ((2 : ℝ) ^ (p.val - 2) + 1) * (‖ξ‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1)) := by
      nlinarith only [mul_nonneg hΛ hξ]
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- A square-integrable slab density gives the corresponding mixed-graph
volume load for the shifted equation. -/
private theorem slab_volume_load_of_memLp_two {n : ℕ} (p : Exponent) (hp : 2 ≤ p.val)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} {f : Space n × ℝ → ℝ}
    (hf : MemLp f 2 (cylinderMeasure D b c)) :
    ∃ d : Time b c → StrongDual ℝ (MixedGraph p hD), IsSlabVolumeLoad p hD f d := by
  obtain ⟨ft, hm, hs⟩ := Comparison.Internal.exists_l2_dual_time_profile p hp D b c f hf
  let L : ValueLp D →L[ℝ] StrongDual ℝ (MixedGraph p hD) :=
    FunctionSpaces.Internal.sourceMixedAdjoint p hD
  refine ⟨fun t => L (ft t), L.comp_memLp' hm, ?_⟩
  filter_upwards [hs] with t ht
  intro ψ
  change inner ℝ (ft t) ψ.val.snd = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx, Real.inner_apply, mul_comm]

set_option linter.unusedVariables false in
/-- The same-slab shifted field and negative source satisfy the mixed evolution
conditions. -/
theorem exists_forcedShiftConditions {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C c₁ : ℝ), 0 < C ∧ 0 < c₁ ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
      (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      (@PParabolic.Coefficient.IsWeakSolutionWith n p A
        (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) →
      (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) →
      (∃ (U : HPath (euclideanBall (4 * R)) b c)
        (Z : Time b c → Sobolev p (Analysis.isOpen_euclideanBall (n := n) (4 * R)))
        (d : Time b c → StrongDual ℝ (MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R)))),
        IsSlabEnergyPath p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) v G U Z d) →
      let B := shiftedField A G
      (∀ ξ, AEStronglyMeasurable (fun z => B z ξ)
        (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)),
        Continuous (B z) ∧
        (∀ ξ η, ν₁ h₂ * ‖ξ - η‖ ^ p.val ≤ inner ℝ (B z ξ - B z η) (ξ - η)) ∧
        (∀ ξ, ‖B z ξ‖ ≤ C * (‖ξ‖ ^ (p.val - 1) + ‖G z‖ ^ (p.val - 1)) ∧
          c₁ * ‖ξ‖ ^ p.val - C * ‖G z‖ ^ p.val ≤ inner ℝ (B z ξ) ξ)) ∧
      (∃ d : Time b c → StrongDual ℝ (MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R))),
        IsSlabVolumeLoad p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) (-f) d) := by
  let C := max 1 Λ * ((2 : ℝ) ^ (p.val - 2) + 1)
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)
  by_cases hν₁ : 0 < ν₁ h₂
  · refine ⟨C, ν₁ h₂, hC, hν₁, ?_⟩
    intro A hA R hR b c hbc v f G hv _ _ _ hLift
    let D : Set (Space n) := euclideanBall (4 * R)
    let μ := volume.restrict (spaceTimeCylinder D b c)
    have hμ : μ ≤ volume := Measure.restrict_le_self
    obtain ⟨U, Z, d, hE⟩ := hLift
    have hG₀ : AEStronglyMeasurable G (cylinderMeasure D b c) := by
      rw [cylinder_measure_eq]
      exact hv.1.rawEnergy.2.1
    have hG : MemLp G p.q μ := by
      change MemLp G p.q (volume.restrict (spaceTimeCylinder D b c))
      rw [← cylinder_measure_eq]
      exact slabGradient_memLp hE.1 hG₀
    refine ⟨?_, ?_, ?_⟩
    · intro ξ
      exact (aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A hμ (hG.aestronglyMeasurable.add aestronglyMeasurable_const)).sub
        (aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A hμ hG.aestronglyMeasurable)
    · filter_upwards [ae_mono hμ hA.continuous, ae_mono hμ hA.growth,
        ae_mono hμ (hA.uniformMono h₂)] with z hz hg hm
      have hmono (ξ η : HilbertVec n) :
          ν₁ h₂ * ‖ξ - η‖ ^ p.val ≤ inner ℝ (shiftedField A G z ξ - shiftedField A G z η) (ξ - η) := by
        simpa only [wienerMonotonicityConstant_of_two_lt p h₂ ν₁, add_sub_add_left_eq_sub,
          shiftedField, sub_sub_sub_cancel_right] using hm (G z + ξ) (G z + η)
      refine ⟨(hz.comp (continuous_const.add continuous_id)).sub continuous_const, hmono, fun ξ => ⟨?_, ?_⟩⟩
      · exact shifted_field_growth_bound p h₂ hA.Λ_pos.le (A z) hg ξ
      · have hb := hmono ξ 0
        simp only [shiftedField, add_zero, sub_self, sub_zero] at hb
        exact (sub_le_self _ (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _))).trans hb
    · let : IsFiniteMeasure μ := ball_cylinder_finite (4 * R) b c
      have hf : MemLp (-f) 2 μ := hv.1.source_memLp.neg.mono_exponent le_top
      exact slab_volume_load_of_memLp_two p h₂.le (Analysis.isOpen_euclideanBall (4 * R))
        ((cylinder_measure_eq D b c).symm ▸ hf)
  · refine ⟨C, 1, hC, zero_lt_one, ?_⟩
    intro A hA
    exact (hν₁ (by simpa only [wienerMonotonicityConstant_of_two_lt p h₂ ν₁] using hA.ν₁_pos)).elim


open scoped NNReal
open Equation.Internal.LocalEnergy.Weak (ae_spatial_sections)
open FunctionSpaces.Internal.Evolution (integral_timeMeasure_comp)

set_option maxHeartbeats 1500000 in
private theorem mixed_dual_eq_zero_of_smooth {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (L : StrongDual ℝ (MixedGraph p hD))
    (hL : ∀ (φ : Space n → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hDφ : tsupport φ ⊆ D),
      L ⟨WithLp.toLp 1 (Comparison.Internal.supportedSmoothMixedGraph p hD φ hs hc hDφ).val,
        (Comparison.Internal.supportedSmoothMixedGraph p hD φ hs hc hDφ).property⟩ = 0) :
    L = 0 := by
  have hpos (v : MixedGraph p hD) (hv : ∀ᵐ x ∂spatialMeasure D, 0 ≤ v.val.snd x) :
      L v = 0 := by
    obtain ⟨φ, hs, hc, hDφ, _, V, hV, hlim⟩ :=
      Dirichlet.Internal.Resolutivity.Dirichlet.source_positive_graph_smooth_density p hD v hv
    have hg : (fun k => L (V k)) = fun _ => 0 := by
      funext k
      rw [hV k]
      exact hL (φ k) (hs k) (hc k) (hDφ k)
    have hlim' := (L.continuous.tendsto v).comp hlim
    change Tendsto (fun k => L (V k)) atTop (𝓝 (L v)) at hlim'
    rw [hg] at hlim'
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  ext v
  let vpos := FunctionSpaces.Internal.sourceMixedPositivePart hn p hD v
  let vneg := FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (-v)
  have hp := (FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD v).1
  have hn := (FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD (-v)).1
  have hid : vpos - vneg = v := by
    apply FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
    rw [map_sub]
    apply Lp.ext
    have hneg : ((-v).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => -v.val.snd x :=
      Lp.coeFn_neg v.val.snd
    filter_upwards [Lp.coeFn_sub vpos.val.snd vneg.val.snd, hp, hn, hneg] with x hx hpx hnx hng
    change (vpos.val.snd-vneg.val.snd) x = v.val.snd x
    rw [hx, Pi.sub_apply]
    change vpos.val.snd x = _ at hpx
    change vneg.val.snd x = _ at hnx
    rw [hpx, hnx, hng]
    by_cases h : 0 ≤ v.val.snd x
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
  rw [← hid, map_sub, hpos vpos, hpos vneg, sub_zero, zero_apply]
  · exact hn.mono fun _ hx => hx ▸ le_max_right _ _
  · exact hp.mono fun _ hx => hx ▸ le_max_right _ _



set_option maxHeartbeats 1500000 in
private theorem exists_mixed_dual_source_minus_flux {n : ℕ} (p : Exponent) (hp : 2 ≤ p.val)
    {D : Set (Space n)} (hD : IsOpen D) (b c : ℝ)
    (f : Space n × ℝ → ℝ) (F : Space n × ℝ → HilbertVec n)
    (hf : MemLp f 2 (Equation.LocalEnergy.Weak.cylinderMeasure D b c))
    (hF : MemLp F p.dual.q (Equation.LocalEnergy.Weak.cylinderMeasure D b c)) :
    ∃ d : Time b c → StrongDual ℝ (MixedGraph p hD), MemLp d p.dual.q (timeMeasure b c) ∧
      ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
        d t ψ = (∫ x in D, f (x,t.val) * ψ.val.snd x) -
          (∫ x in D, inner ℝ (F (x,t.val)) (ψ.val.fst.val.snd x)) := by
  obtain ⟨ft, Ft, hft, hFt⟩ :=
    Comparison.Internal.exists_mixed_coefficient_classes p hp D b c f F hf hF
  let _ : NormedAddCommGroup (MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (MixedGraph p hD) := FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (MixedGraph p hD)) := inferInstance
  let dualNormed : NormedSpace ℝ (StrongDual ℝ (MixedGraph p hD)) :=
    Existence.Internal.Resolutivity.Dirichlet.dd12ClmSpace (MixedGraph p hD) ℝ
  let _ : NormedSpace ℝ (StrongDual ℝ (MixedGraph p hD)) := dualNormed
  let A : ValueLp D →L[ℝ] StrongDual ℝ (MixedGraph p hD) :=
    FunctionSpaces.Internal.sourceMixedAdjoint p hD
  let B : Lp (HilbertVec n) p.dual.q (spatialMeasure D) →L[ℝ] StrongDual ℝ (MixedGraph p hD) :=
    Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD
  refine ⟨fun t => A (ft t) - B (Ft t), ?_, ?_⟩
  · have hA : MemLp (fun t : Time b c => A (ft t)) p.dual.q (timeMeasure b c) :=
      @ContinuousLinearMap.comp_memLp (Time b c) (ValueLp D) (StrongDual ℝ (MixedGraph p hD))
        inferInstance p.dual.q (timeMeasure b c) inferInstance inferInstance
        ℝ ℝ inferInstance inferInstance inferInstance dualNormed (RingHom.id ℝ) inferInstance A ft
    have hB : MemLp (fun t : Time b c => B (Ft t)) p.dual.q (timeMeasure b c) :=
      @ContinuousLinearMap.comp_memLp (Time b c) (Lp (HilbertVec n) p.dual.q (spatialMeasure D))
        (StrongDual ℝ (MixedGraph p hD)) inferInstance p.dual.q (timeMeasure b c) inferInstance
        inferInstance ℝ ℝ inferInstance inferInstance inferInstance dualNormed (RingHom.id ℝ) inferInstance B Ft
    exact hA.sub hB
  · filter_upwards [hft, hFt] with t hs hg
    intro ψ
    change inner ℝ (ft t) ψ.val.snd -
        Analysis.Internal.fluxLpPairing p (Ft t) ψ.val.fst.val.snd = _
    rw [L2.inner_def, Analysis.Internal.fluxLpPairing_apply]
    apply congrArg₂ Sub.sub
    · apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx, Real.inner_apply, mul_comm]
    · apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]



private theorem memLp_mixed_graph_of_coherent_profiles
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {Z : X → SobolevZero p hD} {U : X → ValueLp D}
    (hZ : MemLp Z p.q μ) (hU : MemLp U p.q μ)
    (h : ∀ᵐ t ∂μ, ((Z t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] U t) :
    ∃ V : X → MixedGraph p hD, MemLp V p.q μ ∧
      ∀ᵐ t ∂μ, (V t).val.fst = Z t ∧ FunctionSpaces.Internal.sourceMixedInclusion p hD (V t) = U t := by
  classical
  let L := MixedGraph p hD
  let F (t : X) := WithLp.toLp 1 (Z t, U t)
  have he : ∀ᵐ t ∂μ, F t ∈ L := h
  let V (t : X) : L := if ht : F t ∈ L then ⟨F t, ht⟩ else 0
  have heq : (fun t => (V t).val) =ᵐ[μ] F := by
    filter_upwards [he] with t ht
    simp only [V, dif_pos ht]
  have hF : MemLp F p.q μ := memLp_prodLp_iff.mpr ⟨hZ, hU⟩
  have hval : MemLp (fun t => (V t).val) p.q μ := hF.ae_eq heq.symm
  have hn : ∀ᵐ t ∂μ, ‖V t‖ = ‖(V t).val‖ := ae_of_all _ fun _ => rfl
  have hVm := Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
    hval.aestronglyMeasurable
  refine ⟨V, hval.congr_norm hVm (hn.mono fun _ hz => hz.symm), ?_⟩
  filter_upwards [heq] with t ht
  change (V t).val.fst = Z t ∧ (V t).val.snd = U t
  rw [ht]
  exact ⟨rfl, rfl⟩



private theorem memLp_of_bounded_nonnegative_finite_mass
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f ∞ μ) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hmass : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ∞) {r : ℝ} (hr : 1 < r) :
    MemLp f (ENNReal.ofReal r) μ := by
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hnonneg).1 hmass.ne
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hnorm := integrable_norm_rpow_iff (p := ENNReal.ofReal r)
    hf.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr0.le] at hnorm
  refine hnorm.mp ((hi.norm.mul_const (lpNorm f ∞ μ ^ (r - 1))).mono'
    ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable hf.aestronglyMeasurable.norm) ?_)
  filter_upwards [ae_le_lpNorm_exponent_top hf] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  by_cases hx0 : ‖f x‖ = 0
  · simp [hx0, Real.zero_rpow hr0.ne']
  · calc
      ‖f x‖ ^ r = ‖f x‖ * ‖f x‖ ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by ring]
        rw [Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)), Real.rpow_one]
      _ ≤ ‖f x‖ * lpNorm f ∞ μ ^ (r - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hr.le))
          (norm_nonneg _)


/-- The compact smooth test in the literal mixed graph. -/
private def smoothMixedTest {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) : MixedGraph p hD :=
  ⟨WithLp.toLp 1 (Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).val,
    (Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).property⟩

private theorem dense_mixed_graph_inclusion {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) : DenseRange (sourceMixedInclusion p hD) := by
  let j := sourceMixedInclusion p hD
  let K := j.range
  have hK : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun g hg => ?_
    have hlocal : LocallyIntegrableOn (g : Space n → ℝ) D volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp g).locallyIntegrable (by norm_num))
    have hz := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal (fun ψ hψ hcψ hsψ => by
      let w := smoothMixedTest p hD ψ hψ hcψ hsψ
      have hw : (j w : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
        ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D).coeFn_toLp
      have horth : inner ℝ (j w) g = 0 := (K.mem_orthogonal g).mp hg _ ⟨w, rfl⟩
      rw [L2.inner_def] at horth
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsψ h)), zero_smul])]
      exact (integral_congr_ae (hw.mono fun x hx => by
        rw [Real.inner_apply, hx, smul_eq_mul, mul_comm])).symm.trans horth)
    apply Lp.ext
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem hD.measurableSet,
      Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hmem hzero
    exact (hx hmem).trans hzero.symm
  have hKt : K.topologicalClosure = ⊤ := by
    rw [← K.orthogonal_orthogonal_eq_closure, hK, Submodule.bot_orthogonal_eq_top]
  intro x
  change x ∈ closure (K : Set (ValueLp D))
  rw [← Submodule.topologicalClosure_coe, hKt]
  exact Submodule.mem_top

set_option maxHeartbeats 900000 in
private theorem mixed_derivative_of_tensors {n : ℕ} (hn : 1 ≤ n) {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    {u f : Space n × ℝ → ℝ} {F : Space n × ℝ → HilbertVec n}
    (htensor : ∀ (ψ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ D → ∀ (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
        tsupport η ⊆ Ioo b c →
        (∫ τ : Time b c, (∫ x in D, u (x,τ.val) * ψ x) * deriv η τ.val ∂timeMeasure b c) =
          -(∫ τ : Time b c, ((∫ x in D, f (x,τ.val) * ψ x) -
            (∫ x in D, inner ℝ (F (x,τ.val)) (smoothSpatialGradient ψ x))) *
            η τ.val ∂timeMeasure b c))
    {V : Time b c → ValueLp D} (hV : MemLp V ∞ (timeMeasure b c))
    (hVraw : ∀ᵐ t ∂timeMeasure b c, (V t : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => u (x, t.val))
    {d : Time b c → StrongDual ℝ (MixedGraph p hD)}
    (hd : MemLp d p.dual.q (timeMeasure b c))
    (hdraw : ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
      d t ψ = (∫ x in D, f (x,t.val) * ψ.val.snd x) -
        (∫ x in D, inner ℝ (F (x,t.val)) (ψ.val.fst.val.snd x))) :
    HasEnergyDerivative (sourceMixedInclusion p hD) V d := by
  let j := sourceMixedInclusion p hD
  let E := MixedGraph p hD
  let _ : NormedSpace ℝ E := FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedSpace ℝ (StrongDual ℝ E) := ContinuousLinearMap.toNormedSpace
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := ℝ) (𝕜' := ℝ)
  let J := FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
  intro w η hη hcη hsη
  have hiV : Integrable (fun t : Time b c => deriv η t.val • J (V t)) (timeMeasure b c) :=
    ((J.comp_memLp' hV).integrable le_top).smul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction (hη.continuous_deriv (by simp)) ∞)
  have hid : Integrable (fun t : Time b c => η t.val • d t) (timeMeasure b c) :=
    (hd.integrable p.dual.q_one_lt.le).smul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction hη.continuous ∞)
  let L : StrongDual ℝ E := ∫ t : Time b c, deriv η t.val • J (V t) ∂timeMeasure b c
  let R : StrongDual ℝ E := ∫ t : Time b c, η t.val • d t ∂timeMeasure b c
  have hL (ψ : E) : L ψ = ∫ t, inner ℝ (V t) (j ψ) * deriv η t.val ∂timeMeasure b c := by
    change (∫ t : Time b c, deriv η t.val • J (V t) ∂timeMeasure b c) ψ = _
    rw [ContinuousLinearMap.integral_apply hiV]
    apply integral_congr_ae
    filter_upwards with t
    change deriv η t.val * J (V t) ψ = _
    rw [FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, mul_comm]
  have hR (ψ : E) : R ψ = ∫ t, d t ψ * η t.val ∂timeMeasure b c := by
    change (∫ t : Time b c, η t.val • d t ∂timeMeasure b c) ψ = _
    rw [ContinuousLinearMap.integral_apply hid]
    apply integral_congr_ae
    exact ae_of_all _ fun t => mul_comm (η t.val) (d t ψ)
  have hz : L + R = 0 := by
    apply mixed_dual_eq_zero_of_smooth hn p hD
    intro ψ hψ hcψ hsψ
    let W := smoothMixedTest p hD ψ hψ hcψ hsψ
    change (L + R) W = _
    have hW : (j W : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
      ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D).coeFn_toLp
    have hWg : (W.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        smoothSpatialGradient ψ :=
      (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).coeFn_toLp
    have hleft : L W = ∫ t : Time b c,
        (∫ x in D, u (x, t.val) * ψ x) * deriv η t.val ∂timeMeasure b c := by
      rw [hL]
      apply integral_congr_ae
      filter_upwards [hVraw] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, hW] with x hx hwx
      rw [Real.inner_apply, hx, hwx, mul_comm]
    have hright : R W = ∫ t : Time b c,
        ((∫ x in D, f (x, t.val) * ψ x) -
          (∫ x in D, inner ℝ (F (x,t.val)) (smoothSpatialGradient ψ x))) *
        η t.val ∂timeMeasure b c := by
      rw [hR]
      apply integral_congr_ae
      filter_upwards [hdraw] with t ht
      rw [ht W]
      congr 1
      exact congrArg₂ Sub.sub
        (integral_congr_ae (hW.mono fun x hx => congrArg (f (x,t.val) * ·) hx))
        (integral_congr_ae (hWg.mono fun x hx => congrArg (inner ℝ (F (x,t.val))) hx))
    rw [add_apply, hleft, hright,
      htensor ψ hψ hcψ hsψ η hη hcη hsη, neg_add_cancel]
  have hz' := DFunLike.congr_fun hz w
  rw [add_apply, hL, hR, zero_apply] at hz'
  exact eq_neg_of_add_eq_zero_left hz'

/-- The signed test pairings recover the components of the flux on compact subsets. -/
private theorem aeMeasurable_flux_of_weak_data {n : ℕ} {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u f : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hu : WeakData p A U u G f) :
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


/-- The tensor identity for a merely integrable designated flux. -/
private theorem integral_tensor_of_memLp_flux {n : ℕ} {p : Exponent}
    {D : Set (Space n)} {b c : ℝ} {A : StructureOperator n} {u f : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hu : @PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder D b c) u G f)
    (huBound : MemLp u ∞ (cylinderMeasure D b c))
    (hF : MemLp (fun z => A z (G z)) p.dual.q (cylinderMeasure D b c))
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ Ioo b c) :
    (∫ τ : Time b c, (∫ x in D, u (x,τ.val) * ψ x) * deriv η τ.val ∂timeMeasure b c) =
      -(∫ τ : Time b c, ((∫ x in D, f (x,τ.val) * ψ x) -
        (∫ x in D, inner ℝ (A (x,τ.val) (G (x,τ.val))) (smoothSpatialGradient ψ x))) *
        η τ.val ∂timeMeasure b c) := by
  open Equation.Internal.LocalEnergy.Weak in
  let φ := compactTensorTest ψ hψ hcψ hsψ η hη hcη hsη
  let μ := cylinderMeasure D b c
  let m := fun z : Space n × ℝ => u z * ψ z.1
  let r := fun z : Space n × ℝ => f z * ψ z.1
  let g := fun z : Space n × ℝ => inner ℝ (A z (G z)) (smoothSpatialGradient ψ z.1)
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hpψ : MemLp ψ 1 (spatialMeasure D) :=
    memLp_one_iff_integrable.mpr
      ((hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hcψ).restrict (s := D))
  have hm : Integrable m μ := huBound.integrable_mul (hpψ.comp_fst (volume.restrict (Ioo b c)))
  have hf : MemLp f ∞ μ := by
    change MemLp f ∞ (cylinderMeasure D b c)
    rw [cylinder_measure_eq]
    exact hu.1.source_memLp
  have hr : Integrable r μ := hf.integrable_mul (hpψ.comp_fst (volume.restrict (Ioo b c)))
  have hg : Integrable g μ := Analysis.Internal.integrable_dual_inner p hF
    ((FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).comp_fst _)
  have hweight {θ : ℝ → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ) :
      MemLp (fun z : Space n × ℝ => θ z.2) ∞ μ := by
    obtain ⟨K, hK⟩ := hcθ.exists_bound_of_continuous hθ
    exact memLp_top_of_bound (hθ.comp continuous_snd).aestronglyMeasurable K (ae_of_all _ fun z => hK z.2)
  have hmi : Integrable (fun z => m z * deriv η z.2) μ :=
    hm.mul_of_top_left (hweight (hη.continuous_deriv (by simp)) hcη.deriv)
  have hgi : Integrable (fun z => g z * η z.2) μ := hg.mul_of_top_left (hweight hη.continuous hcη)
  have hri : Integrable (fun z => r z * η z.2) μ := hr.mul_of_top_left (hweight hη.continuous hcη)
  have heq := hu.2 φ
  rw [← cylinder_measure_eq] at heq
  have he (z : Space n × ℝ) : weakIntegrand A u G φ z =
      -(m z * deriv η z.2) + g z * η z.2 := by
    open Equation.Internal.LocalEnergy.Weak in
    change weakIntegrand A u G (tensorTest ψ η) z = _
    rw [weakIntegrand, testTimeDerivative_tensorTest (hψ.of_le (by simp)) (hη.of_le (by simp)),
      testSpatialGradient_tensorTest (hψ.of_le (by simp)) (hη.of_le (by simp)), inner_smul_right]
    dsimp [m, g]
    ring
  have hsource (z : Space n × ℝ) : f z * φ.val z = r z * η z.2 := by
    change f z * (ψ z.1 * η z.2) = _
    exact (mul_assoc _ _ _).symm
  simp_rw [he, hsource] at heq
  change (∫ z, (-fun y => m y * deriv η y.2) z + g z * η z.2 ∂μ) =
    (∫ z, r z * η z.2 ∂μ) at heq
  rw [integral_add hmi.neg hgi] at heq
  simp only [Pi.neg_apply, integral_neg] at heq
  have tensor (K : Space n × ℝ → ℝ) (θ : ℝ → ℝ)
      (hK : Integrable (fun z => K z * θ z.2) μ) :
      (∫ z, K z * θ z.2 ∂μ) =
        ∫ τ : Time b c, (∫ x in D, K (x,τ.val)) * θ τ.val ∂timeMeasure b c := by
    change (∫ z, K z * θ z.2 ∂(spatialMeasure D).prod (volume.restrict (Ioo b c))) = _
    rw [integral_prod_symm _ hK, integral_timeMeasure_comp (b := b) (T := c)
      (fun τ => (∫ x in D, K (x,τ)) * θ τ)]
    apply integral_congr_ae
    filter_upwards with τ
    exact integral_mul_const _ _
  rw [tensor m (deriv η) hmi, tensor g η hgi, tensor r η hri] at heq
  have htμ := Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving b c
  have htr : Integrable (fun τ : Time b c => (∫ x in D, r (x,τ.val)) * η τ.val)
      (timeMeasure b c) := by
    apply (htμ.integrable_comp_of_integrable hri.integral_prod_right).congr
    filter_upwards with τ
    change (∫ x in D, r (x,τ.val) * η τ.val) = _
    exact integral_mul_const _ _
  have htg : Integrable (fun τ : Time b c => (∫ x in D, g (x,τ.val)) * η τ.val)
      (timeMeasure b c) := by
    apply (htμ.integrable_comp_of_integrable hgi.integral_prod_right).congr
    filter_upwards with τ
    change (∫ x in D, g (x,τ.val) * η τ.val) = _
    exact integral_mul_const _ _
  change (∫ τ : Time b c, (∫ x in D, m (x,τ.val)) * deriv η τ.val ∂timeMeasure b c) =
    -(∫ τ : Time b c, ((∫ x in D, r (x,τ.val)) - ∫ x in D, g (x,τ.val)) *
      η τ.val ∂timeMeasure b c)
  simp_rw [sub_mul]
  rw [integral_sub htr htg]
  linarith only [heq]

/-- A raw gradient profile has a product-measurable representative with its
actual slices, even when the prescribed raw function is only slice-measurable. -/
private theorem exists_joint_slab_gradient {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} {b c : ℝ} {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {Z : Time b c → Sobolev p hD} (hZ : IsSlabSobolevProfile p hD v G Z) :
    ∃ G' : Space n × ℝ → HilbertVec n, MemLp G' p.q (cylinderMeasure D b c) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b c), (fun x => G' (x,t)) =ᵐ[spatialMeasure D] fun x => G (x,t) := by
  let proj : Sobolev p hD →L[ℝ] GradientLp p D :=
    (WithLp.sndL p.q ℝ _ _).comp (Sobolev p hD).subtypeL
  let g (t : Time b c) : GradientLp p D := proj (Z t)
  have hgm : MemLp g p.q (timeMeasure b c) := proj.comp_memLp' hZ.1
  obtain ⟨e, _, he⟩ := FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry
    D b c (E := HilbertVec n) p.q p.q_lt_top.ne
  let F := e.symm (hgm.toLp g)
  let F' (z : Space n × ℝ) := if ht : z.2 ∈ Ioo b c then F (z.1, ⟨z.2, ht⟩) else 0
  have hext (z : Space n × Time b c) : F' (z.1,z.2.val) = F z := dif_pos z.2.property
  refine ⟨F', memLp_spaceTimeMeasure_iff.mp
    ((Lp.memLp F).ae_eq (ae_of_all _ fun z => (hext z).symm)), ?_⟩
  apply Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [he (hgm.toLp g), hgm.coeFn_toLp, hZ.2] with t he' heq hZ'
  have hs : (g t : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => G (x,t.val)) := hZ'.2
  have hFt : (fun x => F' (x,t.val)) =ᵐ[spatialMeasure D] fun x => F (x,t) :=
    ae_of_all _ fun x => hext (x,t)
  exact hFt.trans (he'.symm.trans (heq ▸ hs))

/-- A.e. equality of the spatial sections of two jointly measurable fields
identifies the fields in the product measure. -/
private theorem ae_eq_of_joint_sections
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace E] [SecondCountableTopology E]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {F H : X × Y → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hH : AEStronglyMeasurable H (μ.prod ν))
    (h : ∀ᵐ y ∂ν, (fun x => F (x,y)) =ᵐ[μ] fun x => H (x,y)) :
    F =ᵐ[μ.prod ν] H := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hFm := hF.ae_eq_mk
  have hHm := hH.ae_eq_mk
  have hsec {P Q : X × Y → E} (hp : P =ᵐ[μ.prod ν] Q) :
      ∀ᵐ y ∂ν, (fun x => P (x,y)) =ᵐ[μ] fun x => Q (x,y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  have heq : hF.mk F =ᵐ[μ.prod ν] hH.mk H := by
    have hm := measurableSet_eq_fun hF.stronglyMeasurable_mk.measurable
      hH.stronglyMeasurable_mk.measurable
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    filter_upwards [hsec hFm, hsec hHm, h] with y hy hy' hy''
    exact hy.symm.trans (hy''.trans hy')
  exact hFm.trans (heq.trans hHm.symm)

/-- The weak test data make the signed physical flux measurable, and the two
full Sobolev profiles give its joint dual exponent. -/
private theorem memLp_shifted_slab_flux {n : ℕ} {p : Exponent}
    {D : Set (Space n)} {hD : IsOpen D} {b c ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {u v f : Space n × ℝ → ℝ} {J G : Space n × ℝ → HilbertVec n}
    {Zu Zv : Time b c → Sobolev p hD}
    (hu : IsSlabSobolevProfile p hD u J Zu) (hv : IsSlabSobolevProfile p hD v G Zv)
    (hw : WeakData p (shiftedField A J) (spaceTimeCylinder D b c) (v - u) (G - J) f) :
    MemLp (fun z => shiftedField A J z ((G - J) z)) p.dual.q (cylinderMeasure D b c) := by
  obtain ⟨J', hJ', hJraw⟩ := exists_joint_slab_gradient hu
  obtain ⟨G', hG', hGraw⟩ := exists_joint_slab_gradient hv
  have hle : cylinderMeasure D b c ≤ volume := by
    rw [cylinder_measure_eq]
    exact Measure.restrict_le_self
  have hF := (memLp_flux p (ν := ν) (Λ := Λ) A hle hG').sub
    (memLp_flux p (ν := ν) (Λ := Λ) A hle hJ')
  have hFa : AEStronglyMeasurable (fun z => shiftedField A J z ((G - J) z))
      (cylinderMeasure D b c) := by
    rw [cylinder_measure_eq]
    exact (aeMeasurable_flux_of_weak_data hw).aestronglyMeasurable
  apply hF.ae_eq
  apply ae_eq_of_joint_sections hF.aestronglyMeasurable hFa
  filter_upwards [hJraw, hGraw] with t htJ htG
  filter_upwards [htJ, htG] with x hxJ hxG
  simp only [Pi.sub_apply, shiftedField, ← hxJ, ← hxG, add_sub_cancel]

/-- A nonzero bottom pivot would force a positive lower bound for all short
initial square averages of the identified raw value. -/
private theorem signed_path_initial_zero {n : ℕ} {D : Set (Space n)} {b c : ℝ} (hbc : b < c)
    {w : Space n × ℝ → ℝ} (U : HPath D b c)
    (hU : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice w U (Time.toClosed t))
    (hinit : Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
       positiveInitialSquareAverage D b w ε ε.2)
       (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    HasInitialTrace U hbc.le 0 := by
  let I := initialTime hbc
  change U I = 0
  by_contra hne
  let K := ‖U I‖ ^ 2 / 2
  have hK : 0 < K := div_pos (pow_pos (norm_pos_iff.mpr hne) 2) (by norm_num)
  let F : ℝ → ℝ := fun t => ‖U (projIcc b c hbc.le t)‖ ^ 2
  have hF : Continuous F := (U.continuous.comp continuous_projIcc).norm.pow 2
  have hFb : F b = ‖U I‖ ^ 2 := by
    change ‖U (projIcc b c hbc.le b)‖ ^ 2 = ‖U I‖ ^ 2
    rw [show projIcc b c hbc.le b = I from projIcc_of_mem _ I.property]
  have hnear : ∀ᶠ t in 𝓝 b, K < F t := hF.continuousAt (lt_mem_nhds (by rw [hFb]; dsimp [K] at hK ⊢; linarith only [hK]))
  obtain ⟨δ, hδ, hnear'⟩ := Metric.eventually_nhds_iff.mp hnear
  have hUreal : ∀ᵐ t ∂volume.restrict (Ioo b c),
      ∫⁻ x in D, ENNReal.ofReal ((w (x,t)) ^ 2) = ENNReal.ofReal (F t) := by
    apply Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hU] with t ht
    let V := U (Time.toClosed t)
    have hV : V = U (projIcc b c hbc.le t.val) := by
      rw [show projIcc b c hbc.le t.val = Time.toClosed t from
        projIcc_of_mem _ (Time.toClosed t).property]
    have hnorm : (∫ x in D, (V x) ^ 2) = ‖V‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change V x ^ 2 = inner ℝ (V x) (V x)
        rw [Real.inner_apply, pow_two]
    have hi : Integrable (fun x => (V x) ^ 2) (spatialMeasure D) := (Lp.memLp V).integrable_sq
    change (∫⁻ x in D, ENNReal.ofReal ((w (x,t.val)) ^ 2)) = _
    calc
      _ = ∫⁻ x in D, ENNReal.ofReal ((V x) ^ 2) := lintegral_congr_ae
        (ht.mono fun _ hx => congrArg (fun y : ℝ => ENNReal.ofReal (y ^ 2)) hx)
      _ = ENNReal.ofReal (∫ x in D, (V x) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)).symm
      _ = _ := by rw [hnorm, hV]
  have hnearε : ∀ᶠ ε : {ε : ℝ // 0 < ε} in Filter.comap Subtype.val (𝓝[>] (0 : ℝ)),
      ε.val < min δ (c - b) := by
    exact (tendsto_comap.eventually
      (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ (sub_pos.mpr hbc)))))
  have hlower : ∀ᶠ ε : {ε : ℝ // 0 < ε} in Filter.comap Subtype.val (𝓝[>] (0 : ℝ)),
      ENNReal.ofReal K ≤ positiveInitialSquareAverage D b w ε ε.2 := by
    filter_upwards [hnearε] with ε hε
    have hεc := hε.trans_le (min_le_right _ _)
    have hεδ := hε.trans_le (min_le_left _ _)
    let T := Ioo b (b + ε.val)
    have hsub : T ⊆ Ioo b c := Ioo_subset_Ioo_right (by linarith)
    have hlow : ∀ᵐ t ∂volume.restrict T, ENNReal.ofReal K ≤ ∫⁻ x in D, ENNReal.ofReal ((w (x,t)) ^ 2) := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hUreal,
        ae_restrict_mem (measurableSet_Ioo (a := b) (b := b+ε.val))] with t ht ht'
      rw [ht]
      apply ENNReal.ofReal_le_ofReal
      apply (hnear' ?_).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1.le)]
      linarith [ht'.2]
    have hμ : (volume.restrict T) univ = ENNReal.ofReal ε.val := by simp [T]
    calc
      ENNReal.ofReal K = (ENNReal.ofReal ε.val)⁻¹ *
          (∫⁻ _ : ℝ, ENNReal.ofReal K ∂volume.restrict T) := by
        rw [lintegral_const, Measure.restrict_apply_univ, show volume T = ENNReal.ofReal ε.val by
          simpa using hμ, mul_comm (ENNReal.ofReal K), ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ε.2) ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_ae hlow)
  have : NeBot (Filter.comap (Subtype.val : {ε : ℝ // 0 < ε} → ℝ) (𝓝[>] (0 : ℝ))) := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    have hs' : s ∩ Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := inter_mem hs self_mem_nhdsWithin
    obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem hs'
    exact ⟨⟨x, hx'⟩, hx⟩
  exact (ENNReal.ofReal_pos.mpr hK).not_ge (ge_of_tendsto hinit hlower)

open Obstacle.Internal (sourceMixedNegativeLevelPart sourceMixedNegativeLevelPart_spec
  sourceMixedGraph_gradient_zero_on_level)
open FunctionSpaces.Internal (sourceMixedPositivePart sourceMixedPositivePart_spec)
open Equation.Internal.LocalEnergy.Weak (cappedPositivePart cappedPositiveEnergy
  cappedPositiveEnergy_hasDerivAt cappedPositivePart_lipschitz)

private def mixedCap {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (k : Ici (0 : ℝ)) (z : MixedGraph p hD) : MixedGraph p hD :=
  sourceMixedPositivePart hn p hD z - sourceMixedNegativeLevelPart hn p hD k (-z)

/-- The cap is the difference of the zero-level and upper-level positive parts. -/
private theorem mixed_cap_value {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (k : Ici (0 : ℝ)) (z : MixedGraph p hD) :
    ((mixedCap hn p hD k z).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => cappedPositivePart k.val (z.val.snd x) := by
  let a := sourceMixedPositivePart hn p hD z
  let b := sourceMixedNegativeLevelPart hn p hD k (-z)
  have he := Lp.coeFn_sub a.val.snd b.val.snd
  have hn' := Lp.coeFn_neg z.val.snd
  filter_upwards [he, hn', (sourceMixedPositivePart_spec hn p hD z).1,
    (sourceMixedNegativeLevelPart_spec hn p hD k (-z)).1] with x hx hx' ha hb
  change (a.val.snd - b.val.snd) x = _
  rw [hx, Pi.sub_apply]
  change a.val.snd x = _ at ha
  change b.val.snd x = _ at hb
  rw [ha, hb]
  change ((-z).val.snd : Space n → ℝ) x = -z.val.snd x at hx'
  rw [hx']
  rcases le_total (z.val.snd x) 0 with hz | hz
  · rw [cappedPositivePart, max_eq_right hz, min_eq_right k.property]
    have hk : 0 ≤ k.val := k.property
    have h : -k.val - -z.val.snd x ≤ 0 := by linarith only [hz, hk]
    rw [max_eq_right h, sub_zero]
  · rw [cappedPositivePart, max_eq_left hz]
    rcases le_total (z.val.snd x) k.val with h | h
    · have h' : -k.val - -z.val.snd x ≤ 0 := by linarith
      rw [max_eq_right h', sub_zero, min_eq_right h]
    · have h' : 0 ≤ -k.val - -z.val.snd x := by linarith
      rw [max_eq_left h', min_eq_left h]
      ring

set_option maxHeartbeats 850000 in
/-- Borel measurability on the mixed graph follows from its injective Hilbert
projection and the scalar Lipschitz cap on the Hilbert space. -/
private theorem memLp_mixed_cap {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (k : Ici (0 : ℝ)) {b c : ℝ} {Z : Time b c → MixedGraph p hD}
    (hZ : MemLp Z p.q (timeMeasure b c)) :
    MemLp (fun t => mixedCap hn p hD k (Z t)) p.q (timeMeasure b c) := by
  let j := sourceMixedInclusion p hD
  let V := MixedGraph p hD
  let H := ValueLp D
  let : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let : CompleteSpace V := FunctionSpaces.Internal.sourceMixedGraph_complete p hD
  let : SecondCountableTopology (Lp ℝ p.q (spatialMeasure D)) := inferInstance
  let : SecondCountableTopology (Lp (HilbertVec n) p.q (spatialMeasure D)) := inferInstance
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (Lp ℝ 2 (spatialMeasure D)))
  let : PolishSpace V := inferInstanceAs (PolishSpace (MixedGraph p hD))
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hj : MeasurableEmbedding j := j.continuous.measurableEmbedding
    (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
  let cap := cappedPositivePart_lipschitz k.val
  have hz : cappedPositivePart k.val 0 = 0 := by
    change min k.val (max 0 0) = 0
    rw [max_self, min_eq_right k.property]
  have he (z : V) : j (mixedCap hn p hD k z) = cap.compLp hz (j z) := by
    apply Lp.ext
    exact (mixed_cap_value hn p hD k z).trans (cap.coeFn_compLp hz (j z)).symm
  have hm : AEMeasurable (fun t => j (mixedCap hn p hD k (Z t))) (timeMeasure b c) := by
    simp_rw [he]
    exact ((cap.continuous_compLp hz).comp_aestronglyMeasurable
      (j.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)).aemeasurable
  have hmeas : AEStronglyMeasurable (fun t => mixedCap hn p hD k (Z t)) (timeMeasure b c) :=
    (hj.aemeasurable_comp_iff.mp hm).aestronglyMeasurable
  have hbound : MemLp (fun t => ‖Z t‖ + ‖-Z t‖) p.q (timeMeasure b c) :=
    hZ.norm.add hZ.neg.norm
  apply hbound.mono' hmeas
  filter_upwards with t
  exact (norm_sub_le _ _).trans (add_le_add (sourceMixedPositivePart_spec hn p hD _).2.2.2
    (sourceMixedNegativeLevelPart_spec hn p hD k _).2.2.2)

private theorem time_norm_eq {X : Type*} [NormedAddCommGroup X] (b T : ℝ) (q : ℝ≥0∞) (w : ℝ → X) :
    eLpNorm (fun t : Time b T => w t.val) q (timeMeasure b T) =
      eLpNorm w q (volume.restrict (Icc b T)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := b) (b := T)),
    ← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
  rfl


open Equation.Internal.LocalEnergy.Weak (memLp_timeMeasure_iff) in
private theorem time_mem_lp_iff {X : Type*} [NormedAddCommGroup X]
    {b T : ℝ} {q : ℝ≥0∞} {w : ℝ → X} :
    MemLp (fun t : Time b T => w t.val) q (timeMeasure b T) ↔
      MemLp w q (volume.restrict (Ioo b T)) := memLp_timeMeasure_iff

private theorem tendsto_time_translate {X : Type*} [NormedAddCommGroup X]
    (p : Exponent) {w : ℝ → X} (hw : MemLp w p.q volume) :
    Tendsto (fun h : ℝ => eLpNorm (fun t => w (t + h) - w t) p.q volume) (𝓝 0) (𝓝 0) := by
  have hn : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have h := (Analysis.Internal.tendsto_eLpNorm_translate_sub p hw).comp hn
  change Tendsto (fun h : ℝ => eLpNorm (fun t => w (t - -h) - w t) p.q volume)
    (𝓝 0) (𝓝 0) at h
  simpa only [sub_neg_eq_add] using h

private theorem continuous_memLp_on_Icc {X : Type*} [NormedAddCommGroup X]
    {f : ℝ → X} (hf : Continuous f) (s t : ℝ) (q : ℝ≥0∞) :
    MemLp f q (volume.restrict (Icc s t)) := by
  let : IsFiniteMeasure (volume.restrict (Icc s t)) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc s t))
  exact (memLp_const C).mono' hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hC x hx)

private theorem integral_scalar_quotient_limit {F : ℝ → ℝ} (hF : Continuous F)
    {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun h : ℝ => ∫ x in Icc s t, h⁻¹ * (F (x+h) - F x))
      (𝓝[>] 0) (𝓝 (F t - F s)) := by
  have havg (x : ℝ) : Tendsto (fun h : ℝ => h⁻¹ * ∫ r in x..x+h, F r)
      (𝓝[>] 0) (𝓝 (F x)) := by
    have H := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable x x)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
    have H' := H.tendsto_slope_zero_right
    simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] using H'
  apply ((havg t).sub (havg s)).congr
  intro h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (show IntervalIntegrable (fun x => F (x+h)) volume s t from
      (hF.comp (continuous_add_const h)).intervalIntegrable s t)
      (hF.intervalIntegrable s t), intervalIntegral.integral_comp_add_right]
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) s (s+h)) (hF.intervalIntegrable (s+h) (t+h))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) s t) (hF.intervalIntegrable t (t+h))
  rw [← mul_sub]
  apply congrArg (h⁻¹ * ·)
  linarith only [ha, hb]


open FunctionSpaces.Internal.Evolution
open FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual hToDual_apply forward_difference_quotients)

private theorem time_zero_extend_coe {X : Type*} [Zero X] {b T : ℝ}
    (f : Time b T → X) (t : Time b T) : IntervalPartition.zeroExtend f t.val = f t := by
  rw [IntervalPartition.zeroExtend, dif_pos t.property]

private theorem time_zero_extend_memLp {X : Type*} [NormedAddCommGroup X]
    {b T : ℝ} {q : ℝ≥0∞} {f : Time b T → X} (hf : MemLp f q (timeMeasure b T)) :
    MemLp (IntervalPartition.zeroExtend f) q volume := by
  have hres : MemLp (IntervalPartition.zeroExtend f) q (volume.restrict (Ioo b T)) :=
    time_mem_lp_iff.mp (by simpa only [time_zero_extend_coe] using hf)
  rw [← memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet] at hres
  exact hres.ae_eq (Eventually.of_forall fun x => by
    by_cases hx : x ∈ Ioo b T <;> simp [hx, IntervalPartition.zeroExtend])

private theorem continuous_pivot_difference {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (hbt : b < T) (p : Exponent) (j : V →L[ℝ] H)
    (Z : C(ClosedTime b T, H)) {d : Time b T → StrongDual ℝ V}
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasEnergyDerivative j (fun t => Z (Time.toClosed t)) d)
    {s t : ℝ} (hbs : b < s) (hst : s ≤ t) (htT : t < T) :
    Tendsto (fun h : ℝ => eLpNorm (fun x =>
      h⁻¹ • hToDual j (Z (projIcc b T hbt.le (x+h)) - Z (projIcc b T hbt.le x)) -
        IntervalPartition.zeroExtend d x) p.dual.q (volume.restrict (Icc s t)))
      (𝓝[>] 0) (𝓝 0) := by
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let U : ℝ → StrongDual ℝ V := fun x => hToDual j (Z (projIcc b T hbt.le x))
  have hU : Continuous U := (hToDual j).continuous.comp (Z.continuous.comp continuous_projIcc)
  have he (τ : Time b T) : U τ.val = hToDual j (Z (Time.toClosed τ)) := by
    dsimp only [U]
    rw [show projIcc b T hbt.le τ.val = Time.toClosed τ from
      projIcc_of_mem _ (Time.toClosed τ).property]
  have hu : MemLp (fun τ : Time b T => U τ.val) p.dual.q (timeMeasure b T) :=
    time_mem_lp_iff.mpr ((continuous_memLp_on_Icc hU b T p.dual.q).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  have hweak (L : StrongDual ℝ (StrongDual ℝ V)) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo b T) :
      (∫ τ : Time b T, L (U τ.val) * deriv φ τ.val ∂timeMeasure b T) =
        -(∫ τ : Time b T, L (d τ) * φ τ.val ∂timeMeasure b T) := by
    have hφ' := hφ.continuous_deriv (by simp)
    obtain ⟨C₁, hC₁⟩ := hc.deriv.exists_bound_of_continuous hφ'
    obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuous hφ.continuous
    have hi₁ : Integrable (fun τ : Time b T => deriv φ τ.val • U τ.val)
        (timeMeasure b T) := (hu.integrable p.dual.q_one_lt.le).bdd_smul C₁
      (hφ'.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun τ : Time b T => hC₁ τ.val)
    have hi₂ : Integrable (fun τ : Time b T => φ τ.val • d τ)
        (timeMeasure b T) := (hd.integrable p.dual.q_one_lt.le).bdd_smul C₂
      (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun τ : Time b T => hC₂ τ.val)
    have hvec : (∫ τ : Time b T, deriv φ τ.val • U τ.val ∂timeMeasure b T) =
        -(∫ τ, φ τ.val • d τ ∂timeMeasure b T) := by
      ext v
      let ev : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      change ev (∫ τ : Time b T, deriv φ τ.val • U τ.val ∂timeMeasure b T) =
        ev (-(∫ τ, φ τ.val • d τ ∂timeMeasure b T))
      rw [map_neg, ← ev.integral_comp_comm hi₁, ← ev.integral_comp_comm hi₂]
      simpa only [map_smul, smul_eq_mul, ev, ContinuousLinearMap.apply_apply, he,
        hToDual_apply, mul_comm] using hder v φ hφ hc hs
    have hL := congrArg L hvec
    rw [map_neg, ← L.integral_comp_comm hi₁, ← L.integral_comp_comm hi₂] at hL
    simpa only [map_smul, smul_eq_mul, mul_comm] using hL
  have hl := (forward_difference_quotients hbt p.dual.q p.dual.q_lt_top.ne
    (fun τ : Time b T => U τ.val) d hu hd hweak hbs hst htT).2
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htT))] with h hh hsmall
  rw [← time_norm_eq]
  congr 1
  funext x
  have hx : x.val ∈ Ioo b T := ⟨hbs.trans x.property.1, x.property.2.trans htT⟩
  have hxh : x.val + h ∈ Ioo b T := ⟨by linarith [hx.1, show 0 < h from hh],
    by linarith [x.property.2, show h < T-t from hsmall]⟩
  rw [IntervalPartition.zeroExtend, dif_pos hxh, IntervalPartition.zeroExtend, dif_pos hx, map_sub]

set_option maxHeartbeats 850000 in
private theorem dual_pairing_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {μ : Measure ℝ} {a : ℝ → V} {d : ℝ → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ) :
    Integrable (fun x => d x (a x)) μ := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let E : StrongDual ℝ V →L[ℝ] V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ : V →L[ℝ] StrongDual ℝ V →L[ℝ] ℝ).flip
  have h := E.memLp_of_bilin 1 hd ha
  exact memLp_one_iff_integrable.mp h

private theorem dual_pairing_integral_tendsto {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {μ : Measure ℝ} {a : ℝ → V} {d : ℝ → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ)
    {ι : Type*} {l : Filter ι} {A : ι → ℝ → V} {D : ι → ℝ → StrongDual ℝ V}
    (hA : ∀ i, MemLp (A i) p.q μ) (hD : ∀ i, MemLp (D i) p.dual.q μ)
    (hAl : Tendsto (fun i => eLpNorm (A i - a) p.q μ) l (𝓝 0))
    (hDl : Tendsto (fun i => eLpNorm (D i - d) p.dual.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, D i x (A i x) ∂μ) l (𝓝 (∫ x, d x (a x) ∂μ)) := by
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let B := (NormedSpace.inclusionInDoubleDual ℝ V).lpPairing μ p.q p.dual.q
  have hA' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' A hA a ha).mpr hAl
  have hD' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D hD d hd).mpr hDl
  have hcontinuous : Continuous (fun z : Lp V p.q μ × Lp (StrongDual ℝ V) p.dual.q μ =>
      B z.1 z.2) := (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have he (f : ℝ → V) (g : ℝ → StrongDual ℝ V) (hf : MemLp f p.q μ)
      (hg : MemLp g p.dual.q μ) : B (hf.toLp f) (hg.toLp g) = ∫ x, g x (f x) ∂μ := by
    rw [show B (hf.toLp f) (hg.toLp g) = ∫ x, hg.toLp g x (hf.toLp f x) ∂μ from
      (NormedSpace.inclusionInDoubleDual ℝ V).lpPairing_eq_integral _ _]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hlim := (hcontinuous.tendsto _).comp (hA'.prodMk_nhds hD')
  change Tendsto (fun i => B ((hA i).toLp (A i)) ((hD i).toLp (D i))) l
    (𝓝 (B (ha.toLp a) (hd.toLp d))) at hlim
  simpa only [he] using hlim

set_option maxHeartbeats 1500000 in
/-- Integrate the forward convexity bounds over any compact interior interval. -/
private theorem convex_pivot_chain {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (hbt : b < T) (p : Exponent) (j : V →L[ℝ] H)
    (Z : C(ClosedTime b T, H)) {d : Time b T → StrongDual ℝ V}
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasEnergyDerivative j (fun t => Z (Time.toClosed t)) d)
    {w : Time b T → V} (hw : MemLp w p.q (timeMeasure b T))
    (Φ : H → ℝ) (hΦ : Continuous Φ) (G : H → H)
    (hsupport : ∀ a c : H, inner ℝ (c-a) (G a) ≤ Φ c - Φ a ∧
      Φ c - Φ a ≤ inner ℝ (c-a) (G c))
    (hvalue : ∀ᵐ τ ∂timeMeasure b T, j (w τ) = G (Z (Time.toClosed τ))) :
    ∀ s t : ClosedTime b T, s.val ≤ t.val →
      Φ (Z t) - Φ (Z s) = ∫ τ, d τ (w τ) ∂timeSliceMeasure s t := by
  let z : ℝ → H := fun x => Z (projIcc b T hbt.le x)
  let f : ℝ → ℝ := Φ ∘ z
  have hz : Continuous z := Z.continuous.comp continuous_projIcc
  have hf : Continuous f := hΦ.comp hz
  have hzclosed (t : ClosedTime b T) : z t.val = Z t := by
    dsimp only [z]
    rw [projIcc_of_mem _ t.property]
  let W := IntervalPartition.zeroExtend w
  let D := IntervalPartition.zeroExtend d
  let g : ℝ → ℝ := fun x => D x (W x)
  have hW : MemLp W p.q volume := time_zero_extend_memLp hw
  have hD : MemLp D p.dual.q volume := time_zero_extend_memLp hd
  have hg : Integrable g volume := dual_pairing_integrable p hW hD
  have hgtime (τ : Time b T) : g τ.val = d τ (w τ) := by
    dsimp only [g, D, W]
    rw [time_zero_extend_coe, time_zero_extend_coe]
  have hval : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → j (W x) = G (z x) := by
    apply ae_mem_Ioo_imp_of_ae_timeMeasure
    filter_upwards [hvalue] with τ hτ
    change j (IntervalPartition.zeroExtend w τ.val) = G (z (Time.toClosed τ).val)
    rw [time_zero_extend_coe, hzclosed (Time.toClosed τ)]
    exact hτ
  have hinc (s t : ℝ) (hbs : b < s) (hst : s ≤ t) (htT : t < T) :
      f t - f s = ∫ x in s..t, g x := by
    let μ := volume.restrict (Icc s t)
    let Q := fun (h x : ℝ) => h⁻¹ • hToDual j (z (x+h) - z x)
    let R := fun (h x : ℝ) => W (x+h)
    let M := fun (h x : ℝ) => h⁻¹ * (f (x+h) - f x)
    have hWμ : MemLp W p.q μ := hW.restrict _
    have hDμ : MemLp D p.dual.q μ := hD.restrict _
    have hR (h : ℝ) : MemLp (R h) p.q μ :=
      (hW.comp_measurePreserving (measurePreserving_add_right volume h)).restrict _
    have hQ (h : ℝ) : MemLp (Q h) p.dual.q μ :=
      continuous_memLp_on_Icc (by dsimp only [Q]; fun_prop) s t p.dual.q
    have hM (h : ℝ) : Integrable (M h) μ :=
      (continuous_memLp_on_Icc (by dsimp only [M]; fun_prop) s t 1).integrable le_rfl
    have hQl : Tendsto (fun h => eLpNorm (Q h - D) p.dual.q μ) (𝓝[>] 0) (𝓝 0) :=
      continuous_pivot_difference hbt p j Z hd hder hbs hst htT
    have hRl : Tendsto (fun h => eLpNorm (R h - W) p.q μ) (𝓝[>] 0) (𝓝 0) := by
      have hl := (tendsto_time_translate p hW).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
      apply ENNReal.tendsto_nhds_zero.mpr
      intro ε hε
      filter_upwards [hl.eventually (gt_mem_nhds hε)] with h hh
      exact (eLpNorm_restrict_le (R h - W) p.q volume (Icc s t)).trans hh.le
    have hlow := dual_pairing_integral_tendsto p hWμ hDμ (fun _ => hWμ) hQ
      (by simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds) hQl
    have hupp := dual_pairing_integral_tendsto p hWμ hDμ hR hQ hRl hQl
    have hbnd : ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ᵐ x ∂μ, Q h x (W x) ≤ M h x) ∧ (∀ᵐ x ∂μ, M h x ≤ Q h x (R h x)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htT))] with h hh hsmall
      have hh' : 0 < h := hh
      have hsmall' : h < T-t := hsmall
      have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hval
      have hpt : ∀ᵐ x ∂μ, Q h x (W x) ≤ M h x ∧ M h x ≤ Q h x (R h x) := by
        filter_upwards [ae_restrict_of_ae hval, ae_restrict_of_ae hshift,
          ae_restrict_mem measurableSet_Icc] with x hx hx' hxt
        have h₀ : x ∈ Ioo b T := ⟨hbs.trans_le hxt.1, hxt.2.trans_lt htT⟩
        have h₁ : x+h ∈ Ioo b T := ⟨by linarith [h₀.1], by linarith [hxt.2]⟩
        have he₀ := hx h₀
        have he₁ := hx' h₁
        dsimp only [Q, M, R, f, Function.comp_apply]
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          hToDual_apply, hToDual_apply, he₀, he₁]
        exact ⟨mul_le_mul_of_nonneg_left (hsupport (z x) (z (x+h))).1 (inv_nonneg.mpr hh'.le),
          mul_le_mul_of_nonneg_left (hsupport (z x) (z (x+h))).2 (inv_nonneg.mpr hh'.le)⟩
      exact ⟨hpt.mono fun _ hx => hx.1, hpt.mono fun _ hx => hx.2⟩
    have hmid : Tendsto (fun h => ∫ x, M h x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, g x ∂μ)) := by
      apply hlow.squeeze' hupp
      · filter_upwards [hbnd] with h hh
        exact integral_mono_ae (dual_pairing_integrable p hWμ (hQ h)) (hM h) hh.1
      · filter_upwards [hbnd] with h hh
        exact integral_mono_ae (hM h) (dual_pairing_integrable p (hR h) (hQ h)) hh.2
    rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
    exact tendsto_nhds_unique (integral_scalar_quotient_limit hf hst) hmid
  let m := (b+T)/2
  let E : ℝ → ℝ := fun x => f m + ∫ r in m..x, g r
  have hm : m ∈ Ioo b T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hE : Continuous E :=
    continuous_const.add (hg.continuous_primitive m)
  have hEeq : EqOn E f (Icc b T) := by
    rw [← closure_Ioo hbt.ne]
    apply closure_minimal ?_ (isClosed_eq hE hf)
    intro x hx
    change E x = f x
    rcases le_total m x with hx' | hx'
    · have h := hinc m x hm.1 hx' hx.2
      dsimp only [E]
      linarith only [h]
    · have h := hinc x m hx.1 hx' hm.2
      dsimp only [E]
      rw [intervalIntegral.integral_symm]
      linarith only [h]
  have hEend (t : ClosedTime b T) : E t.val = Φ (Z t) := by
    rw [hEeq t.property]
    exact congrArg Φ (hzclosed t)
  intro s t hst
  have hinc' : E t.val - E s.val = ∫ r in s.val..t.val, g r := by
    simpa only [E, add_sub_add_left_eq_sub] using
      intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable (a := m) (b := t.val))
        (hg.intervalIntegrable (a := m) (b := s.val))
  rw [← hEend t, ← hEend s, hinc', ← integral_timeSliceMeasure_comp s t hst]
  exact integral_congr_ae (Eventually.of_forall hgtime)

section CenteredPrimitive
variable {J G : ℝ → ℝ} {A : ℝ≥0}

private theorem primitive_sub_bounds (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : Monotone G) (x y : ℝ) :
    G y * (x-y) ≤ J x - J y ∧ J x - J y ≤ G x * (x-y) := by
  have hc : ConvexOn ℝ univ J := Monotone.convexOn_univ_of_deriv
    (fun s => (hJ s).differentiableAt) (by
      have he : deriv J = G := funext fun s => (hJ s).deriv
      rw [he]
      exact hG)
  rcases lt_trichotomy y x with h | h | h
  · have h₁ := hc.le_slope_of_hasDerivAt (mem_univ y) (mem_univ x) h (hJ y)
    have h₂ := hc.slope_le_of_hasDerivAt (mem_univ y) (mem_univ x) h (hJ x)
    rw [slope_def_field] at h₁ h₂
    exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp h₁,
      (div_le_iff₀ (sub_pos.mpr h)).mp h₂⟩
  · subst x
    simp only [sub_self, mul_zero, le_refl, and_self]
  · have h₁ := hc.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) h (hJ x)
    have h₂ := hc.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) h (hJ y)
    rw [slope_def_field] at h₁ h₂
    have hl := (le_div_iff₀ (sub_pos.mpr h)).mp h₁
    have hu := (div_le_iff₀ (sub_pos.mpr h)).mp h₂
    constructor <;> linarith only [hl, hu]

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem integrable_centered_primitive
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (hJ0 : J 0 = 0) (hG0 : G 0 = 0) (u : Lp ℝ 2 μ) :
    Integrable (fun x => J (u x)) μ := by
  have hJu : Continuous J := (show Differentiable ℝ J from fun s =>
    (hJ s).differentiableAt).continuous
  have hI := (hG.comp_memLp hG0 (Lp.memLp u)).norm.integrable_mul (Lp.memLp u).norm
  refine hI.mono' (hJu.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have hb := primitive_sub_bounds hJ hm (u x) 0
  simp only [hJ0, hG0, sub_zero, zero_mul] at hb
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2.trans (by simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, abs_mul] using le_abs_self (G (u x) * u x))

/-- The two supporting inequalities on the original Hilbert space. -/
private theorem centered_primitive_sub_bounds
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (hJ0 : J 0 = 0) (hG0 : G 0 = 0) (u v : Lp ℝ 2 μ) :
    inner ℝ (u-v) (hG.compLp hG0 v) ≤
      (∫ x, J (u x) ∂μ) - (∫ x, J (v x) ∂μ) ∧
    (∫ x, J (u x) ∂μ) - (∫ x, J (v x) ∂μ) ≤
      inner ℝ (u-v) (hG.compLp hG0 u) := by
  have hu := integrable_centered_primitive hJ hG hm hJ0 hG0 u
  have hv := integrable_centered_primitive hJ hG hm hJ0 hG0 v
  rw [← integral_sub hu hv, L2.inner_def, L2.inner_def]
  constructor
  · apply integral_mono_ae (L2.integrable_inner (u-v) (hG.compLp hG0 v)) (hu.sub hv)
    filter_upwards [Lp.coeFn_sub u v, hG.coeFn_compLp hG0 v] with x hsub hx
    simpa only [hsub, Pi.sub_apply, hx, Function.comp_apply, Real.inner_apply, mul_comm] using
      (primitive_sub_bounds hJ hm (u x) (v x)).1
  · apply integral_mono_ae (hu.sub hv) (L2.integrable_inner (u-v) (hG.compLp hG0 u))
    filter_upwards [Lp.coeFn_sub u v, hG.coeFn_compLp hG0 u] with x hsub hx
    simpa only [hsub, Pi.sub_apply, hx, Function.comp_apply, Real.inner_apply, mul_comm] using
      (primitive_sub_bounds hJ hm (u x) (v x)).2

/-- Continuity of the capped primitive survives arbitrary open spatial bases. -/
private theorem continuous_centered_primitive
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (hJ0 : J 0 = 0) (hG0 : G 0 = 0) :
    Continuous (fun v : Lp ℝ 2 μ => ∫ x, J (v x) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let P (w : Lp ℝ 2 μ) := ∫ x, J (w x) ∂μ
  have hlowC : Continuous (fun u : Lp ℝ 2 μ => P v + inner ℝ (u-v) (hG.compLp hG0 v)) :=
    continuous_const.add ((continuous_id.sub continuous_const).inner continuous_const)
  have hhighC : Continuous (fun u : Lp ℝ 2 μ => P v + inner ℝ (u-v) (hG.compLp hG0 u)) :=
    continuous_const.add ((continuous_id.sub continuous_const).inner (hG.continuous_compLp hG0))
  have hlow : Tendsto (fun u : Lp ℝ 2 μ => P v + inner ℝ (u-v) (hG.compLp hG0 v))
      (𝓝 v) (𝓝 (P v)) := by
    simpa only [sub_self, inner_zero_left, add_zero] using
      (hlowC.continuousAt (x := v)).tendsto
  have hhigh : Tendsto (fun u : Lp ℝ 2 μ => P v + inner ℝ (u-v) (hG.compLp hG0 u))
      (𝓝 v) (𝓝 (P v)) := by
    simpa only [sub_self, inner_zero_left, add_zero] using
      (hhighC.continuousAt (x := v)).tendsto
  change Tendsto P (𝓝 v) (𝓝 (P v))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
  · intro u
    exact le_sub_iff_add_le'.mp (centered_primitive_sub_bounds hJ hG hm hJ0 hG0 u v).1
  · intro u
    exact sub_le_iff_le_add'.mp (centered_primitive_sub_bounds hJ hG hm hJ0 hG0 u v).2

open PParabolic.Equation.Internal.LocalEnergy.Weak
  (cappedPositivePart cappedPositiveEnergy cappedPositiveEnergy_hasDerivAt cappedPositivePart_lipschitz)

private theorem continuous_capped_positive_energy (k : ℝ) (hk : 0 ≤ k) :
    Continuous (fun v : Lp ℝ 2 μ => ∫ x, cappedPositiveEnergy k (v x) ∂μ) :=
  continuous_centered_primitive (cappedPositiveEnergy_hasDerivAt k)
    (cappedPositivePart_lipschitz k) (fun _ _ h => min_le_min_left k (max_le_max_right 0 h))
    (by simp [cappedPositiveEnergy]) (by simp [cappedPositivePart, hk])

end
end CenteredPrimitive

private theorem sign_eq_cap_div {k : ℝ} (hk : 0 < k) (s : ℝ) :
    min 1 (max 0 s / k) = min k (max s 0) / k := by
  rw [← min_div_div_right hk.le, div_self hk.ne', max_comm s 0]

private theorem primitive_sign_eq_capped_energy_div {k : ℝ} (hk : 0 < k) (s : ℝ) :
    primitiveSign k s = (∫ x in (0 : ℝ)..s, min k (max x 0)) / k := by
  simp only [primitiveSign, sign_eq_cap_div hk, intervalIntegral.integral_div]

private theorem capped_energy_eq_primitive_clip (k : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in (0 : ℝ)..s, min k (max x 0)) = primitiveClip k s := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs] at hx
  change min k (max x 0) = min x k
  rw [max_eq_left hx.1, min_comm]

set_option maxHeartbeats 600000 in
private theorem mixed_cap_gradient {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (k : Ici (0 : ℝ)) (z : MixedGraph p hD) :
    ((mixedCap hn p hD k z).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      fun x => if 0 < z.val.snd x ∧ z.val.snd x < k.val then z.val.fst.val.snd x else 0 := by
  let a := sourceMixedPositivePart hn p hD z
  let b := sourceMixedNegativeLevelPart hn p hD k (-z)
  have he := Lp.coeFn_sub a.val.fst.val.snd b.val.fst.val.snd
  have hn' := Lp.coeFn_neg z.val.snd
  have hng := Lp.coeFn_neg z.val.fst.val.snd
  filter_upwards [he, hn', hng, z.property,
    (sourceMixedPositivePart_spec hn p hD z).2.2.1,
    (sourceMixedNegativeLevelPart_spec hn p hD k (-z)).2.2.1,
    sourceMixedGraph_gradient_zero_on_level p hD z k.val] with x hx hx' hxg hc ha hb hzero
  change (a.val.fst.val.snd - b.val.fst.val.snd) x = _
  rw [hx, Pi.sub_apply]
  change a.val.fst.val.snd x = SobolevTruncation.levelGradient 0
    (z.val.fst.val.fst : Space n → ℝ) (z.val.fst.val.snd : Space n → HilbertVec n) x at ha
  change b.val.fst.val.snd x = _ at hb
  change ((-z).val.snd : Space n → ℝ) x = -z.val.snd x at hx'
  change ((-z).val.fst.val.snd : Space n → HilbertVec n) x = -z.val.fst.val.snd x at hxg
  change z.val.fst.val.fst x = z.val.snd x at hc
  rw [ha, hb, hx', hxg, neg_neg]
  simp only [SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hc, neg_lt_neg_iff]
  rcases lt_trichotomy (z.val.snd x) k.val with h | h | h
  · by_cases hpos : 0 < z.val.snd x <;> simp [h, h.not_gt, hpos]
  · simp [h, hzero h]
  · simp [h, h.not_gt, k.property.trans_lt h]

/-- Cache the normed space of spatial Sobolev pairs for the mixed path. -/
local instance signedSobolevPairNorm {n : ℕ} (p : Exponent) (D : Set (Space n)) :
    NormedAddCommGroup (SobolevLpPair p D) :=
  WithLp.instProdNormedAddCommGroup _ _ _

/-- Use the norm induced on the zero-trace spatial graph. -/
local instance signedZeroTraceNorm {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (ZeroTraceClass p hD) :=
  Submodule.normedAddCommGroup (zeroTraceGraph p hD)

/-- Use the induced norm on the mixed Sobolev and Hilbert graph. -/
local instance signedMixedGraphNorm {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (MixedGraph p hD) :=
  Submodule.normedAddCommGroup (MixedGraph p hD)

set_option maxHeartbeats 650000 in
/-- Construct the time-dependent mixed graph and the source-minus-flux
derivative on the original open domain. -/
private theorem signed_difference_profiles {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    {u v f : Space n × ℝ → ℝ} {J G : Space n × ℝ → HilbertVec n}
    (hu : HasSlabEnergyMembership p hD b c u J)
    (hv : HasSlabEnergyMembership p hD b c v G)
    (huBound : MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (hvBound : MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (hf₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), 0 ≤ f z)
    (hweak : @PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J)
      (spaceTimeCylinder D b c) (v - u) (G - J) f)
    (hlat : HasZeroLateralProfileOn p hD (Ioo b c) (v - u) (G - J))
    (hM : sourceMass (spaceTimeCylinder D b c) f < ⊤) :
    ∃ (Z : Time b c → MixedGraph p hD) (d : Time b c → StrongDual ℝ (MixedGraph p hD)),
      MemLp Z p.q (timeMeasure b c) ∧ MemLp d p.dual.q (timeMeasure b c) ∧
        MemLp (fun t => sourceMixedInclusion p hD (Z t)) ∞ (timeMeasure b c) ∧
        HasEnergyDerivative (sourceMixedInclusion p hD) (fun t => sourceMixedInclusion p hD (Z t)) d ∧
        (∀ᵐ t ∂timeMeasure b c,
          ((sourceMixedInclusion p hD (Z t) : ValueLp D) : Space n → ℝ)
            =ᵐ[spatialMeasure D] fun x => (v - u) (x,t.val)) ∧
        (∀ᵐ t ∂timeMeasure b c,
          (Z t).val.fst.val.snd =ᵐ[spatialMeasure D] fun x => (G - J) (x,t.val)) ∧
        (∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
          d t ψ = (∫ x in D, f (x,t.val) * ψ.val.snd x) -
            (∫ x in D, inner ℝ (shiftedField A J (x,t.val) ((G - J) (x,t.val)))
              (ψ.val.fst.val.snd x))) := by
  obtain ⟨Uu, Zu, hUu, hZu, huu⟩ := hu
  obtain ⟨Uv, Zv, hUv, hZv, hvv⟩ := hv
  obtain ⟨Y, hY, hYraw⟩ := hlat
  let V := Uv - Uu
  have hV : MemLp V ∞ (timeMeasure b c) := hUv.sub hUu
  have hVraw : ∀ᵐ t ∂timeMeasure b c, (V t : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => (v - u) (x,t.val) := by
    filter_upwards [huu, hvv] with t ht ht'
    exact (Lp.coeFn_sub (Uv t) (Uu t)).trans (ht'.sub ht)
  have hY' : MemLp (fun t : Time b c => Y t.val) p.q (timeMeasure b c) :=
    Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hY
  have hYraw' := Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hYraw
  obtain ⟨Z, hZ, hZraw⟩ := memLp_mixed_graph_of_coherent_profiles p hD hY'
    (hV.mono_exponent le_top) (by
      filter_upwards [hYraw', hVraw] with t h₁ h₂
      exact h₁.1.trans h₂.symm)
  have hμ := cylinder_measure_eq D b c
  have hf : MemLp f 2 (cylinderMeasure D b c) := by
    rw [hμ]
    have hf2 := memLp_of_bounded_nonnegative_finite_mass hweak.1.source_memLp hf₀ hM
      (by norm_num : (1 : ℝ) < 2)
    norm_num at hf2
    exact hf2
  let w : Space n × ℝ → ℝ := v - u
  let W : Space n × ℝ → HilbertVec n := G - J
  let F : Space n × ℝ → HilbertVec n := fun z => shiftedField A J z (W z)
  have hF : MemLp F p.dual.q (cylinderMeasure D b c) :=
    memLp_shifted_slab_flux (p := p) (ν := ν) (Λ := Λ) (A := A) (J := J) (G := G)
      (u := u) (v := v) (f := f) hZu hZv hweak.1
  have hex := @exists_mixed_dual_source_minus_flux n p h₂.le D hD b c f F hf hF
  obtain ⟨d, hd, hdraw⟩ := hex
  have hW : MemLp (v - u) ∞ (cylinderMeasure D b c) := by
    rw [hμ]
    exact hvBound.sub huBound
  have hder : HasEnergyDerivative (sourceMixedInclusion p hD) V d :=
    mixed_derivative_of_tensors (p := p) (b := b) (c := c) (u := w) (f := f) (F := F)
      (le_trans (by norm_num : 1 ≤ 2) hn) hD
      (integral_tensor_of_memLp_flux (p := p) (u := w) (f := f) (G := W)
        (A := shiftedField A J) hweak hW hF) hV hVraw hd hdraw
  let j := sourceMixedInclusion p hD
  have hVZ : (fun t => j (Z t)) =ᵐ[timeMeasure b c] V := hZraw.mono fun _ h => h.2
  have hder' : HasEnergyDerivative j (fun t => j (Z t)) d := by
    intro w η hη hcη hsη
    calc
      _ = ∫ t : Time b c, inner ℝ (V t) (j w) * deriv η t.val ∂timeMeasure b c :=
        integral_congr_ae (hVZ.mono fun t ht =>
          congrArg (fun x : ValueLp D => inner ℝ x (j w) * deriv η t.val) ht)
      _ = _ := hder w η hη hcη hsη
  have hZvalue : ∀ᵐ t ∂timeMeasure b c, (j (Z t) : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => (v - u) (x,t.val) := by
    filter_upwards [hVZ, hVraw] with t ht ht'
    rw [ht]
    exact ht'
  have hZgrad : ∀ᵐ t ∂timeMeasure b c,
      (Z t).val.fst.val.snd =ᵐ[spatialMeasure D] fun x => (G - J) (x,t.val) := by
    filter_upwards [hZraw, hYraw'] with t hz hy
    rw [hz.1]
    exact hy.2
  exact ⟨Z, d, hZ, hd, hV.ae_eq hVZ.symm, hder', hZvalue, hZgrad, hdraw⟩

/-- Recover the path and its differentiated identity on the mixed Sobolev
graph used in the signed tests. -/
private theorem closed_mixed_path_of_derivative {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c)
    {Z : Time b c → MixedGraph p hD} {d : Time b c → StrongDual ℝ (MixedGraph p hD)}
    (hZ : MemLp Z p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hV : MemLp (fun t => sourceMixedInclusion p hD (Z t)) ∞ (timeMeasure b c))
    (hder : HasEnergyDerivative (sourceMixedInclusion p hD)
      (fun t => sourceMixedInclusion p hD (Z t)) d) :
    ∃ U : HPath D b c, HasEnergyDerivative (sourceMixedInclusion p hD) U.interior d ∧
      (fun t => sourceMixedInclusion p hD (Z t)) =ᵐ[timeMeasure b c] U.interior := by
  let j : MixedGraph p hD →L[ℝ] ValueLp D := sourceMixedInclusion p hD
  obtain ⟨U, hU, _⟩ := FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path
    j (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
    (dense_mixed_graph_inclusion p hD) hbc p (z := Z) (d := d) hZ hd hV hder
  exact ⟨U, hU.2.2.1, hU.1⟩

set_option maxHeartbeats 650000 in
/-- The signed difference has a single Hilbert path for every later test. -/
private theorem exists_signed_difference_path {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c)
    {u v f : Space n × ℝ → ℝ} {J G : Space n × ℝ → HilbertVec n}
    (hu : HasSlabEnergyMembership p hD b c u J)
    (hv : HasSlabEnergyMembership p hD b c v G)
    (huBound : MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (hvBound : MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (hf₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), 0 ≤ f z)
    (hweak : @PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J)
      (spaceTimeCylinder D b c) (v - u) (G - J) f)
    (hlat : HasZeroLateralProfileOn p hD (Ioo b c) (v - u) (G - J))
    (hM : sourceMass (spaceTimeCylinder D b c) f < ⊤) :
    ∃ (U : HPath D b c) (Z : Time b c → MixedGraph p hD)
      (d : Time b c → StrongDual ℝ (MixedGraph p hD)),
      MemLp Z p.q (timeMeasure b c) ∧ MemLp d p.dual.q (timeMeasure b c) ∧
        HasEnergyDerivative (sourceMixedInclusion p hD) U.interior d ∧
        (∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice (v - u) U (Time.toClosed t) ∧
          sourceMixedInclusion p hD (Z t) = U.interior t ∧
          (Z t).val.fst.val.snd =ᵐ[spatialMeasure D] fun x => (G - J) (x,t.val)) ∧
        (∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
          d t ψ = (∫ x in D, f (x,t.val) * ψ.val.snd x) -
            (∫ x in D, inner ℝ (shiftedField A J (x,t.val) ((G - J) (x,t.val)))
              (ψ.val.fst.val.snd x))) := by
  have hex := @signed_difference_profiles n hn p h₂ ν Λ A _ D hD b c u v f J G
    hu hv huBound hvBound hf₀ hweak hlat hM
  obtain ⟨Z, d, hZ, hd, hV, hder, hraw, hgrad, hdraw⟩ := hex
  obtain ⟨U, hUDer, hUZ⟩ := closed_mixed_path_of_derivative p hD hbc hZ hd hV hder
  have hslice : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice (v - u) U (Time.toClosed t) := by
    filter_upwards [hraw, hUZ] with t ht hUt
    change (fun x => (v - u) (x,t.val)) =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ)
    rw [← hUt]
    exact ht.symm
  have hU : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice (v - u) U (Time.toClosed t) ∧
      sourceMixedInclusion p hD (Z t) = U.interior t ∧
      (Z t).val.fst.val.snd =ᵐ[spatialMeasure D] fun x => (G - J) (x,t.val) :=
    hslice.and (hUZ.and hgrad)
  exact ⟨U, Z, d, hZ, hd, hUDer, hU, hdraw⟩

private theorem zero_lateral_gradient_memLp {n : ℕ} {p : Exponent}
    {D : Set (Space n)} {hD : IsOpen D} {b c : ℝ} {w : Space n × ℝ → ℝ}
    {W : Space n × ℝ → HilbertVec n}
    (hlat : HasZeroLateralProfileOn p hD (Ioo b c) w W)
    (hWm : AEStronglyMeasurable W (cylinderMeasure D b c)) :
    MemLp W p.q (cylinderMeasure D b c) := by
  obtain ⟨Y, hY, hYraw⟩ := hlat
  let proj : SobolevZero p hD →L[ℝ] GradientLp p D :=
    (WithLp.sndL p.q ℝ _ _).comp (SobolevZero p hD).subtypeL
  let incl := Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := c)
  have hmap : MeasurePreserving incl (spaceTimeMeasure D b c) (cylinderMeasure D b c) :=
    ⟨(Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b c).measurable,
      Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b c⟩
  apply memLp_spaceTimeMeasure_iff.mp
  exact dd36_joint_memLp_of_time_sections D b c p.q p.q_lt_top.ne _
    (hWm.comp_measurePreserving hmap) (fun τ => proj (Y τ.val))
    (proj.comp_memLp' (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hY))
    ((Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hYraw).mono fun _ h => h.2.symm)

set_option maxHeartbeats 1500000 in
/-- The two signed tests use the same zero-initial Hilbert path. -/
theorem forcedDifferenceSignedTests {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (hD : IsOpen D) (b c : ℝ) (hbc : b < c)
    (u v f : Space n × ℝ → ℝ)
    (J G : Space n × ℝ → HilbertVec n) :
    let w := v - u
    let W := G - J
    let M := sourceMass (spaceTimeCylinder D b c) f
    (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
      MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
        ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
    (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
      MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
        ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
    (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
    (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
    (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J) (spaceTimeCylinder D b c) w W f) →
    HasZeroLateralProfileOn p hD (Ioo b c) w W →
    Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
    M < ⊤ →
    ∃ U : HPath D b c,
      (fun (U : HPath D b c) => HasInitialTrace U hbc.le 0 ∧
        ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice w U (Time.toClosed t)) U ∧
      ∀ (k : ℝ), 0 < k → ∀ t : ClosedTime b c,
        ((∫ x in D, primitiveSign k ((U t : Space n → ℝ) x)) +
          (∫ z in spaceTimeCylinder D b t.val ∩ {z | 0 < w z ∧ w z < k},
            inner ℝ ((shiftedField A J) z (W z)) (W z) / k) =
          ∫ z in spaceTimeCylinder D b t.val, f z * min 1 (max 0 (w z) / k)) ∧
        ((∫ x in D, primitiveClip k ((U t : Space n → ℝ) x)) +
          (∫ z in spaceTimeCylinder D b t.val ∩ {z | 0 < w z ∧ w z < k},
            inner ℝ ((shiftedField A J) z (W z)) (W z)) =
          ∫ z in spaceTimeCylinder D b t.val, f z * min (w z) k) := by
  dsimp only
  intro hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM
  have hn' : 1 ≤ n := (by norm_num : 1 ≤ 2).trans hn
  obtain ⟨U, Z, d, hZ, hd, hder, hU, hdraw⟩ :=
    exists_signed_difference_path hn p h₂ (ν := ν) (Λ := Λ) A hD hbc
      (u := u) (v := v) (f := f) (J := J) (G := G) hu hv hub hvb hf₀ hweak hlat hM
  have hident := hU.mono fun _ h => h.1
  have hU₀ := signed_path_initial_zero hbc U hident hinit
  refine ⟨U, ⟨hU₀, hident⟩, ?_⟩
  let w := v - u
  let W := G - J
  let F : Space n × ℝ → HilbertVec n := fun z => shiftedField A J z (W z)
  let μ := cylinderMeasure D b c
  have hμ : μ = volume.restrict (spaceTimeCylinder D b c) := cylinder_measure_eq D b c
  have hposU := identified_path_nonnegative hbc U hw₀ hident
  intro k hk t
  let K : Ici (0 : ℝ) := ⟨k, hk.le⟩
  let P (t : Time b c) := mixedCap hn' p hD K (Z t)
  let j := sourceMixedInclusion p hD
  let cap := cappedPositivePart_lipschitz k
  have hcap0 : cappedPositivePart k 0 = 0 := by simp [cappedPositivePart, hk.le]
  let Φ (V : ValueLp D) := ∫ x in D, cappedPositiveEnergy k (V x)
  have hPJ : ∀ᵐ τ ∂timeMeasure b c, j (P τ) = cap.compLp hcap0 (U (Time.toClosed τ)) := by
    filter_upwards [hU] with τ hτ
    apply Lp.ext
    have he : j (Z τ) = U (Time.toClosed τ) := hτ.2.1
    rw [← he]
    exact (mixed_cap_value hn' p hD K (Z τ)).trans (cap.coeFn_compLp hcap0 _).symm
  have hsup := centered_primitive_sub_bounds (μ := spatialMeasure D)
    (cappedPositiveEnergy_hasDerivAt k) cap (fun _ _ h => min_le_min_left k (max_le_max_right 0 h))
    (by simp [cappedPositiveEnergy]) hcap0
  have hinc : Φ (U t) - Φ (U (initialTime hbc)) =
      ∫ τ, d τ (P τ) ∂timeSliceMeasure (initialTime hbc) t :=
    convex_pivot_chain hbc p j U hd hder (memLp_mixed_cap hn' p hD K hZ)
    Φ (continuous_capped_positive_energy k hk.le) (cap.compLp hcap0)
    (fun a z => hsup z a) hPJ (initialTime hbc) t t.property.1
  have hbottom : Φ (U (initialTime hbc)) = 0 := by
    change U (initialTime hbc) = 0 at hU₀
    rw [hU₀]
    exact integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx
      change cappedPositiveEnergy k ((0 : ValueLp D) x) = 0
      rw [hx, Pi.zero_apply, cappedPositiveEnergy, intervalIntegral.integral_same])
  rw [hbottom, sub_zero] at hinc
  let S := {z : Space n × ℝ | 0 < w z ∧ w z < k}
  let B : Space n × ℝ → ℝ := S.indicator (fun z => inner ℝ (F z) (W z))
  let C : Space n × ℝ → ℝ := fun z => f z * cappedPositivePart k (w z)
  have hWm : AEStronglyMeasurable W μ := hμ.symm ▸ hweak.1.rawEnergy.2.1
  have hwm : AEStronglyMeasurable w μ := hμ.symm ▸ hweak.1.rawEnergy.1
  have hF : MemLp F p.dual.q μ := by
    obtain ⟨_, Zu, _, hZu, _⟩ := hu
    obtain ⟨_, Zv, _, hZv, _⟩ := hv
    exact memLp_shifted_slab_flux (ν := ν) (Λ := Λ) hZu hZv hweak.1
  have hWt : MemLp W p.q μ := zero_lateral_gradient_memLp hlat hWm
  have hS : NullMeasurableSet S μ := (nullMeasurableSet_lt aemeasurable_const hwm.aemeasurable).inter
    (nullMeasurableSet_lt hwm.aemeasurable aemeasurable_const)
  have hB : Integrable B μ := (Analysis.Internal.integrable_dual_inner p hF hWt).indicator₀ hS
  have hfBound : MemLp f ∞ μ := hμ.symm ▸ hweak.1.source_memLp
  have hf₀' : ∀ᵐ z ∂μ, 0 ≤ f z := hμ.symm ▸ hf₀
  have hfi : Integrable f μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hfBound.aestronglyMeasurable hf₀').mp
    rw [hμ]
    exact hM.ne
  have hcapB : MemLp (fun z => cappedPositivePart k (w z)) ∞ μ := by
    refine memLp_top_of_bound (cap.continuous.comp_aestronglyMeasurable hwm) k ?_
    exact ae_of_all _ fun z => (Real.norm_of_nonneg (le_min hk.le (le_max_right _ _))).trans_le
      (min_le_left _ _)
  have hC : Integrable C μ := hfi.mul_of_top_left hcapB
  have heq : ∀ᵐ τ ∂timeMeasure b c,
      d τ (P τ) = (∫ x in D, C (x,τ.val)) - ∫ x in D, B (x,τ.val) := by
    filter_upwards [hdraw, hU] with τ ht htU
    rw [ht]
    apply congrArg₂ Sub.sub
    · apply integral_congr_ae
      filter_upwards [mixed_cap_value hn' p hD K (Z τ), htU.1] with x hx hwx
      have hvx : (Z τ).val.snd x = w (x,τ.val) := by
        change (j (Z τ) : Space n → ℝ) x = _
        rw [htU.2.1]
        exact hwx.symm
      exact congrArg (f (x,τ.val) * ·) (hx.trans (congrArg (cappedPositivePart k) hvx))
    · apply integral_congr_ae
      filter_upwards [mixed_cap_gradient hn' p hD K (Z τ), htU.1, htU.2.2] with x hx hwx hGx
      change ((P τ).val.fst.val.snd : Space n → HilbertVec n) x = _ at hx
      have hvx : (Z τ).val.snd x = w (x,τ.val) := by
        change (j (Z τ) : Space n → ℝ) x = _
        rw [htU.2.1]
        exact hwx.symm
      change inner ℝ (F (x,τ.val)) ((P τ).val.fst.val.snd x) = _
      rw [hx, hvx, hGx]
      change inner ℝ (F (x,τ.val)) (if 0 < w (x,τ.val) ∧ w (x,τ.val) < k
        then W (x,τ.val) else 0) = B (x,τ.val)
      by_cases hband : 0 < w (x,τ.val) ∧ w (x,τ.val) < k <;>
        simp [B, S, hband]
  let μt := timeSliceMeasure (initialTime hbc) t
  have htμ := Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving b c
  have hsp {E : Space n × ℝ → ℝ} (hE : Integrable E μ) :
      Integrable (fun τ : Time b c => ∫ x in D, E (x,τ.val)) μt :=
    (htμ.integrable_comp_of_integrable hE.integral_prod_right).integrableOn
  have heq' : ∀ᵐ τ ∂μt, d τ (P τ) = (∫ x in D, C (x,τ.val)) - ∫ x in D, B (x,τ.val) :=
    ae_mono Measure.restrict_le_self heq
  rw [integral_congr_ae heq', integral_sub (hsp hC) (hsp hB),
    integral_time_slice_eq_cylinder hbc t hC, integral_time_slice_eq_cylinder hbc t hB] at hinc
  let Q := spaceTimeCylinder D b t.val
  have hS' : NullMeasurableSet S (volume.restrict Q) := by
    apply hS.mono
    rw [hμ]
    exact Measure.restrict_mono (prod_mono subset_rfl (Ioo_subset_Ioo_right t.property.2)) le_rfl
  have hBint : (∫ z in Q, B z) = ∫ z in Q ∩ S, inner ℝ (F z) (W z) := by
    rw [show (∫ z in Q, B z) = ∫ z, S.indicator (fun y => inner ℝ (F y) (W y)) z
      ∂volume.restrict Q from rfl, integral_indicator₀ hS']
    rw [Measure.restrict_restrict₀ hS', inter_comm S Q]
  rw [hBint] at hinc
  have hclip : (∫ x in D, cappedPositiveEnergy k (U t x)) = ∫ x in D, primitiveClip k (U t x) :=
    integral_congr_ae ((hposU t).mono fun x hx => capped_energy_eq_primitive_clip k hx)
  have hCclip : (∫ z in Q, C z) = ∫ z in Q, f z * min (w z) k := by
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono
      (prod_mono subset_rfl (Ioo_subset_Ioo_right t.property.2)) le_rfl) hw₀] with z hz
    change 0 ≤ w z at hz
    change f z * min k (max (w z) 0) = f z * min (w z) k
    rw [max_eq_left hz, min_comm k]
  change (∫ x in D, cappedPositiveEnergy k (U t x)) =
    (∫ z in Q, C z) - ∫ z in Q ∩ S, inner ℝ (F z) (W z) at hinc
  have hclipTest :
      (∫ x in D, primitiveClip k (U t x)) + (∫ z in Q ∩ S, inner ℝ (F z) (W z)) =
        ∫ z in Q, f z * min (w z) k := by
    rw [← hclip, ← hCclip]
    exact eq_sub_iff_add_eq.mp hinc
  refine ⟨?_, hclipTest⟩
  have hsign : (∫ x in D, primitiveSign k (U t x)) =
      (∫ x in D, cappedPositiveEnergy k (U t x)) / k := by
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => primitive_sign_eq_capped_energy_div hk (U t x))
  have hCsign : (∫ z in Q, f z * min 1 (max 0 (w z) / k)) = (∫ z in Q, C z) / k := by
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun z => by
      change f z * min 1 (max 0 (w z) / k) = C z / k
      rw [sign_eq_cap_div hk]
      exact (mul_div_assoc _ _ _).symm)
  change (∫ x in D, primitiveSign k (U t x)) +
    (∫ z in Q ∩ S, inner ℝ (F z) (W z) / k) =
      ∫ z in Q, f z * min 1 (max 0 (w z) / k)
  rw [hsign, integral_div, hCsign, ← add_div]
  exact congrArg (· / k) (eq_sub_iff_add_eq.mp hinc)


/-- The regularized sign and clip identities on the common closed-time energy path. -/
theorem forcedDifferenceRegularizedTests {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (hD : IsOpen D) (b c : ℝ) (hbc : b < c)
    (u v f : Space n × ℝ → ℝ)
    (J G : Space n × ℝ → HilbertVec n) :
    let w := v - u
    let W := G - J
    let M := sourceMass (spaceTimeCylinder D b c) f
    (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
      MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
        ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
    (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
      MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
        ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
    (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
    (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
    (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J) (spaceTimeCylinder D b c) w W f) →
    HasZeroLateralProfileOn p hD (Ioo b c) w W →
    Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
    M < ⊤ →
    ∃ U : HPath D b c,
      (fun (U : HPath D b c) => HasInitialTrace U hbc.le 0 ∧
        ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice w U (Time.toClosed t)) U ∧
      ∀ (k : ℝ), 0 < k → ∀ t : ClosedTime b c,
        ((∫ x in D, primitiveSign k ((U t : Space n → ℝ) x)) +
          (∫ z in spaceTimeCylinder D b t.val ∩ {z | 0 < w z ∧ w z < k},
            inner ℝ ((shiftedField A J) z (W z)) (W z) / k) =
          ∫ z in spaceTimeCylinder D b t.val, f z * min 1 (max 0 (w z) / k)) ∧
        ((∫ x in D, primitiveClip k ((U t : Space n → ℝ) x)) +
          (∫ z in spaceTimeCylinder D b t.val ∩ {z | 0 < w z ∧ w z < k},
            inner ℝ ((shiftedField A J) z (W z)) (W z)) =
          ∫ z in spaceTimeCylinder D b t.val, f z * min (w z) k) := by
  exact forcedDifferenceSignedTests hn p h₂ ν Λ ν₁ A D hD b c hbc u v f J G

private theorem shifted_flux_pairing_lower {n : ℕ} (p : Exponent) (h₂ : 2 < p.val)
    {ν Λ : ℝ} (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [hA : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (J W : Space n × ℝ → HilbertVec n) :
    ∀ᵐ z ∂volume, ν₁ h₂ * ‖W z‖ ^ p.val ≤ inner ℝ (shiftedField A J z (W z)) (W z) := by
  filter_upwards [hA.uniformMono h₂] with z hz
  simpa only [wienerMonotonicityConstant_of_two_lt p h₂ ν₁, add_sub_cancel_left, shiftedField]
    using hz (J z + W z) (J z)

private theorem forced_source_integrable {n : ℕ} {Q : Set (Space n × ℝ)}
    {f : Space n × ℝ → ℝ} (hf : MemLp f ∞ (volume.restrict Q))
    (hf₀ : ∀ᵐ z ∂volume.restrict Q, 0 ≤ f z) (hM : sourceMass Q f < ⊤) :
    Integrable f (volume.restrict Q) :=
  (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hf₀).mp hM.ne

private theorem capped_energy_nonnegative {k : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    0 ≤ cappedPositiveEnergy k s := by
  have h := (primitive_sub_bounds (cappedPositiveEnergy_hasDerivAt k)
    (fun _ _ h => min_le_min_left k (max_le_max_right 0 h)) s 0).1
  simpa [cappedPositiveEnergy, cappedPositivePart, hk] using h

private theorem sub_le_primitive_sign {k : ℝ} (hk : 0 < k) (s : ℝ) :
    s - k ≤ primitiveSign k s := by
  have h := (primitive_sub_bounds (cappedPositiveEnergy_hasDerivAt k)
    (fun _ _ h => min_le_min_left k (max_le_max_right 0 h)) s k).1
  rw [show cappedPositivePart k k = k by simp [cappedPositivePart, hk.le]] at h
  rw [primitive_sign_eq_capped_energy_div hk, le_div_iff₀ hk]
  change (s - k) * k ≤ cappedPositiveEnergy k s
  rw [mul_comm]
  exact h.trans (sub_le_self _ (capped_energy_nonnegative hk.le k))

private theorem primitive_sign_lintegral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (V : Lp ℝ 2 μ) (M : ℝ≥0∞)
    (hM : ∀ k : ℝ, 0 < k → ENNReal.ofReal (∫ x, primitiveSign k (V x) ∂μ) ≤ M) :
    (∫⁻ x, ENNReal.ofReal (V x) ∂μ) ≤ M := by
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let F (j : ℕ) (x : X) := ENNReal.ofReal (V x - δ j)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF (j : ℕ) : AEMeasurable (F j) μ :=
    ((Lp.aestronglyMeasurable V).sub aestronglyMeasurable_const).aemeasurable.ennreal_ofReal
  have hlim (x : X) : Tendsto (fun j => F j x) atTop (𝓝 (ENNReal.ofReal (V x))) := by
    have h : Tendsto (fun j => V x - δ j) atTop (𝓝 (V x)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := V x)).sub hδ
    exact (ENNReal.continuous_ofReal.tendsto (V x)).comp h
  have hbound (j : ℕ) : (∫⁻ x, F j x ∂μ) ≤ M := by
    let k := δ j
    have hk : 0 < k := by dsimp [k, δ]; positivity
    have hI : Integrable (fun x => cappedPositiveEnergy k (V x)) μ :=
      integrable_centered_primitive (cappedPositiveEnergy_hasDerivAt k)
        (cappedPositivePart_lipschitz k) (fun _ _ h => min_le_min_left k (max_le_max_right 0 h))
        (by simp [cappedPositiveEnergy]) (by simp [cappedPositivePart, hk.le]) V
    have hSign : Integrable (fun x => primitiveSign k (V x)) μ := by
      simpa only [primitive_sign_eq_capped_energy_div hk, cappedPositiveEnergy, cappedPositivePart]
        using hI.div_const k
    have hSign₀ : ∀ᵐ x ∂μ, 0 ≤ primitiveSign k (V x) := ae_of_all _ fun x => by
      rw [primitive_sign_eq_capped_energy_div hk]
      exact div_nonneg (capped_energy_nonnegative hk.le (V x)) hk.le
    calc
      (∫⁻ x, F j x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (primitiveSign k (V x)) ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sub_le_primitive_sign hk (V x))
      _ = ENNReal.ofReal (∫ x, primitiveSign k (V x) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hSign hSign₀).symm
      _ ≤ M := hM k hk
  calc
    (∫⁻ x, ENNReal.ofReal (V x) ∂μ) =
        ∫⁻ x, liminf (fun j => F j x) atTop ∂μ :=
      lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ x, F j x ∂μ) atTop := lintegral_liminf_le' hF
    _ ≤ M := by
      simpa only [liminf_const] using
        (liminf_le_liminf (Eventually.of_forall hbound) :
          liminf (fun j => ∫⁻ x, F j x ∂μ) atTop ≤ liminf (fun _ : ℕ => M) atTop)

/-- The regularized sign test bounds the mass of each closed-time slice. -/
theorem forcedDifferenceMass {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (hD : IsOpen D) (b c : ℝ) (hbc : b < c)
    (u v f : Space n × ℝ → ℝ)
    (J G : Space n × ℝ → HilbertVec n) :
    let w := v - u
    let W := G - J
    let M := sourceMass (spaceTimeCylinder D b c) f
    (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
      MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
        ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
    (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
      MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
        ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
    (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
    (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
    (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
    (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J) (spaceTimeCylinder D b c) w W f) →
    HasZeroLateralProfileOn p hD (Ioo b c) w W →
    Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
    M < ⊤ →
    ∃ U : HPath D b c,
      (fun (U : HPath D b c) => HasInitialTrace U hbc.le 0 ∧
        ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice w U (Time.toClosed t)) U ∧
      ∀ t : ClosedTime b c, (∫⁻ x in D, ENNReal.ofReal ((U t : Space n → ℝ) x)) ≤ M := by
  dsimp only
  intro hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM
  obtain ⟨U, hU, htest⟩ := forcedDifferenceRegularizedTests hn p h₂ ν Λ ν₁ A D hD b c hbc
    u v f J G hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM
  refine ⟨U, hU, fun t => primitive_sign_lintegral_bound (U t) _ ?_⟩
  have hν₁ : 0 < ν₁ h₂ := by
    simpa only [wienerMonotonicityConstant_of_two_lt p h₂ ν₁] using
      (IsWienerStructure.ν₁_pos (p := p) (ν := ν) (Λ := Λ)
        (ν₁ := wienerMonotonicityConstant p ν₁) (𝒜 := A))
  have hfi := forced_source_integrable hweak.1.source_memLp hf₀ hM
  intro k hk
  let Q := spaceTimeCylinder D b c
  let Qt := spaceTimeCylinder D b t.val
  let B := {z : Space n × ℝ | 0 < (v - u) z ∧ (v - u) z < k}
  have hQt : volume.restrict Qt ≤ volume.restrict Q :=
    Measure.restrict_mono (prod_mono subset_rfl (Ioo_subset_Ioo_right t.property.2)) le_rfl
  have hFlux : 0 ≤ ∫ z in Qt ∩ B, inner ℝ (shiftedField A J z ((G - J) z)) ((G - J) z) / k := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae
      (shifted_flux_pairing_lower p h₂ (ν := ν) (Λ := Λ) ν₁ A J (G - J))] with z hz
    exact div_nonneg ((mul_nonneg hν₁.le (Real.rpow_nonneg (norm_nonneg _) _)).trans hz) hk.le
  have hSource : (∫ z in Qt, f z * min 1 (max 0 ((v - u) z) / k)) ≤ ∫ z in Q, f z := by
    refine le_trans (integral_mono_of_nonneg ?_ (hfi.mono_measure hQt) ?_)
      (integral_mono_measure hQt hf₀ hfi)
    · filter_upwards [ae_mono hQt hf₀] with z hz
      exact mul_nonneg hz (le_min zero_le_one (div_nonneg (le_max_left _ _) hk.le))
    · filter_upwards [ae_mono hQt hf₀] with z hz
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 _) hz
  have hb := (le_add_of_nonneg_right hFlux).trans ((htest k hk t).1.trans_le hSource)
  calc
    _ ≤ ENNReal.ofReal (∫ z in Q, f z) := ENNReal.ofReal_le_ofReal hb
    _ = _ := ofReal_integral_eq_lintegral_ofReal hfi hf₀

set_option linter.unusedVariables false in
/-- Uniform monotonicity bounds the gradient moment on the strict truncation band. -/
theorem forcedTruncationEnergy {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (D : Set (Space n)) (hD : IsOpen D) (b c : ℝ) (hbc : b < c)
        (u v f : Space n × ℝ → ℝ)
        (J G : Space n × ℝ → HilbertVec n),
        let w := v - u
        let W := G - J
        let M := sourceMass (spaceTimeCylinder D b c) f
        (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
          MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
            ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
        (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
          MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
            ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
        (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
        (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
        (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
        (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
        (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J) (spaceTimeCylinder D b c) w W f) →
        HasZeroLateralProfileOn p hD (Ioo b c) w W →
        Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
        M < ⊤ →
        ∀ k : ℝ, 0 < k →
          gradientMoment ((spaceTimeCylinder D b c) ∩ {z | 0 < w z ∧ w z < k}) W p.val ≤
            ENNReal.ofReal (C * k) * M := by
  by_cases hν₁ : 0 < ν₁ h₂
  swap
  · refine ⟨1, zero_lt_one, ?_⟩
    intro A hA
    exact (hν₁ (by simpa only [wienerMonotonicityConstant_of_two_lt p h₂ ν₁] using hA.ν₁_pos)).elim
  refine ⟨(ν₁ h₂)⁻¹, inv_pos.mpr hν₁, ?_⟩
  intro A hA D hD b c hbc u v f J G
  dsimp only
  intro hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM k hk
  obtain ⟨U, hU, htest⟩ := forcedDifferenceRegularizedTests hn p h₂ ν Λ ν₁ A D hD b c hbc
    u v f J G hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM
  let t : ClosedTime b c := ⟨c, hbc.le, le_rfl⟩
  let w := v - u
  let W := G - J
  let Q := spaceTimeCylinder D b c
  let B := Q ∩ {z | 0 < w z ∧ w z < k}
  let F := fun z => shiftedField A J z (W z)
  have hU₀ := identified_path_nonnegative hbc U hw₀ hU.2 t
  have henergy₀ : 0 ≤ ∫ x in D, primitiveClip k (U t x) :=
    integral_nonneg_of_ae (hU₀.mono fun x hx => by
      change 0 ≤ primitiveClip k (U t x)
      rw [← capped_energy_eq_primitive_clip k hx]
      exact capped_energy_nonnegative hk.le _)
  have hfi := forced_source_integrable hweak.1.source_memLp hf₀ hM
  have hsource : (∫ z in Q, f z * min (w z) k) ≤ k * ∫ z in Q, f z := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · filter_upwards [hf₀, hw₀] with z hf hw
      exact mul_nonneg hf (le_min hw hk.le)
    · exact hfi.const_mul k
    · filter_upwards [hf₀] with z hz
      simpa only [mul_comm k] using mul_le_mul_of_nonneg_left (min_le_right (w z) k) hz
  have htest' : (∫ x in D, primitiveClip k (U t x)) + (∫ z in B, inner ℝ (F z) (W z)) =
      ∫ z in Q, f z * min (w z) k := (htest k hk t).2
  have hflux : (∫ z in B, inner ℝ (F z) (W z)) ≤ k * ∫ z in Q, f z :=
    (le_add_of_nonneg_left henergy₀).trans (htest'.trans_le hsource)
  obtain ⟨_, Zu, _, hZu, _⟩ := hu
  obtain ⟨_, Zv, _, hZv, _⟩ := hv
  have hF : MemLp F p.dual.q (volume.restrict Q) :=
    (cylinder_measure_eq D b c) ▸ memLp_shifted_slab_flux (ν := ν) (Λ := Λ) hZu hZv hweak.1
  have hW : MemLp W p.q (volume.restrict Q) := by
    rw [← cylinder_measure_eq]
    exact zero_lateral_gradient_memLp hlat ((cylinder_measure_eq D b c).symm ▸ hweak.1.rawEnergy.2.1)
  have hBQ : volume.restrict B ≤ volume.restrict Q := Measure.restrict_mono inter_subset_left le_rfl
  have hgrad : Integrable (fun z => ‖W z‖ ^ p.val) (volume.restrict B) := by
    simpa only [p.q_toReal] using
      ((hW.mono_measure hBQ).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne)
  have hpair := (Analysis.Internal.integrable_dual_inner p hF hW).mono_measure hBQ
  have hlower : (ν₁ h₂) * (∫ z in B, ‖W z‖ ^ p.val) ≤ ∫ z in B, inner ℝ (F z) (W z) := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hgrad.const_mul _) hpair
      (ae_restrict_of_ae (shifted_flux_pairing_lower p h₂ (ν := ν) (Λ := Λ) ν₁ A J W))
  have hgradBound : (∫ z in B, ‖W z‖ ^ p.val) ≤ ((ν₁ h₂)⁻¹ * k) * ∫ z in Q, f z := by
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hν₁, mul_comm _ (ν₁ h₂)]
    exact hlower.trans hflux
  change (∫⁻ z in B, ENNReal.ofReal (‖W z‖ ^ p.val)) ≤
    ENNReal.ofReal ((ν₁ h₂)⁻¹ * k) * sourceMass Q f
  rw [← ofReal_integral_eq_lintegral_ofReal hgrad (ae_of_all _ fun z =>
    Real.rpow_nonneg (norm_nonneg (W z)) _), sourceMass,
    ← ofReal_integral_eq_lintegral_ofReal hfi hf₀, ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hν₁.le) hk.le)]
  exact ENNReal.ofReal_le_ofReal hgradBound

/-- The capped state has a zero-lateral profile whose gradient is the strict band
in the interpolation step of the forced difference estimate. -/
private theorem has_zero_lateral_profile_on_cap {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} {w : Space n × ℝ → ℝ}
    {W : Space n × ℝ → HilbertVec n} (U : HPath D b c)
    (hU : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice w U (Time.toClosed t))
    (hlat : HasZeroLateralProfileOn p hD (Ioo b c) w W) {k : ℝ} (hk : 0 ≤ k) :
    HasZeroLateralProfileOn p hD (Ioo b c) (fun z => cappedPositivePart k (w z))
      ({z | 0 < w z ∧ w z < k}.indicator W) := by
  classical
  obtain ⟨Y, hY, hYraw⟩ := hlat
  have hYraw' := Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hYraw
  obtain ⟨Z, hZ, hZraw⟩ := memLp_mixed_graph_of_coherent_profiles p hD
    (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hY) (U.memLp_interior p.q)
    (by
      filter_upwards [hYraw', hU] with t ht htU
      exact ht.1.trans htU)
  let K : Ici (0 : ℝ) := ⟨k, hk⟩
  let P (t : ℝ) : SobolevZero p hD :=
    if ht : t ∈ Ioo b c then (mixedCap hn p hD K (Z ⟨t, ht⟩)).val.fst else 0
  let proj : MixedGraph p hD →L[ℝ] SobolevZero p hD :=
    (WithLp.fstL 1 ℝ _ _).comp (MixedGraph p hD).subtypeL
  refine ⟨P, Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp ?_,
    Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp ?_⟩
  · have hP (t : Time b c) : P t.val = proj (mixedCap hn p hD K (Z t)) :=
      dif_pos t.property
    simp_rw [hP]
    exact proj.comp_memLp' (memLp_mixed_cap hn p hD K hZ)
  · filter_upwards [hYraw', hZraw, hU] with t ht htZ htU
    have hZval : (Z t).val.snd = U (Time.toClosed t) := htZ.2
    have hval : ((Z t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => w (x,t.val) := by
      rw [hZval]
      exact htU.symm
    have hgrad : ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => W (x,t.val) := by
      rw [htZ.1]
      exact ht.2
    simp only [P, dif_pos t.property]
    constructor
    · let z := mixedCap hn p hD K (Z t)
      have hcoh : (z.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] z.val.snd := z.property
      exact hcoh.trans ((mixed_cap_value hn p hD K (Z t)).trans
        (hval.fun_comp (cappedPositivePart k)))
    · filter_upwards [mixed_cap_gradient hn p hD K (Z t), hval, hgrad] with x hx hv hg
      simpa only [K, hv, hg, Set.indicator_apply, mem_ofPred_eq] using hx

set_option linter.unusedVariables false in
/-- The cap of the forced difference satisfies the time-integrated interpolation
estimate on the physical cylinder. -/
theorem forcedTruncatedInterpolation {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n))
      (hD : IsOpen D) (b c : ℝ) (hbc : b < c) (u v f : Space n × ℝ → ℝ)
      (J G : Space n × ℝ → HilbertVec n),
      let w := v - u
      let W := G - J
      let M := sourceMass (spaceTimeCylinder D b c) f
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
      (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
      (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J)
        (spaceTimeCylinder D b c) w W f) →
      HasZeroLateralProfileOn p hD (Ioo b c) w W →
      Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
      M < ⊤ →
      ∀ k : ℝ, 0 < k →
        (∫⁻ z in (spaceTimeCylinder D b c),
          ENNReal.ofReal (min (w z) k ^ (p.val * (1 + 1 / (n : ℝ))))) ≤
          ENNReal.ofReal (C * k) * M ^ (1 + p.val / (n : ℝ)) := by
  classical
  obtain ⟨C, hC, hInterp⟩ := exists_mass_interpolation_on_zeroLateral hn p
  obtain ⟨E, hE, hEnergy⟩ := forcedTruncationEnergy hn p h₂ ν Λ ν₁
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  refine ⟨(C : ℝ) * E, mul_pos hC' hE, ?_⟩
  intro A hA D hD b c hbc u v f J G
  dsimp only
  intro hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM k hk
  let Q := spaceTimeCylinder D b c
  let M := sourceMass Q f
  let w := v - u
  let W := G - J
  let S := {z | 0 < w z ∧ w z < k}
  let wk := fun z => cappedPositivePart k (w z)
  let Wk := S.indicator W
  let a := p.val / (n : ℝ)
  have ha : 0 ≤ a := div_nonneg p.pos.le (Nat.cast_nonneg n)
  obtain ⟨U, hU, hMass⟩ := forcedDifferenceMass hn p h₂ ν Λ ν₁ A D hD b c hbc u v f J G
    hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM
  have hcap : HasZeroLateralProfileOn p hD (Ioo b c) wk Wk :=
    has_zero_lateral_profile_on_cap ((by decide : 1 ≤ 2).trans hn) p hD U hU.2 hlat hk.le
  have hcap₀ (z : Space n × ℝ) : 0 ≤ wk z := le_min hk.le (le_max_right _ _)
  have hmass : ∀ᵐ t ∂volume.restrict (Ioo b c), (∫⁻ x in D, ‖wk (x,t)‖ₑ) ≤ M := by
    apply Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hU.2] with t ht
    refine le_trans (lintegral_mono_ae ?_) (hMass (Time.toClosed t))
    filter_upwards [ht] with x hx
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hcap₀ (x,t.val)), ← hx]
    change ENNReal.ofReal (min k (max (w (x,t.val)) 0)) ≤ ENNReal.ofReal (w (x,t.val))
    calc
      _ ≤ ENNReal.ofReal (max (w (x,t.val)) 0) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = _ := by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero,
          max_eq_left (zero_le : 0 ≤ ENNReal.ofReal (w (x,t.val)))]
  have hμ : cylinderMeasure D b c = volume.restrict Q := cylinder_measure_eq D b c
  have hwm : AEMeasurable w (volume.restrict Q) := hweak.1.rawEnergy.1.aemeasurable
  have hWm : AEMeasurable W (volume.restrict Q) := hweak.1.rawEnergy.2.1.aemeasurable
  have hS : NullMeasurableSet S (volume.restrict Q) :=
    (nullMeasurableSet_lt aemeasurable_const hwm).inter (nullMeasurableSet_lt hwm aemeasurable_const)
  have hWkm : AEMeasurable Wk (volume.restrict Q) :=
    (aemeasurable_indicator_iff₀ hS).mpr (hWm.mono_measure Measure.restrict_le_self)
  have hvalue : (∫⁻ z in Q, ENNReal.ofReal (min (w z) k ^ (p.val * (1 + 1 / (n : ℝ))))) =
      ∫⁻ t in Ioo b c, ∫⁻ x in D, ‖wk (x,t)‖ₑ ^ (p.val + a) := by
    have hm : AEMeasurable (fun z => ‖wk z‖ₑ ^ (p.val + a)) (volume.restrict Q) := by
      apply ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      exact continuous_enorm.measurable.comp_aemeasurable
        ((cappedPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable hwm)
    rw [← hμ] at hm
    rw [← lintegral_prod_symm _ hm, ← hμ]
    apply lintegral_congr_ae
    have hw₀' : ∀ᵐ z ∂cylinderMeasure D b c, 0 ≤ w z := hμ.symm ▸ hw₀
    filter_upwards [hw₀'] with z hz
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hcap₀ z),
      ENNReal.ofReal_rpow_of_nonneg (hcap₀ z) (add_nonneg p.pos.le ha)]
    rw [show p.val * (1 + 1 / (n : ℝ)) = p.val + a by dsimp [a]; ring]
    simp only [wk, cappedPositivePart, max_eq_left hz, min_comm]
  have hgrad : (∫⁻ t in Ioo b c, ∫⁻ x in D, ‖Wk (x,t)‖ₑ ^ p.val) =
      gradientMoment (Q ∩ S) W p.val := by
    have hm : AEMeasurable (fun z => ‖Wk z‖ₑ ^ p.val) (cylinderMeasure D b c) := by
      rw [hμ]
      exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (continuous_enorm.measurable.comp_aemeasurable hWkm)
    rw [← lintegral_prod_symm _ hm]
    change (∫⁻ z, ‖Wk z‖ₑ ^ p.val ∂cylinderMeasure D b c) = gradientMoment (Q ∩ S) W p.val
    rw [hμ, gradientMoment,
      ← inter_comm S Q, ← Measure.restrict_restrict₀ hS, ← lintegral_indicator₀ hS]
    apply lintegral_congr
    intro z
    change ‖S.indicator W z‖ₑ ^ p.val = S.indicator (fun y => ENNReal.ofReal (‖W y‖ ^ p.val)) z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem hz, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, enorm_zero,
        ENNReal.zero_rpow_of_pos p.pos]
  have hbound := hEnergy A D hD b c hbc u v f J G hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM k hk
  change gradientMoment (Q ∩ S) W p.val ≤ ENNReal.ofReal (E * k) * M at hbound
  rw [hvalue]
  calc
    _ ≤ (C : ℝ≥0∞) * M ^ a * (∫⁻ t in Ioo b c, ∫⁻ x in D, ‖Wk (x,t)‖ₑ ^ p.val) :=
      (hInterp D hD (Ioo b c) wk Wk M hcap hM.ne hmass).2
    _ ≤ (C : ℝ≥0∞) * M ^ a * (ENNReal.ofReal (E * k) * M) := by
      rw [hgrad]
      exact mul_le_mul' le_rfl hbound
    _ = ENNReal.ofReal ((C : ℝ) * E * k) * M ^ (1 + a) := by
      rw [ENNReal.rpow_add_of_nonneg 1 a zero_le_one ha, ENNReal.rpow_one,
        mul_assoc (C : ℝ), ENNReal.ofReal_mul hC'.le, ENNReal.ofReal_coe_nnreal]
      ac_rfl

/-- Integrate a uniform bound on the identified slice masses over the physical slab. -/
private theorem lintegral_slab_le_of_slice_mass {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    {w : Space n × ℝ → ℝ} {U : HPath D b c} {M : ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict (spaceTimeCylinder D b c)))
    (hU : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice w U (Time.toClosed t))
    (hMass : ∀ t : ClosedTime b c,
      (∫⁻ x in D, ENNReal.ofReal ((U t : Space n → ℝ) x)) ≤ M) :
    (∫⁻ z in spaceTimeCylinder D b c, ENNReal.ofReal (w z)) ≤
      ENNReal.ofReal (c - b) * M := by
  have hSlice : ∀ᵐ t ∂volume.restrict (Ioo b c),
      (∫⁻ x in D, ENNReal.ofReal (w (x,t))) ≤ M := by
    apply Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hU] with t ht
    refine le_trans (lintegral_congr_ae ?_).le (hMass (Time.toClosed t))
    exact ht.fun_comp ENNReal.ofReal
  have hDensity : AEMeasurable (fun z => ENNReal.ofReal (w z)) (cylinderMeasure D b c) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((cylinder_measure_eq D b c).symm ▸ hw)
  calc
    _ = ∫⁻ t in Ioo b c, ∫⁻ x in D, ENNReal.ofReal (w (x,t)) := by
      rw [← cylinder_measure_eq]
      exact lintegral_prod_symm _ hDensity
    _ ≤ ∫⁻ _t in Ioo b c, M := lintegral_mono_ae hSlice
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, mul_comm]

set_option linter.unusedVariables false in
/-- The slice mass and the capped interpolation moment control the same
strict superlevel set (`eq:distribution-w`). -/
theorem forcedDifferenceDistribution {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n))
      (hD : IsOpen D) (b c : ℝ) (hbc : b < c) (u v f : Space n × ℝ → ℝ)
      (J G : Space n × ℝ → HilbertVec n),
      let w := v - u
      let W := G - J
      let M := sourceMass (spaceTimeCylinder D b c) f
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
      (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
      (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J)
        (spaceTimeCylinder D b c) w W f) →
      HasZeroLateralProfileOn p hD (Ioo b c) w W →
      Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
      M < ⊤ →
      ∀ k : ℝ, 0 < k →
        volume ((spaceTimeCylinder D b c) ∩ {z | k < w z}) ≤
          min (ENNReal.ofReal ((c - b) / k) * M)
            (ENNReal.ofReal (C * k ^ (-(p.val - 1 + p.val / (n : ℝ)))) *
              M ^ (1 + p.val / (n : ℝ))) := by
  obtain ⟨C, hC, hInterp⟩ := forcedTruncatedInterpolation hn p h₂ ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A hA D hD b c hbc u v f J G
  dsimp only
  intro hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM k hk
  let Q := spaceTimeCylinder D b c
  let μ := volume.restrict Q
  let w := v - u
  let M := sourceMass Q f
  let S := {z | k < w z}
  let q := p.val * (1 + 1 / (n : ℝ))
  have hQ : MeasurableSet Q := hD.measurableSet.prod measurableSet_Ioo
  have hw : AEMeasurable w μ := hweak.1.rawEnergy.1.aemeasurable
  have hq : 0 ≤ q := mul_nonneg p.pos.le
    (add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg n)))
  have hkq : 0 < k ^ q := Real.rpow_pos_of_pos hk _
  obtain ⟨U, hU, hMass⟩ := forcedDifferenceMass hn p h₂ ν Λ ν₁ A D hD b c hbc u v f J G
    hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM
  have hMassMeas : AEMeasurable (fun z => ENNReal.ofReal (w z)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hw
  have hMassSlab := lintegral_slab_le_of_slice_mass hw hU.2 hMass
  change volume (Q ∩ S) ≤ _
  rw [inter_comm Q S, ← Measure.restrict_apply' hQ]
  change μ S ≤ _
  apply le_min
  · have hS : S ⊆ {z | ENNReal.ofReal k ≤ ENNReal.ofReal (w z)} :=
      fun z hz => ENNReal.ofReal_le_ofReal (le_of_lt (show k < w z from hz))
    calc
      μ S ≤ (∫⁻ z, ENNReal.ofReal (w z) ∂μ) / ENNReal.ofReal k :=
        (measure_mono hS).trans
          (meas_ge_le_lintegral_div hMassMeas (ENNReal.ofReal_pos.mpr hk).ne'
            ENNReal.ofReal_ne_top)
      _ ≤ (ENNReal.ofReal (c - b) * M) / ENNReal.ofReal k := ENNReal.div_le_div_right hMassSlab _
      _ = ENNReal.ofReal ((c - b) / k) * M := by
        rw [ENNReal.ofReal_div_of_pos hk]
        simp only [div_eq_mul_inv, mul_right_comm]
  · have hCapMeas : AEMeasurable (fun z => ENNReal.ofReal (min (w z) k ^ q)) μ :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((Real.continuous_rpow_const hq).measurable.comp_aemeasurable
          ((continuous_id.min continuous_const).measurable.comp_aemeasurable hw))
    have hS : S ⊆ {z | ENNReal.ofReal (k ^ q) ≤ ENNReal.ofReal (min (w z) k ^ q)} := by
      intro z hz
      have hz' : k < w z := hz
      change ENNReal.ofReal (k ^ q) ≤ ENNReal.ofReal (min (w z) k ^ q)
      rw [min_eq_right hz'.le]
    have hCap := hInterp A D hD b c hbc u v f J G hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM k hk
    change (∫⁻ z, ENNReal.ofReal (min (w z) k ^ q) ∂μ) ≤
      ENNReal.ofReal (C * k) * M ^ (1 + p.val / (n : ℝ)) at hCap
    have hPower : k / k ^ q = k ^ (-(p.val - 1 + p.val / (n : ℝ))) := by
      calc
        k / k ^ q = k ^ (1 : ℝ) / k ^ q := by rw [Real.rpow_one]
        _ = k ^ (1 - q) := (Real.rpow_sub hk _ _).symm
        _ = _ := by
          apply congrArg (fun e : ℝ => k ^ e)
          dsimp [q]
          ring
    calc
      μ S ≤ (∫⁻ z, ENNReal.ofReal (min (w z) k ^ q) ∂μ) / ENNReal.ofReal (k ^ q) :=
        (measure_mono hS).trans
          (meas_ge_le_lintegral_div hCapMeas (ENNReal.ofReal_pos.mpr hkq).ne'
            ENNReal.ofReal_ne_top)
      _ ≤ (ENNReal.ofReal (C * k) * M ^ (1 + p.val / (n : ℝ))) /
          ENNReal.ofReal (k ^ q) := ENNReal.div_le_div_right hCap _
      _ = (ENNReal.ofReal (C * k) / ENNReal.ofReal (k ^ q)) *
          M ^ (1 + p.val / (n : ℝ)) := by simp only [div_eq_mul_inv, mul_right_comm]
      _ = _ := by rw [← ENNReal.ofReal_div_of_pos hkq, mul_div_assoc, hPower]

/-- Lift the compact level-set locality result to the open slab. -/
private theorem level_flux_gradient_zero_on_level {n : ℕ} {p : Exponent}
    {Q : Set (Space n × ℝ)} (hQ : IsOpen Q)
    {w : Space n × ℝ → ℝ} {W : Space n × ℝ → HilbertVec n}
    (hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q w W) (l : ℝ) :
    ∀ᵐ z ∂volume.restrict Q, w z = l → W z = 0 := by
  let : LocallyCompactSpace Q := hQ.locallyCompactSpace
  obtain ⟨K, hK, hcover⟩ := (isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance : IsSigmaCompact Q)
  rw [← hcover, ae_restrict_iUnion_iff]
  intro j
  exact hraw.gradient_zero_on_level_compact hQ (K j) (hK j) (hcover ▸ subset_iUnion K j) l

/-- Hölder on the actual finite band, with energy from the strict cap at its top. -/
private theorem level_flux_holder {n : ℕ} (p : Exponent)
    {Q : Set (Space n × ℝ)} (hQ : IsOpen Q)
    {w : Space n × ℝ → ℝ} {W : Space n × ℝ → HilbertVec n}
    (hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q w W)
    (hW : MemLp W p.q (volume.restrict Q)) {k : ℝ} (hk : 0 < k)
    {E : ℝ≥0∞} (hE : gradientMoment (Q ∩ {z | 0 < w z ∧ w z < 2 * k}) W p.val ≤ E)
    (hS : volume (Q ∩ {z | k < w z}) < ⊤) :
    gradientMoment (Q ∩ {z | k < w z ∧ w z ≤ 2 * k}) W (p.val - 1) ≤
      E ^ ((p.val - 1) / p.val) * (volume (Q ∩ {z | k < w z})) ^ (1 / p.val) := by
  let μ := volume.restrict Q
  let R := {z | k < w z ∧ w z ≤ 2 * k}
  let L := Q ∩ R
  let S := Q ∩ {z | k < w z}
  let B := {z | 0 < w z ∧ w z < 2 * k}
  let μL := volume.restrict L
  let F := fun z => ENNReal.ofReal (‖W z‖ ^ p.val)
  have hLQ : μL ≤ μ := Measure.restrict_mono inter_subset_left le_rfl
  have hLS : L ⊆ S := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hLfin : volume L < ⊤ := (measure_mono hLS).trans_lt hS
  let : IsFiniteMeasure μL := isFiniteMeasure_restrict.mpr hLfin.ne
  have hw : AEMeasurable w μ := hraw.1.aemeasurable
  have hR : NullMeasurableSet R μ :=
    (nullMeasurableSet_lt aemeasurable_const hw).inter
      (nullMeasurableSet_le hw aemeasurable_const)
  have hB : NullMeasurableSet B μL :=
    (nullMeasurableSet_lt aemeasurable_const (hw.mono_measure hLQ)).inter
      (nullMeasurableSet_lt (hw.mono_measure hLQ) aemeasurable_const)
  have hμL : μ.restrict R = μL := by
    rw [Measure.restrict_restrict₀ hR, inter_comm]
  have hEnergy : gradientMoment L W p.val ≤ E := by
    change (∫⁻ z, F z ∂μL) ≤ E
    calc
      _ = ∫⁻ z, B.indicator F z ∂μL := by
        apply lintegral_congr_ae
        have hRae : ∀ᵐ z ∂μL, z ∈ R := hμL ▸ ae_restrict_mem₀ hR
        filter_upwards [hRae, ae_mono hLQ (level_flux_gradient_zero_on_level hQ hraw (2 * k))]
          with z hz hzero
        by_cases ht : w z = 2 * k
        · have hz₀ : F z = 0 := by
            simp only [F, hzero ht, norm_zero, Real.zero_rpow p.pos.ne', ENNReal.ofReal_zero]
          have hzB : z ∉ B := fun h => h.2.ne ht
          rw [indicator_of_notMem hzB F, hz₀]
        · have hzB : z ∈ B := ⟨hk.trans hz.1, lt_of_le_of_ne hz.2 ht⟩
          exact (indicator_of_mem hzB F).symm
      _ = ∫⁻ z in B ∩ L, F z := by
        rw [lintegral_indicator₀ hB, Measure.restrict_restrict₀ hB]
      _ ≤ gradientMoment (Q ∩ B) W p.val := by
        have hsub : B ∩ L ⊆ Q ∩ B := fun _ hz => ⟨hz.2.1, hz.1⟩
        exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
      _ ≤ E := hE
  have hi : Integrable (fun z => ‖W z‖ ^ p.val) μL := by
    simpa only [p.q_toReal] using
      (hW.mono_measure hLQ).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  obtain ⟨hfi, hH⟩ :=
    Regularity.Internal.Necessity.integral_gradient_flux_le_energy_measure μL p W hi
  have ha : 0 ≤ (p.val - 1) / p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have hb : 0 ≤ 1 / p.val := one_div_nonneg.mpr p.pos.le
  have hEn : 0 ≤ ∫ z, ‖W z‖ ^ p.val ∂μL :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (W z)) _
  have hEeq : ENNReal.ofReal (∫ z, ‖W z‖ ^ p.val ∂μL) = gradientMoment L W p.val :=
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hMeq : ENNReal.ofReal (μL.real univ) = volume L := by
    rw [measureReal_def, Measure.restrict_apply_univ, ENNReal.ofReal_toReal hLfin.ne]
  calc
    gradientMoment L W (p.val - 1) = ENNReal.ofReal (∫ z, ‖W z‖ ^ (p.val - 1) ∂μL) :=
      (ofReal_integral_eq_lintegral_ofReal hfi
        (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _)).symm
    _ ≤ ENNReal.ofReal ((∫ z, ‖W z‖ ^ p.val ∂μL) ^ ((p.val - 1) / p.val) *
        (μL.real univ) ^ (1 / p.val)) := ENNReal.ofReal_le_ofReal hH
    _ = (gradientMoment L W p.val) ^ ((p.val - 1) / p.val) * (volume L) ^ (1 / p.val) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hEn _),
        ← ENNReal.ofReal_rpow_of_nonneg hEn ha, ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hb,
        hEeq, hMeq]
    _ ≤ E ^ ((p.val - 1) / p.val) * (volume S) ^ (1 / p.val) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hEnergy ha) (ENNReal.rpow_le_rpow (measure_mono hLS) hb)

/-- Combine the two distribution bounds with the energy and Hölder exponents. -/
private theorem level_flux_of_distribution {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {C B T k : ℝ} (hC : 0 ≤ C) (hB : 0 < B) (hT : 0 < T) (hk : 0 < k)
    {M S : ℝ≥0∞}
    (hS : S ≤ min (ENNReal.ofReal (T / k) * M)
      (ENNReal.ofReal (B * k ^ (-(p.val - 1 + p.val / (n : ℝ)))) *
        M ^ (1 + p.val / (n : ℝ)))) :
    ENNReal.ofReal C * (ENNReal.ofReal k * M) ^ ((p.val - 1) / p.val) *
        S ^ (1 / p.val) ≤
      ENNReal.ofReal (C * max 1 (B ^ (1 / p.val))) *
        min (ENNReal.ofReal (T ^ (1 / p.val) * k ^ ((p.val - 2) / p.val)) * M)
          (ENNReal.ofReal (k ^ (-(1 / (n : ℝ)))) * M ^ (1 + 1 / (n : ℝ))) := by
  let a := (p.val - 1) / p.val
  let b := 1 / p.val
  let d := p.val / (n : ℝ)
  let s := -(p.val - 1 + d)
  let K := max 1 (B ^ b)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have hb : 0 ≤ b := one_div_nonneg.mpr p.pos.le
  have hd : 0 ≤ d := div_nonneg p.pos.le (Nat.cast_nonneg n)
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [p.pos.ne']
    ring
  have hsub : a - b = (p.val - 2) / p.val := by
    dsimp [a, b]
    ring
  have hmass : a + (1 + d) * b = 1 + 1 / (n : ℝ) := by
    dsimp [a, b, d]
    field_simp [p.pos.ne', hn₀]
    ring
  have hlevel : a + s * b = -(1 / (n : ℝ)) := by
    dsimp [a, b, s, d]
    field_simp [p.pos.ne', hn₀]
    ring
  have hLow : k ^ a * (T / k) ^ b = T ^ b * k ^ ((p.val - 2) / p.val) := by
    rw [Real.div_rpow hT.le hk.le, ← mul_div_assoc, mul_comm (k ^ a), mul_div_assoc,
      ← Real.rpow_sub hk, hsub]
  have hHigh : k ^ a * (B * k ^ s) ^ b = B ^ b * k ^ (-(1 / (n : ℝ))) := by
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hk.le _), ← Real.rpow_mul hk.le,
      ← mul_assoc, mul_comm (k ^ a), mul_assoc, ← Real.rpow_add hk, hlevel]
  change ENNReal.ofReal C * (ENNReal.ofReal k * M) ^ a * S ^ b ≤ _
  rw [le_min_iff] at hS
  rw [ENNReal.ofReal_mul hC, mul_min]
  apply le_min
  · calc
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal k * M) ^ a *
          (ENNReal.ofReal (T / k) * M) ^ b :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hS.1 hb) _
      _ = ENNReal.ofReal C * (ENNReal.ofReal (T ^ b * k ^ ((p.val - 2) / p.val)) * M) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb,
          ENNReal.ofReal_rpow_of_nonneg hk.le ha,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg hT.le hk.le) hb]
        calc
          _ = ENNReal.ofReal C * ((ENNReal.ofReal (k ^ a) *
                ENNReal.ofReal ((T / k) ^ b)) * (M ^ a * M ^ b)) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _), hLow,
              ← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
      _ ≤ _ := by
        rw [mul_assoc]
        have hK : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left (1 : ℝ) (B ^ b))
        exact mul_le_mul_right (le_mul_of_one_le_left' hK) _
  · calc
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal k * M) ^ a *
          (ENNReal.ofReal (B * k ^ s) * M ^ (1 + d)) ^ b :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hS.2 hb) _
      _ = ENNReal.ofReal C * (ENNReal.ofReal (B ^ b) *
          (ENNReal.ofReal (k ^ (-(1 / (n : ℝ)))) * M ^ (1 + 1 / (n : ℝ)))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb,
          ENNReal.ofReal_rpow_of_nonneg hk.le ha,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hB.le (Real.rpow_nonneg hk.le _)) hb,
          ← ENNReal.rpow_mul]
        calc
          _ = ENNReal.ofReal C * ((ENNReal.ofReal (k ^ a) *
                ENNReal.ofReal ((B * k ^ s) ^ b)) * (M ^ a * M ^ ((1 + d) * b))) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _), hHigh,
              ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _),
              ← ENNReal.rpow_add_of_nonneg _ _ ha (mul_nonneg (add_nonneg zero_le_one hd) hb),
              hmass, mul_assoc (ENNReal.ofReal (B ^ b))]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_right (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (show B ^ b ≤ K from le_max_right _ _)) _) _

set_option linter.unusedVariables false in
/-- Flux on the actual dyadic level band (`eq:level-flux`). -/
theorem forcedDifferenceLevelFlux {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n))
      (hD : IsOpen D) (b c : ℝ) (hbc : b < c) (u v f : Space n × ℝ → ℝ)
      (J G : Space n × ℝ → HilbertVec n),
      let w := v - u
      let W := G - J
      let M := sourceMass (spaceTimeCylinder D b c) f
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
      (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
      (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J)
        (spaceTimeCylinder D b c) w W f) →
      HasZeroLateralProfileOn p hD (Ioo b c) w W →
      Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
      M < ⊤ →
      ∀ k : ℝ, 0 < k →
        gradientMoment ((spaceTimeCylinder D b c) ∩ {z | k < w z ∧ w z ≤ 2 * k}) W (p.val - 1) ≤
          ENNReal.ofReal C₁ * (ENNReal.ofReal k * M) ^ ((p.val - 1) / p.val) *
            (volume ((spaceTimeCylinder D b c) ∩ {z | k < w z})) ^ (1 / p.val) ∧
        ENNReal.ofReal C₁ * (ENNReal.ofReal k * M) ^ ((p.val - 1) / p.val) *
            (volume ((spaceTimeCylinder D b c) ∩ {z | k < w z})) ^ (1 / p.val) ≤
          ENNReal.ofReal C₂ *
            min (ENNReal.ofReal ((c - b) ^ (1 / p.val) * k ^ ((p.val - 2) / p.val)) * M)
              (ENNReal.ofReal (k ^ (-(1 / (n : ℝ)))) * M ^ (1 + 1 / (n : ℝ))) := by
  obtain ⟨E, hE, hEnergy⟩ := forcedTruncationEnergy hn p h₂ ν Λ ν₁
  obtain ⟨B, hB, hDistribution⟩ := forcedDifferenceDistribution hn p h₂ ν Λ ν₁
  let a := (p.val - 1) / p.val
  let C := (E * 2) ^ a
  have hC : 0 < C := Real.rpow_pos_of_pos (mul_pos hE (by norm_num)) _
  refine ⟨C, C * max 1 (B ^ (1 / p.val)), hC,
    mul_pos hC (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro A hA D hD b c hbc u v f J G
  dsimp only
  intro hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM k hk
  let Q := spaceTimeCylinder D b c
  let w := v - u
  let W := G - J
  let M := sourceMass Q f
  let S := volume (Q ∩ {z | k < w z})
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hW : MemLp W p.q (volume.restrict Q) := by
    rw [← cylinder_measure_eq]
    exact zero_lateral_gradient_memLp hlat
      ((cylinder_measure_eq D b c).symm ▸ hweak.1.rawEnergy.2.1)
  have hDist := hDistribution A D hD b c hbc u v f J G
    hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM k hk
  have hS : S < ⊤ := (le_min_iff.mp hDist).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)
  have hCap := hEnergy A D hD b c hbc u v f J G
    hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM (2 * k) (mul_pos (by norm_num) hk)
  constructor
  · calc
      _ ≤ (ENNReal.ofReal (E * (2 * k)) * M) ^ a * S ^ (1 / p.val) :=
        level_flux_holder p hQ hweak.1.rawEnergy hW hk hCap hS
      _ = ENNReal.ofReal C * (ENNReal.ofReal k * M) ^ a * S ^ (1 / p.val) := by
        have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
        have hE₂ : 0 ≤ E * 2 := mul_nonneg hE.le (by norm_num)
        rw [← mul_assoc E 2 k, ENNReal.ofReal_mul hE₂, mul_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.ofReal_rpow_of_nonneg hE₂ ha]
  · exact level_flux_of_distribution hn p hC.le hB (sub_pos.mpr hbc) hk hDist

open PParabolic.Capacity.Internal.Necessity (growthLambda) in
set_option linter.unusedVariables false in
/-- The zero-mass case and the balanced dyadic sum of the gradient flux. -/
theorem forcedDifferenceDyadicSum {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n))
      (hD : IsOpen D) (b c : ℝ) (hbc : b < c) (u v f : Space n × ℝ → ℝ)
      (J G : Space n × ℝ → HilbertVec n),
      let w := v - u
      let W := G - J
      let M := sourceMass (spaceTimeCylinder D b c) f
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
      (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
      (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J)
        (spaceTimeCylinder D b c) w W f) →
      HasZeroLateralProfileOn p hD (Ioo b c) w W →
      Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
      M < ⊤ →
      let k₀ := M.toReal ^ (p.val / growthLambda n p.val) *
        (c - b) ^ (-(n : ℝ) / growthLambda n p.val)
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), w z = 0 → W z = 0) ∧
      (M = 0 → gradientMoment (spaceTimeCylinder D b c) W (p.val - 1) = 0) ∧
      (M ≠ 0 → 0 < k₀ ∧
        (∑' ℓ : ℤ, gradientMoment (spaceTimeCylinder D b c ∩
          {z | k₀ * (2 : ℝ) ^ (ℓ : ℝ) < w z ∧ w z ≤ 2 * (k₀ * (2 : ℝ) ^ (ℓ : ℝ))})
          W (p.val - 1)) = gradientMoment (spaceTimeCylinder D b c) W (p.val - 1) ∧
        gradientMoment (spaceTimeCylinder D b c) W (p.val - 1) ≤
          ENNReal.ofReal (C * (c - b) ^ (1 / growthLambda n p.val)) *
            M ^ (1 + (p.val - 2) / growthLambda n p.val)) := by
  obtain ⟨_C₁, B, _hC₁, hB, hLevel⟩ := forcedDifferenceLevelFlux hn p h₂ ν Λ ν₁
  obtain ⟨C, hC, hDyadic⟩ :=
    Regularity.Internal.Necessity.integral_flux_norm_le_of_dyadic_band_bounds hn p h₂ B B hB hB
  refine ⟨C, hC, ?_⟩
  intro A hA D hD b c hbc u v f J G
  dsimp only
  intro hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM
  let Q := spaceTimeCylinder D b c
  let μ := volume.restrict Q
  let w := v - u
  let W := G - J
  let M := sourceMass Q f
  let T := c - b
  let lam := growthLambda n p.val
  let k₀ := M.toReal ^ (p.val / lam) * T ^ (-(n : ℝ) / lam)
  have hw : AEStronglyMeasurable w μ := hweak.1.rawEnergy.1
  have hW : AEStronglyMeasurable W μ := hweak.1.rawEnergy.2.1
  have hzero : ∀ᵐ z ∂μ, w z = 0 → W z = 0 :=
    level_flux_gradient_zero_on_level (hD.prod isOpen_Ioo) hweak.1.rawEnergy 0
  refine ⟨hzero, ?_, ?_⟩
  · intro hM₀
    change M = 0 at hM₀
    obtain ⟨U, hU, hMass⟩ := forcedDifferenceMass hn p h₂ ν Λ ν₁ A D hD b c hbc
      u v f J G hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM
    have hSlab := lintegral_slab_le_of_slice_mass hw.aemeasurable hU.2 hMass
    change (∫⁻ z, ENNReal.ofReal (w z) ∂μ) ≤ ENNReal.ofReal T * M at hSlab
    rw [hM₀, mul_zero] at hSlab
    have hnpos := (lintegral_eq_zero_iff'
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hw.aemeasurable)).mp
      (le_antisymm hSlab bot_le)
    change (∫⁻ z, ENNReal.ofReal (‖W z‖ ^ (p.val - 1)) ∂μ) = 0
    calc
      _ = ∫⁻ z, (0 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hnpos, hw₀, hzero] with z hz hnonneg hloc
        have hwz : w z = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hz) hnonneg
        simp only [hloc hwz, norm_zero, Real.zero_rpow (sub_pos.mpr p.one_lt).ne',
          ENNReal.ofReal_zero]
      _ = 0 := lintegral_zero
  · intro hM₀
    have hm : 0 < M.toReal := ENNReal.toReal_pos hM₀ hM.ne
    have hT : 0 < T := sub_pos.mpr hbc
    have hk₀ : 0 < k₀ := mul_pos (Real.rpow_pos_of_pos hm _) (Real.rpow_pos_of_pos hT _)
    let band (k : ℝ) : Set (Space n × ℝ) := {z | k < w z ∧ w z ≤ 2 * k}
    have hband (k : ℝ) : μ.restrict (band k) = volume.restrict (Q ∩ band k) := by
      have hNull : NullMeasurableSet (band k) μ :=
        (nullMeasurableSet_lt aemeasurable_const hw.aemeasurable).inter
          (nullMeasurableSet_le hw.aemeasurable aemeasurable_const)
      rw [Measure.restrict_restrict₀ hNull, inter_comm]
    refine ⟨hk₀, ?_, ?_⟩
    · have hsum := Regularity.Internal.Necessity.lintegral_flux_norm_eq_tsum_dyadic_bands
        μ p w hw hw₀ W hzero k₀ hk₀
      change (∑' ℓ : ℤ, gradientMoment (Q ∩ band (k₀ * (2 : ℝ) ^ (ℓ : ℝ))) W
        (p.val - 1)) = _
      simp only [Real.rpow_intCast]
      calc
        _ = ∑' ℓ : ℤ, ∫⁻ z in band (k₀ * (2 : ℝ) ^ ℓ),
            ENNReal.ofReal (‖W z‖ ^ (p.val - 1)) ∂μ := by
          refine congrArg (fun f : ℤ → ℝ≥0∞ => ∑' ℓ : ℤ, f ℓ) (funext fun ℓ => ?_)
          rw [hband]
          rfl
        _ = _ := hsum.symm
    · let F : Space n × ℝ → ℝ := fun z => ‖W z‖ ^ (p.val - 1)
      have hF (z : Space n × ℝ) : 0 ≤ F z := Real.rpow_nonneg (norm_nonneg _) _
      have hFm : AEMeasurable (fun z => ENNReal.ofReal (F z)) μ :=
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((Real.continuous_rpow_const (sub_nonneg.mpr p.one_lt.le)).measurable.comp_aemeasurable
            hW.aemeasurable.norm)
      have hMr : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hM.ne
      have ofReal_massPow {q : ℝ} (hq : 0 ≤ q) :
          ENNReal.ofReal (M.toReal ^ q) = M ^ q := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hm.le hq, hMr]
      have hbands (k : ℝ) (hk : 0 < k) :
          Integrable F (μ.restrict (band k)) ∧
          (∫ z in band k, F z ∂μ) ≤
            B * M.toReal * T ^ (1 / p.val) * k ^ ((p.val - 2) / p.val) ∧
          (∫ z in band k, F z ∂μ) ≤
            B * M.toReal ^ (1 + 1 / (n : ℝ)) * k ^ (-1 / (n : ℝ)) := by
        obtain ⟨hEnergy, hMin⟩ := hLevel A D hD b c hbc u v f J G
          hu hv hub hvb hw₀ hf₀ hweak hlat hinit hM k hk
        have hbound := hEnergy.trans hMin
        change gradientMoment (Q ∩ band k) W (p.val - 1) ≤ _ at hbound
        let L := B * M.toReal * T ^ (1 / p.val) * k ^ ((p.val - 2) / p.val)
        let H := B * M.toReal ^ (1 + 1 / (n : ℝ)) * k ^ (-1 / (n : ℝ))
        have hL : 0 ≤ L := by
          dsimp [L]
          positivity
        have hH : 0 ≤ H := by
          dsimp [H]
          positivity
        have hScale : 0 ≤ T ^ (1 / p.val) * k ^ ((p.val - 2) / p.val) := by
          positivity
        have hlow :
            ENNReal.ofReal B * (ENNReal.ofReal (T ^ (1 / p.val) *
              k ^ ((p.val - 2) / p.val)) * M) = ENNReal.ofReal L := by
          calc
            _ = ENNReal.ofReal (B * ((T ^ (1 / p.val) *
                k ^ ((p.val - 2) / p.val)) * M.toReal)) := by
              rw [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_mul hScale, hMr]
            _ = ENNReal.ofReal L := congrArg ENNReal.ofReal (by
              dsimp [L]
              ring)
        have hhigh :
            ENNReal.ofReal B * (ENNReal.ofReal (k ^ (-(1 / (n : ℝ)))) *
              M ^ (1 + 1 / (n : ℝ))) = ENNReal.ofReal H := by
          calc
            _ = ENNReal.ofReal (B * (k ^ (-1 / (n : ℝ)) *
                M.toReal ^ (1 + 1 / (n : ℝ)))) := by
              rw [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_mul (by positivity),
                ofReal_massPow (by positivity)]
              simp only [neg_div]
            _ = ENNReal.ofReal H := congrArg ENNReal.ofReal (by
              dsimp [H]
              ring)
        have hLow : (∫⁻ z in band k, ENNReal.ofReal (F z) ∂μ) ≤ ENNReal.ofReal L := by
          rw [hband]
          exact (hbound.trans (mul_le_mul_right (min_le_left _ _) _)).trans_eq hlow
        have hHigh : (∫⁻ z in band k, ENNReal.ofReal (F z) ∂μ) ≤ ENNReal.ofReal H := by
          rw [hband]
          exact (hbound.trans (mul_le_mul_right (min_le_right _ _) _)).trans_eq hhigh
        have hI : Integrable F (μ.restrict (band k)) :=
          (integrable_toReal_of_lintegral_ne_top (hFm.mono_measure Measure.restrict_le_self)
            (hLow.trans_lt ENNReal.ofReal_lt_top).ne).congr
            (ae_of_all _ fun z => ENNReal.toReal_ofReal (hF z))
        have hEq := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hF)
        exact ⟨hI, (ENNReal.ofReal_le_ofReal_iff hL).mp (hEq.trans_le hLow),
          (ENNReal.ofReal_le_ofReal_iff hH).mp (hEq.trans_le hHigh)⟩
      have hBound := (hDyadic μ w hw hw₀ W hW hzero M.toReal T hm hT hbands).1
      have hlam : 0 < lam := by
        exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr h₂).le) p.pos
      have hq : 0 ≤ 1 + (p.val - 2) / lam :=
        add_nonneg zero_le_one (div_nonneg (sub_pos.mpr h₂).le hlam.le)
      change (∫⁻ z, ENNReal.ofReal (F z) ∂μ) ≤
        ENNReal.ofReal (C * T ^ (1 / lam)) * M ^ (1 + (p.val - 2) / lam)
      rw [← ofReal_massPow hq, ← ENNReal.ofReal_mul (by positivity)]
      exact hBound

open PParabolic.Capacity.Internal.Necessity (growthLambda) in
set_option linter.unusedVariables false in
/-- The forced difference gradient estimate on the full slab (`lem:forced-difference`). -/
theorem exists_forcedDifferenceFlux {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n))
      (hD : IsOpen D) (b c : ℝ) (hbc : b < c) (u v f : Space n × ℝ → ℝ)
      (J G : Space n × ℝ → HilbertVec n),
      let w := v - u
      let W := G - J
      let M := sourceMass (spaceTimeCylinder D b c) f
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD u J Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t.val)) →
      (∃ (U : Time b c → ValueLp D) (Z : Time b c → Sobolev p hD),
        MemLp U ∞ (timeMeasure b c) ∧ IsSlabSobolevProfile p hD v G Z ∧
          ∀ᵐ t ∂timeMeasure b c, (U t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => v (x,t.val)) →
      (MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (MemLp v ∞ (volume.restrict (spaceTimeCylinder D b c))) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ w z) →
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) →
      (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A J)
        (spaceTimeCylinder D b c) w W f) →
      HasZeroLateralProfileOn p hD (Ioo b c) w W →
      Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) →
      gradientMoment (spaceTimeCylinder D b c) W (p.val - 1) ≤
        ENNReal.ofReal (C * (c - b) ^ (1 / growthLambda n p.val)) *
          M ^ (1 + (p.val - 2) / growthLambda n p.val) := by
  obtain ⟨C, hC, hDyadic⟩ := forcedDifferenceDyadicSum hn p h₂ ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A hA D hD b c hbc u v f J G
  dsimp only
  intro hu hv hub hvb hw₀ hf₀ hweak hlat hinit
  by_cases hM : sourceMass (spaceTimeCylinder D b c) f = ⊤
  · have hlam : 0 < growthLambda n p.val :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr h₂).le) p.pos
    have hpow : 0 < 1 + (p.val - 2) / growthLambda n p.val :=
      add_pos zero_lt_one (div_pos (sub_pos.mpr h₂) hlam)
    have hcoef : ENNReal.ofReal (C * (c - b) ^ (1 / growthLambda n p.val)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hbc) _))
    rw [hM, ENNReal.top_rpow_of_pos hpow, ENNReal.mul_top hcoef]
    exact le_top
  · have hsum := hDyadic A D hD b c hbc u v f J G hu hv hub hvb hw₀ hf₀ hweak hlat hinit
      (lt_top_iff_ne_top.mpr hM)
    by_cases hzero : sourceMass (spaceTimeCylinder D b c) f = 0
    · exact (hsum.2.1 hzero).le.trans bot_le
    · exact (hsum.2.2 hzero).2.2

section KPGradient

open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spaceTimeMeasure_iff
  integral_spaceTimeMeasure)
open PParabolic.Capacity.Internal.Necessity (growthLambda)

/-- Absorb the mixed term of the positive regularized KP power test using
the given structural coercivity and growth constants. -/
private theorem kp_positive_power_flux_lower (p : Exponent) {ν Λ : ℝ} (hν : 0 < ν)
    (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (F G D : HilbertVec n) (β v χ : ℝ),
      0 < β → 0 < v → 0 ≤ χ →
      ν * ‖G‖ ^ p.val ≤ inner ℝ F G →
      ‖F‖ ≤ Λ * ‖G‖ ^ (p.val - 1) →
      (ν * β / 2) * v ^ (β - 1) * ‖G‖ ^ p.val * χ ^ p.val ≤
        inner ℝ F ((β * v ^ (β - 1) * χ ^ p.val) • G +
          (p.val * v ^ β * χ ^ (p.val - 1)) • D) +
        C * β ^ (1 - p.val) * v ^ (p.val - 1 + β) * ‖D‖ ^ p.val := by
  obtain ⟨K, hK, hY⟩ :=
    Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_young_constant p
  let a := Λ / ν
  have ha : 0 ≤ a := (div_pos hΛ hν).le
  have hv₀ : ν * a = Λ := mul_div_cancel₀ _ hν.ne'
  refine ⟨ν * K * a ^ p.val, by positivity, ?_⟩
  intro n F G D β v χ hβ hv hχ hcoer hgrowth
  have hy := mul_le_mul_of_nonneg_left
    (hY β v ‖G‖ χ (a * ‖D‖) hβ hv (norm_nonneg _) hχ (mul_nonneg ha (norm_nonneg _))) hν.le
  rw [Real.mul_rpow ha (norm_nonneg _)] at hy
  have he : ν * (p.val * v ^ β * ‖G‖ ^ (p.val - 1) * χ ^ (p.val - 1) * (a * ‖D‖)) =
      (p.val * v ^ β * χ ^ (p.val - 1)) * (Λ * ‖G‖ ^ (p.val - 1) * ‖D‖) := by
    rw [← hv₀]
    ring
  rw [he] at hy
  have hc : 0 ≤ β * v ^ (β - 1) * χ ^ p.val :=
    mul_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg hv.le _)) (Real.rpow_nonneg hχ _)
  have hm : 0 ≤ p.val * v ^ β * χ ^ (p.val - 1) :=
    mul_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg hv.le _)) (Real.rpow_nonneg hχ _)
  have hD : -(Λ * ‖G‖ ^ (p.val - 1) * ‖D‖) ≤ inner ℝ F D := by
    have h := (abs_real_inner_le_norm F D).trans
      (mul_le_mul_of_nonneg_right hgrowth (norm_nonneg _))
    exact (neg_le_neg h).trans (neg_abs_le _)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith only [hy, mul_le_mul_of_nonneg_left hcoer hc, mul_le_mul_of_nonneg_left hD hm]

open Equation.Internal.LocalEnergy.Weak (tensorTest testTimeDerivative_tensorTest
  testSpatialGradient_tensorTest hasCompactSupport_tensorTest tsupport_tensorTest_subset)
open FunctionSpaces.Internal.LocalEnergy.Spatial
  (powerCutoff contDiff_powerCutoff gradient_powerCutoff continuous_spatialGradient)

set_option linter.unusedVariables false in
/-- The structural compact weighted KP estimate, before exhaustion in time.
The spatial and temporal weights remain on the physical slab. -/
private theorem kp_compact_weighted_energy {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
      {b c l r : ℝ} (hbl : b ≤ l) (hlr : l < r) (hrc : r < c)
      {U : Set (Space n × ℝ)} (hU : closure D ×ˢ Icc b c ⊆ U)
      {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      (hu : @PParabolic.Coefficient.IsWeakSolutionWith n p A U u G 0)
      {ρ β M : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
      (hRange : ∀ᵐ z ∂cylinderMeasure D l r, u z ∈ Icc 0 M)
      (χ : Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
      (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) (hχ01 : ∀ x, χ x ∈ Icc 0 1)
      (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo l r) (hθ₀ : ∀ t, 0 ≤ θ t),
      let μ := cylinderMeasure D l r
      let v := fun z => u z + ρ
      Integrable (fun z => θ z.2 * (v z ^ (β - 1) * ‖G z‖ ^ p.val * χ z.1 ^ p.val)) μ ∧
      (ν * β / 2) * (∫ z, θ z.2 * (v z ^ (β - 1) * ‖G z‖ ^ p.val * χ z.1 ^ p.val) ∂μ) ≤
        (∫ z, v z ^ (β + 1) / (β + 1) * χ z.1 ^ p.val * deriv θ z.2 ∂μ) +
        C * (∫ z, θ z.2 * β ^ (1 - p.val) * v z ^ (p.val - 1 + β) *
          ‖smoothSpatialGradient χ z.1‖ ^ p.val ∂μ) := by
  obtain ⟨C, hC, hY⟩ := kp_positive_power_flux_lower p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A hA D hD hDb b c l r hbl hlr hrc U hU u G hu ρ β M hρ hβ hβ₁ hM hRange
    χ hχ hcχ hsχ hχ01 θ hθ hcθ hsθ hθ₀ μ v
  let ψ := powerCutoff p χ
  have hψ : ContDiff ℝ 1 ψ := contDiff_powerCutoff p hχ
  have hsψ : tsupport ψ ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    by_contra hn
    have hz : χ x = 0 := Function.notMem_support.mp hn
    exact hx (show χ x ^ p.val = 0 by rw [hz, Real.zero_rpow p.pos.ne'])
  have hcψ : HasCompactSupport ψ := hcχ.isCompact.of_isClosed_subset (isClosed_tsupport _) hsψ
  let φ := tensorTest ψ θ
  have hφ : ContDiff ℝ 1 φ := (hψ.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hcφ : HasCompactSupport φ := hasCompactSupport_tensorTest hcψ hcθ
  have hsφ : tsupport φ ⊆ spaceTimeCylinder D l r :=
    (tsupport_tensorTest_subset ψ θ).trans (prod_mono (hsψ.trans hsχ) hsθ)
  have hφ₀ (z : Space n × ℝ) : 0 ≤ φ z :=
    mul_nonneg (Real.rpow_nonneg (hχ01 z.1).1 _) (hθ₀ _)
  have htest := (Harnack.regularized_power_test_signs hn hp hD hDb hbl hlr hrc
    (ν := ν) (Λ := Λ) (A := A) (u := u) (f := 0) (G := G) (e := β) hρ hM hU hRange hφ hcφ hsφ hφ₀).1 hu.to_super_and_sub.2
  let E := fun z : Space n × ℝ => θ z.2 * (v z ^ (β - 1) * ‖G z‖ ^ p.val * χ z.1 ^ p.val)
  let K := fun z : Space n × ℝ =>
    θ z.2 * β ^ (1 - p.val) * v z ^ (p.val - 1 + β) * ‖smoothSpatialGradient χ z.1‖ ^ p.val
  let F := fun z : Space n × ℝ => A z (G z)
  let B := fun z : Space n × ℝ => inner ℝ (F z)
    ((θ z.2 * (β * v z ^ (β - 1) * χ z.1 ^ p.val)) • G z +
      (θ z.2 * (p.val * v z ^ β * χ z.1 ^ (p.val - 1))) • smoothSpatialGradient χ z.1)
  have htEq (z : Space n × ℝ) :
      testTimeDerivative φ z = χ z.1 ^ p.val * deriv θ z.2 :=
    testTimeDerivative_tensorTest hψ hθ z
  have hB (z : Space n × ℝ) :
      inner ℝ (F z) ((φ z * (β * v z ^ (β - 1))) • G z +
        v z ^ β • testSpatialGradient φ z) = B z := by
    rw [testSpatialGradient_tensorTest hψ hθ, gradient_powerCutoff p hχ]
    simp only [B, smul_smul, φ, tensorTest, ψ, powerCutoff, inner_add_right, real_inner_smul_right]
    ring
  have hraw := hu.1.rawEnergy.2.2 D hD hDb.isCompact_closure b c
    (hbl.trans_lt (hlr.trans hrc)) hU
  have hloc := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hraw
    (Subset.refl D) (Ioo_subset_Ioo hbl hrc.le)
  have hG : MemLp G p.q μ := hloc.gradient_memLp
  have hm : μ ≤ volume := by
    change cylinderMeasure D l r ≤ volume
    rw [cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have huM : AEStronglyMeasurable u μ := hloc.value_memLp.aestronglyMeasurable
  have hv₀ : ∀ᵐ z ∂μ, 0 ≤ u z := hRange.mono fun _ hz => hz.1
  have hGχsp := continuous_spatialGradient (hχ.of_le (by simp) : ContDiff ℝ 1 χ)
  have hGχ := hGχsp.comp (continuous_fst (X := Space n) (Y := ℝ))
  obtain ⟨T, hT⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  obtain ⟨J, hJ⟩ := hGχsp.norm.bddAbove_range_of_hasCompactSupport (by
      apply HasCompactSupport.of_support_subset_isCompact hcχ.isCompact
      intro x hx
      exact Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset χ
        (subset_tsupport _ fun hz => hx (by simp only [hz, norm_zero])))
  have hpower (e : ℝ) :
      ∃ L : ℝ, ∀ᵐ z ∂μ, ‖v z ^ e‖ ≤ L := by
    have hcont : ContinuousOn (fun s : ℝ => s ^ e) (Icc ρ (M + ρ)) :=
      fun x hx => (Real.continuousAt_rpow_const x e
        (Or.inl (hρ.trans_le hx.1).ne')).continuousWithinAt
    obtain ⟨L, hL⟩ := (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove
    refine ⟨L, ?_⟩
    filter_upwards [hRange] with z hz
    exact hL ⟨v z, ⟨by dsimp [v]; linarith [hz.1], by dsimp [v]; linarith [hz.2]⟩, rfl⟩
  have hμfin : IsFiniteMeasure μ := by
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo l r)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    exact inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo l r))))
  let := hμfin
  have hV (e : ℝ) : AEStronglyMeasurable (fun z => v z ^ e) μ := by
    have hc : Continuous (fun x : ℝ => (max ρ (x + ρ)) ^ e) :=
      (continuous_const.max (continuous_id.add continuous_const)).rpow_const
        fun x => Or.inl (hρ.trans_le (le_max_left ρ (x + ρ))).ne'
    apply (hc.comp_aestronglyMeasurable huM).congr
    filter_upwards [hv₀] with z hz
    change (max ρ (u z + ρ)) ^ e = (u z + ρ) ^ e
    rw [max_eq_right (by linarith)]
  have hEi : Integrable E μ := by
    have hGpow : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
      simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    obtain ⟨L, hL⟩ := hpower (β - 1)
    have hχae : AEStronglyMeasurable (fun z : Space n × ℝ => χ z.1 ^ p.val) μ :=
      ((Real.continuous_rpow_const p.pos.le).comp (hχ.continuous.comp continuous_fst)).aestronglyMeasurable
    have hχb : ∀ᵐ z ∂μ, ‖χ z.1 ^ p.val‖ ≤ 1 := ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hχ01 z.1).1 _)]
      exact Real.rpow_le_one (hχ01 z.1).1 (hχ01 z.1).2 p.pos.le
    exact (((hGpow.bdd_mul (hV _) hL).mul_bdd hχae hχb).bdd_mul
      (hθ.continuous.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun z => hT (mem_range_self z.2)))
  have hKi : Integrable K μ := by
    obtain ⟨L, hL⟩ := hpower (p.val - 1 + β)
    apply Integrable.mono' (g := fun _ => T * (β ^ (1 - p.val) * L * J ^ p.val))
      (integrable_const _) ?_ ?_
    · exact (((hθ.continuous.comp continuous_snd).aestronglyMeasurable.mul
        aestronglyMeasurable_const).mul (hV _)).mul
          (((Real.continuous_rpow_const p.pos.le).comp hGχ.norm).aestronglyMeasurable)
    · filter_upwards [hL] with z hz
      have hJ' : ‖smoothSpatialGradient χ z.1‖ ≤ J := hJ (mem_range_self z.1)
      have hJ₀ := (norm_nonneg _).trans hJ'
      have hL₀ := (norm_nonneg _).trans hz
      simp only [K, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (smoothSpatialGradient χ z.1)) _)]
      have hB := mul_le_mul_of_nonneg_left
        (mul_le_mul hz (Real.rpow_le_rpow (norm_nonneg _) hJ' p.pos.le)
          (Real.rpow_nonneg (norm_nonneg _) _) hL₀)
        (Real.rpow_nonneg hβ.le (1 - p.val))
      have hT₀ := (norm_nonneg _).trans (hT (mem_range_self z.2))
      have hN := mul_nonneg (Real.rpow_nonneg hβ.le (1 - p.val))
        (mul_nonneg (norm_nonneg (v z ^ (p.val - 1 + β)))
          (Real.rpow_nonneg (norm_nonneg (smoothSpatialGradient χ z.1)) p.val))
      simpa only [mul_assoc] using mul_le_mul (hT (mem_range_self z.2)) hB hN hT₀
  have hBi : Integrable B μ := by
    have hF := memLp_flux p (ν := ν) (Λ := Λ) A hm hG
    let F₁ := fun z : Space n × ℝ => inner ℝ (F z) (G z)
    let F₂ := fun z : Space n × ℝ => inner ℝ (F z) (smoothSpatialGradient χ z.1)
    have hF₁ : Integrable F₁ μ := Analysis.Internal.integrable_dual_inner p hF hG
    have hF₂ : Integrable F₂ μ := Analysis.Internal.integrable_dual_inner p hF
      ((FunctionSpaces.Internal.memLp_smoothSpatialGradient (D := D) p hχ hcχ).comp_fst
        (volume.restrict (Ioo l r)))
    have hcoef (e k q : ℝ) (hq : 0 ≤ q) :
        MemLp (fun z : Space n × ℝ => θ z.2 * (k * v z ^ e * χ z.1 ^ q)) ∞ μ := by
      obtain ⟨L, hL⟩ := hpower e
      refine memLp_top_of_bound ?_ (T * (‖k‖ * L * 1)) ?_
      · exact (hθ.continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((aestronglyMeasurable_const.mul (hV e)).mul
            (((Real.continuous_rpow_const hq).comp (hχ.continuous.comp continuous_fst)).aestronglyMeasurable))
      · filter_upwards [hL] with z hz
        have hχpow := Real.rpow_le_one (hχ01 z.1).1 (hχ01 z.1).2 hq
        have hL₀ := (norm_nonneg _).trans hz
        simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hχ01 z.1).1 _)]
        have hT₀ := (norm_nonneg _).trans (hT (mem_range_self z.2))
        exact mul_le_mul (hT (mem_range_self z.2))
          (mul_le_mul (mul_le_mul_of_nonneg_left hz (norm_nonneg k)) hχpow
            (Real.rpow_nonneg (hχ01 z.1).1 _) (mul_nonneg (norm_nonneg _) hL₀))
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg (hχ01 z.1).1 _)) hT₀
    refine ((hF₁.mul_of_top_left (hcoef (β - 1) β p.val p.pos.le)).add
      (hF₂.mul_of_top_left (hcoef β p.val (p.val - 1) (sub_nonneg.mpr p.one_lt.le)))).congr ?_
    exact ae_of_all _ fun z => by
      simp only [B, F₁, F₂, Pi.add_apply, Pi.mul_apply, inner_add_right, real_inner_smul_right]
      ring
  have hpoint : ∀ᵐ z ∂μ, (ν * β / 2) * E z ≤ B z + C * K z := by
    filter_upwards [hRange, ae_mono hm hA.coercive, ae_mono hm hA.growth] with z hz hcz hgz
    have hs := mul_le_mul_of_nonneg_left
      (hY (F z) (G z) (smoothSpatialGradient χ z.1) β (v z) (χ z.1) hβ
        (add_pos_of_nonneg_of_pos hz.1 hρ) (hχ01 z.1).1 (hcz _) (hgz _)) (hθ₀ z.2)
    simpa only [B, E, K, inner_add_right, real_inner_smul_right] using
      (show (ν * β / 2) * E z ≤ B z + C * K z by
        dsimp only [E, B, K]
        simp only [inner_add_right, real_inner_smul_right] at hs ⊢
        nlinarith only [hs])
  have hi := integral_mono_ae (hEi.const_mul (ν * β / 2)) (hBi.add (hKi.const_mul C)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hBi (hKi.const_mul C), integral_const_mul] at hi
  change -(∫ z, (if β = -1 then Real.log (v z) else v z ^ (β + 1) / (β + 1)) *
        testTimeDerivative φ z ∂μ) +
      (∫ z, inner ℝ (F z) ((φ z * (β * v z ^ (β - 1))) • G z +
        v z ^ β • testSpatialGradient φ z) ∂μ) ≤ _ at htest
  have hβne : β ≠ -1 := by linarith
  simp only [if_neg hβne, htEq, hB, Pi.zero_apply, zero_mul, integral_zero] at htest
  dsimp only [E, K] at hi
  have htime : (∫ z, v z ^ (β + 1) / (β + 1) * (χ z.1 ^ p.val * deriv θ z.2) ∂μ) =
      ∫ z, v z ^ (β + 1) / (β + 1) * χ z.1 ^ p.val * deriv θ z.2 ∂μ := by
    simp only [mul_assoc]
  rw [htime] at htest
  exact ⟨hEi, by linarith only [hi, htest]⟩

/-- Smooth compact approximations to the KP time weight. Only the lower
transition contributes a positive error to its derivative. -/
private theorem kp_compact_time_weight (b c γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ θ : ℝ → ℝ,
      ContDiff ℝ 1 θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo (b + δ/2) (c - δ/2) ∧
      (∀ s, 0 ≤ θ s) ∧
      (∀ s ∈ Ioo b c, θ s ≤ (s - b) ^ γ) ∧
      (∀ s ∈ Icc (b + 2 * δ) (c - 2 * δ), θ s = (s - b) ^ γ) ∧
      ∀ s ∈ Ioo b c, deriv θ s ≤ γ * (s-b) ^ (γ - 1) +
        ((2 * δ) ^ γ * Analysis.smoothTransitionDerivativeBound / δ) *
          (Icc (b + δ) (b + 2 * δ)).indicator (fun _ => (1 : ℝ)) s := by
  let L (s : ℝ) := (s - b) / δ - 1
  let Q (s : ℝ) := (c - s) / δ - 1
  let l := Real.smoothTransition ∘ L
  let q := Real.smoothTransition ∘ Q
  let θ (s : ℝ) := (s - b) ^ γ * l s * q s
  have hl : ContDiff ℝ 1 l := Real.smoothTransition.contDiff.comp (by dsimp only [L]; fun_prop)
  have hq : ContDiff ℝ 1 q := Real.smoothTransition.contDiff.comp (by dsimp only [Q]; fun_prop)
  have hl0 (s : ℝ) : 0 ≤ l s := Real.smoothTransition.nonneg _
  have hq0 (s : ℝ) : 0 ≤ q s := Real.smoothTransition.nonneg _
  have hl1 (s : ℝ) : l s ≤ 1 := Real.smoothTransition.le_one _
  have hq1 (s : ℝ) : q s ≤ 1 := Real.smoothTransition.le_one _
  have hlo (s : ℝ) (hs : s ≤ b + δ) : l s = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    dsimp only [L]
    exact sub_nonpos.mpr ((div_le_one hδ).mpr (by linarith))
  have hqo (s : ℝ) (hs : c - δ ≤ s) : q s = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    dsimp only [Q]
    exact sub_nonpos.mpr ((div_le_one hδ).mpr (by linarith))
  have hsupport : tsupport θ ⊆ Icc (b + δ) (c - δ) := by
    apply closure_minimal _ isClosed_Icc
    intro s hs
    constructor
    · by_contra! h
      exact hs (show θ s = 0 by dsimp only [θ]; rw [ hlo s h.le, mul_zero, zero_mul])
    · by_contra! h
      exact hs (show θ s = 0 by dsimp only [θ]; rw [ hqo s h.le, mul_zero])
  have hsmooth : ContDiff ℝ 1 θ := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases h : b < s
    · have hsub : ContDiffAt ℝ 1 (fun x : ℝ => x - b) s :=
        contDiffAt_id.sub contDiffAt_const
      have hpow : ContDiffAt ℝ 1 (fun s : ℝ => (s - b) ^ γ) s :=
        hsub.rpow_const_of_ne (sub_pos.mpr h).ne'
      exact (hpow.mul hl.contDiffAt).mul hq.contDiffAt
    · have heq : θ =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show s < b + δ by linarith)] with x hx
        dsimp only [θ]; rw [ hlo x hx.le, mul_zero, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hθ0 (s : ℝ) : 0 ≤ θ s := by
    by_cases h : b < s
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr h).le _) (hl0 s)) (hq0 s)
    · dsimp only [θ]; rw [ hlo s (by linarith), mul_zero, zero_mul]
  refine ⟨θ, hsmooth, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupport,
    hsupport.trans (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
    hθ0, ?_, ?_, ?_⟩
  · intro s hs
    change (s-b)^γ * l s * q s ≤ (s-b)^γ
    exact (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.1).le _) (hl0 s))
      (hq1 s)).trans (mul_le_of_le_one_right (Real.rpow_nonneg (sub_pos.mpr hs.1).le _) (hl1 s))
  · intro s hs
    have hl' : l s = 1 := Real.smoothTransition.one_of_one_le (by
      dsimp only [L]
      have h := (le_div_iff₀ hδ).mpr (show 2 * δ ≤ s - b by linarith [hs.1])
      linarith)
    have hq' : q s = 1 := Real.smoothTransition.one_of_one_le (by
      dsimp only [Q]
      have h := (le_div_iff₀ hδ).mpr (show 2 * δ ≤ c - s by linarith [hs.2])
      linarith)
    dsimp only [θ]; rw [ hl', hq', mul_one, mul_one]
  · intro s hs
    let B := Analysis.smoothTransitionDerivativeBound
    have hL : HasDerivAt L (1 / δ) s := by
      simpa only [L, id_eq] using (((hasDerivAt_id s).sub_const b).div_const δ).sub_const 1
    have hQ : HasDerivAt Q (-1 / δ) s := by
      simpa only [Q, id_eq] using (((hasDerivAt_id s).const_sub c).div_const δ).sub_const 1
    have hsm (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
    have hdl : HasDerivAt l (deriv Real.smoothTransition (L s) * (1 / δ)) s :=
      (hsm _).comp s hL
    have hdq : HasDerivAt q (deriv Real.smoothTransition (Q s) * (-1 / δ)) s :=
      (hsm _).comp s hQ
    have hdγ : HasDerivAt (fun x : ℝ => (x - b) ^ γ) (γ * (s - b) ^ (γ - 1)) s := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id s).sub_const b).rpow_const
        (p := γ) (Or.inl (sub_pos.mpr hs.1).ne')
    have hlb : deriv l s ≤ B / δ := by
      rw [hdl.deriv, mul_one_div]
      exact div_le_div_of_nonneg_right
        ((le_abs_self _).trans (Analysis.abs_deriv_smoothTransition_le_bound _)) hδ.le
    have hqneg : deriv q s ≤ 0 := by
      rw [hdq.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hδ.le)
    have he : deriv θ s =
        γ * (s-b) ^ (γ-1) * l s * q s +
          (s-b)^γ * deriv l s * q s + (s-b)^γ * l s * deriv q s := by
      have h := ((hdγ.mul hdl).mul hdq).deriv
      change deriv θ s = _ at h
      rw [h, hdl.deriv, hdq.deriv]
      simp only [Pi.mul_apply]
      ring
    have hs0 := (sub_pos.mpr hs.1).le
    have hnon := Real.rpow_nonneg hs0 γ
    have hprincipal : γ * (s-b) ^ (γ-1) * l s * q s ≤ γ * (s-b) ^ (γ-1) := by
      have h := mul_nonneg hγ.le (Real.rpow_nonneg hs0 (γ - 1))
      exact (mul_le_of_le_one_right (mul_nonneg h (hl0 s)) (hq1 s)).trans
        (mul_le_of_le_one_right h (hl1 s))
    have hdecrease : (s-b)^γ * l s * deriv q s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hnon (hl0 s)) hqneg
    rw [he]
    suffices hinc : (s-b)^γ * deriv l s * q s ≤
        ((2 * δ) ^ γ * B / δ) *
          (Icc (b + δ) (b + 2*δ)).indicator (fun _ => (1 : ℝ)) s by
      linarith only [hprincipal, hdecrease, hinc]
    by_cases hband : s ∈ Icc (b + δ) (b + 2 * δ)
    · rw [indicator_of_mem hband, mul_one]
      have hdl0 : 0 ≤ deriv l s := by
        rw [hdl.deriv]
        exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)
      calc
        _ ≤ (s-b)^γ * deriv l s :=
          mul_le_of_le_one_right (mul_nonneg hnon hdl0) (hq1 s)
        _ ≤ (2 * δ)^γ * (B / δ) :=
          mul_le_mul (Real.rpow_le_rpow hs0 (by linarith [hband.2]) hγ.le)
            hlb hdl0 (Real.rpow_nonneg (by positivity) _)
        _ = _ := by ring
    · have hnot : L s ∉ Icc (0 : ℝ) 1 := by
        intro h
        have h₁ := (le_div_iff₀ hδ).mp (show 1 ≤ (s - b) / δ by dsimp [L] at h; linarith [h.1])
        have h₂ := (div_le_iff₀ hδ).mp (show (s - b) / δ ≤ 2 by dsimp [L] at h; linarith [h.2])
        exact hband ⟨by linarith, by linarith⟩
      have hzero : deriv Real.smoothTransition (L s) = 0 :=
        Function.notMem_support.mp
          (fun h => hnot (Analysis.support_deriv_smoothTransition_subset h))
      rw [hdl.deriv, hzero, zero_mul, mul_zero, zero_mul, indicator_of_notMem hband, mul_zero]

private theorem kp_lintegral_of_supported {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (g : α → ℝ) (hg : ∀ x ∉ s, g x = 0)
    (hi : IntegrableOn g s μ) (hn : 0 ≤ᵐ[μ.restrict s] g) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = ENNReal.ofReal (∫ x in s, g x ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi hn, ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hg x hx, ENNReal.ofReal_zero]

private theorem kp_weighted_time_collar
    {n : ℕ} {D : Set (Space n)} {b c l r δ γ β M ρ : ℝ} {u : Space n × ℝ → ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hM : 0 ≤ M) (hbl : b ≤ l) (hrc : r ≤ c)
    (hδ : 0 < δ) (hγ : 0 < γ) (hβ : 0 < β) (hρ : 0 < ρ)
    (hu : AEStronglyMeasurable u (cylinderMeasure D b c))
    (hRange : ∀ᵐ z ∂cylinderMeasure D b c, u z ∈ Icc 0 M)
    (p : Exponent) (χ : Space n → ℝ) (hχ : Continuous χ)
    (hχ01 : ∀ x, χ x ∈ Icc 0 1) (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ)
    (hcθ : HasCompactSupport θ)
    (hd : ∀ s ∈ Ioo b c, deriv θ s ≤ γ * (s-b) ^ (γ - 1) +
        ((2 * δ) ^ γ * Analysis.smoothTransitionDerivativeBound / δ) *
          (Icc (b + δ) (b + 2 * δ)).indicator (fun _ => (1 : ℝ)) s)
    (hI : Integrable (fun z => (z.2 - b) ^ (γ - 1) * (u z + ρ) ^ (1 + β))
      (cylinderMeasure D b c)) :
    (∫ z, (u z + ρ) ^ (β + 1) / (β + 1) * χ z.1 ^ p.val * deriv θ z.2
        ∂cylinderMeasure D l r) ≤
      (γ / (β + 1)) * (∫ z, (z.2 - b) ^ (γ - 1) * (u z + ρ) ^ (1 + β)
        ∂cylinderMeasure D b c) +
      (M + ρ) ^ (β + 1) / (β + 1) * ((volume D).toReal *
        (2 * δ) ^ γ * Analysis.smoothTransitionDerivativeBound) := by
  let μ := cylinderMeasure D b c
  let μ' := cylinderMeasure D l r
  let L := (M + ρ) ^ (β + 1) / (β + 1)
  let B := Analysis.smoothTransitionDerivativeBound
  let e := (2 * δ) ^ γ * B / δ
  let s := Icc (b + δ) (b + 2 * δ)
  let P := fun z : Space n × ℝ => (u z + ρ) ^ (β + 1) / (β + 1) * χ z.1 ^ p.val
  let I := fun z : Space n × ℝ => (z.2 - b) ^ (γ - 1) * (u z + ρ) ^ (1 + β)
  let Y := fun z : Space n × ℝ => s.indicator (fun _ => (1 : ℝ)) z.2
  have hre : μ' ≤ μ := Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo hbl hrc) le_rfl)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo l r)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ' := inferInstanceAs (IsFiniteMeasure
    (((volume : Measure (Space n)).restrict D).prod ((volume : Measure ℝ).restrict (Ioo l r))))
  have hL : 0 ≤ L := div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  have he : 0 ≤ e := by
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      Analysis.smoothTransitionDerivativeBound_nonneg) hδ.le
  have hs : MeasurableSet s := measurableSet_Icc
  have hYeq : Y = (Prod.snd ⁻¹' s).indicator (fun _ => 1) := by
    funext z
    by_cases hz : z.2 ∈ s <;> simp [Y, hz, indicator]
  have hYi : Integrable Y μ' := by
    rw [hYeq]
    exact (integrable_const _).indicator (hs.preimage measurable_snd)
  have hY₀ : ∀ z, 0 ≤ Y z := fun z => indicator_nonneg (fun _ _ => zero_le_one) _
  have hP₀ : ∀ᵐ z ∂μ', 0 ≤ P z := by
    filter_upwards [ae_mono hre hRange] with z hz
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hz.1]) _) (by positivity))
      (Real.rpow_nonneg (hχ01 z.1).1 _)
  have hP_le : ∀ᵐ z ∂μ', P z ≤ L := by
    filter_upwards [ae_mono hre hRange] with z hz
    have hzv : 0 ≤ u z + ρ := by linarith [hz.1]
    have hχp := Real.rpow_le_one (hχ01 z.1).1 (hχ01 z.1).2 p.pos.le
    dsimp only [P, L]
    calc
      _ ≤ (u z + ρ) ^ (β + 1) / (β + 1) :=
        mul_le_of_le_one_right (div_nonneg (Real.rpow_nonneg hzv _) (by positivity)) hχp
      _ ≤ _ := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hzv (by linarith [hz.2]) (by positivity)) (by positivity)
  have hI₀ : 0 ≤ᵐ[μ] I := by
    have ht : ∀ᵐ z ∂μ, z ∈ spaceTimeCylinder D b c := by
      dsimp only [μ]
      rw [cylinder_measure_eq]
      exact ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)
    filter_upwards [hRange, ht] with z hz ht
    exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2.1).le _)
      (Real.rpow_nonneg (by linarith [hz.1]) _)
  have hpv := ((Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hu
    (hRange.mono fun _ h => h.1) hρ (β + 1)).mono_measure hre)
  have hPi : AEStronglyMeasurable P μ' := by
    convert (hpv.mul_const (β + 1)⁻¹).mul
      (((Real.continuous_rpow_const p.pos.le).comp (hχ.comp continuous_fst)).aestronglyMeasurable) using 1
    ext z
    simp [P, div_eq_mul_inv]
  have hder := hθ.continuous_deriv (by norm_num)
  obtain ⟨K, hK⟩ := hder.norm.bddAbove_range_of_hasCompactSupport hcθ.deriv.norm
  have hLeft : Integrable (fun z => P z * deriv θ z.2) μ' := by
    refine (integrable_const (L * K)).mono'
      (hPi.mul (hder.comp continuous_snd).aestronglyMeasurable) ?_
    filter_upwards [hP₀, hP_le] with z hz hzL
    rw [norm_mul, Real.norm_of_nonneg hz]
    exact mul_le_mul hzL (hK (mem_range_self _)) (norm_nonneg _) hL
  have ht : ∀ᵐ z ∂μ', z.2 ∈ Ioo b c := by
    dsimp only [μ']
    rw [cylinder_measure_eq]
    exact (ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)).mono fun _ hz => Ioo_subset_Ioo hbl hrc hz.2
  have hpoint : ∀ᵐ z ∂μ', P z * deriv θ z.2 ≤ (γ / (β + 1)) * I z + L * e * Y z := by
    filter_upwards [ht, ae_mono hre hRange, hP₀, hP_le] with z ht hz hzP hzL
    have hzv : 0 ≤ u z + ρ := by linarith [hz.1]
    calc
      _ ≤ P z * (γ * (z.2 - b) ^ (γ - 1) + e * Y z) :=
        mul_le_mul_of_nonneg_left (hd z.2 ht) hzP
      _ = P z * (γ * (z.2 - b) ^ (γ - 1)) + P z * (e * Y z) := mul_add _ _ _
      _ ≤ _ := by
        apply add_le_add
        · dsimp only [I, P]
          rw [show 1 + β = β + 1 from add_comm _ _]
          calc
            _ ≤ ((u z + ρ) ^ (β + 1) / (β + 1)) * (γ * (z.2 - b) ^ (γ - 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right (div_nonneg (Real.rpow_nonneg hzv _) (by positivity))
                  (Real.rpow_le_one (hχ01 z.1).1 (hχ01 z.1).2 p.pos.le))
                (mul_nonneg hγ.le (Real.rpow_nonneg (sub_pos.mpr ht.1).le _))
            _ = _ := by ring
        · calc
            _ ≤ L * (e * Y z) := mul_le_mul_of_nonneg_right hzL (mul_nonneg he (hY₀ z))
            _ = _ := (mul_assoc _ _ _).symm
  have hLi := integral_mono_ae hLeft
    (((hI.mono_measure hre).const_mul (γ / (β + 1))).add (hYi.const_mul (L * e))) hpoint
  simp only [Pi.add_apply, integral_add ((hI.mono_measure hre).const_mul (γ / (β + 1)))
    (hYi.const_mul (L * e)), integral_const_mul] at hLi
  have hYu : (∫ z, Y z ∂μ') ≤ (volume D).toReal * δ := by
    rw [hYeq, integral_indicator (hs.preimage measurable_snd), integral_const,
      smul_eq_mul, mul_one]
    rw [show Prod.snd ⁻¹' s = (univ : Set (Space n)) ×ˢ s from by ext z; simp,
      measureReal_def, Measure.restrict_apply_univ, show μ' = (volume.restrict D).prod (volume.restrict (Ioo l r)) from rfl, Measure.prod_prod,
      Measure.restrict_apply_univ, ENNReal.toReal_mul, Measure.restrict_apply hs]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have hvol : volume s = ENNReal.ofReal δ := by
      rw [Real.volume_Icc]
      congr 1
      ring
    rw [← ENNReal.toReal_ofReal hδ.le, ← hvol]
    exact ENNReal.toReal_mono (hvol ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
  refine hLi.trans (add_le_add (mul_le_mul_of_nonneg_left (integral_mono_measure hre hI₀ hI)
    (by positivity)) ?_)
  calc
    _ ≤ L * e * ((volume D).toReal * δ) := mul_le_mul_of_nonneg_left hYu (mul_nonneg hL he)
    _ = _ := by dsimp only [e, L, B]; field_simp [hδ.ne']

set_option linter.unusedVariables false in
private theorem kp_full_weighted_energy {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
      {b c : ℝ} (hbc : b < c)
      {U : Set (Space n × ℝ)} (hU : closure D ×ˢ Ioo b c ⊆ U)
      {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      (hu : @PParabolic.Coefficient.IsWeakSolutionWith n p A U u G 0)
      {ρ β γ M K : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hγ : 0 < γ)
      (hM : 0 ≤ M) (hK : 0 ≤ K)
      (hRange : ∀ᵐ z ∂cylinderMeasure D b c, u z ∈ Icc 0 M)
      (χ : Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
      (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) (hχ01 : ∀ x, χ x ∈ Icc 0 1)
      (hgχ : ∀ x, ‖smoothSpatialGradient χ x‖ ≤ K),
      let μ := cylinderMeasure D b c
      let v := fun z => u z + ρ
      let I := fun z : Space n × ℝ => (z.2 - b) ^ (γ - 1) * (v z) ^ (1 + β)
      let H := fun z : Space n × ℝ => (z.2 - b) ^ γ * (v z) ^ (p.val - 1 + β)
      let E := fun z : Space n × ℝ =>
        (z.2 - b) ^ γ * (v z ^ (β - 1) * ‖G z‖ ^ p.val * χ z.1 ^ p.val)
      Integrable I μ → Integrable H μ → Integrable E μ ∧
        (ν * β / 2) * (∫ z, E z ∂μ) ≤
          (γ / (β + 1)) * (∫ z, I z ∂μ) +
          C * (β ^ (1 - p.val) * K ^ p.val * ∫ z, H z ∂μ) := by
  obtain ⟨C, hC, hcompact⟩ := kp_compact_weighted_energy hn p hp hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A hA D hD hDb b c hbc U hU u G hu ρ β γ M K hρ hβ hβ₁ hγ hM hK hRange
    χ hχ hcχ hsχ hχ01 hgχ μ v I H E hIi hHi
  have hμ : μ ≤ volume.restrict U := by
    dsimp only [μ]
    rw [cylinder_measure_eq]
    exact Measure.restrict_mono ((Set.prod_mono subset_closure (Subset.refl (Ioo b c))).trans hU) le_rfl
  have hum := hu.1.rawEnergy.1.mono_measure hμ
  have hGm := hu.1.rawEnergy.2.1.mono_measure hμ
  have htμ : ∀ᵐ z ∂μ, z ∈ spaceTimeCylinder D b c := by
    dsimp only [μ]
    rw [cylinder_measure_eq]
    exact ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)
  have hv : ∀ᵐ z ∂μ, 0 < v z := hRange.mono fun _ hz => add_pos_of_nonneg_of_pos hz.1 hρ
  let δ (j : ℕ) := ((c - b) / 8) / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδle (j : ℕ) : δ j ≤ (c - b) / 8 :=
    div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, Function.comp_def, Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((c - b) / 8)).comp (tendsto_add_atTop_nat 1)
  choose θ hθ hcθ hsθ hθ₀ hθle hθeq hθder using
    fun j => kp_compact_time_weight b c γ (δ j) hγ (hδ j)
  let a := ν * β / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  let F (j : ℕ) (z : Space n × ℝ) :=
    a * (θ j z.2 * (v z ^ (β - 1) * ‖G z‖ ^ p.val * χ z.1 ^ p.val))
  let D0 := (γ / (β + 1)) * (∫ z, I z ∂μ) + C * (β ^ (1 - p.val) * K ^ p.val * ∫ z, H z ∂μ)
  let err (j : ℕ) := (M + ρ) ^ (β + 1) / (β + 1) * ((volume D).toReal *
    (2 * δ j) ^ γ * Analysis.smoothTransitionDerivativeBound)
  have hbase : AEStronglyMeasurable (fun z => v z ^ (β - 1) * ‖G z‖ ^ p.val *
      χ z.1 ^ p.val) μ :=
    ((Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hum
      (hRange.mono fun _ h => h.1) hρ (β - 1)).mul
      (((Real.continuous_rpow_const p.pos.le).comp continuous_norm).comp_aestronglyMeasurable hGm)).mul
      (((Real.continuous_rpow_const p.pos.le).comp (hχ.continuous.comp continuous_fst)).aestronglyMeasurable)
  have hF (j : ℕ) : AEMeasurable (fun z => ENNReal.ofReal (F j z)) μ :=
    Measurable.comp_aemeasurable (g := ENNReal.ofReal) ENNReal.continuous_ofReal.measurable
      ((((hθ j).continuous.comp continuous_snd).aestronglyMeasurable.mul hbase).const_mul a).aemeasurable
  have htest (j : ℕ) : (∫⁻ z, ENNReal.ofReal (F j z) ∂μ) ≤ ENNReal.ofReal (D0 + err j) := by
    let l := b + δ j / 2
    let r := c - δ j / 2
    let μ' := cylinderMeasure D l r
    have hbl : b ≤ l := by dsimp only [l]; linarith [hδ j]
    have hrc : r < c := by dsimp only [r]; linarith [hδ j]
    have hlr : l < r := by dsimp only [l, r]; linarith [hδle j]
    have hle : μ' ≤ μ := Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioo_subset_Ioo hbl hrc.le) le_rfl)
    let e := b + δ j / 4
    let d := c - δ j / 4
    have heb : b < e := by dsimp only [e]; linarith [hδ j]
    have hdc : d < c := by dsimp only [d]; linarith [hδ j]
    have hel : e ≤ l := by dsimp only [e, l]; linarith [hδ j]
    have hrd : r < d := by dsimp only [r, d]; linarith [hδ j]
    have hbuffer : closure D ×ˢ Icc e d ⊆ U :=
      (prod_mono Subset.rfl (Icc_subset_Ioo heb hdc)).trans hU
    have hcompact' := hcompact A hD hDb hel hlr hrd hbuffer hu hρ hβ hβ₁ hM (ae_mono hle hRange)
      χ hχ hcχ hsχ hχ01 (θ j) (hθ j) (hcθ j) (hsθ j) (hθ₀ j)
    have hloc : μ.restrict (Prod.snd ⁻¹' Ioo l r) = μ' := by
      rw [show μ = cylinderMeasure D b c from rfl, cylinder_measure_eq, Measure.restrict_restrict
        (measurableSet_Ioo.preimage measurable_snd), show μ' = cylinderMeasure D l r from rfl, cylinder_measure_eq]
      congr 1
      ext z
      simp only [mem_inter_iff, mem_preimage, spaceTimeCylinder, mem_prod]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, Ioo_subset_Ioo hbl hrc.le h.2⟩⟩
    rw [kp_lintegral_of_supported (measurableSet_Ioo.preimage measurable_snd) (F j) (fun z hz => by
      have hzero : θ j z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hz (hsθ j hm))
      simp [F, hzero]) (by rw [IntegrableOn, hloc]; exact hcompact'.1.const_mul a)
      (by
        rw [hloc]
        filter_upwards [ae_mono hle hv] with z hz
        exact mul_nonneg ha.le (mul_nonneg (hθ₀ j z.2)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg (hχ01 z.1).1 _))))]
    apply ENNReal.ofReal_le_ofReal
    rw [hloc, show (∫ z, F j z ∂μ') = a * (∫ z, θ j z.2 *
      (v z ^ (β - 1) * ‖G z‖ ^ p.val * χ z.1 ^ p.val) ∂μ') from integral_const_mul _ _]
    have htime := kp_weighted_time_collar hD hDb hM hbl hrc.le (hδ j) hγ hβ hρ hum hRange
      p χ hχ.continuous hχ01 (θ j) (hθ j) (hcθ j) (hθder j) hIi
    let Q := fun z : Space n × ℝ => θ j z.2 * β ^ (1 - p.val) * v z ^ (p.val - 1 + β) *
      ‖smoothSpatialGradient χ z.1‖ ^ p.val
    let k := β ^ (1 - p.val) * K ^ p.val
    have hk : 0 ≤ k := mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg hK _)
    have hQm : AEStronglyMeasurable Q μ' := by
      exact ((((hθ j).continuous.comp continuous_snd).aestronglyMeasurable.mul
        aestronglyMeasurable_const).mul
          ((Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hum
            (hRange.mono fun _ h => h.1) hρ _).mono_measure hle)).mul
        (((Real.continuous_rpow_const p.pos.le).comp
          ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
            (hχ.of_le (by simp) : ContDiff ℝ 1 χ)).norm.comp continuous_fst)).aestronglyMeasurable)
    have hH₀ : 0 ≤ᵐ[μ] H := by
      filter_upwards [hv, htμ] with z hz ht
      exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2.1).le _) (Real.rpow_nonneg hz.le _)
    have hdom : ∀ᵐ z ∂μ', 0 ≤ Q z ∧ Q z ≤ k * H z := by
      filter_upwards [ae_mono hle hv, ae_mono hle htμ] with z hz ht
      have hq₀ := mul_nonneg (Real.rpow_nonneg hβ.le (1 - p.val))
        (Real.rpow_nonneg hz.le (p.val - 1 + β))
      have hX : 0 ≤ ‖smoothSpatialGradient χ z.1‖ ^ p.val := Real.rpow_nonneg (norm_nonneg _) _
      constructor
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hθ₀ j z.2) (Real.rpow_nonneg hβ.le _))
          (Real.rpow_nonneg hz.le _)) hX
      · calc
          _ = (θ j z.2 * (β ^ (1 - p.val) * v z ^ (p.val - 1 + β))) *
              ‖smoothSpatialGradient χ z.1‖ ^ p.val := by dsimp only [Q]; ring
          _ ≤ ((z.2 - b) ^ γ * (β ^ (1 - p.val) * v z ^ (p.val - 1 + β))) *
              K ^ p.val :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hθle j z.2 ht.2) hq₀)
              (Real.rpow_le_rpow (norm_nonneg _) (hgχ z.1) p.pos.le) hX
              (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2.1).le _) hq₀)
          _ = _ := by dsimp only [k, H]; ring
    have hQi : Integrable Q μ' := ((hHi.mono_measure hle).const_mul k).mono' hQm
      (hdom.mono fun z hz => (Real.norm_of_nonneg hz.1).trans_le hz.2)
    have hQbound : (∫ z, Q z ∂μ') ≤ k * ∫ z, H z ∂μ := by
      calc
        _ ≤ ∫ z, k * H z ∂μ' :=
          integral_mono_ae hQi ((hHi.mono_measure hle).const_mul k) (hdom.mono fun _ hz => hz.2)
        _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_mono_measure hle hH₀ hHi) hk
    have hQB := mul_le_mul_of_nonneg_left hQbound hC
    have hineq := hcompact'.2
    change a * (∫ z, θ j z.2 * (v z ^ (β - 1) * ‖G z‖ ^ p.val * χ z.1 ^ p.val) ∂μ') ≤
      (∫ z, v z ^ (β + 1) / (β + 1) * χ z.1 ^ p.val * deriv (θ j) z.2 ∂μ') +
        C * (∫ z, Q z ∂μ') at hineq
    dsimp only [D0, err]
    exact hineq.trans ((add_le_add htime hQB).trans_eq (by dsimp only [k, μ]; ring))
  have h2δlim : Tendsto (fun j => 2 * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul 2
  have herr : Tendsto (fun j => ENNReal.ofReal (D0 + err j)) atTop (𝓝 (ENNReal.ofReal D0)) := by
    have hpow : Tendsto (fun j => (2 * δ j) ^ γ) atTop (𝓝 0) := by
      have hh := ((Real.continuous_rpow_const hγ.le).continuousAt (x := (0 : ℝ))).tendsto.comp
        h2δlim
      simpa only [mul_zero, Function.comp_def, Real.zero_rpow hγ.ne'] using hh
    have he : Tendsto err atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using
        (((hpow.const_mul (volume D).toReal).mul_const Analysis.smoothTransitionDerivativeBound).const_mul
          ((M + ρ) ^ (β + 1) / (β + 1)))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by simpa only [add_zero] using he.const_add D0)
  have hbig : (∫⁻ z, ENNReal.ofReal (a * E z) ∂μ) ≤ ENNReal.ofReal D0 := by
    calc
      _ = ∫⁻ z, liminf (fun j => ENNReal.ofReal (F j z)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [htμ] with z hz
        have hδL := h2δlim.eventually (eventually_lt_nhds (sub_pos.mpr hz.2.1))
        have hδR := h2δlim.eventually (eventually_lt_nhds (sub_pos.mpr hz.2.2))
        symm
        trans liminf (fun _ : ℕ => ENNReal.ofReal (a * E z)) atTop
        · apply Filter.liminf_congr
          filter_upwards [hδL, hδR] with j hjL hjR
          change 2 * δ j < z.2 - b at hjL
          change 2 * δ j < c - z.2 at hjR
          dsimp only [F, E]
          rw [hθeq j z.2 ⟨by linarith, by linarith⟩]
        · exact tendsto_const_nhds.liminf_eq
      _ ≤ liminf (fun j => ∫⁻ z, ENNReal.ofReal (F j z) ∂μ) atTop := lintegral_liminf_le' hF
      _ ≤ _ := herr.liminf_eq ▸ Filter.liminf_le_liminf (Eventually.of_forall htest)
  have hEm : AEStronglyMeasurable (fun z => a * E z) μ :=
    ((((Real.continuous_rpow_const hγ.le).comp (continuous_snd.sub continuous_const)).aestronglyMeasurable.mul
      hbase).const_mul a)
  have hE₀ : 0 ≤ᵐ[μ] fun z => a * E z := by
    filter_upwards [hv, htμ] with z hz ht
    exact mul_nonneg ha.le (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2.1).le _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (hχ01 z.1).1 _)))
  have hAi : Integrable (fun z => a * E z) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hEm hE₀).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbig)
  refine ⟨(integrable_const_mul_iff ha.ne'.isUnit E).mp hAi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hAi hE₀, integral_const_mul] at hbig
  have hI₀ : 0 ≤ ∫ z, I z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hv, htμ] with z hz ht
    exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2.1).le _) (Real.rpow_nonneg hz.le _)
  have hH₀ : 0 ≤ ∫ z, H z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hv, htμ] with z hz ht
    exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2.1).le _) (Real.rpow_nonneg hz.le _)
  have hD₀ : 0 ≤ D0 := by
    dsimp only [D0]
    exact add_nonneg (mul_nonneg (by positivity) hI₀) (mul_nonneg hC
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg hK _)) hH₀))
  exact (ENNReal.ofReal_le_ofReal_iff hD₀).mp hbig

open PParabolic.FunctionSpaces (quantitativePhysicalBall)

/-- The coefficient local upper bound at the optimized radius of KP. -/
private theorem exists_kp_coefficient_smoothing {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (R b c S : ℝ), 0 < R → b < c → 0 < S →
      ∀ (u : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
      (@PParabolic.Coefficient.IsWeakSolutionWith n p A
        (spaceTimeCylinder (euclideanBall (4 * R)) b c) u J 0) →
      ContinuousOn u (spaceTimeCylinder (euclideanBall (4 * R)) b c) →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c), 0 ≤ u z) →
      (∀ᵐ t ∂volume.restrict (Ioo b c), sliceMass (euclideanBall (4 * R)) u t ≤ ENNReal.ofReal S) →
      let L := (n : ℝ) * (p.val - 2) + p.val
      (c - b) * S ^ (p.val - 2) ≤ (16 : ℝ) ^ (-L) * R ^ L →
      ∀ x ∈ euclideanBall (3 * R), ∀ t ∈ Ioo b c,
        u (x, t) ≤ C * (t - b) ^ (-(n : ℝ) / L) * S ^ (p.val / L) := by
  obtain ⟨C₀, hC₀, H⟩ := PParabolic.Coefficient.Internal.kpLocalBoundedness hn p hp ν Λ ν₁
  let B := (volume (euclideanBall (n := n) 1)).toReal
  let C := C₀ * (1 + B ^ (-(p.val - 1)))
  have hB : 0 < B := by
    simpa only [B, FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos
        (0 : Space n) (by norm_num : (0 : ℝ) < 1)
  have hC : 0 < C := mul_pos hC₀ (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hB.le _))
  refine ⟨C, hC, ?_⟩
  intro A _ R b c S hR hbc hS u J hu hcont hnon hmass L hsmall x hx t ht
  let τ := t - b
  let r := (τ * S ^ (p.val - 2)) ^ (1 / L)
  have hτ : τ ∈ Ioo 0 (c - b) := ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 b⟩
  obtain ⟨hr, hmargin, hfirst, hsecond⟩ :=
    Regularity.Internal.Necessity.optimized_mass_radius n p hp R (c - b) S hR
      (sub_pos.mpr hbc) hS hsmall τ hτ
  change 0 < r at hr
  change r < R / 8 at hmargin
  let D := quantitativePhysicalBall x (2 * r)
  have hD : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hBD : D ⊆ euclideanBall (4 * R) := by
    simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      Regularity.Internal.Necessity.mass_smoothing_ball_containment n R r hR hmargin x
        (by simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hx)
  let U := spaceTimeCylinder (euclideanBall (n := n) (4 * R)) b c
  have hDsub : spaceTimeCylinder D b (b + (c - b)) ⊆ U := by
    rw [add_sub_cancel]
    exact prod_mono hBD subset_rfl
  have hu' := hu.restrict (hD.prod isOpen_Ioo) hDsub
  have hnon' := ae_mono (Measure.restrict_mono hDsub le_rfl) hnon
  have hupper := H A x r b (c - b) hr (sub_pos.mpr hbc) u J hu' hnon' τ hτ.1 hτ.2.le
  let Q := spaceTimeCylinder (quantitativePhysicalBall x r) (b + τ / 2) (b + τ)
  let V := (volume D).toReal
  have hV0 : volume D ≠ 0 := (hD.measure_pos volume ⟨x, by
    simpa [D, quantitativePhysicalBall, Analysis.spatialLength_eq_norm] using
      (show 0 < 2 * r by positivity)⟩).ne'
  have hVt : volume D ≠ ⊤ :=
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x (2 * r)).measure_lt_top.ne
  have hV : 0 < V := ENNReal.toReal_pos hV0 hVt
  have hmass' : (essSup (fun s => (volume D)⁻¹ * sliceMass D u s)
      (volume.restrict (Ioo b (b + τ)))) ≤ ENNReal.ofReal (V⁻¹ * S) := by
    apply essSup_le_of_ae_le _
    have htime : Ioo b (b + τ) ⊆ Ioo b c :=
      Ioo_subset_Ioo_right (by dsimp [τ]; linarith [ht.2])
    filter_upwards [ae_mono (Measure.restrict_mono htime le_rfl) hmass] with s hs
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hV.le), ENNReal.ofReal_inv_of_pos hV,
      ENNReal.ofReal_toReal hVt]
    exact mul_le_mul' le_rfl ((lintegral_mono_set hBD : sliceMass D u s ≤ _).trans hs)
  let M := (t - b) ^ (-(n : ℝ) / L) * S ^ (p.val / L)
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hτ.1.le _) (Real.rpow_nonneg hS.le _)
  have hfac : 0 ≤ C₀ * τ / r ^ p.val :=
    div_nonneg (mul_nonneg hC₀.le hτ.1.le) (Real.rpow_nonneg hr.le _)
  have hfirst' : (r ^ p.val / τ) ^ (1 / (p.val - 2)) = M := hfirst
  have hvol := Regularity.Internal.Necessity.inverse_double_ball_volume_le n x r hr
  have hav : V⁻¹ * S ≤ B⁻¹ * (S * r ^ (-(n : ℝ))) := by
    calc
      _ ≤ (B⁻¹ * r ^ (-(n : ℝ))) * S := mul_le_mul_of_nonneg_right hvol hS.le
      _ = _ := by ring
  have hsecond' : C₀ * τ / r ^ p.val * (V⁻¹ * S) ^ (p.val - 1) ≤
      C₀ * B ^ (-(p.val - 1)) * M := by
    calc
      _ ≤ C₀ * τ / r ^ p.val * (B⁻¹ * (S * r ^ (-(n : ℝ)))) ^ (p.val - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hav (sub_nonneg.mpr p.one_lt.le))
          hfac
      _ = C₀ * B ^ (-(p.val - 1)) *
          (τ * r ^ (-p.val) * (S * r ^ (-(n : ℝ))) ^ (p.val - 1)) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hB.le) (by positivity), Real.inv_rpow hB.le,
          ← Real.rpow_neg hB.le, Real.rpow_neg hr.le p.val]
        ring
      _ = _ := by rw [hsecond]
  have hupper' : essSup (fun z => ENNReal.ofReal (u z)) (volume.restrict Q) ≤
      ENNReal.ofReal (C * M) := by
    refine hupper.trans ?_
    change ENNReal.ofReal (C₀ * (r ^ p.val / τ) ^ (1 / (p.val - 2))) +
      ENNReal.ofReal (C₀ * τ / r ^ p.val) *
        (essSup (fun s => (volume D)⁻¹ * sliceMass D u s) (volume.restrict (Ioo b (b + τ)))) ^
          (p.val - 1) ≤ ENNReal.ofReal (C * M)
    rw [hfirst']
    calc
      _ ≤ ENNReal.ofReal (C₀ * M) +
          ENNReal.ofReal (C₀ * τ / r ^ p.val) * (ENNReal.ofReal (V⁻¹ * S)) ^ (p.val - 1) :=
        add_le_add le_rfl (mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow hmass' (sub_nonneg.mpr p.one_lt.le)))
      _ = ENNReal.ofReal (C₀ * M + C₀ * τ / r ^ p.val * (V⁻¹ * S) ^ (p.val - 1)) := by
        let A₁ := C₀ * M
        let A₂ := C₀ * τ / r ^ p.val
        let m := V⁻¹ * S
        let q := p.val - 1
        change ENNReal.ofReal A₁ + ENNReal.ofReal A₂ * (ENNReal.ofReal m) ^ q =
          ENNReal.ofReal (A₁ + A₂ * m ^ q)
        have hm : 0 ≤ m := mul_nonneg (inv_nonneg.mpr hV.le) hS.le
        have hq : 0 ≤ q := sub_nonneg.mpr p.one_lt.le
        rw [ENNReal.ofReal_add (mul_nonneg hC₀.le hM) (mul_nonneg hfac (Real.rpow_nonneg hm _)),
          ENNReal.ofReal_mul hfac, ENNReal.ofReal_rpow_of_nonneg hm hq]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith only [hsecond'])
  have hAE : ∀ᵐ z ∂volume.restrict Q, u z ≤ C * M := by
    filter_upwards [ENNReal.ae_le_essSup (fun z => ENNReal.ofReal (u z)) (μ := volume.restrict Q)]
      with z hz
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hM)).mp (hz.trans hupper')
  have hQopen : IsOpen Q := (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  have hQsub : Q ⊆ U := by
    apply Set.prod_mono ?_ ?_
    · refine (show quantitativePhysicalBall x r ⊆ D from fun y hy => ?_).trans hBD
      change spatialLength (y - x) < 2 * r
      exact (show spatialLength (y - x) < r from hy).trans (by linarith)
    · exact Ioo_subset_Ioo (by linarith [hτ.1]) (by dsimp [τ]; linarith [ht.2])
  have hEq : EqOn (fun z => max (u z) (C * M)) (fun _ => C * M) Q :=
    Measure.eqOn_open_of_ae_eq (hAE.mono fun _ hz => max_eq_right hz) hQopen
      (continuous_max.continuousOn.comp ((hcont.mono hQsub).prodMk continuousOn_const)
        (fun _ _ => mem_univ _)) continuousOn_const
  have hQcl : (x, t) ∈ closure Q := by
    have htime : b + τ / 2 < b + τ := by linarith [hτ.1]
    rw [show Q = quantitativePhysicalBall x r ×ˢ Ioo (b + τ / 2) (b + τ) from rfl,
      closure_prod_eq, closure_Ioo htime.ne]
    refine ⟨subset_closure ?_, ?_⟩
    · simpa [quantitativePhysicalBall, Analysis.spatialLength_eq_norm] using hr
    · dsimp [τ] at hτ ⊢
      constructor <;> linarith [hτ.1]
  have : NeBot (𝓝[Q] (x,t)) := mem_closure_iff_nhdsWithin_neBot.mp hQcl
  have htend : Tendsto u (𝓝[Q] (x,t)) (𝓝 (u (x,t))) :=
    (hcont (x,t) (show (x,t) ∈ U from ⟨(show x ∈ euclideanBall (4 * R) from
      (show spatialLength x < 3 * R from hx).trans (by linarith)), ht⟩)).mono hQsub
  have htop : u (x,t) ≤ C * M := le_of_tendsto htend
    (Filter.Eventually.mono self_mem_nhdsWithin fun z hz => max_eq_right_iff.mp (hEq hz))
  exact htop.trans_eq (by dsimp [M]; ring)

private theorem kp_finite_mass_and_ae_real_bound {n : ℕ} {D : Set (Space n)} (hDb : Bornology.IsBounded D)
    {b c : ℝ} {u : Space n × ℝ → ℝ}
    (hu : MemLp u ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (h0 : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), 0 ≤ u z) :
    let S := essSup (sliceMass D u) (volume.restrict (Ioo b c))
    S < ∞ ∧ ∀ᵐ t ∂volume.restrict (Ioo b c), (∫ x in D, u (x,t)) ≤ S.toReal := by
  let μx := (volume : Measure (Space n)).restrict D
  let μt := (volume : Measure ℝ).restrict (Ioo b c)
  let S := essSup (sliceMass D u) μt
  have hμ : μx.prod μt = volume.restrict (spaceTimeCylinder D b c) :=
    Measure.prod_restrict D (Ioo b c)
  let C := lpNorm u ∞ (μx.prod μt)
  have hu' : MemLp u ∞ (μx.prod μt) := hμ.symm ▸ hu
  have h0' : ∀ᵐ z ∂μx.prod μt, 0 ≤ u z := hμ.symm ▸ h0
  have hC : ∀ᵐ z ∂μx.prod μt, ‖u z‖ ≤ C := ae_le_lpNorm_exponent_top hu'
  have hCs := Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hC
  have h0s := Equation.Internal.LocalEnergy.Weak.ae_spatial_sections h0'
  have hbound : ∀ᵐ t ∂μt, sliceMass D u t ≤ ENNReal.ofReal C * μx univ := by
    filter_upwards [hCs] with t ht
    calc
      _ ≤ ∫⁻ _ : Space n, ENNReal.ofReal C ∂μx := by
        exact lintegral_mono_ae (ht.mono fun x hx =>
          ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (Real.norm_eq_abs _ ▸ hx)))
      _ = _ := lintegral_const _
  have hvol : μx univ < ∞ := by
    simpa [μx] using hDb.measure_lt_top (μ := volume)
  have hS : S < ∞ := (essSup_le_of_ae_le _ hbound).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)
  refine ⟨hS, ?_⟩
  have hSup : ∀ᵐ t ∂μt, sliceMass D u t ≤ S := ae_le_essSup ⟨_, hbound⟩
  filter_upwards [hu'.aestronglyMeasurable.prodMk_right, hCs, h0s, hSup] with t ht hCt h0t hSt
  have hi : Integrable (fun x => u (x,t)) μx := by
    let : IsFiniteMeasure μx := ⟨hvol⟩
    exact memLp_one_iff_integrable.mp (MemLp.of_bound ht C hCt)
  apply (ENNReal.ofReal_le_iff_le_toReal hS.ne).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi h0t]
  exact hSt

private theorem kp_shift_mass {n : ℕ} {D : Set (Space n)} (hDb : Bornology.IsBounded D)
    {b c : ℝ} {u : Space n × ℝ → ℝ} {ρ S : ℝ} (hρ : 0 < ρ)
    (hu : MemLp u ∞ (cylinderMeasure D b c))
    (h0 : ∀ᵐ z ∂cylinderMeasure D b c, 0 ≤ u z)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo b c), (∫ x in D, u (x,t)) ≤ S) :
    ∀ᵐ t ∂volume.restrict (Ioo b c),
      sliceMass D (fun z => u z + ρ) t ≤ ENNReal.ofReal (S + ρ * (volume D).toReal) := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  filter_upwards [hu.aestronglyMeasurable.prodMk_right, ae_spatial_sections (ae_le_lpNorm_exponent_top hu),
    ae_spatial_sections h0, hS] with t ht htB ht0 htS
  have hi : Integrable (fun x => u (x,t)) (spatialMeasure D) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound ht _ htB)
  have hi' : Integrable (fun x => u (x,t) + ρ) (spatialMeasure D) := hi.add (integrable_const ρ)
  have he : (∫ x, u (x,t) + ρ ∂spatialMeasure D) = (∫ x in D, u (x,t)) + ρ * (volume D).toReal := by
    rw [integral_add hi (integrable_const ρ), integral_const, smul_eq_mul, measureReal_def]
    change _ + ((volume.restrict D) univ).toReal * ρ = _
    rw [Measure.restrict_apply_univ, mul_comm _ ρ]
  change (∫⁻ x, ENNReal.ofReal (u (x,t) + ρ) ∂spatialMeasure D) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ht0.mono fun _ hx => add_nonneg hx hρ.le), he]
  exact ENNReal.ofReal_le_ofReal (add_le_add htS le_rfl)

private theorem kp_weighted_product_moments {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} {b c : ℝ} (hbc : b < c)
    {v : Space n × ℝ → ℝ} {C S : ℝ}
    (hC : 0 < C) (hS : 0 < S)
    (hvi : Integrable v (cylinderMeasure D b c))
    (hv₀ : ∀ᵐ z ∂cylinderMeasure D b c, 0 ≤ v z)
    (hHeight : ∀ᵐ z ∂cylinderMeasure D b c,
      v z ≤ C * (z.2 - b) ^ (-(n : ℝ) / growthLambda n p.val) * S ^ (p.val / growthLambda n p.val))
    (hm : ∀ᵐ t ∂volume.restrict (Ioo b c), (∫ x in D, v (x,t)) ≤ S) :
    let L := growthLambda n p.val
    let β := (p.val - 2) / (2 * (p.val - 1))
    let γ := 1 / (2 * (p.val - 1))
    let a₁ := γ - (n : ℝ) * β / L
    let a₂ := 1 + γ - (n : ℝ) * (p.val - 2 + β) / L
    let a₃ := p.val / (2 * L)
    let I := fun z : Space n × ℝ => (z.2 - b) ^ (γ - 1) * (v z) ^ (1 + β)
    let H := fun z : Space n × ℝ => (z.2 - b) ^ γ * (v z) ^ (p.val - 1 + β)
    let P := fun z : Space n × ℝ => (v z) ^ (p.val / 2) * (z.2 - b) ^ (-(1 : ℝ) / 2)
    (Integrable I (cylinderMeasure D b c) ∧ (∫ z, I z ∂cylinderMeasure D b c) ≤
      (C ^ β / a₁) * S ^ (1 + p.val * β / L) * (c - b) ^ a₁) ∧
    (Integrable H (cylinderMeasure D b c) ∧ (∫ z, H z ∂cylinderMeasure D b c) ≤
      (C ^ (p.val - 2 + β) / a₂) * S ^ (1 + p.val * (p.val - 2 + β) / L) * (c - b) ^ a₂) ∧
    (Integrable P (cylinderMeasure D b c) ∧ (∫ z, P z ∂cylinderMeasure D b c) ≤
      (C ^ (p.val / 2 - 1) / a₃) * S ^ (1 + p.val * (p.val - 2) / (2 * L)) * (c - b) ^ a₃) := by
  intro L β γ a₁ a₂ a₃ I H P
  let V := fun y : Space n × Time b c => v (y.1, y.2.val)
  have hvi' : Integrable V (spaceTimeMeasure D b c) :=
    memLp_one_iff_integrable.mp (memLp_spaceTimeMeasure_iff.mpr (memLp_one_iff_integrable.mpr hvi))
  have hs := (ae_spaceTimeMeasure_iff (D := D) (b := b) (T := c)).mpr hHeight
  have hv := (ae_spaceTimeMeasure_iff (D := D) (b := b) (T := c)).mpr hv₀
  have hmass := (ae_timeMeasure_iff (b := b) (T := c)).mpr hm
  obtain ⟨hI, hH⟩ := Regularity.Internal.Necessity.homogeneous_energy_moments
    (spatialMeasure D) n p hp hbc V hvi'.aestronglyMeasurable hvi'.prod_left_ae C S hC.le hS hv hs hmass
  have hs' : ∀ᵐ y ∂spaceTimeMeasure D b c, V y ≤
      C * (y.2.val - b) ^ (-((n : ℝ) / L)) * S ^ (p.val / L) := by
    rw [← neg_div]
    exact hs
  have hex := Regularity.Internal.Necessity.homogeneous_moment_time_exponents n p hp
  have hL : 0 < L := hex.1
  have he : 1 + (-(1 : ℝ) / 2) - (n : ℝ) / L * (p.val / 2 - 1) = a₃ := by
    calc
      _ = 1 / 2 - (n : ℝ) * (p.val - 2) / (2 * L) := by field_simp [hL.ne']; ring
      _ = _ := hex.2.2.2.1
  have hP := Regularity.Internal.Necessity.weighted_product_moment_bound (spatialMeasure D) hbc
    V hvi'.aestronglyMeasurable hvi'.prod_left_ae C S (-(1 : ℝ) / 2) ((n : ℝ) / L) (p.val / L)
    (p.val / 2) hC.le hS (by linarith) hv hs' hmass (by rw [he]; dsimp only [a₃]; positivity)
  have htransport (f : Space n × ℝ → ℝ) (bound : ℝ) :
      (Integrable (fun y : Space n × Time b c => f (y.1,y.2.val)) (spaceTimeMeasure D b c) ∧
        (∫ y : Space n × Time b c, f (y.1,y.2.val) ∂spaceTimeMeasure D b c) ≤ bound) →
      Integrable f (cylinderMeasure D b c) ∧ (∫ z, f z ∂cylinderMeasure D b c) ≤ bound := by
    rintro ⟨h, hb⟩
    exact ⟨memLp_one_iff_integrable.mp (memLp_spaceTimeMeasure_iff.mp (memLp_one_iff_integrable.mpr h)),
      (integral_spaceTimeMeasure D b c f).symm ▸ hb⟩
  refine ⟨htransport I _ hI, htransport H _ hH, htransport P _ ?_⟩
  have hsx : 1 + p.val / L * (p.val / 2 - 1) =
      1 + p.val * (p.val - 2) / (2 * L) := by field_simp [hL.ne']
  rw [he, hsx] at hP
  have hfun : (fun y : Space n × Time b c => P (y.1,y.2.val)) =
      (fun y => (y.2.val - b) ^ (-(1 : ℝ) / 2) * V y ^ (p.val / 2)) := by
    funext y
    exact mul_comm _ _
  rw [hfun]
  refine ⟨hP.1, hP.2.trans_eq ?_⟩
  ring

set_option linter.unusedVariables false in
/-- The structural KP bound for the actual gradient throughout the open slab. -/
theorem exists_kpHomogeneousGradient {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (c₀ C : ℝ), 0 < c₀ ∧ 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
        (u : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
        let S := essSup (sliceMass (euclideanBall (4 * R)) u) (volume.restrict (Ioo b c))
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (spaceTimeCylinder (euclideanBall (4 * R)) b c) u J 0) →
        ContinuousOn u (spaceTimeCylinder (euclideanBall (4 * R)) b c) →
        (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ u z) →
        (MemLp u ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) →
        ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤ ENNReal.ofReal (c₀ * R ^ (growthLambda n p.val)) →
        gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b c) J (p.val - 1) ≤
          ENNReal.ofReal (C * (c - b) ^ (1 / (growthLambda n p.val))) *
            S ^ (1 + (p.val - 2) / (growthLambda n p.val)) := by
  by_cases hStruct : 0 < ν ∧ 0 < Λ
  swap
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro A hA
    exact (hStruct ⟨IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A),
      IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)⟩).elim
  obtain ⟨Cw, hCw, hweighted⟩ := kp_full_weighted_energy hn p h₂ hStruct.1 hStruct.2
  obtain ⟨Cm, hCm, hsmooth⟩ := exists_kp_coefficient_smoothing hn p h₂ ν Λ ν₁
  obtain ⟨K, hK, hcutoff⟩ := Regularity.Internal.Necessity.exists_flux_spatial_cutoff_constant
  let L := growthLambda n p.val
  let β := (p.val - 2) / (2 * (p.val - 1))
  let γ := 1 / (2 * (p.val - 1))
  let a₁ := γ - (n : ℝ) * β / L
  let a₂ := 1 + γ - (n : ℝ) * (p.val - 2 + β) / L
  let a₃ := p.val / (2 * L)
  let A₁ := Cm ^ β / a₁
  let A₂ := Cm ^ (p.val - 2 + β) / a₂
  let C₁ := Cm ^ (p.val / 2 - 1) / a₃
  let C₂ := ((γ / (β + 1)) * A₁ + Cw * (β ^ (1 - p.val) * K ^ p.val * A₂)) / (ν * β / 2)
  let C := C₁ ^ (1 / p.val) * C₂ ^ ((p.val - 1) / p.val)
  have ex := Regularity.Internal.Necessity.homogeneous_moment_time_exponents n p h₂
  have hL : 0 < L := ex.1
  have ha₁ : 0 < a₁ := ex.2.2.2.2.1
  have ha₂ : 0 < a₂ := ex.2.2.2.2.2.1
  have ha₃ : 0 < a₃ := div_pos p.pos (by positivity)
  have hβ : 0 < β := (Regularity.Internal.Necessity.homogeneous_flux_beta_range p h₂).1
  have hβ₁ : β ≤ 1 := (Regularity.Internal.Necessity.homogeneous_flux_beta_range p h₂).2.1.le
  have hγ : 0 < γ := one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr p.one_lt))
  have hA₁ : 0 < A₁ := div_pos (Real.rpow_pos_of_pos hCm _) ha₁
  have hA₂ : 0 < A₂ := div_pos (Real.rpow_pos_of_pos hCm _) ha₂
  have hC₁ : 0 < C₁ := div_pos (Real.rpow_pos_of_pos hCm _) ha₃
  have ha : 0 < ν * β / 2 := div_pos (mul_pos hStruct.1 hβ) (by norm_num)
  have hβp : 0 < β + 1 := by linarith
  have hC₂ : 0 < C₂ := div_pos (add_pos_of_pos_of_nonneg
    (mul_pos (div_pos hγ hβp) hA₁)
    (mul_nonneg hCw (mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg hK.le _))
      hA₂.le))) ha
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos hC₂ _)
  let cs := (16 : ℝ) ^ (-L)
  obtain ⟨c₀, hc₀, hmargin⟩ := Regularity.Internal.Necessity.exists_regularization_smallness_margin
    cs (p.val - 2) (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr h₂)
  refine ⟨c₀, C, hc₀, hC, ?_⟩
  intro A hA R hR b c hbc u J S hweak hcont hnonneg hbounded hgate
  let B₄ := euclideanBall (n := n) (4 * R)
  let B₃ := euclideanBall (n := n) (3 * R)
  let B₂ := euclideanBall (n := n) (2 * R)
  let μ₄ := cylinderMeasure B₄ b c
  let μ₃ := cylinderMeasure B₃ b c
  let μ₂ := cylinderMeasure B₂ b c
  let T := c - b
  let s := S.toReal
  let V := (volume B₄).toReal
  have hT : 0 < T := sub_pos.mpr hbc
  have hB₄ := Analysis.isOpen_euclideanBall (n := n) (4 * R)
  have hb₄ := Analysis.isBounded_euclideanBall (n := n) (4 * R)
  have hB₃ := Analysis.isOpen_euclideanBall (n := n) (3 * R)
  have hb₃ := Analysis.isBounded_euclideanBall (n := n) (3 * R)
  have hB₂ := Analysis.isOpen_euclideanBall (n := n) (2 * R)
  have h₂₃ : B₂ ⊆ B₃ := fun x hx => (show spatialLength x < 2 * R from hx).trans (by linarith)
  have h₃₄ : closure B₃ ⊆ B₄ := by
    have hh : closure B₃ ⊆ {x | spatialLength x ≤ 3 * R} :=
      closure_minimal (fun x hx => (show spatialLength x < 3 * R from hx).le)
        (isClosed_le Analysis.continuous_spatialLength continuous_const)
    exact fun x hx => (show spatialLength x ≤ 3 * R from hh hx).trans_lt (show 3 * R < 4 * R by linarith)
  have hμ₃₄ : μ₃ ≤ μ₄ := Measure.prod_mono
    (Measure.restrict_mono (subset_closure.trans h₃₄) le_rfl) le_rfl
  have hμ₂₃ : μ₂ ≤ μ₃ := Measure.prod_mono (Measure.restrict_mono h₂₃ le_rfl) le_rfl
  have hV : 0 < V := by
    simpa only [V, B₄, FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos
        (0 : Space n) (mul_pos (by norm_num : (0 : ℝ) < 4) hR)
  have hu₄ : MemLp u ∞ μ₄ := by simpa only [μ₄, cylinder_measure_eq] using hbounded
  have hu₀ : ∀ᵐ z ∂μ₄, 0 ≤ u z := by simpa only [μ₄, cylinder_measure_eq] using hnonneg
  obtain ⟨hSfin, hmass⟩ := kp_finite_mass_and_ae_real_bound hb₄ hbounded hnonneg
  have hSrepr : ENNReal.ofReal s = S := ENNReal.ofReal_toReal hSfin.ne
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  have hgate' : T * s ^ (p.val - 2) ≤ c₀ * R ^ L := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₀.le (Real.rpow_nonneg hR.le _))).mp
    rw [ENNReal.ofReal_mul hT.le, ← ENNReal.ofReal_rpow_of_nonneg hs (sub_nonneg.mpr h₂.le), hSrepr]
    exact hgate
  let α := 1 + (p.val - 2) / L
  have hα : 0 < α := by dsimp only [α]; positivity
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hone, hgrad⟩ := hcutoff n R hR
  let M := lpNorm u ∞ μ₄
  have hM : 0 ≤ M := lpNorm_nonneg
  have hRange : ∀ᵐ z ∂μ₃, u z ∈ Icc 0 M :=
    ae_mono hμ₃₄ (hu₀.and ((ae_le_lpNorm_exponent_top hu₄).mono fun _ hz => (le_abs_self _).trans hz))
  let Flux := fun z : Space n × ℝ => ‖J z‖ ^ (p.val - 1)
  have hsmall := hmargin R L T s V hR hgate'
  have hboundρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Integrable Flux μ₂ ∧
      (∫ z, Flux z ∂μ₂) ≤ (C * T ^ (1 / L)) * (s + ρ * V) ^ α := by
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ρ hρsm hρ
    have hρ' : 0 < ρ := hρ
    let Se := s + ρ * V
    have hSe : 0 < Se := add_pos_of_nonneg_of_pos hs (mul_pos hρ' hV)
    let v := fun z => u z + ρ
    have hv₀ : ∀ᵐ z ∂μ₄, 0 ≤ v z := hu₀.mono fun _ hz => add_nonneg hz hρ'.le
    have hvnon : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder B₄ b c), 0 ≤ v z := by
      simpa only [μ₄, cylinder_measure_eq] using hv₀
    have hmρ := kp_shift_mass hb₄ hρ' hu₄ hu₀ hmass
    have hup := hsmooth A R b c Se hR hbc hSe v J (hweak.add_const ρ)
      (hcont.add continuousOn_const) hvnon hmρ hρsm.1.le
    let : IsFiniteMeasure (volume.restrict B₄) := isFiniteMeasure_restrict.mpr hb₄.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo b c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure μ₄ := inferInstanceAs (IsFiniteMeasure
      (((volume : Measure (Space n)).restrict B₄).prod ((volume : Measure ℝ).restrict (Ioo b c))))
    have hvI : Integrable v μ₄ := (hu₄.integrable le_top).add (integrable_const ρ)
    have hvm : ∀ᵐ t ∂volume.restrict (Ioo b c), (∫ x in B₃, v (x,t)) ≤ Se := by
      filter_upwards [hvI.prod_left_ae, ae_spatial_sections hv₀, hmρ] with t ht ht₀ htS
      have hB₄mass : (∫ x in B₄, v (x,t)) ≤ Se := by
        apply (ENNReal.ofReal_le_ofReal_iff hSe.le).mp
        rw [ofReal_integral_eq_lintegral_ofReal ht ht₀]
        exact htS
      exact (setIntegral_mono_set ht ht₀ (Eventually.of_forall (subset_closure.trans h₃₄))).trans hB₄mass
    have hheight : ∀ᵐ z ∂μ₃, v z ≤ Cm * (z.2 - b) ^ (-(n : ℝ) / L) * Se ^ (p.val / L) := by
      dsimp only [μ₃]
      rw [cylinder_measure_eq]
      filter_upwards [ae_restrict_mem (hB₃.measurableSet.prod measurableSet_Ioo)] with z hz
      exact hup z.1 hz.1 z.2 hz.2
    obtain ⟨hI, hH, hP⟩ := kp_weighted_product_moments p h₂ hbc hCm hSe
      (hvI.mono_measure hμ₃₄) (ae_mono hμ₃₄ hv₀) hheight hvm
    obtain ⟨hEi, hE⟩ := hweighted A hB₃ hb₃ hbc (Set.prod_mono h₃₄ Subset.rfl) hweak
      hρ' hβ hβ₁ hγ hM (div_nonneg hK.le hR.le) hRange χ hχ hcχ hsχ (fun x => hχ01 x) hgrad hI.1 hH.1
    let E := fun z : Space n × ℝ => (z.2 - b) ^ γ * (v z ^ (β - 1) * ‖J z‖ ^ p.val * χ z.1 ^ p.val)
    let J₁ := fun z : Space n × ℝ => v z ^ (p.val / 2) * (z.2 - b) ^ (-(1 : ℝ) / 2)
    let J₂ := fun z : Space n × ℝ => v z ^ (β - 1) * ‖J z‖ ^ p.val * (z.2 - b) ^ γ
    have hE₀ : 0 ≤ᵐ[μ₃] E := by
      have hm : ∀ᵐ z ∂μ₃, z ∈ spaceTimeCylinder B₃ b c := by
        dsimp only [μ₃]
        rw [cylinder_measure_eq]
        exact ae_restrict_mem (hB₃.measurableSet.prod measurableSet_Ioo)
      filter_upwards [ae_mono hμ₃₄ hv₀, hm] with z hz ht
      exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2.1).le _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hz _) (Real.rpow_nonneg (norm_nonneg _) _))
          (Real.rpow_nonneg (hχ01 z.1).1 _))
    have ht₂ : ∀ᵐ z ∂μ₂, z ∈ spaceTimeCylinder B₂ b c := by
      dsimp only [μ₂]
      rw [cylinder_measure_eq]
      exact ae_restrict_mem (hB₂.measurableSet.prod measurableSet_Ioo)
    have heq : E =ᵐ[μ₂] J₂ := ht₂.mono fun z hz => by
      dsimp only [E, J₂]
      rw [hone z.1 hz.1, Real.one_rpow, mul_one, mul_comm]
    have hJ₂i : Integrable J₂ μ₂ := (hEi.mono_measure hμ₂₃).congr heq
    have hJ₂le : (∫ z, J₂ z ∂μ₂) ≤ ∫ z, E z ∂μ₃ := by
      rw [← integral_congr_ae heq]
      exact integral_mono_measure hμ₂₃ hE₀ hEi
    have hJ₁i : Integrable J₁ μ₂ := hP.1.mono_measure hμ₂₃
    have hJ₁₀ : 0 ≤ᵐ[μ₃] J₁ := by
      have ht₃ : ∀ᵐ z ∂μ₃, z ∈ spaceTimeCylinder B₃ b c := by
        dsimp only [μ₃]
        rw [cylinder_measure_eq]
        exact ae_restrict_mem (hB₃.measurableSet.prod measurableSet_Ioo)
      filter_upwards [ae_mono hμ₃₄ hv₀, ht₃] with z hz ht
      exact mul_nonneg (Real.rpow_nonneg hz _) (Real.rpow_nonneg (sub_pos.mpr ht.2.1).le _)
    have hJ₁le := (integral_mono_measure hμ₂₃ hJ₁₀ hP.1).trans hP.2
    have hk : 0 ≤ β ^ (1 - p.val) * K ^ p.val * A₂ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg hK.le _)) hA₂.le
    have hratio := Regularity.Internal.Necessity.homogeneous_cutoff_moment_bound n p h₂
      R T Se (β ^ (1 - p.val) * K ^ p.val * A₂) hR hT hSe hk hρsm.2.le
    have hpow : (K / R) ^ p.val = K ^ p.val * R ^ (-p.val) := by
      rw [Real.div_rpow hK.le hR.le, Real.rpow_neg hR.le, div_eq_mul_inv]
    let base := Se ^ (1 + p.val * β / L) * T ^ a₁
    have hcut : β ^ (1 - p.val) * (K / R) ^ p.val *
        (∫ z, (z.2 - b) ^ γ * v z ^ (p.val - 1 + β) ∂μ₃) ≤
          (β ^ (1 - p.val) * K ^ p.val * A₂) * base := by
      refine (mul_le_mul_of_nonneg_left hH.2 (mul_nonneg (Real.rpow_nonneg hβ.le _)
        (Real.rpow_nonneg (div_nonneg hK.le hR.le) _))).trans ?_
      rw [hpow]
      exact (show _ = (β ^ (1 - p.val) * K ^ p.val * A₂) *
        (R ^ (-p.val) * Se ^ (1 + p.val * (p.val - 2 + β) / L) * T ^ a₂) by
          dsimp only [A₂, a₂, T]; ring).trans_le hratio
    have hJ₂bound : (∫ z, J₂ z ∂μ₂) ≤ C₂ * base := by
      have hj := mul_le_mul_of_nonneg_left hJ₂le ha.le
      have hIbound := mul_le_mul_of_nonneg_left hI.2 (div_nonneg hγ.le hβp.le)
      have hh := hj.trans (hE.trans (add_le_add hIbound (mul_le_mul_of_nonneg_left hcut hCw)))
      have hscale : (ν * β / 2) * (C₂ * base) =
          (γ / (β + 1)) * (A₁ * Se ^ (1 + p.val * β / L) * T ^ a₁) +
          Cw * ((β ^ (1 - p.val) * K ^ p.val * A₂) * base) := by
        dsimp only [C₂, base]
        field_simp [hStruct.1.ne', hβ.ne']
      rw [← hscale] at hh
      exact (mul_le_mul_iff_right₀ ha).mp hh
    have hu₂ : ∀ᵐ z ∂μ₂, 0 ≤ u z := ae_mono (hμ₂₃.trans hμ₃₄) hu₀
    have hvp : ∀ᵐ z ∂μ₂, 0 < v z := hu₂.mono fun _ hz => add_pos_of_nonneg_of_pos hz hρ'
    have htp : ∀ᵐ z ∂μ₂, 0 < z.2 - b := ht₂.mono fun _ hz => sub_pos.mpr hz.2.1
    obtain ⟨hiF, hF⟩ := Regularity.Internal.Necessity.integral_flux_of_power_moments μ₂ p h₂
      v (fun z => z.2 - b) (fun z => ‖J z‖) hvp htp (ae_of_all _ fun _ => norm_nonneg _) hJ₁i hJ₂i
    have hj₁ : 0 ≤ ∫ z, J₁ z ∂μ₂ := integral_nonneg_of_ae (ae_mono hμ₂₃ hJ₁₀)
    have hj₂ : 0 ≤ ∫ z, J₂ z ∂μ₂ := by
      rw [← integral_congr_ae heq]
      exact integral_nonneg_of_ae (ae_mono hμ₂₃ hE₀)
    refine ⟨hiF, ?_⟩
    have hJ₂le' : (∫ z, J₂ z ∂μ₂) ≤ C₂ * Se ^ (1 + p.val * β / L) * T ^ a₁ := by
      rw [mul_assoc]
      exact hJ₂bound
    have hh := Regularity.Internal.Necessity.homogeneous_flux_of_moment_bounds n p h₂
      T Se C₁ C₂ _ _ _ hT hSe hC₁.le hC₂.le hj₁ hj₂ hJ₁le hJ₂le' hF
    change (∫ z, Flux z ∂μ₂) ≤ (C * T ^ (1 / L)) * Se ^ α at hh
    exact hh
  have hiF : Integrable Flux μ₂ := (hboundρ.mono fun _ h => h.1).exists.choose_spec
  have hF := Regularity.Internal.Necessity.le_of_eventually_shifted_mass_bound
    (∫ z, Flux z ∂μ₂) (C * T ^ (1 / L)) s V α hα (hboundρ.mono fun _ h => h.2)
  change (∫⁻ z, ENNReal.ofReal (Flux z) ∂volume.restrict (spaceTimeCylinder B₂ b c)) ≤ _
  rw [← cylinder_measure_eq, ← ofReal_integral_eq_lintegral_ofReal hiF
    (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg (J z)) _)]
  rw [← hSrepr, ENNReal.ofReal_rpow_of_nonneg hs hα.le, ← ENNReal.ofReal_mul
    (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))]
  exact ENNReal.ofReal_le_ofReal hF

set_option linter.unusedVariables false in
/-- The homogeneous KP estimate in spatial mass normalization (`eq:homogeneous-flux`). -/
theorem exists_homogeneousFlux {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (c₀ C : ℝ), 0 < c₀ ∧ 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
        (u : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
        let S := essSup (sliceMass (euclideanBall (4 * R)) u) (volume.restrict (Ioo b c))
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (spaceTimeCylinder (euclideanBall (4 * R)) b c) u J 0) →
        ContinuousOn u (spaceTimeCylinder (euclideanBall (4 * R)) b c) →
        (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ u z) →
        (MemLp u ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) →
        ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤ ENNReal.ofReal (c₀ * R ^ (growthLambda n p.val)) →
        gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b c) J (p.val - 1) ≤
          ENNReal.ofReal (C * (c - b) ^ (1 / (growthLambda n p.val))) *
            S ^ (1 + (p.val - 2) / (growthLambda n p.val)) :=
  exists_kpHomogeneousGradient hn p h₂ ν Λ ν₁

end KPGradient

section ShiftedEvolution

open Equation.Internal.LocalEnergy.Weak (memLp_testTimeDerivative memLp_testSpatialGradient)

/-- Subtracting a base weak solution from another weak solution of the same field gives
the shifted field at the base gradient with the difference of the sources. -/
private theorem shifted_evolution_difference {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {Q : Set (Space n × ℝ)} {u v f₁ f₂ : Space n × ℝ → ℝ} {Gu G : Space n × ℝ → HilbertVec n}
    (hu : @PParabolic.Coefficient.IsWeakSolutionWith n p A Q u Gu f₁)
    (hv : @PParabolic.Coefficient.IsWeakSolutionWith n p A Q v G f₂) :
    @PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A G) Q (u - v) (Gu - G)
      (f₁ - f₂) := by
  have he (φ : Analysis.smoothTestSubmodule Q) :
      weakIntegrand (shiftedField A G) (u - v) (Gu - G) φ =
        weakIntegrand A u Gu φ - weakIntegrand A v G φ := by
    funext z
    simp only [weakIntegrand, shiftedField, Pi.sub_apply, add_sub_cancel, inner_sub_left]
    ring
  have hr : HasEnergyOnOpen p Q (u - v) (Gu - G) := by
    refine ⟨hu.1.rawEnergy.1.sub hv.1.rawEnergy.1, hu.1.rawEnergy.2.1.sub hv.1.rawEnergy.2.1, ?_⟩
    intro D hD hDc a t hat hsub
    have hE := hu.1.rawEnergy.2.2 D hD hDc a t hat hsub
    have hV := hv.1.rawEnergy.2.2 D hD hDc a t hat hsub
    exact Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD
      (hDc.isBounded.subset subset_closure) hE hV
  refine ⟨⟨hv.1.isOpen, hr.localBochnerSobolev, hr.coherent, ?_,
    hu.1.source_memLp.sub hv.1.source_memLp⟩, ?_⟩
  · intro φ
    rw [he φ]
    exact (hu.1.integrableTests φ).sub (hv.1.integrableTests φ)
  · intro φ
    rw [he φ]
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (hu.1.integrableTests φ) (hv.1.integrableTests φ), hu.2 φ, hv.2 φ,
      integral_sub (integrable_source_mul_test hu.1.source_memLp φ)
        (integrable_source_mul_test hv.1.source_memLp φ)]

set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
/-- The bounded-load mixed evolution with zero incoming increment at the physical bottom
gives the zero-data correction of the shifted problem with load `-f`. The corrected
profile `v + W` is homogeneous and `-W` solves the difference equation. -/
theorem exists_forcedShiftedEvolution {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) → (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) → ∀ (P : HPath (euclideanBall (4 * R)) b c) (Z₀ : Time b c → Sobolev p (Analysis.isOpen_euclideanBall (n := n) (4 * R))) (d₀ : Time b c → StrongDual ℝ (MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R)))), IsSlabEnergyPath p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) v G P Z₀ d₀ → ∃ W : CorrectionSlab p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) b c, IsZeroSlabCorrection p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) hbc (shiftedField A G) W.value (-f) W.gradient W.path W.profile W.derivative ∧ (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) (v + W.value) (G + W.gradient) 0) ∧ (@PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A (G + W.gradient)) (spaceTimeCylinder (euclideanBall (4 * R)) b c) (-W.value) (-W.gradient) f) := by
  intro hv hv₀ hvBound hf₀ P Z₀ d₀ hpath
  let D := euclideanBall (n := n) (4 * R)
  have ho : IsOpen D := Analysis.isOpen_euclideanBall _
  have hb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall _
  have hWS : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A := inferInstance
  have : IsPStructure p ν Λ A := hWS.toIsPStructure
  let V := spaceTimeCylinder D b c
  have hμ : cylinderMeasure D b c = volume.restrict V := cylinder_measure_eq D b c
  have hV : IsOpen V := ho.prod isOpen_Ioo
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  let : IsFiniteMeasure (volume.restrict V) :=
    hμ ▸ inferInstanceAs (IsFiniteMeasure (cylinderMeasure D b c))
  -- The actual energy of the given lift.
  have henergy : HasEnergyOn p D b c v G := by
    have hZ := hpath.1
    have hvp : MemLp v p.q (cylinderMeasure D b c) :=
      ((cylinder_measure_eq D b c).symm ▸ hvBound : MemLp v ∞ (cylinderMeasure D b c)).mono_exponent le_top
    have hGm : AEStronglyMeasurable G (cylinderMeasure D b c) := by
      rw [cylinder_measure_eq]
      exact hv.1.rawEnergy.2.1
    refine ⟨hvp, slabGradient_memLp hZ hGm, ?_⟩
    exact (ae_restrict_iff_subtype measurableSet_Ioo).mpr (hZ.2.mono fun t ht =>
      HasWeakGradientOn.Internal.congr_ae ht.1
        (fun i => ht.2.fun_comp (fun ξ : HilbertVec n => ξ.ofLp i)) (Z₀ t).property)
  -- The bounded-load mixed evolution at the actual lift with zero incoming increment.
  obtain ⟨W, hW, hW0⟩ :=
    (exists_specialized_mixed_slab_evolution (by omega) p ν Λ A D
      (Analysis.isOpen_euclideanBall (n := n) (4 * R)) hb b c hbc).2
      (wienerMonotonicityConstant p ν₁) hWS hn h₂ ⟨R, hR, rfl⟩ v f G henergy
      hv.1.source_memLp hf₀
  have ha : MemLp G p.q (volume.restrict V) := hμ ▸ henergy.gradient_memLp
  let J := fun z => A z (G z + W.gradient z) - A z (G z)
  have hJ : MemLp J p.dual.q (cylinderMeasure D b c) := by
    rw [hμ]
    exact (memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self
      (ha.add (hμ ▸ W.energy.gradient_memLp))).sub
      (memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self ha)
  have hfint : Integrable (-f) (cylinderMeasure D b c) :=
    hμ.symm ▸ hv.1.source_memLp.neg.integrable le_top
  -- The corrected profile is a homogeneous weak solution.
  have hEv : HasEnergyOn p D b c (fun z => v z + W.value z) (fun z => G z + W.gradient z) :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_raw ho hb henergy W.energy
  have hvData : WeakData p A V (v + W.value) (G + W.gradient) 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hV
      (Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toRawHasEnergyOnOpen hEv) MemLp.zero
  have hu : @PParabolic.Coefficient.IsWeakSolutionWith n p A V (v + W.value)
      (G + W.gradient) 0 := by
    refine ⟨hvData, fun φ => ?_⟩
    have hc := mixed_balance_integral_smooth_test p ho hb hbc W.profile W.path W.derivative
      W.profile_memLp W.derivative_memLp W.profile_eq W.derivative_eq W.value (-f) J
      W.energy.value_memLp hfint hJ W.value_eq (hW.mono fun t ht ψ => (ht ψ).2.2) φ
    let B : (Space n × ℝ) → ℝ := fun z =>
      -W.value z * testTimeDerivative φ.val z + inner ℝ (J z) (testSpatialGradient φ.val z)
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hB : Integrable B (volume.restrict V) := hμ ▸
      (W.energy.value_memLp.neg.integrable_mul
        (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q _)).add
        (Analysis.Internal.integrable_dual_inner p hJ
          (memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _))
    have hadd (z : Space n × ℝ) :
        weakIntegrand A (v + W.value) (G + W.gradient) φ z = weakIntegrand A v G φ z + B z := by
      simp only [weakIntegrand, B, J, Pi.add_apply, inner_sub_left]
      ring
    change (∫ z in V, weakIntegrand A (v + W.value) (G + W.gradient) φ z) =
      ∫ z in V, (0 : Space n × ℝ → ℝ) z * φ.val z
    calc
      _ = ∫ z in V, weakIntegrand A v G φ z + B z :=
        integral_congr_ae (Eventually.of_forall hadd)
      _ = 0 := by
        rw [integral_add (hv.1.integrableTests φ) hB, hv.2 φ, show (∫ z in V, B z) =
          ∫ z in V, (-f) z * φ.val z from hc]
        simp only [Pi.neg_apply, neg_mul, integral_neg]
        exact add_neg_cancel _
      _ = _ := by simp
  have h1 := (sameDataShift hn p h₂ ν Λ ν₁ A R hR b c hbc v f G hv W.value W.gradient).mp hu
  have h3 := shifted_evolution_difference hv hu
  have e1 : v - (v + W.value) = -W.value := by funext z; simp
  have e2 : G - (G + W.gradient) = -W.gradient := by funext z; simp
  have e3 : f - (0 : Space n × ℝ → ℝ) = f := sub_zero f
  rw [e1, e2, e3] at h3
  refine ⟨W, ⟨h1, hW0, W.profile_memLp, W.derivative_memLp,
    fun w η h₁ h₂ h₃ => W.derivative_eq.test w η h₁ h₂ h₃, ?_, ?_⟩, hu, h3⟩
  · filter_upwards [W.profile_eq, W.value_eq, W.gradient_eq] with t ht₁ ht₂ ht₃
    exact ⟨ht₁, ht₂, ht₃.symm⟩
  · filter_upwards [hW] with t ht ψ
    exact (ht ψ).2.2

end ShiftedEvolution

section OrderedReplacement

open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative dd2_graphDerivative_sub)
open FunctionSpaces.Internal (sourceMixedGraphToSobolev zeroTraceSubspace)
open FunctionSpaces.Internal.Replacement.Order (positivePartClass positivePartClass_value_ae
  positivePartClass_gradient_ae positivePartClass_gradient_norm_le continuous_positivePartClass)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff)

private theorem ordered_replacement_pos_norm_le {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} (v : Sobolev p hD) : ‖positivePartClass v‖ ≤ ‖v‖ := by
  have hv : ‖(positivePartClass v).val.fst‖ ≤ ‖v.val.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [positivePartClass_value_ae v] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [Sobolev.norm_eq, Sobolev.norm_eq]
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) (positivePartClass_gradient_norm_le v) p.pos.le))
    (one_div_pos.mpr p.pos).le

private theorem ordered_replacement_closed_nonpos {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (P : HPath D b c) (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hd : MemLp d p.dual.q (timeMeasure b c)) (hder : HasDD2GraphDerivative p hD P d)
    (S : Time b c → MixedGraph p hD) (hS : MemLp S p.q (timeMeasure b c))
    (hpos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p hD (S t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => max (P.interior t x) 0)
    (hsign : ∀ᵐ t ∂timeMeasure b c, d t (S t) ≤ 0)
    (hini : ∀ᵐ x ∂spatialMeasure D, P (initialTime hbc) x ≤ 0) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, P t x ≤ 0 := by
  obtain ⟨_, Φ, _, hΦ, _, hinc⟩ :=
    mixed_positive_part_closed_energy_identity p D hD hDb b c hbc P d hd hder S hS hpos
  have hΦ0 : Φ b = 0 := by
    have h := hΦ (initialTime hbc)
    change Φ b = _ at h
    rw [h]
    have hz : (∫ x in D, positivePart (P (initialTime hbc) x) ^ (2 : ℕ)) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hini] with x hx
      rw [positivePart, max_eq_right hx, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [hz, zero_div]
  intro t
  have hinc' := hinc (initialTime hbc) t t.property.1
  change Φ t.val - Φ b = _ at hinc'
  rw [hΦ0, sub_zero] at hinc'
  have hle : Φ t.val ≤ 0 := by
    rw [hinc']
    exact integral_nonpos_of_ae (ae_mono Measure.restrict_le_self hsign)
  have he := (hΦ t).ge.trans hle
  let F := Lp.posPart (P t)
  have hpow : (∫ x in D, positivePart (P t x) ^ (2 : ℕ)) = inner ℝ F F := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_posPart (P t)] with x hx
    change max (P t x) 0 ^ (2 : ℕ) = inner ℝ (F x) (F x)
    change F x = max (P t x) 0 at hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hpow] at he
  have hinner := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp he
  rw [zero_mul] at hinner
  have hzero : F = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
    (le_antisymm hinner real_inner_self_nonneg)
  filter_upwards [Lp.ext_iff.mp hzero, Lp.coeFn_posPart (P t),
    Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hp hz
  exact (le_max_left _ _).trans_eq (hp.symm.trans (hx.trans hz))

/-- The active spatial gradient and the mixed time derivative give the comparison
for a signed path whose positive slices have zero lateral trace. -/
private theorem ordered_replacement_compare {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (P : HPath D b c) (V : Time b c → Sobolev p hD)
    (hV : MemLp V p.q (timeMeasure b c))
    (hVP : ∀ᵐ t ∂timeMeasure b c,
      ((V t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
    (hzero : ∀ᵐ t ∂timeMeasure b c, positivePartClass (V t) ∈ zeroTraceSubspace p hD)
    (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hd : MemLp d p.dual.q (timeMeasure b c)) (hder : HasDD2GraphDerivative p hD P d)
    (B : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (hbal : ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
      d t ψ = (∫ x in D, q (x,t.val) * ψ.val.snd x) -
        (∫ x in D, inner ℝ (B (x,t.val)) (ψ.val.fst.val.snd x)))
    (hq : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, q (x,t.val) ≤ 0)
    (hB : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ inner ℝ (B (x,t.val)) ((V t).val.snd x))
    (hini : ∀ᵐ x ∂spatialMeasure D, P (initialTime hbc) x ≤ 0) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, P t x ≤ 0 := by
  classical
  let Z (t : Time b c) : SobolevZero p hD :=
    if ht : positivePartClass (V t) ∈ zeroTraceSubspace p hD then
      ⟨(positivePartClass (V t)).val, ht⟩ else 0
  have hZV : ∀ᵐ t ∂timeMeasure b c, (Z t).val = (positivePartClass (V t)).val := by
    filter_upwards [hzero] with t ht
    simp only [Z, dif_pos ht]
  have hZm : AEStronglyMeasurable Z (timeMeasure b c) := by
    apply Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
    exact ((continuous_subtype_val.comp continuous_positivePartClass).comp_aestronglyMeasurable
      hV.aestronglyMeasurable).congr (hZV.mono fun _ ht => ht.symm)
  have hZ : MemLp Z p.q (timeMeasure b c) := by
    refine hV.of_le hZm ?_
    filter_upwards [hZV] with t ht
    change ‖(Z t).val‖ ≤ ‖V t‖
    rw [ht]
    exact ordered_replacement_pos_norm_le (V t)
  let L (t : Time b c) := Lp.posPart (P.interior t)
  have hL : MemLp L p.q (timeMeasure b c) := by
    apply MemLp.of_bound (Lp.continuous_posPart.comp P.continuous_interior).aestronglyMeasurable ‖P‖
    refine ae_of_all _ fun t => ?_
    have h := LipschitzWith.norm_compLp_le
      MeasureTheory.Lp.lipschitzWith_pos_part (max_eq_right le_rfl) (P.interior t)
    rw [NNReal.coe_one, one_mul] at h
    exact h.trans (ContinuousMap.norm_coe_le_norm P (Time.toClosed t))
  obtain ⟨S, hS, hSL⟩ := memLp_mixed_graph_of_coherent_profiles p hD hZ hL (by
    filter_upwards [hZV, hVP] with t hz hv
    rw [hz]
    exact (positivePartClass_value_ae (V t)).trans
      ((hv.fun_comp (fun r : ℝ => max r 0)).trans (Lp.coeFn_posPart (P.interior t)).symm))
  have hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p hD (S t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => max (P.interior t x) 0 := by
    filter_upwards [hSL] with t ht
    rw [ht.2]
    exact Lp.coeFn_posPart _
  apply ordered_replacement_closed_nonpos p hD hDb hbc P d hd hder S hS hspos _ hini
  filter_upwards [hbal, hspos, hSL, hZV, hq, hB] with t ht hpt hst hzt hqt hBt
  rw [ht (S t)]
  apply sub_nonpos.mpr
  refine le_trans (b := 0) ?_ ?_
  · apply integral_nonpos_of_ae
    filter_upwards [hqt, hpt] with x hx hv
    change (S t).val.snd x = _ at hv
    rw [hv]
    exact mul_nonpos_of_nonpos_of_nonneg hx (le_max_right _ _)
  · apply integral_nonneg_of_ae
    filter_upwards [positivePartClass_gradient_ae (V t), hBt] with x hx hm
    change 0 ≤ inner ℝ _ (((S t).val.fst.val.snd : Space n → HilbertVec n) x)
    rw [hst.1, hzt, hx]
    simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq]
    split_ifs
    · exact hm
    · rw [inner_zero_right]

private theorem ordered_replacement_derivative_neg {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) {b c : ℝ} (P : HPath D b c)
    (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hd : MemLp d p.dual.q (timeMeasure b c)) (hder : HasDD2GraphDerivative p hD P d) :
    HasDD2GraphDerivative p hD (-P) (-d) := by
  have hz : HasDD2GraphDerivative p hD (0 : HPath D b c) 0 := by
    constructor
    intro w η hη hc hs
    simp [HPath.interior]
  simpa only [zero_sub] using dd2_graphDerivative_sub p hD 0 P 0 d MemLp.zero hd hz hder

private theorem ordered_replacement_joint_nonpos {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    {w : Space n × ℝ → ℝ} (hw : AEStronglyMeasurable w (cylinderMeasure D b c))
    (h : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, w (x,t.val) ≤ 0) :
    ∀ᵐ z ∂cylinderMeasure D b c, w z ≤ 0 := by
  have heq : (fun z => max (w z) 0) =ᵐ[cylinderMeasure D b c] 0 := by
    refine ae_eq_of_joint_sections
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hw)
      aestronglyMeasurable_zero (ae_timeMeasure_iff.mp ?_)
    exact h.mono fun t ht => ht.mono fun x hx => max_eq_right hx
  exact heq.mono fun z hz => (le_max_left (w z) 0).trans_eq hz

private theorem ordered_replacement_reverse_correction {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c)
    (A : StructureOperator n) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (W : CorrectionSlab p hD b c)
    (hW : IsZeroSlabCorrection p hD hbc (shiftedField A G) W.value (-f) W.gradient
      W.path W.profile W.derivative)
    (hw : @PParabolic.Coefficient.IsWeakSolutionWith n p (shiftedField A (G + W.gradient))
      (spaceTimeCylinder D b c) (-W.value) (-W.gradient) f) :
    IsZeroSlabCorrection p hD hbc (shiftedField A (G + W.gradient))
      (-W.value) f (-W.gradient) (-W.path) (-W.profile) (-W.derivative) := by
  have h0 : W.path (initialTime hbc) = 0 := hW.2.1
  refine ⟨hw, ?_, W.profile_memLp.neg, W.derivative_memLp.neg,
    (ordered_replacement_derivative_neg p hD W.path W.derivative W.derivative_memLp
      W.derivative_eq).test, ?_, ?_⟩
  · change -(W.path (initialTime hbc)) = 0
    rw [h0, neg_zero]
  · filter_upwards [W.profile_eq, W.value_eq, W.gradient_eq] with t hp hv hg
    refine ⟨?_, ?_, ?_⟩
    · change sourceMixedInclusion p hD (-(W.profile t)) = -(W.path.interior t)
      rw [map_neg, hp]
    · change (fun x => -W.value (x,t.val)) =ᵐ[spatialMeasure D]
        (-(W.path.interior t) : ValueLp D)
      exact (hv.fun_comp Neg.neg).trans (Lp.coeFn_neg (W.path.interior t)).symm
    · change (-(W.profile t).val.fst.val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) =ᵐ[spatialMeasure D]
        (fun x => -W.gradient (x,t.val))
      exact (Lp.coeFn_neg _).trans (hg.symm.fun_comp Neg.neg)
  · filter_upwards [hW.2.2.2.2.2.2] with t ht
    intro ψ
    have hflux (z : Space n × ℝ) :
        shiftedField A (G + W.gradient) z ((-W.gradient) z) =
          -(shiftedField A G z (W.gradient z)) := by
      simp only [shiftedField, Pi.add_apply, Pi.neg_apply, add_neg_cancel_right, neg_sub]
    simp only [Pi.neg_apply, neg_apply, hflux, inner_neg_left, integral_neg] at *
    rw [← neg_add, ht ψ]
    simp only [neg_mul, integral_neg, neg_neg]

set_option maxHeartbeats 1400000 in
/-- The same-data replacement lies between zero and the forced solution on the
physical slab. Its difference retains the original zero initial and lateral data. -/
theorem exists_orderedHomogeneousReplacement {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) → (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) → HasSlabEnergyMembership p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) b c v G → ∃ (u : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) (U : HPath (euclideanBall (4 * R)) b c) (Z : Time b c → MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R))) (d : Time b c → StrongDual ℝ (MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R)))), (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) u J 0) ∧ (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ u z ∧ u z ≤ v z) ∧ IsZeroSlabCorrection p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) hbc (shiftedField A J) (v - u) f (G - J) U Z d := by
  intro hv hv₀ hvBound hf₀ hmem
  let D := euclideanBall (n := n) (4 * R)
  have ho : IsOpen D := Analysis.isOpen_euclideanBall _
  have hb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall _
  let Q := spaceTimeCylinder D b c
  have hμ : cylinderMeasure D b c = volume.restrict Q := cylinder_measure_eq D b c
  have hn₁ : 1 ≤ n := by omega
  have hWS : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A := inferInstance
  let ha : IsPStructure p ν Λ A := hWS.toIsPStructure
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  let : IsFiniteMeasure (volume.restrict Q) :=
    hμ ▸ inferInstanceAs (IsFiniteMeasure (cylinderMeasure D b c))
  obtain ⟨P, Zv, dv, hP⟩ := exists_forcedLiftEnergy hn p h₂ ν Λ ν₁ A R hR b c hbc
    v f G hv hv₀ hvBound hf₀ hmem
  obtain ⟨W, hW, hu, hw⟩ := exists_forcedShiftedEvolution hn p h₂ ν Λ ν₁ A R hR b c hbc
    v f G hv hv₀ hvBound hf₀ P Zv dv hP
  let u := v + W.value
  let J := G + W.gradient
  let Y : Time b c → Sobolev p ho := fun t => sourceMixedGraphToSobolev p ho (W.profile t)
  have hY : MemLp Y p.q (timeMeasure b c) :=
    (sourceMixedGraphToSobolev p ho).comp_memLp' W.profile_memLp
  have hYval : ∀ᵐ t ∂timeMeasure b c,
      ((Y t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (W.path.interior t : Space n → ℝ) := by
    filter_upwards [W.profile_eq] with t ht
    rw [← ht]
    exact (W.profile t).property
  have hYgrad : ∀ᵐ t ∂timeMeasure b c,
      ((Y t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => W.gradient (x,t.val)) :=
    W.gradient_eq.mono fun _ ht => ht.symm
  have hmono : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      A (x,t.val) 0 = 0 ∧ ∀ ξ η : HilbertVec n,
        0 ≤ inner ℝ (A (x,t.val) ξ - A (x,t.val) η) (ξ - η) := by
    have hm : ∀ᵐ z ∂cylinderMeasure D b c, A z 0 = 0 ∧ ∀ ξ η : HilbertVec n,
        0 ≤ inner ℝ (A z ξ - A z η) (ξ - η) := by
      rw [hμ]
      apply ae_mono Measure.restrict_le_self
      filter_upwards [ae_flux_zero p (ν := ν) (Λ := Λ) A, ha.strictMono] with z hz hmono
      refine ⟨hz, fun ξ η => ?_⟩
      by_cases h : ξ = η
      · simp only [h, sub_self, inner_zero_right, le_refl]
      · exact (hmono ξ η h).le
    exact ae_timeMeasure_iff.mpr (ae_spatial_sections hm)
  have hW0 : W.path (initialTime hbc) = 0 := hW.2.1
  -- Compare the increment with zero using its nonpositive source.
  have hupper : ∀ᵐ z ∂volume.restrict Q, u z ≤ v z := by
    have hYpos : ∀ᵐ t ∂timeMeasure b c, positivePartClass (Y t) ∈ zeroTraceSubspace p ho := by
      refine ae_of_all _ fun t => ?_
      have h0 : ∀ᵐ x ∂spatialMeasure D, 0 ≤ ((0 : Sobolev p ho).val.fst : Space n → ℝ) x :=
        (Lp.coeFn_zero ℝ p.q (spatialMeasure D)).mono fun x hx => hx.ge
      simpa only [sub_zero] using
        Existence.Internal.Replacement.Order.positivePart_sub_mem_zeroTrace (0 : Sobolev p ho)
          (Y t) h0 (W.profile t).val.fst.property
    have hq : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, (-f) (x,t.val) ≤ 0 := by
      have h : ∀ᵐ z ∂cylinderMeasure D b c, (-f) z ≤ 0 :=
        hμ.symm ▸ (hf₀.mono fun z hz => neg_nonpos.mpr hz)
      exact ae_timeMeasure_iff.mpr (ae_spatial_sections h)
    have hB : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
        0 ≤ inner ℝ (shiftedField A G (x,t.val) (W.gradient (x,t.val))) ((Y t).val.snd x) := by
      filter_upwards [hmono, hYgrad] with t ht hg
      filter_upwards [ht, hg] with x hx hxg
      rw [hxg]
      simpa only [shiftedField, add_sub_cancel_left] using hx.2 (G (x,t.val) + W.gradient (x,t.val)) (G (x,t.val))
    have hbal := hW.2.2.2.2.2.2.mono fun t ht ψ => eq_sub_of_add_eq (ht ψ)
    have hini : ∀ᵐ x ∂spatialMeasure D, W.path (initialTime hbc) x ≤ 0 := by
      rw [hW0]
      exact (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).mono fun x hx => hx.le
    have hle := ordered_replacement_compare p ho hb hbc W.path Y hY hYval hYpos W.derivative
      W.derivative_memLp W.derivative_eq (fun z => shiftedField A G z (W.gradient z))
      (-f) hbal hq hB hini
    rw [← hμ]
    have hnonpos := ordered_replacement_joint_nonpos W.energy.value_memLp.aestronglyMeasurable
      (W.value_eq.mono fun t ht =>
        (ht.and (hle (Time.toClosed t))).mono fun x ⟨hvx, hx⟩ => hvx.trans_le hx)
    exact hnonpos.mono fun z hz => add_le_of_nonpos_right hz
  -- Compare zero with the homogeneous path, using the nonnegative original lift.
  have hlower : ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z := by
    let U : HPath D b c := P + W.path
    have hUval : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice u U (Time.toClosed t) := by
      filter_upwards [hP.2.2.2, W.value_eq] with t hp hw
      exact (hp.add hw).trans (Lp.coeFn_add (P.interior t) (W.path.interior t)).symm
    have hJ : MemLp J p.q (volume.restrict Q) := by
      have hm : AEStronglyMeasurable G (cylinderMeasure D b c) := by
        rw [hμ]
        exact hv.1.rawEnergy.2.1
      exact hμ ▸ (slabGradient_memLp hP.1 hm).add W.energy.gradient_memLp
    let F : Space n × ℝ → HilbertVec n := fun z => A z (J z)
    have hF : MemLp F p.dual.q (cylinderMeasure D b c) :=
      hμ.symm ▸ memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hJ
    obtain ⟨e, he, hebal⟩ := exists_mixed_dual_source_minus_flux p h₂.le ho b c
      (0 : Space n × ℝ → ℝ) F MemLp.zero hF
    have hUtop : MemLp U.interior ∞ (timeMeasure b c) :=
      MemLp.of_bound U.continuous_interior.aestronglyMeasurable ‖U‖
        (ae_of_all _ fun t => ContinuousMap.norm_coe_le_norm U (Time.toClosed t))
    have hder : HasDD2GraphDerivative p ho U e :=
      ⟨mixed_derivative_of_tensors hn₁ ho (hu.integral_tensor_identity (ν := ν) (Λ := Λ))
        hUtop (hUval.mono fun _ ht => ht.symm) he hebal⟩
    let V : Time b c → Sobolev p ho := fun t =>
      sourceMixedGraphToSobolev p ho (-(W.profile t)) - Zv t
    have hV : MemLp V p.q (timeMeasure b c) :=
      ((sourceMixedGraphToSobolev p ho).comp_memLp' W.profile_memLp.neg).sub hP.1.1
    have hVval : ∀ᵐ t ∂timeMeasure b c, ((V t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        ((-U).interior t : Space n → ℝ) := by
      filter_upwards [hP.1.2, hYval, hP.2.2.2] with t hz hy hp
      have hZP := hz.1.trans hp
      filter_upwards [Lp.coeFn_sub (-(Y t).val.fst) (Zv t).val.fst,
        Lp.coeFn_neg (Y t).val.fst, Lp.coeFn_neg (U.interior t),
        Lp.coeFn_add (P.interior t) (W.path.interior t), hy, hZP] with x hsub hneg hUneg hUadd hYx hZx
      change ((-(Y t).val.fst - (Zv t).val.fst : Lp ℝ p.q (spatialMeasure D)) x) =
        (-(U.interior t) : ValueLp D) x
      rw [hsub, hUneg, Pi.sub_apply, hneg, Pi.neg_apply, hYx, hZx]
      change -W.path.interior t x - P.interior t x =
        -((P.interior t + W.path.interior t : ValueLp D) x)
      rw [hUadd, Pi.add_apply, neg_add_rev, sub_eq_add_neg]
    have hVgrad : ∀ᵐ t ∂timeMeasure b c, ((V t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        (fun x => (-J) (x,t.val)) := by
      filter_upwards [hP.1.2, hYgrad] with t hz hy
      filter_upwards [Lp.coeFn_sub (-(Y t).val.snd) (Zv t).val.snd, Lp.coeFn_neg (Y t).val.snd,
        hz.2, hy] with x hsub hneg hZx hYx
      change ((-(Y t).val.snd - (Zv t).val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) x) =
        -(G (x,t.val) + W.gradient (x,t.val))
      rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, hYx, hZx, neg_add_rev, sub_eq_add_neg]
    have hVpos : ∀ᵐ t ∂timeMeasure b c, positivePartClass (V t) ∈ zeroTraceSubspace p ho := by
      have hvsec : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ v (x,t.val) :=
        ae_timeMeasure_iff.mpr (ae_spatial_sections (hμ.symm ▸ hv₀))
      filter_upwards [hvsec, hP.1.2] with t hvt hz
      exact Existence.Internal.Replacement.Order.positivePart_sub_mem_zeroTrace (Zv t)
        (sourceMixedGraphToSobolev p ho (-(W.profile t)))
        ((hz.1.and hvt).mono fun x ⟨hx, hle⟩ => hx.symm ▸ hle) (-(W.profile t)).val.fst.property
    have hbal : ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p ho,
        (-e) t ψ = (∫ x in D, (0 : Space n × ℝ → ℝ) (x,t.val) * ψ.val.snd x) -
          (∫ x in D, inner ℝ ((-F) (x,t.val)) (ψ.val.fst.val.snd x)) := by
      filter_upwards [hebal] with t ht
      intro ψ
      simp only [Pi.neg_apply, neg_apply, ht ψ, Pi.zero_apply, zero_mul, integral_zero,
        zero_sub, inner_neg_left, integral_neg]
    have hB : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
        0 ≤ inner ℝ ((-F) (x,t.val)) ((V t).val.snd x) := by
      filter_upwards [hVgrad, hmono] with t hg hm
      filter_upwards [hg, hm] with x hx hxA
      rw [hx]
      simpa only [F, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg,
        hxA.1, sub_zero] using hxA.2 (J (x,t.val)) 0
    have hP0 : ∀ᵐ x ∂spatialMeasure D, 0 ≤ P (initialTime hbc) x := by
      have hzero : (fun _ : Space n × ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict Q] v := hv₀
      have h := ae_time_order_on_closed_slab D ho b c hbc 0 P 0 v aestronglyMeasurable_zero
        hvBound.aestronglyMeasurable
        (ae_of_all _ fun _ => (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).symm)
        hP.2.2.2 hzero (initialTime hbc)
      filter_upwards [h, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hz
      change (0 : ValueLp D) x ≤ P (initialTime hbc) x at hx
      rw [hz] at hx
      exact hx
    have hU0 : U (initialTime hbc) = P (initialTime hbc) := by
      change P (initialTime hbc) + W.path (initialTime hbc) = _
      rw [hW0, add_zero]
    have hini : ∀ᵐ x ∂spatialMeasure D, (-U) (initialTime hbc) x ≤ 0 := by
      change ∀ᵐ x ∂spatialMeasure D, (-(U (initialTime hbc)) : ValueLp D) x ≤ 0
      rw [hU0]
      filter_upwards [Lp.coeFn_neg (P (initialTime hbc)), hP0] with x hx hp
      rw [hx, Pi.neg_apply]
      exact neg_nonpos.mpr hp
    have hle := ordered_replacement_compare p ho hb hbc (-U) V hV hVval hVpos (-e) he.neg
      (ordered_replacement_derivative_neg p ho U e he hder) (-F) 0 hbal
      (ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl) hB hini
    have humeas : AEStronglyMeasurable u (cylinderMeasure D b c) :=
      (hμ.symm ▸ hvBound.aestronglyMeasurable).add W.energy.value_memLp.aestronglyMeasurable
    have hneg : ∀ᵐ z ∂cylinderMeasure D b c, (-u) z ≤ 0 :=
      ordered_replacement_joint_nonpos humeas.neg (by
        filter_upwards [hUval] with t ht
        filter_upwards [ht, Lp.coeFn_neg (U.interior t), hle (Time.toClosed t)] with x hx hx' hle'
        change (-(U.interior t) : ValueLp D) x ≤ 0 at hle'
        change u (x,t.val) = U.interior t x at hx
        rw [hx', Pi.neg_apply, ← hx] at hle'
        exact hle')
    rw [← hμ]
    exact hneg.mono fun z hz => neg_nonpos.mp hz
  have hc := ordered_replacement_reverse_correction p ho hbc A G f W hW hw
  have hvu : v - u = -W.value := by
    funext z
    change v z - (v z + W.value z) = -W.value z
    abel
  have hGJ : G - J = -W.gradient := by
    funext z
    change G z - (G z + W.gradient z) = -W.gradient z
    abel
  refine ⟨u, J, -W.path, -W.profile, -W.derivative, hu, hlower.and hupper, ?_⟩
  rw [hvu, hGJ]
  exact hc

private theorem replacement_congr_value {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {Q : Set (Space n × ℝ)} {u w f : Space n × ℝ → ℝ} {J : Space n × ℝ → HilbertVec n}
    (hu : @PParabolic.Coefficient.IsWeakSolutionWith n p A Q u J f) (huw : u =ᵐ[volume.restrict Q] w) :
    @PParabolic.Coefficient.IsWeakSolutionWith n p A Q w J f := by
  have hraw := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hu.1.rawEnergy huw
  have hpair (φ : Analysis.smoothTestSubmodule Q) :
      weakIntegrand A u J φ =ᵐ[volume.restrict Q] weakIntegrand A w J φ := by
    filter_upwards [huw] with z hz
    simp only [weakIntegrand, hz]
  refine ⟨⟨hu.1.isOpen, hraw.localBochnerSobolev, hraw.coherent,
    fun φ => (hu.1.integrableTests φ).congr (hpair φ), hu.1.source_memLp⟩, ?_⟩
  intro φ
  rw [← integral_congr_ae (hpair φ)]
  exact hu.2 φ

/-- The ordered homogeneous replacement has a continuous interior representative
on the original slab with the same gradient and energy correction. -/
theorem exists_continuousOrderedReplacement {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) → (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) → HasSlabEnergyMembership p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) b c v G → ∃ (u : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) (U : HPath (euclideanBall (4 * R)) b c) (Z : Time b c → MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R))) (d : Time b c → StrongDual ℝ (MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R)))), ContinuousOn u (spaceTimeCylinder (euclideanBall (4 * R)) b c) ∧ (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) u J 0) ∧ (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ u z ∧ u z ≤ v z) ∧ IsZeroSlabCorrection p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) hbc (shiftedField A J) (v - u) f (G - J) U Z d := by
  intro hv hv₀ hvBound hf₀ hmem
  let D := euclideanBall (n := n) (4 * R)
  have hD : IsOpen D := Analysis.isOpen_euclideanBall _
  let Q := spaceTimeCylinder D b c
  obtain ⟨u, J, U, Z, d, hu, horder, hcorrection⟩ :=
    exists_orderedHomogeneousReplacement hn p h₂ ν Λ ν₁ A R hR b c hbc
      v f G hv hv₀ hvBound hf₀ hmem
  have huBound : MemLp u ∞ (volume.restrict Q) := by
    refine hvBound.mono hu.1.rawEnergy.1 ?_
    filter_upwards [horder] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2.trans (le_abs_self (v z))
  obtain ⟨u₀, hcontinuous, hrep⟩ :=
    exists_continuousHomogeneousRepresentative hn p h₂ ν Λ ν₁ A D hD b c hbc u J hu huBound
  have hdiff : v - u =ᵐ[volume.restrict Q] v - u₀ :=
    hrep.symm.mono fun z hz => congrArg (v z - ·) hz
  have hdiffProd : v - u =ᵐ[cylinderMeasure D b c] v - u₀ :=
    cylinder_measure_eq D b c |>.symm ▸ hdiff
  have hdiffSlices : ∀ᵐ t ∂timeMeasure b c,
      (fun x => (v - u) (x, t.val)) =ᵐ[spatialMeasure D] (fun x => (v - u₀) (x, t.val)) :=
    ae_timeMeasure_iff.mpr (ae_spatial_sections hdiffProd)
  refine ⟨u₀, J, U, Z, d, hcontinuous, replacement_congr_value hu hrep.symm, ?_, ?_⟩
  · filter_upwards [hrep, horder] with z hz h
    simpa only [hz] using h
  · obtain ⟨hw, htrace, hZ, hd, hder, hslices, hbalance⟩ := hcorrection
    refine ⟨replacement_congr_value hw hdiff, htrace, hZ, hd, hder, ?_, hbalance⟩
    filter_upwards [hdiffSlices, hslices] with t heq ht
    exact ⟨ht.1, heq.symm.trans ht.2.1, ht.2.2⟩

end OrderedReplacement

section ComparisonBudgets

open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff)
open FunctionSpaces.Internal (sourceMixedGraphToSobolev)
open PParabolic.Capacity.Internal.Necessity (growthLambda)

/-- The zero incoming Hilbert value gives the averaged initial condition for the
same raw correction on the physical slab. -/
private theorem correction_initial_square_average {n : ℕ} {D : Set (Space n)}
    {b c : ℝ} (hbc : b < c) (U : HPath D b c) (hstart : HasInitialTrace U hbc.le 0)
    (w : Space n × ℝ → ℝ)
    (hU : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice w U (Time.toClosed t)) :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} => positiveInitialSquareAverage D b w ε ε.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  have hnorm (t : Time b c) :
      (∫⁻ x in D, ENNReal.ofReal ((U.interior t x) ^ 2)) = ‖U.interior t‖ₑ ^ (2 : ℝ) := by
    have hpow : ‖U.interior t‖ₑ ^ (2 : ℝ) =
        ∫⁻ x, ‖U.interior t x‖ₑ ^ (2 : ℝ) ∂spatialMeasure D := by
      rw [Lp.enorm_def]
      simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := spatialMeasure D)
        (f := (U.interior t : Space n → ℝ)) (p := (2 : ℝ≥0)) (by norm_num) (Lp.aestronglyMeasurable _))
    rw [hpow]
    apply lintegral_congr
    intro x
    let y := U.interior t x
    change ENNReal.ofReal (y ^ (2 : ℕ)) = ‖y‖ₑ ^ (2 : ℝ)
    calc
      _ = ENNReal.ofReal (|y| ^ (2 : ℕ)) := congrArg ENNReal.ofReal (sq_abs y).symm
      _ = (ENNReal.ofReal |y|) ^ (2 : ℕ)  := ENNReal.ofReal_pow (abs_nonneg _) 2
      _ = _ := by
        rw [Real.enorm_eq_ofReal_abs]
        exact (ENNReal.rpow_natCast _ 2).symm
  have hs : ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ ht : t ∈ Ioo b c,
      (∫⁻ x in D, ENNReal.ofReal ((w (x,t)) ^ 2)) =
        ‖U.interior ⟨t, ht⟩‖ₑ ^ (2 : ℝ) := by
    apply ae_timeMeasure_iff.mp
    filter_upwards [hU] with t ht ht'
    rw [← hnorm ⟨t.val, ht'⟩]
    exact lintegral_congr_ae (ht.mono fun _ hx => congrArg (fun r : ℝ => ENNReal.ofReal (r ^ 2)) hx)
  change U (initialTime hbc) = 0 at hstart
  apply ENNReal.tendsto_nhds_zero.2
  intro k hk
  have hc : Continuous (fun t : ClosedTime b c => ‖U t‖ₑ ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.comp U.continuous.enorm
  have hnear : ∀ᶠ t : ClosedTime b c in 𝓝 (initialTime hbc), ‖U t‖ₑ ^ (2 : ℝ) < k :=
    hc.continuousAt.eventually (Iio_mem_nhds (by simpa [hstart] using hk))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hshort : ∀ᶠ ε : {ε : ℝ // 0 < ε} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ε.val < min r (c - b) :=
    tendsto_comap.eventually
      (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hr (sub_pos.mpr hbc))))
  filter_upwards [hshort] with ε hε
  rw [positiveInitialSquareAverage_eq_initialSquareAverage, initialSquareAverage]
  have hsub : Ioo b (b + ε.val) ⊆ Ioo b c :=
    Ioo_subset_Ioo_right (by linarith only [hε.trans_le (min_le_right r (c - b))])
  have havg :
      (∫⁻ t in Ioo b (b + ε.val), ∫⁻ x in D, ENNReal.ofReal ((w (x,t)) ^ 2)) ≤
        k * ENNReal.ofReal ε.val := by
    rw [← show (∫⁻ _ in Ioo b (b + ε.val), k) = k * ENNReal.ofReal ε.val by
      simp [Real.volume_Ioo]]
    apply lintegral_mono_ae
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) hs,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t hts ht
    rw [hts (hsub ht)]
    have htball : Time.toClosed ⟨t, hsub ht⟩ ∈ Metric.ball (initialTime hbc) r := by
      change dist t b < r
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith only [ht.2, hε.trans_le (min_le_left r (c - b))]
    exact (hball htball).le
  calc
    _ ≤ (ENNReal.ofReal ε.val)⁻¹ * (k * ENNReal.ofReal ε.val) := mul_le_mul_right havg _
    _ = k := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ε.2)
        ENNReal.ofReal_ne_top, mul_one]

/-- Subtracting the identified correction profile from the forced profile gives
full slab membership for the homogeneous value and its prescribed gradient. -/
private theorem correction_slab_membership {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} {b c : ℝ} {u v : Space n × ℝ → ℝ} {J G : Space n × ℝ → HilbertVec n}
    (hv : HasSlabEnergyMembership p hD b c v G) (U : HPath D b c)
    (Z : Time b c → MixedGraph p hD) (hZ : MemLp Z p.q (timeMeasure b c))
    (hs : ∀ᵐ t ∂timeMeasure b c,
      sourceMixedInclusion p hD (Z t) = U.interior t ∧
      IsIdentifiedSlice (v - u) U (Time.toClosed t) ∧
      ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        (fun x => (G - J) (x,t.val))) :
    HasSlabEnergyMembership p hD b c u J ∧ HasZeroLateralProfileOn p hD (Ioo b c) (v - u) (G - J) := by
  obtain ⟨V, Y, hV, hY, hv⟩ := hv
  have hvalue : ∀ᵐ t ∂timeMeasure b c,
      ((Z t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => (v - u) (x,t.val) := by
    filter_upwards [hs] with t ht
    have hc := (Z t).property
    change ((Z t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      (sourceMixedInclusion p hD (Z t) : Space n → ℝ) at hc
    exact (ht.1 ▸ hc).trans ht.2.1.symm
  let L := sourceMixedGraphToSobolev p hD
  constructor
  · refine ⟨V - U.interior, Y - fun t => L (Z t), hV.sub (U.memLp_interior ∞),
      ⟨hY.1.sub (L.comp_memLp' hZ), ?_⟩, ?_⟩
    · filter_upwards [hY.2, hvalue, hs] with t hyt hzt ht
      constructor
      · change (↑((Y t).val.fst - (Z t).val.fst.val.fst) : Space n → ℝ) =ᵐ[spatialMeasure D] _
        filter_upwards [Lp.coeFn_sub (Y t).val.fst (Z t).val.fst.val.fst, hyt.1, hzt] with x hx hy hz
        rw [hx, Pi.sub_apply, hy, hz, Pi.sub_apply, sub_sub_cancel]
      · change (↑((Y t).val.snd - (Z t).val.fst.val.snd) : Space n → HilbertVec n) =ᵐ[spatialMeasure D] _
        filter_upwards [Lp.coeFn_sub (Y t).val.snd (Z t).val.fst.val.snd, hyt.2, ht.2.2] with x hx hy hz
        rw [hx, Pi.sub_apply, hy, hz, Pi.sub_apply, sub_sub_cancel]
    · filter_upwards [hv, hs] with t hvt ht
      filter_upwards [Lp.coeFn_sub (V t) (U.interior t), hvt, ht.2.1] with x hx hvx hwx
      change ((V t - U.interior t : ValueLp D) : Space n → ℝ) x = _
      rw [hx, Pi.sub_apply, hvx, ← show (v - u) (x,t.val) = U.interior t x from hwx,
        Pi.sub_apply, sub_sub_cancel]
  · let P (t : ℝ) : SobolevZero p hD := if ht : t ∈ Ioo b c then (Z ⟨t, ht⟩).val.fst else 0
    let proj : MixedGraph p hD →L[ℝ] SobolevZero p hD :=
      (WithLp.fstL 1 ℝ _ _).comp (MixedGraph p hD).subtypeL
    have hP (t : Time b c) : P t.val = proj (Z t) := dif_pos t.property
    refine ⟨P, memLp_timeMeasure_iff.mp ?_, ae_timeMeasure_iff.mp ?_⟩
    · exact (proj.comp_memLp' hZ).ae_eq (ae_of_all _ fun t => (hP t).symm)
    · filter_upwards [hvalue, hs] with t hv ht
      rw [hP]
      exact ⟨hv, ht.2.2⟩

/-- Order on the physical slab bounds the essential supremum of the replacement's slice mass. -/
private theorem comparison_ess_sup_slice_mass_le {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    {u v : Space n × ℝ → ℝ}
    (h : u ≤ᵐ[volume.restrict (spaceTimeCylinder D b c)] v) :
    essSup (sliceMass D u) (volume.restrict (Ioo b c)) ≤
      essSup (sliceMass D v) (volume.restrict (Ioo b c)) := by
  have hprod : u ≤ᵐ[cylinderMeasure D b c] v := (cylinder_measure_eq D b c).symm ▸ h
  refine essSup_mono_ae ?_ ⟨0, fun _ _ => zero_le⟩ ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [ae_spatial_sections hprod] with t ht
  exact lintegral_mono_ae (ht.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

set_option linter.unusedVariables false in
/-- The ordered homogeneous replacement and its zero-data correction satisfy
the two flux budgets on the original comparison slab. -/
theorem exists_forcedComparisonBudgets {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) : ∃ (c₀ C : ℝ), 0 < c₀ ∧ 0 < C ∧ ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n), let S := forcedFluxBudget (euclideanBall (4 * R)) b c v f; (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) → (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) → HasSlabEnergyMembership p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) b c v G → ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤ ENNReal.ofReal (c₀ * R ^ (growthLambda n p.val)) → ∃ (u : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) (U : HPath (euclideanBall (4 * R)) b c) (Z : Time b c → MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R))) (d : Time b c → StrongDual ℝ (MixedGraph p (Analysis.isOpen_euclideanBall (n := n) (4 * R)))), ContinuousOn u (spaceTimeCylinder (euclideanBall (4 * R)) b c) ∧ (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) u J 0) ∧ (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ u z ∧ u z ≤ v z) ∧ IsZeroSlabCorrection p (Analysis.isOpen_euclideanBall (n := n) (4 * R)) hbc (shiftedField A J) (v - u) f (G - J) U Z d ∧ let Sᵤ := essSup (sliceMass (euclideanBall (4 * R)) u) (volume.restrict (Ioo b c)); Sᵤ ≤ S ∧ sourceMass (spaceTimeCylinder (euclideanBall (4 * R)) b c) f ≤ S ∧ gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b c) J (p.val - 1) ≤ ENNReal.ofReal (C * (c - b) ^ (1 / (growthLambda n p.val))) * S ^ (1 + (p.val - 2) / (growthLambda n p.val)) ∧ gradientMoment (spaceTimeCylinder (euclideanBall (4 * R)) b c) (G - J) (p.val - 1) ≤ ENNReal.ofReal (C * (c - b) ^ (1 / (growthLambda n p.val))) * S ^ (1 + (p.val - 2) / (growthLambda n p.val)) := by
  obtain ⟨c₀, C₁, hc₀, hC₁, homogeneous⟩ := exists_homogeneousFlux hn p h₂ ν Λ ν₁
  obtain ⟨C₂, _, difference⟩ := exists_forcedDifferenceFlux hn p h₂ ν Λ ν₁
  refine ⟨c₀, max C₁ C₂, hc₀, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro A hA R hR b c hbc v f G
  let D := euclideanBall (n := n) (4 * R)
  have hD : IsOpen D := Analysis.isOpen_euclideanBall _
  let Q := spaceTimeCylinder D b c
  let S := forcedFluxBudget D b c v f
  change _ → _ → _ → _ → _ →
    ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤ _ → _
  intro hv hv₀ hvBound hf₀ hmem hgate
  obtain ⟨u, J, U, Z, d, hcont, hu, horder, hcorrection⟩ :=
    @exists_continuousOrderedReplacement n hn p h₂ ν Λ ν₁ A hA R hR b c hbc v f G
      hv hv₀ hvBound hf₀ hmem
  have huBound : MemLp u ∞ (volume.restrict Q) := by
    refine hvBound.mono hu.1.rawEnergy.1 ?_
    filter_upwards [horder] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2.trans (le_abs_self (v z))
  let Sᵤ := essSup (sliceMass D u) (volume.restrict (Ioo b c))
  have hSᵤ : Sᵤ ≤ S :=
    (comparison_ess_sup_slice_mass_le (horder.mono fun _ h => h.2)).trans le_self_add
  have hM : sourceMass Q f ≤ S := le_add_self
  have hgateᵤ : ENNReal.ofReal (c - b) * Sᵤ ^ (p.val - 2) ≤
      ENNReal.ofReal (c₀ * R ^ (growthLambda n p.val)) :=
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hSᵤ (sub_pos.mpr h₂).le)).trans hgate
  have huFlux := @homogeneous A hA R hR b c hbc u J hu hcont (horder.mono fun _ h => h.1)
    huBound hgateᵤ
  have hw₀ : ∀ᵐ z ∂volume.restrict Q, 0 ≤ (v - u) z :=
    horder.mono fun _ h => sub_nonneg.mpr h.2
  have hs := hcorrection.2.2.2.2.2.1
  have hprofiles := @correction_slab_membership n p D hD b c u v J G hmem U Z
    hcorrection.2.2.1 hs
  have hslices : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice (v - u) U (Time.toClosed t) :=
    hs.mono fun _ ht => ht.2.1
  have hinit := @correction_initial_square_average n D b c hbc U hcorrection.2.1 (v - u) hslices
  have hwFlux := @difference A hA D hD b c hbc u v f J G hprofiles.1 hmem huBound hvBound
    hw₀ hf₀ hcorrection.1 hprofiles.2 hinit
  have hlambda : 0 < growthLambda n p.val :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr h₂).le) p.pos
  have hq : 0 ≤ 1 + (p.val - 2) / growthLambda n p.val :=
    add_nonneg zero_le_one (div_nonneg (sub_pos.mpr h₂).le hlambda.le)
  have hBudget (K : ℝ) (hK : K ≤ max C₁ C₂) (m : ℝ≥0∞) (hm : m ≤ S) :
      ENNReal.ofReal (K * (c - b) ^ (1 / growthLambda n p.val)) *
        m ^ (1 + (p.val - 2) / growthLambda n p.val) ≤
      ENNReal.ofReal (max C₁ C₂ * (c - b) ^ (1 / growthLambda n p.val)) *
        S ^ (1 + (p.val - 2) / growthLambda n p.val) :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK
      (Real.rpow_nonneg (sub_pos.mpr hbc).le _))) (ENNReal.rpow_le_rpow hm hq)
  refine ⟨u, J, U, Z, d, hcont, hu, horder, hcorrection, hSᵤ, hM, ?_, ?_⟩
  · exact huFlux.trans (hBudget C₁ (le_max_left _ _) Sᵤ hSᵤ)
  · exact hwFlux.trans (hBudget C₂ (le_max_right _ _) (sourceMass Q f) hM)

end ComparisonBudgets

section InteriorExhaustion

open PParabolic.Capacity.Internal.Necessity (growthLambda)

private theorem interior_flux_slab_membership {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {Q : Set (Space n × ℝ)} {v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A Q v G f)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a d : ℝ} (had : a < d) (hsub : closure D ×ˢ Icc a d ⊆ Q) :
    HasSlabEnergyMembership p hD a d v G := by
  have hpE : IsEnergyExponent n p := (isEnergyExponent_iff n p).mpr
    (Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
  obtain ⟨P, Z, _, hP⟩ :=
    hv.hasLocalFullEnergy (hn := hn) (hp := hpE) (ν := ν) (Λ := Λ)
      D hD hDb hDb.isCompact_closure a d had hsub
  exact ⟨P.interior, Z, P.memLp_interior ∞,
    ⟨hP.full.1, hP.sobolev_slices.mono fun _ h => ⟨h.1.symm, h.2.symm⟩⟩,
    hP.slices.mono fun _ h => h.1.symm⟩

private theorem interior_flux_budget_mono {n : ℕ} {D E : Set (Space n)}
    (hDE : D ⊆ E) {a d b c : ℝ} (ht : Ioo a d ⊆ Ioo b c)
    (v f : Space n × ℝ → ℝ) :
    forcedFluxBudget D a d v f ≤ forcedFluxBudget E b c v f := by
  unfold forcedFluxBudget sourceMass
  refine add_le_add ?_ (lintegral_mono_set (Set.prod_mono hDE ht))
  calc
    _ ≤ essSup (sliceMass E v) (volume.restrict (Ioo a d)) :=
      essSup_mono_ae (Eventually.of_forall fun _ => lintegral_mono_set hDE)
    _ ≤ _ := essSup_mono_measure' (Measure.restrict_mono ht le_rfl)

private theorem interior_flux_gradient_moment_le {n : ℕ} {Q : Set (Space n × ℝ)}
    {G J : Space n × ℝ → HilbertVec n} {q : ℝ} (hq : 0 ≤ q)
    (hW : AEStronglyMeasurable (G - J) (volume.restrict Q)) :
    gradientMoment Q G q ≤ ENNReal.ofReal ((2 : ℝ) ^ q) *
      (gradientMoment Q J q + gradientMoment Q (G - J) q) := by
  let m (H : Space n × ℝ → HilbertVec n) (z : Space n × ℝ) := ENNReal.ofReal (‖H z‖ ^ q)
  have hWm : AEMeasurable (m (G - J)) (volume.restrict Q) :=
    (hW.norm.aemeasurable.pow_const _).ennreal_ofReal
  have hK : ENNReal.ofReal ((2 : ℝ) ^ q) = (2 : ℝ≥0∞) ^ q := by
    simpa only [ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_rpow_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hq).symm
  change (∫⁻ z in Q, m G z) ≤ _
  calc
    _ ≤ ∫⁻ z in Q, ENNReal.ofReal ((2 : ℝ) ^ q) * (m J z + m (G - J) z) := by
      apply lintegral_mono
      intro z
      have htri : ‖G z‖ ≤ ‖J z‖ + ‖(G - J) z‖ := by
        simpa only [Pi.sub_apply, add_sub_cancel] using
          (norm_add_le (J z) (G z - J z))
      have htri' : ENNReal.ofReal ‖G z‖ ≤
          ENNReal.ofReal ‖J z‖ + ENNReal.ofReal ‖(G - J) z‖ := by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal htri
      simp only [m, hK, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (G z)) hq,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (J z)) hq,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ((G - J) z)) hq]
      exact (ENNReal.rpow_le_rpow htri' hq).trans
        (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ hWm]
      rfl

private theorem interior_flux_le_of_strict_slabs {n : ℕ} {R b c : ℝ}
    (hR : 0 < R) (hbc : b < c) (G : Space n × ℝ → HilbertVec n) (q : ℝ) {M : ℝ≥0∞}
    (hlocal : ∀ r, R / 2 ≤ r → r < R → ∀ a d, b < a → a < d → d < c →
      gradientMoment (spaceTimeCylinder (euclideanBall (2 * r)) a d) G q ≤ M) :
    gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b c) G q ≤ M := by
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j ∧ δ j ≤ 1 := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    exact ⟨by dsimp only [δ]; positivity, div_le_one (by positivity) |>.mpr (by linarith)⟩
  have hδanti : Antitone δ := fun i j hij =>
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (j : ℕ) := R - (R / 2) * δ j
  let e (j : ℕ) := ((c - b) / 4) * δ j
  let Q (j : ℕ) := spaceTimeCylinder (euclideanBall (n := n) (2 * r j)) (b + e j) (c - e j)
  have hr (j : ℕ) : R / 2 ≤ r j ∧ r j < R := by
    have h := mul_le_mul_of_nonneg_left (hδ j).2 (show 0 ≤ R / 2 by positivity)
    have h' := mul_pos (show 0 < R / 2 by positivity) (hδ j).1
    dsimp only [r]
    constructor <;> linarith only [h, h']
  have he (j : ℕ) : 0 < e j ∧ b + e j < c - e j := by
    have hT : 0 < c - b := sub_pos.mpr hbc
    refine ⟨mul_pos (by positivity) (hδ j).1, ?_⟩
    have h := mul_le_mul_of_nonneg_left (hδ j).2 (show 0 ≤ (c - b) / 4 by positivity)
    dsimp only [e]
    linarith only [h, hT]
  have hmono : Monotone Q := by
    intro i j hij
    have hr' : r i ≤ r j := sub_le_sub_left
      (mul_le_mul_of_nonneg_left (hδanti hij) (by positivity)) _
    have he' : e j ≤ e i :=
      mul_le_mul_of_nonneg_left (hδanti hij) (by positivity)
    exact Set.prod_mono (fun x hx => (show spatialLength x < 2 * r i from hx).trans_le
      (mul_le_mul_of_nonneg_left hr' (by norm_num)))
      (Ioo_subset_Ioo (add_le_add le_rfl he') (sub_le_sub_left he' _))
  have hrLim : Tendsto (fun j => 2 * r j) atTop (𝓝 (2 * R)) := by
    simpa only [r, mul_zero, sub_zero] using
      ((tendsto_const_nhds (x := R)).sub (hδlim.const_mul (R / 2))).const_mul (2 : ℝ)
  have heLim : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul ((c - b) / 4)
  have hUnion : (⋃ j, Q j) = spaceTimeCylinder (euclideanBall (n := n) (2 * R)) b c := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact ⟨(show spatialLength z.1 < 2 * r j from hj.1).trans
        (mul_lt_mul_of_pos_left (hr j).2 (by norm_num)),
        (lt_add_of_pos_right b (he j).1).trans hj.2.1,
        hj.2.2.trans (sub_lt_self c (he j).1)⟩
    · intro hz
      have hx : ∀ᶠ j in atTop, spatialLength z.1 < 2 * r j :=
        hrLim.eventually (lt_mem_nhds (show spatialLength z.1 < 2 * R from hz.1))
      have hb : ∀ᶠ j in atTop, e j < z.2 - b :=
        heLim.eventually (gt_mem_nhds (sub_pos.mpr hz.2.1))
      have hc : ∀ᶠ j in atTop, e j < c - z.2 :=
        heLim.eventually (gt_mem_nhds (sub_pos.mpr hz.2.2))
      obtain ⟨j, hj, hjb, hjc⟩ := (hx.and (hb.and hc)).exists
      exact mem_iUnion.mpr ⟨j, hj, by linarith only [hjb], by linarith only [hjc]⟩
  unfold gradientMoment
  rw [← hUnion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le fun j =>
    hlocal (r j) (hr j).1 (hr j).2 (b + e j) (c - e j)
      (lt_add_of_pos_right _ (he j).1) (he j).2 (sub_lt_self _ (he j).1)

set_option linter.unusedVariables false in
/-- The full-slab comparison estimate passes to the local cylinder by interior exhaustion. -/
theorem exists_forcedFluxByInteriorExhaustion {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) : ∃ (c₀ C : ℝ), 0 < c₀ ∧ 0 < C ∧ ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n), let S := forcedFluxBudget (euclideanBall (4 * R)) b c v f; (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) → (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) → ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤ ENNReal.ofReal (c₀ * R ^ (growthLambda n p.val)) → gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b c) G (p.val - 1) ≤ ENNReal.ofReal (C * (c - b) ^ (1 / (growthLambda n p.val))) * S ^ (1 + (p.val - 2) / (growthLambda n p.val)) := by
  obtain ⟨cInner, CInner, hcInner, hCInner, comparison⟩ :=
    exists_forcedComparisonBudgets hn p h₂ ν Λ ν₁
  let growth := growthLambda n p.val
  let K := (2 : ℝ) ^ (p.val - 1)
  have hGrowth : 0 < growth :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr h₂).le) p.pos
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨cInner * ((1 / 2 : ℝ) ^ growth), K * (2 * CInner), ?_, by positivity, ?_⟩
  · exact mul_pos hcInner (Real.rpow_pos_of_pos (by norm_num) _)
  intro A hA R hR b c hbc v f G
  let S := forcedFluxBudget (euclideanBall (4 * R)) b c v f
  change _ → _ → _ → _ →
    ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤
      ENNReal.ofReal ((cInner * ((1 / 2 : ℝ) ^ growth)) * R ^ growth) → _
  intro hv hv₀ hvBound hf₀ hgate
  apply interior_flux_le_of_strict_slabs hR hbc
  intro r hrLower hrUpper a d hba had hdc
  have hr : 0 < r := (half_pos hR).trans_le hrLower
  let D := euclideanBall (n := n) (4 * r)
  let Q := spaceTimeCylinder D a d
  let Q₂ := spaceTimeCylinder (euclideanBall (n := n) (2 * r)) a d
  let S' := forcedFluxBudget D a d v f
  have hD : IsOpen D := Analysis.isOpen_euclideanBall _
  have hDb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall _
  have hDclosure : closure D ⊆ euclideanBall (4 * R) := by
    have hle : closure D ⊆ {x | spatialLength x ≤ 4 * r} :=
      closure_minimal (fun x hx => (show spatialLength x < 4 * r from hx).le)
        (isClosed_le Analysis.continuous_spatialLength continuous_const)
    exact fun x hx => (hle hx).trans_lt (mul_lt_mul_of_pos_left hrUpper (by norm_num))
  have hstrict : closure D ×ˢ Icc a d ⊆ spaceTimeCylinder (euclideanBall (4 * R)) b c :=
    Set.prod_mono hDclosure (fun t ht => ⟨hba.trans_le ht.1, ht.2.trans_lt hdc⟩)
  have ht : Ioo a d ⊆ Ioo b c := Ioo_subset_Ioo hba.le hdc.le
  have hDsub : D ⊆ euclideanBall (4 * R) := subset_closure.trans hDclosure
  have hQ : Q ⊆ spaceTimeCylinder (euclideanBall (4 * R)) b c := Set.prod_mono hDsub ht
  have hμ : volume.restrict Q ≤ volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c) :=
    Measure.restrict_mono hQ le_rfl
  have hmem := interior_flux_slab_membership hn h₂ (ν := ν) (Λ := Λ) hv hD hDb had hstrict
  have hS : S' ≤ S := interior_flux_budget_mono hDsub ht v f
  have hT : d - a ≤ c - b := sub_le_sub hdc.le hba.le
  have hscale : (cInner * ((1 / 2 : ℝ) ^ growth)) * R ^ growth ≤ cInner * r ^ growth := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hR.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith only [hrLower]) hGrowth.le) hcInner.le
  have hgate' : ENNReal.ofReal (d - a) * S' ^ (p.val - 2) ≤
      ENNReal.ofReal (cInner * r ^ growth) :=
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal hT)
      (ENNReal.rpow_le_rpow hS (sub_pos.mpr h₂).le)).trans hgate).trans
      (ENNReal.ofReal_le_ofReal hscale)
  obtain ⟨u, J, U, Z, deriv, _, _, _, hw, _, _, hJ, hW⟩ :=
    @comparison A hA r hr a d had v f G (hv.restrict (hD.prod isOpen_Ioo) hQ)
      (ae_mono hμ hv₀) (hvBound.mono_measure hμ) (ae_mono hμ hf₀) hmem hgate'
  have hQ₂ : Q₂ ⊆ Q := by
    refine Set.prod_mono (fun x hx => ?_) subset_rfl
    exact (show spatialLength x < 2 * r from hx).trans_le (by linarith only [hr])
  have hμ₂ : volume.restrict Q₂ ≤ volume.restrict Q := Measure.restrict_mono hQ₂ le_rfl
  have hq : 0 ≤ p.val - 1 := by linarith only [h₂]
  have hmoment := interior_flux_gradient_moment_le hq
    (hw.1.1.rawEnergy.2.1.mono_measure hμ₂)
  have hWsmall : gradientMoment Q₂ (G - J) (p.val - 1) ≤
      gradientMoment Q (G - J) (p.val - 1) := lintegral_mono_set hQ₂
  let θ := 1 / growth
  let σ := 1 + (p.val - 2) / growth
  have hDura : (d - a) ^ θ ≤ (c - b) ^ θ :=
    Real.rpow_le_rpow (sub_nonneg.mpr had.le) hT (by positivity)
  have hMass : S' ^ σ ≤ S ^ σ :=
    ENNReal.rpow_le_rpow hS
      (add_nonneg zero_le_one (div_nonneg (sub_pos.mpr h₂).le hGrowth.le))
  let B := ENNReal.ofReal (CInner * (c - b) ^ θ) * S ^ σ
  have hB : ENNReal.ofReal (CInner * (d - a) ^ θ) * S' ^ σ ≤ B :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hDura hCInner.le)) hMass
  refine hmoment.trans ((mul_le_mul' le_rfl
    (add_le_add (hJ.trans hB) (hWsmall.trans (hW.trans hB)))).trans_eq ?_)
  change ENNReal.ofReal K * (B + B) = ENNReal.ofReal (K * (2 * CInner) * (c - b) ^ θ) * S ^ σ
  rw [← two_mul B]
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := (ENNReal.ofReal_ofNat 2).symm
  rw [htwo]
  dsimp only [B]
  rw [← mul_assoc (ENNReal.ofReal 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← mul_assoc, ← ENNReal.ofReal_mul hK.le]
  exact congrArg (fun x : ℝ => ENNReal.ofReal x * S ^ σ) (by ring)

set_option linter.unusedVariables false in
/-- The local forced-flux estimate on the full open cylinder (`lem:forced-flux`). -/
theorem exists_forcedFlux {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) : ∃ (c₀ C : ℝ), 0 < c₀ ∧ 0 < C ∧ ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n), let S := forcedFluxBudget (euclideanBall (4 * R)) b c v f; (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) → (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) → ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤ ENNReal.ofReal (c₀ * R ^ (growthLambda n p.val)) → gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b c) G (p.val - 1) ≤ ENNReal.ofReal (C * (c - b) ^ (1 / (growthLambda n p.val))) * S ^ (1 + (p.val - 2) / (growthLambda n p.val)) :=
  exists_forcedFluxByInteriorExhaustion hn p h₂ ν Λ ν₁

open PParabolic.Capacity.Internal.Necessity (growthNu growth_parameters_and_norm) in
set_option linter.unusedVariables false in
/-- The forced-flux estimate in the critical spatial mass normalization. -/
theorem exists_criticalFluxBound {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) : ∃ (c₀ C : ℝ), 0 < c₀ ∧ 0 < C ∧ ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (v f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n), let S := forcedFluxBudget (euclideanBall (4 * R)) b c v f; (@PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder (euclideanBall (4 * R)) b c) v G f) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ v z) → (MemLp v ∞ (volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c))) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder (euclideanBall (4 * R)) b c)), 0 ≤ f z) → ENNReal.ofReal (c - b) * S ^ (p.val - 2) ≤ ENNReal.ofReal (c₀ * R ^ (growthLambda n p.val)) → ENNReal.ofReal (1 / R) * gradientMoment (spaceTimeCylinder (euclideanBall (2 * R)) b c) G (p.val - 1) ≤ ENNReal.ofReal (C * (c - b) ^ (1 / (growthLambda n p.val)) * R ^ (growthNu n p.val)) * (S / ENNReal.ofReal (R ^ (growthNu n p.val))) ^ (1 + (p.val - 2) / (growthLambda n p.val)) := by
  obtain ⟨c₀, C, hc₀, hC, flux⟩ := exists_forcedFlux hn p h₂ ν Λ ν₁
  refine ⟨c₀, C, hc₀, hC, ?_⟩
  intro A hA R hR b c hbc v f G S hv hv₀ hvBound hf₀ hgate
  let μ := growthNu n p.val
  let σ := 1 + (p.val - 2) / growthLambda n p.val
  let D := ENNReal.ofReal (R ^ μ)
  let K := C * (c - b) ^ (1 / growthLambda n p.val)
  have hlam : 0 < growthLambda n p.val :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr h₂).le) p.pos
  have hσ : 0 ≤ σ :=
    add_nonneg zero_le_one (div_nonneg (sub_pos.mpr h₂).le hlam.le)
  have hK : 0 ≤ K := mul_nonneg hC.le (Real.rpow_nonneg (sub_nonneg.mpr hbc.le) _)
  have hD : 0 < R ^ μ := Real.rpow_pos_of_pos hR _
  have hμσ : μ * σ = μ + 1 := (growth_parameters_and_norm n p.val h₂).2.2.1
  have hDpow : D ^ σ = D * ENNReal.ofReal R := by
    dsimp only [D]
    rw [ENNReal.ofReal_rpow_of_pos hD, ← Real.rpow_mul hR.le, hμσ, Real.rpow_add hR,
      Real.rpow_one, ENNReal.ofReal_mul hD.le]
  have hMass : S ^ σ = (S / D) ^ σ * (D * ENNReal.ofReal R) := by
    calc
      S ^ σ = ((S / D) * D) ^ σ := by
        rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hD).ne' ENNReal.ofReal_ne_top]
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hσ, hDpow]
  have hRadius : ENNReal.ofReal (1 / R) * ENNReal.ofReal R = 1 := by
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hR.le), one_div_mul_cancel hR.ne',
      ENNReal.ofReal_one]
  calc
    _ ≤ ENNReal.ofReal (1 / R) * (ENNReal.ofReal K * S ^ σ) :=
      mul_le_mul' le_rfl (@flux A hA R hR b c hbc v f G hv hv₀ hvBound hf₀ hgate)
    _ = ENNReal.ofReal (K * R ^ μ) * (S / D) ^ σ := by
      rw [ENNReal.ofReal_mul hK, hMass]
      calc
        _ = (ENNReal.ofReal (1 / R) * ENNReal.ofReal R) *
              (ENNReal.ofReal K * D * (S / D) ^ σ) := by ac_rfl
        _ = _ := by rw [hRadius, one_mul]

end InteriorExhaustion

end PParabolic.Coefficient.Internal
