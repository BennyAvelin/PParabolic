/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Regularity.Coefficient.Harnack.Tests
public import PParabolic.Equation.Scaling.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PParabolic.Regularity.Continuity.CappedEnergyAtL1Trace
public import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
public import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
public import PParabolic.Regularity.Singular.Mass.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPoint.CenteredTransfer
public import PParabolic.Obstacle.LocalEnergy.Weak.AveragedResidual.BoundedMajorant
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyStabilization
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport

/-! # Structural finite propagation and plateau persistence

The finite-propagation input of `sec:coefficient-wiener` (forthcoming revision of arXiv:2610.26466)
gives the plateau in `lem:persistence`, reception and the source-free exterior collar. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Harnack

open Propagation FunctionSpaces
open Propagation.Internal (FinitePropagationAt propagationTime)
open FunctionSpaces.Evolution (HPath ClosedTime)


/-- One structural clock for bounded finite propagation (forthcoming revision of arXiv:2610.26466,
`sec:coefficient-wiener`), preservation of the floor (`lem:persistence`), reception
(`lem:reception`), and synchronization (`eq:weak-harnack`). -/
theorem exists_local_propagation_package (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      (∀ (x₀ : Space n) (R M s T : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < M → s < T →
        IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ u z ∧ u z ≤ M) →
        (∀ r, 0 < r → r < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T u) →
        ∀ᵐ z ∂volume.restrict
            (spaceTimeCylinder (quantitativePhysicalBall x₀ (R/2)) s (min T (s + κ * M ^ (2 - p.val) * R ^ p.val))),
          u z = 0) ∧
      (∀ (x₀ : Space n) (R b s T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        0 < R → 0 < b → s < T →
        let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
        let D := quantitativePhysicalBall x₀ (R/2)
        let stop := min T (s + κ * b ^ (2 - p.val) * R ^ p.val)
        IsWeakSupersolutionWith p A Q v G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ M) →
        HasInitialTraceAtLeast x₀ R b s T v →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s stop), b ≤ v z) ∧
        (∀ z : Q, z.val ∈ spaceTimeCylinder D s stop → (b : EReal) ≤ essLiminf Q v z) ∧
        (∀ c, s < c → c < T → c ≤ stop → ∀ P : HPath D s c,
          (∀ᵐ t ∂Evolution.timeMeasure s c, IsIdentifiedSlice v P (Evolution.Time.toClosed t)) →
          ∀ t : ClosedTime s c, ∀ᵐ x ∂spatialMeasure D, b ≤ P t x)) ∧
      (∀ (L r q σ T : ℝ) (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        4 < L → 0 < r → 0 < q → 2 ≤ κ * (2 * L) ^ p.val →
        let s := q ^ (2 - p.val) * r ^ p.val
        let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (4 * L * r)) σ T
        (-(9/2 : ℝ) * s < σ) → σ < -s → s/2 < T →
        IsWeakSupersolutionWith p A Q v G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ M) →
        HasInitialTraceAtLeast (0 : Space n) (4 * L * r) (2 * q) σ T v →
        ∀ (z : Q), z.val ∈ (quantitativePhysicalBall (0 : Space n) (2 * L * r) ×ˢ Icc (-s) (s/2)) →
          ((2 * q : ℝ) : EReal) ≤ essLiminf Q v z) ∧
      (∀ (H τ S b : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
        (P : HPath (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)) τ S),
        τ < S → S < H → 0 < b → S ≤ τ + κ * b ^ (2 - p.val) * (4 : ℝ) ^ p.val →
        let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) τ H
        IsWeakSupersolutionWith p A Q u G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M) →
        HasInitialTraceAtLeast (0 : Space n) 4 b τ H u →
        (∀ᵐ t ∂Evolution.timeMeasure τ S, IsIdentifiedSlice u P (Evolution.Time.toClosed t)) →
        ∀ t : ClosedTime τ S, t.val = S → IsIdentifiedSlice u P t →
          ∀ᵐ x ∂volume.restrict (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)), b ≤ u (x,S)) ∧
      (∀ (H τ b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        0 < b → τ ≤ t₁ → t₁ < t₂ → t₂ ≤ min H (τ + κ * b ^ (2 - p.val) * (4 : ℝ) ^ p.val) →
        let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 4) τ H
        IsWeakSupersolutionWith p A Q u G →
        (∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M) →
        HasInitialTraceAtLeast (0 : Space n) 4 b τ H u →
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) ((4 : ℝ)/2)) t₁ t₂),
          b ≤ u z) := by
  obtain ⟨κProp, hκProp, hProp⟩ := exists_finitePropagationAt n hn p hp hν hΛ
  obtain ⟨κReceiver, hκReceiver, hReceiver⟩ := exists_plateau_receiver_clock n hn p hp hν hΛ
  let κ := min κProp κReceiver
  refine ⟨κ, lt_min hκProp hκReceiver, ?_⟩
  intro A _
  obtain ⟨hPlateau, hReception, hCommon, hSync, _⟩ := hReceiver A
  have clock_le {κ' b R : ℝ} (h : κ ≤ κ') (hb : 0 < b) (hR : 0 < R) :
      κ * b ^ (2 - p.val) * R ^ p.val ≤ κ' * b ^ (2 - p.val) * R ^ p.val :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hb.le _)) (Real.rpow_nonneg hR.le _)
  have stop_le {κ' b R : ℝ} (s T : ℝ) (h : κ ≤ κ') (hb : 0 < b) (hR : 0 < R) :
      min T (s + κ * b ^ (2 - p.val) * R ^ p.val) ≤
        min T (s + κ' * b ^ (2 - p.val) * R ^ p.val) :=
    min_le_min_left _ (add_le_add le_rfl (clock_le h hb hR))
  have hκP : κ ≤ κProp := min_le_left _ _
  have hκR : κ ≤ κReceiver := min_le_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x₀ R M s T u G hR hM hsT hu hBounds hTrace
    have hsub := Set.prod_mono (subset_rfl (a := quantitativePhysicalBall x₀ (R/2)))
      (Ioo_subset_Ioo (le_refl s) (stop_le s T hκP hM hR))
    exact ae_mono (Measure.restrict_mono hsub le_rfl)
      (hProp A x₀ R M s T u G hR hM hsT hu hBounds hTrace)
  · intro x₀ R b s T v G hR hb hsT Q D stop hv hBounds hTrace
    obtain ⟨hFloor, hCanonical, hPath⟩ := hPlateau x₀ R b s T v G hR hb hsT hv hBounds hTrace
    have hstop := stop_le s T hκR hb hR
    have hsub := Set.prod_mono (subset_rfl (a := D)) (Ioo_subset_Ioo (le_refl s) hstop)
    exact ⟨ae_mono (Measure.restrict_mono hsub le_rfl) hFloor,
      fun z hz => hCanonical z (hsub hz),
      fun c hsc hcT hc => hPath c hsc hcT (hc.trans hstop)⟩
  · intro L r q σ T v G hL hr hq hClock
    exact hReception L r q σ T v G hL hr hq
      (hClock.trans (mul_le_mul_of_nonneg_right hκR (Real.rpow_nonneg (by linarith) _)))
  · intro H τ S b u G P hτS hSH hb hClock
    exact hCommon H τ S b u G P hτS hSH hb
      (hClock.trans (add_le_add le_rfl (clock_le hκR hb (by norm_num))))
  · intro H τ b t₁ t₂ u G hb hτ h12 hClock
    exact hSync H τ b t₁ t₂ u G hb hτ h12 (hClock.trans (stop_le τ H hκR hb (by norm_num)))

/-- Assume finite propagation for the field, a weak subsolution with `0 ≤ u ≤ M` almost
everywhere, and zero initial traces on every smaller concentric ball. If the time interval
fits the propagation bound, `u` vanishes almost everywhere on the concentric half-radius
cylinder throughout that interval. -/
theorem Internal.ae_zero_on_full_window {n : ℕ} {p : Exponent} {A : StructureOperator n} {κ : ℝ}
    (hProp : FinitePropagationAt p A κ) {x₀ : Space n} {R M s T : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hR : 0 < R) (hM : 0 < M) (hsT : s < T)
    (hfit : T - s ≤ propagationTime p κ M R)
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G)
    (hBounds : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T),
      0 ≤ u z ∧ u z ≤ M)
    (hTrace : ∀ r, 0 < r → r < R → HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T u) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R/2)) s T), u z = 0 := by
  have hTop : T ≤ s + propagationTime p κ M R := by linarith
  simpa only [min_eq_left hTop] using hProp x₀ R M s T u G hR hM hsT hu hBounds hTrace

/-- For positive propagation constant and positive height a, choose an exterior radius c > R so that
the propagation time at radius c - R strictly exceeds the requested interval length. -/
theorem exists_exterior_radius {p : Exponent} {κ a s S R : ℝ}
    (hκ : 0 < κ) (ha : 0 < a) (hsS : s < S) :
    ∃ c : ℝ, R < c ∧ S - s < κ * a ^ (2 - p.val) * (c - R) ^ p.val := by
  let C := κ * a ^ (2 - p.val)
  have hC : 0 < C := mul_pos hκ (Real.rpow_pos_of_pos ha _)
  let d := (((S - s) + 1) / C) ^ (1 / p.val)
  have hbase : 0 < ((S - s) + 1) / C := div_pos (by linarith) hC
  have hd : 0 < d := Real.rpow_pos_of_pos hbase _
  refine ⟨R + d, lt_add_of_pos_right _ hd, ?_⟩
  have hpow : d ^ p.val = ((S - s) + 1) / C := by
    dsimp only [d]
    rw [← Real.rpow_mul hbase.le, one_div, inv_mul_cancel₀ p.pos.ne', Real.rpow_one]
  rw [add_sub_cancel_left, ← show C = κ * a ^ (2 - p.val) from rfl, hpow]
  rw [mul_div_cancel₀ _ hC.ne']
  linarith

section Exterior

variable {n : ℕ} {s T : ℝ}

/-- The spatial exterior for the support application in `sec:coefficient-wiener` (forthcoming
revision of arXiv:2610.26466). -/
def exterior (R : ℝ) : Set (Space n) := {x | R < spatialLength x}

/-- The source-free exterior in `sec:coefficient-wiener` (forthcoming revision of arXiv:2610.26466)
is open. -/
private theorem isOpen_exterior (R : ℝ) : IsOpen (exterior (n := n) R) := by
  have hc : Continuous (spatialLength (n := n)) := by
    rw [show spatialLength (n := n) = (fun x => ‖HilbertVec.ofVecL n x‖) from
      funext (fun x => Analysis.spatialLength_eq_norm x)]
    exact (HilbertVec.ofVecL n).continuous.norm
  exact isOpen_lt continuous_const hc

/-- The source-free balls used in `sec:coefficient-wiener` (forthcoming revision of arXiv:2610.26466). -/
private theorem outerBall_subset_exterior {R d : ℝ} {y : Space n} (hy : y ∈ exterior (R + d)) :
    quantitativePhysicalBall y d ⊆ exterior R := by
  intro x hx
  have h := Regularity.LocalEnergy.Singular.mass_spatialLength_add_le (y - x) x
  rw [sub_add_cancel] at h
  have hsym : spatialLength (y - x) = spatialLength (x - y) := by
    rw [← neg_sub x y]
    simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_neg, norm_neg]
  rw [hsym] at h
  change spatialLength (x-y) < d at hx
  change R+d < spatialLength y at hy
  change R < spatialLength x
  linarith

/-- Countable localization of an a.e. statement on the exterior cylinders (forthcoming revision of
arXiv:2610.26466, `sec:coefficient-wiener`). -/
private theorem ae_on_exterior_of_ae_on_balls {R d : ℝ} (hd : 0 < d)
    {P : Space n × ℝ → Prop}
    (h : ∀ y ∈ exterior (R+d),
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall y (d/2)) s T), P z) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior (R+d)) s T), P z := by
  let B : exterior (n := n) (R+d) → Set (Space n) :=
    fun y => quantitativePhysicalBall y.val (d/2)
  have hc : exterior (n := n) (R+d) ⊆ ⋃ y, B y := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
    change spatialLength (x - x) < d/2
    simpa [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply] using (half_pos hd)
  obtain ⟨r, hr, hcov⟩ := (HereditarilyLindelofSpace.isLindelof (exterior (n := n) (R+d))).elim_countable_subcover
    B (fun y => FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y.val _) hc
  let : Countable r := hr.to_subtype
  let Q : r → Set (Space n × ℝ) := fun y => spaceTimeCylinder (B y.val) s T
  have hsub : spaceTimeCylinder (exterior (n := n) (R+d)) s T ⊆ ⋃ y, Q y := by
    rintro ⟨x,t⟩ hx
    obtain ⟨y, hy, hxB⟩ := mem_iUnion₂.mp (hcov hx.1)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, ⟨hxB,hx.2⟩⟩
  apply ae_mono (Measure.restrict_mono hsub le_rfl)
  rw [ae_restrict_iUnion_eq]
  exact Filter.eventually_iSup.mpr (fun (y : r) => h y.val.val y.val.property)

/-- Assume finite propagation for the field, an exterior weak subsolution with 0 ≤ u ≤ a almost
everywhere, and zero initial traces on the smaller balls about exterior centers. If the time
interval fits the propagation bound at the specified radius and height, the solution vanishes
almost everywhere beyond R + d over that interval. -/
theorem Internal.exterior_zeros_of_propagation {p : Exponent} {A : StructureOperator n} {κ R a d : ℝ}
    (hProp : FinitePropagationAt p A κ)
    (hsT : s < T) (ha : 0 < a) (hd : 0 < d)
    (hClock : T - s ≤ propagationTime p κ a d)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hWeak : IsWeakSubsolutionWith p A (spaceTimeCylinder (exterior R) s T) u G)
    (hBound : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior R) s T),
      0 ≤ u z ∧ u z ≤ a)
    (hTrace : ∀ y ∈ exterior (R+d), ∀ r, 0 < r → r < d →
      HasZeroInitialTrace (quantitativePhysicalBall y r) s T u) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior (R+d)) s T), u z = 0 := by
  apply ae_on_exterior_of_ae_on_balls hd
  intro y hy
  have hsub := Set.prod_mono (outerBall_subset_exterior hy) (Subset.rfl : Ioo s T ⊆ Ioo s T)
  exact Internal.ae_zero_on_full_window hProp hd ha hsT hClock
    (hWeak.restrict ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y d).prod isOpen_Ioo) hsub)
    (ae_mono (Measure.restrict_mono hsub le_rfl) hBound) (hTrace y hy)

end Exterior

/-- Useful separately from the analytic iteration: a common exceptional
subset of a finite cylinder has measure zero when contained in every set
of an extinguishing recurrence. No measurability of the low sets is needed. (`eq:weak-harnack`) -/
theorem Internal.recurrence_exception_null {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {E : Set X} (F : ℕ → Set X) (hEF : ∀ j, E ⊆ F j)
    {N C B : ℝ} (hN : 0 < N) (hC : 0 < C) (hB : 1 < B)
    (hRec : ∀ j, (μ (F (j+1))).toReal ≤ C * B^j * ((μ (F j)).toReal)^(1+1/N))
    (hSmall : (μ (F 0)).toReal ≤ C^(-N) * B^(-(N^2))) :
    μ E = 0 := by
  have hLim := (Regularity.Internal.nonlinear_iteration_threshold N C B hN hC hB
    (fun j => (μ (F j)).toReal) (fun _ => ENNReal.toReal_nonneg) hRec hSmall).2
  have hZero : (μ E).toReal ≤ 0 := ge_of_tendsto hLim
    (Eventually.of_forall fun j => ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hEF j)))
  exact ((ENNReal.toReal_eq_zero_iff (μ E)).mp (le_antisymm hZero ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top μ _)


open FunctionSpaces

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak.Renormalized (nonlinearGradient memLp_testSpatialGradient_C1)

/-- Passage through the smooth levels for the reflected subsolution in
`lem:persistence`. Coercivity is used on the original gradient and flux. -/
private theorem integral_positivePart_nonpos {n : ℕ} (_hn : 2 ≤ n) {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c e : ℝ} (hae : a < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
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
    (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo a e))))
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
  have hFm := (memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub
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
    exact mul_nonneg (mul_nonneg (hφ0 _) ((hNₘ j).deriv_nonneg))
      ((mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hz (G z)))
  have hsign (j : ℕ) : -(∫ z, J j (u z) * dₜφ z ∂μ) + ∫ z, S j z ∂μ ≤ 0 := by
    have h := Internal.renormalized_sub_nonpos_of_bounded_multiplier ho hb le_rfl hae hec (ν := ν) (Λ := Λ)
      hu hE hφ1 hcφ hsφ hφ0 (hN j) (hJ j) (hder j) (hN0 j) (hN1 j) (hNder j)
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
    · exact fun j => (Internal.integral_smoothTransition_bounds (hepos j) r).2.2
    · exact fun j => (Internal.integral_smoothTransition_bounds (hepos j) r).2.1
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
      have hJ0 : 0 ≤ J j (u z) := (Internal.integral_smoothTransition_bounds (hepos j) (u z)).1
      rw [norm_mul, Real.norm_of_nonneg hJ0]
      exact mul_le_mul_of_nonneg_right
        ((Internal.integral_smoothTransition_bounds (hepos j) (u z)).2.1.trans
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

/-- The reflected deficit is a subsolution with its masked gradient,
on the raw carrier of `eq:weak-harnack`. -/
private theorem deficit_isWeakSubsolutionWith_all_exponents {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D₀ : Set (Space n)} (hD : IsOpen D₀) {s T : ℝ} (hsT : s < T)
    {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : IsWeakSupersolutionWith p A (spaceTimeCylinder D₀ s T) v G) (b : ℝ) :
    IsWeakSubsolutionWith p A (spaceTimeCylinder D₀ s T) (deficit b v) (deficitGradient b v G) := by
  let Q := spaceTimeCylinder D₀ s T
  have hd := deficit_weakData p (ν := ν) (Λ := Λ) A hv.1 b
  refine ⟨hd, ?_⟩
  · intro φ hφ0
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    obtain ⟨D, ho, hcD, hDQ, a, e, hsa, hae, heT, hsφ⟩ :=
      Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hsT
        φ.property.2.1.isCompact φ.property.2.2
    let c := (e + T) / 2
    have hec : e < c := by dsimp [c]; linarith
    have hcT : c < T := by dsimp [c]; linarith
    have hinc : closure D ×ˢ Icc a c ⊆ Q := by
      intro z hz
      exact ⟨hDQ hz.1, hsa.trans_le hz.2.1, hz.2.2.trans_lt hcT⟩
    let f := fun z => b - v z
    have hu : IsWeakSubsolutionWith p A Q f (-G) := by
      simpa only [neg_zero] using hv.const_sub (ν := ν) (Λ := Λ) b
    have hE := hu.1.rawEnergy.2.2 D ho hcD a c (hae.trans hec) hinc
    have hsub : spaceTimeCylinder D a c ⊆ Q :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hinc
    have h := integral_positivePart_nonpos hn ho (hcD.isBounded.subset subset_closure)
      hae hec (ν := ν) (Λ := Λ) (hu.restrict (ho.prod isOpen_Ioo) hsub) hE
      φ.property.1 φ.property.2.1 hsφ hφ0
    have heq : (fun z => if 0 < f z then (-G) z else 0) = deficitGradient b v G := by
      funext z
      simp only [f, sub_pos, deficitGradient, Pi.neg_apply]
    rw [heq] at h
    change (∫ z, weakIntegrand A (deficit b v) (deficitGradient b v G) φ.val z
      ∂cylinderMeasure D a e) ≤ 0 at h
    rw [show cylinderMeasure D a e = volume.restrict (spaceTimeCylinder D a e)
      from Measure.prod_restrict D (Ioo a e)] at h
    let ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a e) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hsφ⟩
    exact (integral_weakIntegrand_of_subset (u := deficit b v) (G := deficitGradient b v G)
      (A := A) ((Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hec.le)).trans hsub) ψ) ▸ h

/-- The reflected deficit subsolution for `lem:persistence` and its
degenerate propagation consumer. -/
theorem deficit_isWeakSubsolutionWith {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    (_hp : 2 < p.val) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D₀ : Set (Space n)} (hD : IsOpen D₀) {s T : ℝ} (hsT : s < T)
    {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hv : IsWeakSupersolutionWith p A (spaceTimeCylinder D₀ s T) v G) (b : ℝ) :
    IsWeakSubsolutionWith p A (spaceTimeCylinder D₀ s T) (deficit b v) (deficitGradient b v G) :=
  deficit_isWeakSubsolutionWith_all_exponents hn (ν := ν) (Λ := Λ) hD hsT hv b

open Equation.Internal.LocalEnergy.Weak (cappedEnergyTimeWindow
  cappedEnergyTimeWindow_admissible cappedEnergyTimeWindow_contDiff) in
/-- The scalar distribution inequality in `eq:weak-harnack` gives the
energy comparison at every pair from one full-measure set of times. -/
private theorem exists_energy_endpoints_of_distribution {a c : ℝ} (hac : a < c)
    {E F : ℝ → ℝ} (hE : IntegrableOn E (Ioo a c)) (hF : IntegrableOn F (Ioo a c))
    (hweak : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∀ r, 0 ≤ θ r) → (∫ r in Ioo a c, F r * θ r) ≤ ∫ r in Ioo a c, E r * deriv θ r) :
    ∃ good : Set ℝ, (∀ᵐ r ∂volume.restrict (Ioo a c), r ∈ good) ∧
      ∀ s t, s ∈ good → t ∈ good → a < s → s < t → t < c →
        E t + (∫ r in Ioo s t, F r) ≤ E s := by
  let P := fun t => ∫ r in a..t, F r
  let W := fun t => E t + P t
  let Z := (Ioo a c).indicator W
  have hFi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).mpr hF
  have hPc : ContinuousOn P (Icc a c) := by
    simpa only [uIcc_of_le hac.le] using intervalIntegral.continuousOn_primitive_interval' hFi left_mem_uIcc
  have hPi : IntegrableOn P (Ioo a c) := hPc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hWi : IntegrableOn W (Ioo a c) := hE.add hPi
  have hZi : Integrable Z volume := (integrable_indicator_iff measurableSet_Ioo).mpr hWi
  have hgood := Regularity.Internal.LocalEnergy.Degenerate.ae_one_sided_averaged_norm_traces Z
    hZi.locallyIntegrable
  let good := {r : ℝ |
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ v in Ioo 0 h, ‖Z (r+v)-Z r‖ₑ)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ v in Ioo 0 h, ‖Z (r-v)-Z r‖ₑ)
      (𝓝[>] 0) (𝓝 0)}
  have hg : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ good := hgood
  refine ⟨good, ae_mono Measure.restrict_le_self hg, ?_⟩
  intro s t hs ht has hst htc
  have hR : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ v in Ioo 0 h, ENNReal.ofReal |W (s+v)-W s|) (𝓝[>] 0) (𝓝 0) := by
    apply hs.1.congr'
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (hst.trans htc))).filter_mono nhdsWithin_le_nhds] with h hh
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 h) measurableSet_Ioo] with v hv
    have hsv : s + v ∈ Ioo a c := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [show Z (s+v) = W (s+v) from indicator_of_mem hsv _,
      show Z s = W s from indicator_of_mem (show s ∈ Ioo a c from ⟨has, hst.trans htc⟩) _, Real.enorm_eq_ofReal_abs]
  have hL : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ v in Ioo 0 h, ENNReal.ofReal |W (t-v)-W t|) (𝓝[>] 0) (𝓝 0) := by
    apply ht.2.congr'
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (has.trans hst))).filter_mono nhdsWithin_le_nhds] with h hh
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 h) measurableSet_Ioo] with v hv
    have htv : t - v ∈ Ioo a c := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [show Z (t-v) = W (t-v) from indicator_of_mem htv _,
      show Z t = W t from indicator_of_mem (show t ∈ Ioo a c from ⟨has.trans hst, htc⟩) _, Real.enorm_eq_ofReal_abs]
  have hST : Ioo s t ⊆ Ioo a c := Ioo_subset_Ioo has.le htc.le
  have hmono := Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows
    (E := 0) hst W (hWi.mono_set hST) hR hL ?_
  · have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le has.le).mpr
        (hF.mono_set (Ioo_subset_Ioo_right (hst.trans htc).le)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr (hF.mono_set hST))
    have hP : P s + (∫ r in Ioo s t, F r) = P t := by
      change (∫ r in a..s, F r) + (∫ r in Ioo s t, F r) = ∫ r in a..t, F r
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le]
      exact hadd
    dsimp only [W] at hmono
    linarith only [hmono, hP]
  · intro ε hε hfit
    let θ := cappedEnergyTimeWindow s (t-2*ε) ε
    have hθ : ContDiff ℝ ∞ θ := cappedEnergyTimeWindow_contDiff _ _ _
    obtain ⟨_, hcθ, hsθ, hθb⟩ := cappedEnergyTimeWindow_admissible hε
      (show s+ε ≤ t-2*ε by linarith) (show t-2*ε+ε < t by linarith)
    have h := hweak hθ hcθ (hsθ.trans hST) (fun u => (hθb u).1)
    have hp := Regularity.Internal.LocalEnergy.Power.integral_primitive_mul_deriv
      hac hF hθ (hsθ.trans hST)
    have hdθ : MemLp (deriv θ) ⊤ (volume.restrict (Ioo a c)) :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have heq : (∫ r in Ioo a c, W r * deriv θ r) =
        (∫ r in Ioo a c, E r * deriv θ r) + (∫ r in Ioo a c, P r * deriv θ r) := by
      simp only [W, add_mul]
      exact integral_add (hE.mul_of_top_left hdθ) (hPi.mul_of_top_left hdθ)
    rw [add_zero, Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization
      W θ hsθ (hsθ.trans hST), heq, hp]
    linarith only [h]

open Equation.Internal.LocalEnergy.Weak.Trace (productTest tsupport_productTest
  hasCompactSupport_productTest) in
open FunctionSpaces.Internal.LocalEnergy.Spatial in
/-- The bounded quadratic test for `eq:weak-harnack` integrated against a
temporal test, with the actual same-gradient coefficient flux. -/
private theorem exists_good_bounded_square_energy {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} (hac : a < c) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z ∧ u z ≤ M)
    (q : Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) :
    ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
      ∀ s t, s ∈ good → t ∈ good → a < s → s < t → t < c →
      MemLp (fun x => u (x,s)) 2 (volume.restrict D) ∧
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (1/2 : ℝ) * q x * (u (x,t))^2) +
        (∫ z, inner ℝ (A z (G z)) (q z.1 • G z + u z • smoothSpatialGradient q z.1)
          ∂cylinderMeasure D s t) ≤
      ∫ x in D, (1/2 : ℝ) * q x * (u (x,s))^2 := by
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo a c)
  let μ := cylinderMeasure D a c
  let E := fun z : Space n × ℝ => (1/2 : ℝ) * q z.1 * (u z)^2
  let F := fun z : Space n × ℝ =>
    inner ℝ (A z (G z)) (q z.1 • G z + u z • smoothSpatialGradient q z.1)
  let E₁ := fun t => ∫ x, E (x,t) ∂μx
  let F₁ := fun t => ∫ x, F (x,t) ∂μx
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hu2 : MemLp u 2 μ := MemLp.of_bound hE.value_memLp.aestronglyMeasurable M
    (hB.mono fun z hz => by simpa only [Real.norm_of_nonneg hz.1] using hz.2)
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ μx).comp_fst μt
  have hEi : Integrable E μ := by
    have hs : Integrable (fun z => u z * u z) μ := hu2.integrable_mul hu2
    exact ((hs.mul_of_top_left hqtop).const_mul (1/2)).congr
      (Eventually.of_forall fun z => by simp only [E, Pi.mul_apply]; ring)
  have hdqtop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ μx).comp_fst μt
  have hFi : Integrable F μ := Analysis.Internal.integrable_dual_inner p
    (Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp)
    ((hqtop.smul hE.gradient_memLp).add (MemLp.smul (p := p.q) (q := ⊤) (r := p.q)
      hE.value_memLp hdqtop))
  have hw {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo a c) (hθ0 : ∀ r, 0 ≤ θ r) :
      (∫ r in Ioo a c, F₁ r * θ r) ≤ ∫ r in Ioo a c, E₁ r * deriv θ r := by
    have hθe : ∃ e ∈ Ioo a c, tsupport θ ⊆ Ioo a e := by
      by_cases h : (tsupport θ).Nonempty
      · obtain ⟨b, hb', hbmax⟩ := hcθ.isCompact.exists_isGreatest h
        have hbc := hsθ hb'
        refine ⟨(b+c)/2, ⟨by linarith [hbc.1, hbc.2], by linarith [hbc.2]⟩, ?_⟩
        intro r hr
        exact ⟨(hsθ hr).1, by linarith [hbmax hr, hbc.2]⟩
      · exact ⟨(a+c)/2, ⟨by linarith, by linarith⟩, by rw [Set.not_nonempty_iff_eq_empty.mp h]; exact empty_subset _⟩
    obtain ⟨e, he, hsθe⟩ := hθe
    let φ := productTest q θ
    have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
    have hφ : ContDiff ℝ 1 φ := (hq.comp contDiff_fst).mul (hθ₁.comp contDiff_snd)
    have hcφ : HasCompactSupport φ := hasCompactSupport_productTest hcq hcθ
    have hsφ : tsupport φ ⊆ spaceTimeCylinder D a e :=
      tsupport_productTest.trans (Set.prod_mono hsq hsθe)
    have hsign := Internal.quadratic_sub_nonpos (ν := ν) (Λ := Λ) hn ho hb le_rfl he.1 he.2
      hu hE hM hB hφ hcφ hsφ (fun z => mul_nonneg (hq0 z.1) (hθ0 z.2))
    have htd (z : Space n × ℝ) : testTimeDerivative φ z = q z.1 * deriv θ z.2 := by
      have h := (hφ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
        (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2))
      change HasDerivAt (fun t => q z.1 * θ t) _ _ at h
      exact h.unique (((hθ₁.differentiable (by simp) z.2).hasDerivAt).const_mul _)
    have hsd (z : Space n × ℝ) : testSpatialGradient φ z =
        θ z.2 • smoothSpatialGradient q z.1 := by
      apply PiLp.ext
      intro i
      rw [PiLp.smul_apply, smul_eq_mul]
      change fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i, 0) =
        θ z.2 * fderiv ℝ q z.1 (FunctionSpaces.Internal.basisVec i)
      rw [← Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
        (hφ.differentiable (by simp)) z.1 z.2]
      rw [show (fun x => φ (x,z.2)) = fun x => θ z.2 * q x from
        funext fun x => mul_comm (q x) (θ z.2)]
      rw [((hq.differentiable (by simp) z.1).hasFDerivAt.const_mul _).fderiv]
      rfl
    have hTeq : (fun z => (u z)^2/2 * testTimeDerivative φ z) = fun z => E z * deriv θ z.2 := by
      funext z
      rw [htd]
      dsimp only [E]
      ring
    have hFeq : (fun z => inner ℝ (A z (G z)) (φ z • G z + u z • testSpatialGradient φ z)) =
        fun z => F z * θ z.2 := by
      funext z
      rw [hsd]
      have heq : φ z • G z + u z • (θ z.2 • smoothSpatialGradient q z.1) =
          θ z.2 • (q z.1 • G z + u z • smoothSpatialGradient q z.1) := by
        dsimp only [φ, productTest]
        simp only [smul_add, smul_smul, mul_comm]
      rw [heq, real_inner_smul_right, mul_comm]
    rw [hTeq, hFeq] at hsign
    have hθm : MemLp (fun z : Space n × ℝ => θ z.2) ⊤ μ :=
      (hθ.continuous.memLp_of_hasCompactSupport hcθ : MemLp θ ⊤ μt).comp_snd μx
    have hdθm : MemLp (fun z : Space n × ℝ => deriv θ z.2) ⊤ μ :=
      ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv :
        MemLp (deriv θ) ⊤ μt).comp_snd μx
    have hθi : Integrable (fun z => F z * θ z.2) (μx.prod μt) := hFi.mul_of_top_left hθm
    have hdθi : Integrable (fun z => E z * deriv θ z.2) (μx.prod μt) := hEi.mul_of_top_left hdθm
    have hl (g : Space n × ℝ → ℝ) (ψ : ℝ → ℝ) (hψ : Function.support ψ ⊆ Ioo a e) :
        (∫ z, g z * ψ z.2 ∂cylinderMeasure D a e) = ∫ z, g z * ψ z.2 ∂μ := by
      have heq : cylinderMeasure D a e = μ.restrict (univ ×ˢ Ioo a e) := by
        change μx.prod (volume.restrict (Ioo a e)) = (μx.prod μt).restrict (univ ×ˢ Ioo a e)
        rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo_right he.2.le)]
      rw [heq]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [Function.notMem_support.mp (fun h => hz ⟨mem_univ _, hψ h⟩), mul_zero]
    rw [hl E (deriv θ) ((subset_tsupport _).trans (tsupport_deriv_subset.trans hsθe)),
      hl F θ ((subset_tsupport _).trans hsθe)] at hsign
    change -(∫ z, E z * deriv θ z.2 ∂μx.prod μt) +
      (∫ z, F z * θ z.2 ∂μx.prod μt) ≤ 0 at hsign
    rw [integral_prod_symm _ hdθi, integral_prod_symm _ hθi] at hsign
    simp_rw [integral_mul_const] at hsign
    exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg, add_comm] using hsign)
  obtain ⟨good, hgood, hbound⟩ := exists_energy_endpoints_of_distribution hac
    hEi.integral_prod_right hFi.integral_prod_right hw
  refine ⟨{t | t ∈ good ∧ MemLp (fun x => u (x,t)) 2 μx}, ?_, ?_⟩
  · let two : Exponent := ⟨2, by norm_num⟩
    have htwo : two.q = 2 := by norm_num [two, Exponent.q]
    have hsub : MemLp u two.q (μx.prod μt) := by
      rw [htwo]
      exact hu2
    simpa only [mem_ofPred_eq, htwo] using hgood.and (Analysis.Internal.ae_memLp_sections two hsub)
  · intro s t hs ht has hst htc
    refine ⟨hs.2, ht.2, ?_⟩
    have hsub : cylinderMeasure D s t ≤ μ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has.le htc.le) le_rfl)
    change E₁ t + (∫ z, F z ∂μx.prod (volume.restrict (Ioo s t))) ≤ E₁ s
    rw [integral_prod_symm _ (hFi.mono_measure hsub)]
    exact hbound s t hs.1 ht.1 has hst htc

open FunctionSpaces.Internal.LocalEnergy.Spatial in
/-- Young absorption in the interior square estimate of `lem:persistence`,
with the coercivity and growth constants fixed before the coefficient field. -/
private theorem exists_bounded_weighted_energy_absorption (p : Exponent) {ν Λ : ℝ}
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
      ENNReal.ofReal X + weightedGradientMoment p D a t η G ≤
        ENNReal.ofReal C * (ENNReal.ofReal Y + cutoffError p D a t ⟨η, hη⟩ u) := by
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
  have hgm : weightedGradientMoment p D a t η G = ENNReal.ofReal (∫ z, g z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    unfold weightedGradientMoment
    rw [← hμ]
    apply lintegral_congr
    intro z
    change _ = ENNReal.ofReal (η z.1 ^ p.val * ‖G z‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hη01 z.1).1 _),
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 z.1).1 p.pos.le, Real.enorm_eq_ofReal (hη01 z.1).1,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
  have hem : cutoffError p D a t ⟨η, hη⟩ u = ENNReal.ofReal (∫ z, e z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hei (Eventually.of_forall he0)]
    unfold cutoffError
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

/-- The buffered cutoff estimate for `lem:persistence`, with one common
full-measure set for the lower and upper endpoints. -/
private theorem exists_bounded_interiorEnergyAt (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (D : Set (Space n)) (a c : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ) (M : ℝ),
        IsOpen D → Bornology.IsBounded D → a < c →
        IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G →
        Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), 0 ≤ u z ∧ u z ≤ M) →
        (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
          ∀ a' t, a' ∈ good → t ∈ good → a < a' → a' < t → t < c →
            weightedSliceMoment p D η u t + weightedGradientMoment p D a' t η G ≤
              ENNReal.ofReal C * (weightedSliceMoment p D η u a' + cutoffError p D a' t ⟨η, hη⟩ u) := by
  obtain ⟨C, hC, hAbsorb⟩ := exists_bounded_weighted_energy_absorption p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ D a c u G η M ho hb hac hu hE hB hη hcη hsη hη01
  let q := fun x => η x ^ p.val
  obtain ⟨hq, hcq, hqs, hdq⟩ := cutoff_rpow p.one_lt.le hη hcη
  have hq0 (x : Space n) : 0 ≤ q x := Real.rpow_nonneg (hη01 x).1 _
  have hq1 (x : Space n) : q x ≤ 1 := Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le
  have hB' : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z ∧ u z ≤ M := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hB
  obtain ⟨good, hgood, hest⟩ :=
    exists_good_bounded_square_energy hn ho hb hac (ν := ν) (Λ := Λ) hu hE (le_max_right M 0)
      (hB'.mono fun _ hz => ⟨hz.1, hz.2.trans (le_max_left M 0)⟩) q hq hcq
      (hqs.trans hsη) hq0
  refine ⟨good, hgood, ?_⟩
  intro a' t ha' ht' ha hat ht
  obtain ⟨ha2, ht2, hab⟩ := hest a' t ha' ht' ha hat ht
  let X (t : ℝ) := ∫ x in D, q x * (u (x,t))^2
  have hX0 (t : ℝ) : 0 ≤ X t := integral_nonneg fun x => mul_nonneg (hq0 x) (sq_nonneg _)
  have heq (b : ℝ) (hb : MemLp (fun x => u (x,b)) 2 (volume.restrict D)) :
      weightedSliceMoment p D η u b = ENNReal.ofReal (X b) := by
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

/-- Structural energy on one common set of admissible slices for the
lower deficit in `eq:weak-harnack`. The two terms use the actual cutoff
and the same masked gradient as the weak sign. -/
theorem Internal.exists_deficit_energy (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (s t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < t →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      ∃ good : Set ℝ, (∀ᵐ t' ∂volume.restrict (Ioo s t), t' ∈ good) ∧
        ∀ a' t', a' ∈ good → t' ∈ good → s < a' → a' < t' → t' < t →
          weightedSliceMoment p D η (deficit k u) t' +
            weightedGradientMoment p D a' t' η (deficitGradient k u G) ≤
          ENNReal.ofReal C * (weightedSliceMoment p D η (deficit k u) a' +
            cutoffError p D a' t' ⟨η, hη⟩ (deficit k u)) := by
  obtain ⟨C, hC, hEnergy⟩ := exists_bounded_interiorEnergyAt n hn p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ D s t k M u G η hD hb hst hu hE hfloor hη hcη hsη hηb hM
  have hw := deficit_isWeakSubsolutionWith_all_exponents hn (ν := ν) (Λ := Λ) hD hst hu k
  have hwBounds : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t),
      0 ≤ deficit k u z ∧ deficit k u z ≤ M := by
    filter_upwards [hfloor] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith) hM⟩
  have hDef := HasEnergyOn.Internal.neg_value_gradient
    (HasEnergyOn.Internal.min_const hD hb hE k)
  have he := HasEnergyOn.Internal.add_const_bounded hb hDef k
  have hval : (fun z => (-(fun y => min (u y) k)) z + k) = deficit k u := by
    funext z
    dsimp [deficit]
    rcases le_total (u z) k with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      ring
  have hgrad : (fun z => -(if u z < k then G z else 0)) = deficitGradient k u G := by
    funext z
    by_cases h : u z < k <;> simp [deficitGradient, h]
  simp only [Pi.neg_apply] at hval
  rw [hval, hgrad] at he
  exact hEnergy A D s t _ _ η M hD hb hst hw he
    hwBounds hη hcη hsη hηb

/-- Past time collar for the structural lower-truncation estimate of
`eq:weak-harnack`. Averaging over the admissible bottom times allows the
same spatial cutoff to be used on the entire later open window. -/
theorem Internal.exists_deficit_energy_after (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (s c t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < c → c < t →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      essSup (weightedSliceMoment p D η (deficit k u)) (volume.restrict (Ioo c t)) +
        weightedGradientMoment p D c t η (deficitGradient k u G) ≤
        ENNReal.ofReal C *
          ((ENNReal.ofReal (c-s))⁻¹ *
            (∫⁻ a in Ioo s c, weightedSliceMoment p D η (deficit k u) a) +
            cutoffError p D s t ⟨η, hη⟩ (deficit k u)) := by
  obtain ⟨C, hC, hEnergy⟩ := Internal.exists_deficit_energy n hn p hν hΛ
  refine ⟨2*C, mul_pos (by norm_num) hC, ?_⟩
  intro A _ D s c t k M u G η hD hb hsc hct hu hE hfloor hη hcη hsη hη01 hM
  obtain ⟨good, hg, hineq⟩ := hEnergy A D s t k M u G η hD hb
    (hsc.trans hct) hu hE hfloor hη hcη hsη hη01 hM
  let m := weightedSliceMoment p D η (deficit k u)
  let W := cutoffError p D s t ⟨η, hη⟩ (deficit k u)
  let H := ENNReal.ofReal (c-s)
  let b := H⁻¹ * (∫⁻ a in Ioo s c, m a) + W
  let L := ENNReal.ofReal C * b
  let g := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖deficitGradient k u G z‖ₑ ^ p.val
  let μx := spatialMeasure D
  let μa := volume.restrict (Ioo s c)
  have hH₁ : H ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsc)).ne'
  have hH₂ : H ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμa : μa univ = H := by simp only [μa, Measure.restrict_apply_univ, Real.volume_Ioo, H]
  have hm : AEMeasurable m μa := by
    have huM := hE.value_memLp.aestronglyMeasurable.mono_measure
      (show μx.prod μa ≤ cylinderMeasure D s t from
        Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hct.le) le_rfl))
    have hw : AEStronglyMeasurable (deficit k u) (μx.prod μa) :=
      ((continuous_const.sub continuous_id).max continuous_const :
        Continuous (fun x : ℝ => max (k-x) 0)).comp_aestronglyMeasurable huM
    have hm' : AEMeasurable
        (fun z : Space n × ℝ => ‖deficit k u z‖ₑ ^ (2 : ℝ) * ‖η z.1‖ₑ ^ p.val)
        (μx.prod μa) := (hw.enorm.pow_const _).mul
          ((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    exact hm'.lintegral_prod_left'
  have hg₁ := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hct.le) hg
  have hg₂ := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hsc.le) hg
  have hlocal (τ : ℝ) (hτ : τ ∈ Ioo c t) (hτg : τ ∈ good) :
      m τ + (∫⁻ z in spaceTimeCylinder D c τ, g z) ≤ L := by
    let x := m τ + ∫⁻ z in spaceTimeCylinder D c τ, g z
    have hright : ∀ᵐ a ∂μa, x ≤ ENNReal.ofReal C * (m a + W) := by
      filter_upwards [hg₁, ae_restrict_mem (μ := volume) (s := Ioo s c) measurableSet_Ioo]
        with a ha ha'
      have h := hineq a τ ha hτg ha'.1 (ha'.2.trans hτ.1) hτ.2
      have h₁ : weightedGradientMoment p D c τ η (deficitGradient k u G) ≤
          weightedGradientMoment p D a τ η (deficitGradient k u G) :=
        lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left ha'.2.le))
      have h₂ : cutoffError p D a τ ⟨η, hη⟩ (deficit k u) ≤ W :=
        lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo ha'.1.le hτ.2.le))
      exact (add_le_add_right h₁ _).trans (h.trans (mul_le_mul' le_rfl (add_le_add_right h₂ _)))
    have hh := lintegral_mono_ae hright
    have hm' : AEMeasurable (fun a => m a + W) μa := hm.add aemeasurable_const
    rw [lintegral_const, hμa, lintegral_const_mul'' _ hm',
      lintegral_add_left' hm, lintegral_const, hμa] at hh
    calc
      x = H⁻¹ * (x * H) := by rw [mul_comm x H, ← mul_assoc, ENNReal.inv_mul_cancel hH₁ hH₂, one_mul]
      _ ≤ H⁻¹ * (ENNReal.ofReal C * ((∫⁻ a in Ioo s c, m a) + W * H)) :=
        mul_le_mul' le_rfl hh
      _ = L := by
        dsimp only [L, b, μa] at *
        rw [mul_left_comm, mul_add, mul_comm W H, ← mul_assoc,
          ENNReal.inv_mul_cancel hH₁ hH₂, one_mul]
  have hs : essSup m (volume.restrict (Ioo c t)) ≤ L := by
    apply essSup_le_of_ae_le L
    filter_upwards [hg₂, ae_restrict_mem (μ := volume) (s := Ioo c t) measurableSet_Ioo]
      with τ hτg hτ
    exact le_self_add.trans (hlocal τ hτ hτg)
  have hprefix (d : ℝ) (hd : d < t) : (∫⁻ z in spaceTimeCylinder D c d, g z) ≤ L := by
    have hpos : volume (Ioo (max c d) t) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hct hd))).ne'
    have hgood := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (le_max_left c d)) hg₂
    let : NeBot (ae (volume.restrict (Ioo (max c d) t))) :=
      ae_neBot.2 (by simpa [Measure.restrict_eq_zero] using hpos)
    obtain ⟨τ, hτg, hτ⟩ :=
      (hgood.and (ae_restrict_mem (μ := volume) (s := Ioo (max c d) t) measurableSet_Ioo)).exists
    exact (lintegral_mono_set (Set.prod_mono subset_rfl
      (Ioo_subset_Ioo_right ((le_max_right c d).trans hτ.1.le)))).trans
        (le_add_self.trans (hlocal τ ⟨(le_max_left c d).trans_lt hτ.1, hτ.2⟩ hτg))
  have hgrad : (∫⁻ z in spaceTimeCylinder D c t, g z) ≤ L := by
    let q (j : ℕ) := t - 1 / ((j : ℝ) + 1)
    have hq : Tendsto q atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hq' (j : ℕ) : q j < t := sub_lt_self _ (by positivity)
    have hmon : Monotone q := fun i j hij =>
      sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) _
    have he : (⋃ j, spaceTimeCylinder D c (q j)) = spaceTimeCylinder D c t := by
      ext z
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        exact ⟨hj.1, hj.2.1, hj.2.2.trans (hq' j)⟩
      · intro hz
        obtain ⟨j, hj⟩ := (hq.eventually (lt_mem_nhds hz.2.2)).exists
        exact mem_iUnion.mpr ⟨j, hz.1, hz.2.1, hj⟩
    have hdir : Directed (· ⊆ ·) (fun j => spaceTimeCylinder D c (q j)) :=
      fun i j => ⟨max i j,
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hmon (le_max_left i j))),
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hmon (le_max_right i j)))⟩
    rw [← he, setLIntegral_iUnion_of_directed g hdir]
    exact iSup_le (fun j => hprefix _ (hq' j))
  change essSup m (volume.restrict (Ioo c t)) + (∫⁻ z in spaceTimeCylinder D c t, g z) ≤
    ENNReal.ofReal (2*C) * b
  calc
    _ ≤ L + L := add_le_add hs hgrad
    _ = _ := by
      dsimp only [L]
      rw [← add_mul, ← ENNReal.ofReal_add hC.le hC.le, two_mul]

open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffPair_mem_zeroTrace cutoffPair_value_ae cutoffPair_gradient_ae)

/-- The cutoff localization used with the structural energy of
`eq:weak-harnack` has the same value and gradient on each good slice. -/
private theorem ae_cutoff_deficit_zero_trace {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {c t : ℝ} {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D c t w H)
    {q : Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) :
    ∀ᵐ τ ∂volume.restrict (Ioo c t), ∃ f : W10pFunction D p.q,
      (fun x => q x * w (x,τ)) =ᵐ[spatialMeasure D] f.toFun ∧
      (fun x => q x • H (x,τ) + w (x,τ) • smoothSpatialGradient q x)
        =ᵐ[spatialMeasure D] fun x => HilbertVec.ofVec (f.grad x) := by
  obtain ⟨z, _, hzs⟩ := HasEnergyOn.Internal.exists_profile (h := hE) hD hb
  filter_upwards [hzs] with τ hτ
  obtain ⟨f, hf, hfg⟩ := cutoffPair_mem_zeroTrace (z τ) q hq hcq hsq
  refine ⟨f, ?_, ?_⟩
  · apply EventuallyEq.trans _ hf
    filter_upwards [hτ.1, cutoffPair_value_ae (z τ) q hq hcq] with x hx hx'
    rw [hx', hx]
  · filter_upwards [hτ.1, hτ.2, cutoffPair_gradient_ae (z τ) q hq hcq, hfg] with x hx hxg hgrad hwx
    rw [← hx, ← hxg, ← hgrad]
    exact hwx

/-- The spatially localized deficit keeps the square weight and has
controlled product gradient in the Sobolev gain of `eq:weak-harnack`. -/
private theorem deficit_cutoff_gradient_bound (p : Exponent) {α : ℝ} (hα : 1 ≤ α)
    {n : ℕ} {e w : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (G Dη : HilbertVec n) :
    ‖e ^ (α) • G + (w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val ≤
      ((2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((α) ^ p.val))) *
        (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + ‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
  let P := (2 : ℝ≥0∞) ^ (p.val - 1)
  let C := ENNReal.ofReal ((α) ^ p.val)
  have e₁ : ‖e‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal he]
    simpa using ENNReal.ofReal_le_ofReal he₁
  have pow_eq (a : ℝ) (ha : 0 ≤ a) : ‖e ^ a‖ₑ = ‖e‖ₑ ^ a := by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg he _), Real.enorm_eq_ofReal he,
      ENNReal.ofReal_rpow_of_nonneg he ha]
  have hmain : ‖e ^ (α) • G‖ₑ ^ p.val ≤ ‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val := by
    rw [enorm_smul, pow_eq _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ← ENNReal.rpow_mul]
    exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge e₁
      (le_mul_of_one_le_left p.pos.le (by linarith))) le_rfl
  have herr : ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val ≤
      C * (‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
    have hcoeff : ‖α‖ₑ ^ p.val = C := by
      rw [Real.enorm_eq_ofReal (by positivity : 0 ≤ α)]
      exact ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ α) p.pos.le
    rw [enorm_smul, enorm_mul, enorm_mul, pow_eq _ (by linarith),
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, hcoeff, ← ENNReal.rpow_mul]
    have hpow : ‖e‖ₑ ^ ((α - 1) * p.val) ≤ 1 := by
      rw [← ENNReal.one_rpow ((α - 1) * p.val)]
      exact ENNReal.rpow_le_rpow e₁ (mul_nonneg (by linarith) p.pos.le)
    calc
      _ ≤ ‖w‖ₑ ^ p.val * (C * 1) * ‖Dη‖ₑ ^ p.val :=
        mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hpow)) le_rfl
      _ = _ := by rw [mul_one]; ac_rfl
  calc
    _ ≤ (‖e ^ (α) • G‖ₑ + ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ) ^ p.val :=
      ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le
    _ ≤ P * (‖e ^ (α) • G‖ₑ ^ p.val +
        ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val) := by
      simpa only [P, mul_add] using ENNReal.rpow_add_le_mul_rpow_add_rpow
        ‖e ^ (α) • G‖ₑ ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ p.one_lt.le
    _ ≤ P * (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + C * (‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val)) :=
      mul_le_mul' le_rfl (add_le_add hmain herr)
    _ ≤ _ := by
      change P * (_ + _) ≤ (P * (1 + C)) * (_ + _)
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      rw [mul_add]
      exact add_le_add (by exact le_mul_of_one_le_left' (le_self_add (a := 1)))
        (mul_le_mul' le_add_self le_rfl)

/-- One lower-iteration step of `eq:weak-harnack` with a quantified time
collar and cutoff gap. The next low set is estimated by a strictly
superlinear power of the preceding low-set measure. -/
theorem Internal.exists_deficit_sublevel_step (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D D' : Set (Space n)) (s c t k M d B : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → MeasurableSet D' → D' ⊆ D →
      s < c → c < t → 0 < d → 0 ≤ M → 0 ≤ B →
      IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ x ∈ D', η x = 1) → (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) →
      let q := p.val * (n+2)/(n:ℝ)
      let Y := volume {z ∈ spaceTimeCylinder D s t | u z < k}
      let Z := volume {z ∈ spaceTimeCylinder D' c t | u z < k-d}
      ENNReal.ofReal (d^q) * Z ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (M^2/(c-s) + M^p.val*B^p.val)*Y)^(1+p.val/(n:ℝ)) := by
  obtain ⟨CE, hCE, hEnergy⟩ := Internal.exists_deficit_energy_after n hn p hν hΛ
  obtain ⟨CS, hCS, hSob⟩ := Regularity.Internal.exists_parabolic_sobolev_all_exponents n hn p
  let α := max (p.val/2) 1
  have hα : 1 ≤ α := le_max_right _ _
  have hαp : p.val/2 ≤ α := le_max_left _ _
  let K := (2 : ℝ)^(p.val-1)*(1 + (α)^p.val)
  let P := CE + K*(CE+1)
  have hK : 0 < K := by positivity
  have hP : 0 < P := by positivity
  have hp0 : 0 < p.val := p.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨CS * P^(1+p.val/(n:ℝ)), by positivity, ?_⟩
  intro A _ D D' s c t k M d B u G η hD hb hD' hDD hsc hct hd hM hB hu hE hfloor
    hη hcη hsη hη01 hone hgrad q Y Z
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo c t)
  let μ := cylinderMeasure D c t
  let μ₀ := cylinderMeasure D s t
  let w := deficit k u
  let H := deficitGradient k u G
  let X := ENNReal.ofReal (M^2/(c-s) + M^p.val*B^p.val)*Y
  let J := weightedGradientMoment p D c t η H
  let E := cutoffError p D s t ⟨η, hη⟩ w
  have hμ₀ : μ₀ = volume.restrict (spaceTimeCylinder D s t) := Measure.prod_restrict _ _
  have hμ : μ = volume.restrict (spaceTimeCylinder D c t) := Measure.prod_restrict _ _
  have hcut := hEnergy A D s c t k M u G η hD hb hsc hct hu hE hfloor hη hcη hsη hη01 hM
  have hwE : HasEnergyOn p D c t w H := by
    have he := HasEnergyOn.Internal.add_const_bounded hb
      (HasEnergyOn.Internal.neg_value_gradient
        (HasEnergyOn.Internal.min_const hD hb (HasEnergyOn.Internal.restrict hE
          subset_rfl (Ioo_subset_Ioo_left hsc.le)) k)) k
    have h₁ : (fun z => -(min (u z) k) + k) = w := by
      funext z
      rcases le_total (u z) k with hz | hz
      · rw [min_eq_left hz]; simp only [w, deficit, max_eq_left (sub_nonneg.mpr hz)]; ring
      · rw [min_eq_right hz]; simp only [w, deficit, max_eq_right (sub_nonpos.mpr hz), neg_add_cancel]
    have h₂ : (fun z => -(if u z < k then G z else 0)) = H := by
      funext z
      by_cases hz : u z < k <;> simp [H, deficitGradient, hz]
    rw [h₁, h₂] at he
    exact he
  have hw₀ : AEStronglyMeasurable w μ₀ :=
    ((continuous_const.sub continuous_id).max continuous_const :
      Continuous (fun x : ℝ => max (k-x) 0)).comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable
  have hwB : ∀ᵐ z ∂μ₀, 0 ≤ w z ∧ w z ≤ M := by
    rw [← hμ₀] at hfloor
    filter_upwards [hfloor] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith) hM⟩
  let low := {z | u z < k}
  have hmeas₀ : MeasurableSet (spaceTimeCylinder D s t) := hD.measurableSet.prod measurableSet_Ioo
  have hmeas : MeasurableSet (spaceTimeCylinder D c t) := hD.measurableSet.prod measurableSet_Ioo
  have hY : μ₀ low = Y := by rw [hμ₀, Measure.restrict_apply' hmeas₀, inter_comm]; rfl
  have hYf : Y ≠ ⊤ := by
    have hfin : volume (spaceTimeCylinder D s t) < ⊤ :=
      (hb.prod (Metric.isBounded_Ioo s t)).measure_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono (fun _ hz => hz.1))
  have hlowm : NullMeasurableSet low μ₀ :=
    nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hmoment (r : ℝ) (hr : 0 < r) :
      ∫⁻ z, ‖w z‖ₑ ^ r ∂μ₀ ≤ ENNReal.ofReal (M^r) * Y := by
    have hpoint : ∀ᵐ z ∂μ₀, ‖w z‖ₑ ^ r ≤ low.indicator (fun _ => ENNReal.ofReal (M^r)) z := by
      filter_upwards [hwB] with z hz
      by_cases h : z ∈ low
      · rw [indicator_of_mem h]
        calc
          ‖w z‖ₑ ^ r ≤ (ENNReal.ofReal M)^r := ENNReal.rpow_le_rpow
            ((Real.enorm_eq_ofReal hz.1).trans_le (ENNReal.ofReal_le_ofReal hz.2)) hr.le
          _ = ENNReal.ofReal (M^r) := ENNReal.ofReal_rpow_of_nonneg hM hr.le
      · have hz' : w z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
        rw [hz', enorm_zero, ENNReal.zero_rpow_of_pos hr, indicator_of_notMem h]
    exact (lintegral_mono_ae hpoint).trans_eq (by rw [lintegral_indicator_const₀ hlowm, hY])
  have hErr : E ≤ ENNReal.ofReal (M^p.val*B^p.val)*Y := by
    change (∫⁻ z in spaceTimeCylinder D s t, ‖w z‖ₑ ^ p.val *
      ‖smoothSpatialGradient η z.1‖ₑ ^ p.val) ≤ _
    rw [← hμ₀]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (B^p.val)*‖w z‖ₑ ^ p.val ∂μ₀ := by
        apply lintegral_mono
        intro z
        change ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ≤
          ENNReal.ofReal (B^p.val) * ‖w z‖ₑ ^ p.val
        rw [mul_comm (ENNReal.ofReal (B^p.val)), ← ENNReal.ofReal_rpow_of_nonneg hB p.pos.le]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ((ofReal_norm _).symm.trans_le
          (ENNReal.ofReal_le_ofReal (hgrad z.1))) p.pos.le)
      _ ≤ _ := by
        rw [lintegral_const_mul'' _ (hw₀.enorm.pow_const _)]
        have h := mul_le_mul' (a := ENNReal.ofReal (B^p.val)) le_rfl (hmoment _ p.pos)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _), mul_comm (B^p.val)] at h
        exact h
  have hA : (∫⁻ r in Ioo s c, weightedSliceMoment p D η w r) ≤ ENNReal.ofReal (M^2)*Y := by
    let μa := volume.restrict (Ioo s c)
    have hle : μx.prod μa ≤ μ₀ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hct.le) le_rfl)
    calc
      _ ≤ ∫⁻ r, ∫⁻ x, ‖w (x,r)‖ₑ ^ (2 : ℝ) ∂μx ∂μa := by
        apply lintegral_mono
        intro r
        apply lintegral_mono
        intro x
        have hηx : ‖η x‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal (hη01 x).1]
          exact ENNReal.ofReal_le_one.mpr (hη01 x).2
        exact mul_le_of_le_one_right' (ENNReal.rpow_le_one hηx p.pos.le)
      _ ≤ _ := by
        rw [← lintegral_prod_symm _ ((hw₀.mono_measure hle).enorm.pow_const _)]
        exact (lintegral_mono' hle le_rfl).trans (by simpa only [Real.rpow_two] using hmoment 2 (by norm_num))
  have hX : (ENNReal.ofReal (c-s))⁻¹ *
      (∫⁻ r in Ioo s c, weightedSliceMoment p D η w r) + E ≤ X := by
    refine (add_le_add (mul_le_mul' le_rfl hA) hErr).trans_eq ?_
    have heq : (c-s)⁻¹ * M^2 = M^2/(c-s) := by rw [div_eq_inv_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hsc),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hsc.le)), heq,
      ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hCe := hcut.trans (mul_le_mul' le_rfl hX)
  let U := ENNReal.ofReal P * X
  have hJ : J ≤ ENNReal.ofReal CE * X := le_add_self.trans hCe
  have hS : essSup (weightedSliceMoment p D η w) μt ≤ ENNReal.ofReal CE * X :=
    le_self_add.trans hCe
  have hEx : E ≤ X := hErr.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (show 0 ≤ M^2/(c-s) by positivity))) le_rfl)
  let η₀ := fun x => η x^α
  obtain ⟨hη₀, hcη₀, hsη₀, hdη₀⟩ := Propagation.cutoff_rpow hα hη hcη
  let V := fun z : Space n × ℝ => η₀ z.1 * w z
  let F := fun z : Space n × ℝ => η₀ z.1 • H z + w z • smoothSpatialGradient η₀ z.1
  have hVm : AEStronglyMeasurable V μ :=
    (hη₀.continuous.comp continuous_fst).aestronglyMeasurable.mul hwE.value_memLp.aestronglyMeasurable
  have hFm : AEStronglyMeasurable F μ :=
    ((hη₀.continuous.comp continuous_fst).aestronglyMeasurable.smul hwE.gradient_memLp.aestronglyMeasurable).add
      (hwE.value_memLp.aestronglyMeasurable.smul ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        hη₀).comp continuous_fst).aestronglyMeasurable)
  have hSm : (essSup (fun r => ∫⁻ x, ‖V (x,r)‖ₑ^(2 : ℝ) ∂μx) μt) ≤ U := by
    have he (r : ℝ) : (∫⁻ x, ‖V (x,r)‖ₑ^(2 : ℝ) ∂μx) ≤ weightedSliceMoment p D η w r := by
      apply lintegral_mono
      intro x
      dsimp only [V, η₀, weightedSliceMoment]
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        Real.enorm_eq_ofReal (Real.rpow_nonneg (hη01 x).1 _),
        ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 (by positivity), ← ENNReal.rpow_mul,
        Real.enorm_eq_ofReal (hη01 x).1, mul_comm]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_ge
        (ENNReal.ofReal_le_one.mpr (hη01 x).2) (by linarith))
    exact (essSup_mono_ae (Eventually.of_forall he)).trans (hS.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (show 0 ≤ K*(CE+1) by positivity))) le_rfl))
  have hGm : (∫⁻ z, ‖F z‖ₑ ^ p.val ∂μ) ≤ U := by
    let g := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖H z‖ₑ ^ p.val
    let e := fun z : Space n × ℝ => ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val
    have hg : AEMeasurable g μ := (((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm
      (μ := μ)).pow_const _).mul (hwE.gradient_memLp.aestronglyMeasurable.enorm.pow_const _)
    have he : AEMeasurable e μ := (hwE.value_memLp.aestronglyMeasurable.enorm.pow_const _).mul
      (((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    have hKeq : ENNReal.ofReal K =
      (2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((α) ^ p.val)) := by
      dsimp only [K]
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num)
        (sub_nonneg.mpr p.one_lt.le), ENNReal.ofReal_ofNat, ENNReal.ofReal_add zero_le_one
        (by positivity), ENNReal.ofReal_one]
    have hpoint : ∀ z, ‖F z‖ₑ ^ p.val ≤ ENNReal.ofReal K * (g z + e z) := by
      intro z
      dsimp only [F, η₀, g, e]
      rw [hdη₀, smul_smul, hKeq]
      exact deficit_cutoff_gradient_bound p hα (hη01 z.1).1 (hη01 z.1).2 (H z) _
    have hi := lintegral_mono (μ := μ) hpoint
    have hm : AEMeasurable (fun z => g z + e z) μ := hg.add he
    rw [lintegral_const_mul'' _ hm, lintegral_add_left' hg] at hi
    have h₁ : (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal CE * X := hμ.symm ▸ hJ
    have h₂ : (∫⁻ z, e z ∂μ) ≤ X := by
      rw [hμ]
      exact (lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left hsc.le))).trans hEx
    apply hi.trans (mul_le_mul' le_rfl (add_le_add h₁ h₂)) |>.trans
    change ENNReal.ofReal K * (ENNReal.ofReal CE * X + X) ≤ ENNReal.ofReal P * X
    have heq : ENNReal.ofReal CE * X + X = ENNReal.ofReal (CE+1) * X := by
      rw [ENNReal.ofReal_add hCE.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hCE.le)) le_rfl
  have hUf : U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYf)
  have hFin := hSob D hD hb μt (fun r x => V (x,r)) (fun r x => F (x,r))
    (ae_cutoff_deficit_zero_trace hD hb hwE hη₀ hcη₀ (hsη₀.trans hsη))
    (ne_top_of_le_ne_top hUf hSm)
  rw [← lintegral_prod_symm _ (hVm.enorm.pow_const _),
    ← lintegral_prod_symm _ (hFm.enorm.pow_const _)] at hFin
  have hhigh : (∫⁻ z, ‖V z‖ₑ ^ q ∂μ) ≤ ENNReal.ofReal CS * U^(1+p.val/(n:ℝ)) := by
    apply hFin.trans
    have hexp : 0 ≤ p.val / (n : ℝ) := div_nonneg p.pos.le hnR.le
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hexp, ENNReal.rpow_one, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hGm) (ENNReal.rpow_le_rpow hSm hexp)
  let I := {z ∈ spaceTimeCylinder D' c t | u z < k-d}
  have hZ : μ I = Z := by
    have hID : I ⊆ spaceTimeCylinder D c t := fun z hz => ⟨hDD hz.1.1, hz.1.2⟩
    rw [hμ, Measure.restrict_apply' hmeas, inter_eq_left.mpr hID]
  have hIm : NullMeasurableSet I μ := (hD'.prod measurableSet_Ioo).nullMeasurableSet.inter
    (nullMeasurableSet_lt (hE.value_memLp.aestronglyMeasurable.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_left hsc.le) le_rfl))).aemeasurable
      aemeasurable_const)
  have hq₀ : 0 ≤ q := div_nonneg (mul_nonneg p.pos.le (by positivity)) hnR.le
  have hpoint : ∀ z, I.indicator (fun _ => ENNReal.ofReal (d^q)) z ≤ ‖V z‖ₑ ^ q := by
    intro z
    by_cases hz : z ∈ I
    · have hδ : d ≤ w z := le_trans (by linarith [hz.2]) (le_max_left _ _)
      have hV : V z = w z := by simp [V, η₀, hone z.1 hz.1.1]
      rw [indicator_of_mem hz, hV, ← ENNReal.ofReal_rpow_of_nonneg hd.le hq₀,
        Real.enorm_eq_ofReal (hd.le.trans hδ)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hδ) hq₀
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hlow : ENNReal.ofReal (d^q) * Z ≤ ∫⁻ z, ‖V z‖ₑ ^ q ∂μ := by
    have h := lintegral_mono (μ := μ) hpoint
    rw [lintegral_indicator_const₀ hIm, hZ] at h
    exact h
  refine hlow.trans (hhigh.trans_eq ?_)
  change ENNReal.ofReal CS * (ENNReal.ofReal P * X)^(1+p.val/(n:ℝ)) =
    ENNReal.ofReal (CS * P^(1+p.val/(n:ℝ))) * X^(1+p.val/(n:ℝ))
  have hq' : 0 ≤ 1+p.val/(n:ℝ) := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq', ENNReal.ofReal_rpow_of_nonneg hP.le hq',
    ← mul_assoc, ← ENNReal.ofReal_mul hCS.le]

/-- A uniform structural threshold for nested lower sublevels in
`eq:weak-harnack`. Spatial gradients, time gaps and level gaps are controlled
geometrically. The threshold is chosen before the field and the weak state. -/
theorem Internal.exists_deficit_sublevel_threshold (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (M δ γ K : ℝ) (hM : 0 < M) (hδ : 0 < δ) (hγ : 0 < γ) (hK : 0 < K) :
    ∃ β : ℝ, 0 < β ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : ℕ → Set (Space n)) (s k : ℕ → ℝ) (t R : ℝ)
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (η : ℕ → Space n → ℝ),
      0 < R →
      (∀ j, IsOpen (D j) ∧ Bornology.IsBounded (D j)) →
      (∀ j, D (j+1) ⊆ D j) →
      (∀ j, s j < t) →
      (∀ j, γ * R^p.val / (2:ℝ)^j ≤ s (j+1) - s j) →
      (∀ j, δ / (2:ℝ)^j ≤ k j - k (j+1)) →
      (∀ j, IsWeakSupersolutionWith p A (spaceTimeCylinder (D j) (s j) t) u G) →
      (∀ j, HasEnergyOn p (D j) (s j) t u G) →
      (∀ j, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D j) (s j) t), k j - M ≤ u z) →
      (∀ j, ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧ tsupport (η j) ⊆ D j ∧
        (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧ (∀ x ∈ D (j+1), η j x = 1) ∧
        (∀ x, ‖smoothSpatialGradient (η j) x‖ ≤ K * (2:ℝ)^j / R)) →
      (volume {z ∈ spaceTimeCylinder (D 0) (s 0) t | u z < k 0}).toReal / R^((n:ℝ)+p.val) ≤ β →
      ∀ (S : Set (Space n × ℝ)),
        (∀ j, S ⊆ {z ∈ spaceTimeCylinder (D j) (s j) t | u z < k j}) →
        volume S = 0 := by
  obtain ⟨C, hC, hstep⟩ := Internal.exists_deficit_sublevel_step n hn p hν hΛ
  let q := p.val*(n+2)/(n:ℝ)
  let b := 1+p.val/(n:ℝ)
  let N := (n:ℝ)/p.val
  let L := M^2/γ + M^p.val*K^p.val
  let C₀ := C*L^b/δ^q
  let B := (2:ℝ)^(p.val*b+q)
  have hp0 : 0 < p.val := p.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < q := by positivity
  have hb : 0 < b := by positivity
  have hL : 0 < L := by positivity
  have hN : 0 < N := by positivity
  have hC₀ : 0 < C₀ := by positivity
  have hB : 1 < B := by
    simpa only [B, Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
        (show 0 < p.val*b+q by positivity)
  have hβ : 0 < C₀^(-N)*B^(-N^2) := by positivity
  refine ⟨_, hβ, ?_⟩
  intro A _ D s k t R u G η hR hD hDD hst htime hlevel hu hE hfloor hη hsmall S hS
  let Q (j : ℕ) := spaceTimeCylinder (D j) (s j) t
  let Ys (j : ℕ) := {z ∈ Q j | u z < k j}
  let d := (n:ℝ)+p.val
  let V := R^d
  let Y (j : ℕ) := (volume (Ys j)).toReal / V
  have hRp : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  have hV : 0 < V := Real.rpow_pos_of_pos hR _
  have hscl : (V / R^p.val)^b = V := by
    dsimp only [V]
    rw [← Real.rpow_sub hR, ← Real.rpow_mul hR.le]
    congr 1
    dsimp only [d, b]
    field_simp
    ring
  have hYf (j : ℕ) : volume (Ys j) ≠ ⊤ := by
    have hfin : volume (Q j) < ⊤ :=
      ((hD j).2.prod (Metric.isBounded_Ioo (s j) t)).measure_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono (fun _ hz => hz.1))
  have hrecur (j : ℕ) : Y (j+1) ≤ C₀ * B^j * Y j^(1+1/N) := by
    let m := (2:ℝ)^j
    have hm : 0 < m := pow_pos (by norm_num) _
    have hm₁ : 1 ≤ m := one_le_pow₀ (by norm_num)
    have hgap : 0 < s (j+1) - s j := (div_pos (mul_pos hγ hRp) hm).trans_le (htime j)
    have hd : 0 < δ/m := div_pos hδ hm
    obtain ⟨hsη, hcη, hKη, hη01, hη1, hdη⟩ := hη j
    have h := hstep A (D j) (D (j+1)) (s j) (s (j+1)) t (k j) M (δ/m) (K*m/R)
      u G (η j) (hD j).1 (hD j).2 (hD (j+1)).1.measurableSet (hDD j)
      (sub_pos.mp hgap) (hst (j+1)) hd hM.le (by positivity)
      (hu j) (hE j) (hfloor j) hsη hcη hKη hη01 hη1 hdη
    let Z := {z ∈ Q (j+1) | u z < k j - δ/m}
    have hsub : Ys (j+1) ⊆ Z := fun z hz => ⟨hz.1, hz.2.trans_le (by linarith [hlevel j])⟩
    let L₁ := M^2/(s (j+1)-s j)+M^p.val*(K*m/R)^p.val
    have hbnd : L₁ ≤ L*m^p.val/R^p.val := by
      have ht₁ := div_le_div_of_nonneg_left (sq_nonneg M) (div_pos (mul_pos hγ hRp) hm) (htime j)
      have ht₂ : M^2/(γ*R^p.val/m) = (M^2/γ*m)/R^p.val := by field_simp
      rw [ht₂] at ht₁
      have hmP : m ≤ m^p.val := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm₁ p.one_lt.le
      have ht₃ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmP (show 0 ≤ M^2/γ by positivity)) hRp.le
      dsimp only [L₁, L]
      rw [Real.div_rpow (mul_nonneg hK.le hm.le) hR.le, Real.mul_rpow hK.le hm.le,
        add_mul, add_div]
      exact add_le_add (ht₁.trans ht₃) (by ring_nf; exact le_rfl)
    have hYstep : ENNReal.ofReal ((δ/m)^q) * volume (Ys (j+1)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (L*m^p.val/R^p.val)*volume (Ys j))^b := by
      refine (mul_le_mul' le_rfl (measure_mono hsub)).trans (h.trans ?_)
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hbnd) le_rfl) hb.le)
    have hf : ENNReal.ofReal C * (ENNReal.ofReal (L*m^p.val/R^p.val)*volume (Ys j))^b ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hb.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hYf j)))
    have hr := ENNReal.toReal_mono hf hYstep
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hd.le _),
      ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (show 0 ≤ L*m^p.val/R^p.val by positivity)] at hr
    have hrr : (δ/m)^q * Y (j+1) ≤ C * (L*m^p.val*Y j)^b := by
      have he (j : ℕ) : (volume (Ys j)).toReal = Y j * V := (div_mul_cancel₀ _ hV.ne').symm
      rw [he (j+1), he j, ← mul_assoc,
        show L*m^p.val/R^p.val*(Y j*V) = (L*m^p.val*Y j)*(V/R^p.val) by ring,
        Real.mul_rpow (by positivity : 0 ≤ L*m^p.val*Y j) (by positivity), hscl] at hr
      rw [← mul_assoc] at hr
      exact le_of_mul_le_mul_right hr hV
    apply ((le_div_iff₀ (Real.rpow_pos_of_pos hd q)).mpr
      (show Y (j+1) * (δ/m)^q ≤ _ by simpa only [mul_comm] using hrr)).trans_eq
    have hbn : 1+1/N = b := by dsimp only [N, b]; field_simp
    have hmB : m^(p.val*b+q) = B^j := by
      dsimp only [m, B]
      rw [← Real.rpow_natCast (2:ℝ) j, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm (j:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    have hY₀ : 0 ≤ Y j := div_nonneg ENNReal.toReal_nonneg hV.le
    rw [hbn, Real.mul_rpow (by positivity : 0 ≤ L*m^p.val) hY₀,
      Real.mul_rpow hL.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le,
      Real.div_rpow hδ.le hm.le, div_div_eq_mul_div]
    calc
      _ = C * L^b * (m^(p.val*b)*m^q) * Y j^b / δ^q := by dsimp only [Y]; ring
      _ = _ := by rw [← Real.rpow_add hm, hmB]; dsimp only [C₀]; ring
  have hLim := (Regularity.Internal.nonlinear_iteration_threshold N C₀ B hN hC₀ hB
    Y (fun _ => div_nonneg ENNReal.toReal_nonneg hV.le) hrecur hsmall).2
  have hZero : (volume S).toReal / V ≤ 0 := ge_of_tendsto hLim
    (Eventually.of_forall fun j => div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hYf j) (measure_mono (hS j))) hV.le)
  have hz : (volume S).toReal ≤ 0 := by simpa only [zero_mul] using (div_le_iff₀ hV).mp hZero
  exact ((ENNReal.toReal_eq_zero_iff (volume S)).mp (le_antisymm hz ENNReal.toReal_nonneg)).resolve_right
    (ne_top_of_le_ne_top (hYf 0) (measure_mono (hS 0)))

/-- The normalized ball lower iteration used in `eq:weak-harnack`.
The argument exhausts the open time top by compact testing windows. -/
theorem exists_unit_lower_iteration (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ β ∈ Ioo (0 : ℝ) 1, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 1) (-1) 0
      IsWeakSupersolutionWith p A Q u G →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
      volume {z ∈ Q | u z < 1} ≤ ENNReal.ofReal β * volume Q →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (1/2)) (-((1/2 : ℝ)^p.val)) 0),
        (1/2 : ℝ) ≤ u z := by
  obtain ⟨K, hK, hCut⟩ := exists_nested_ball_cutoffs
  let γ := (1/2:ℝ)^(p.val-1)/8
  let R (j : ℕ) := 1/2 + 1/(4*(2:ℝ)^j)
  let s (j : ℕ) := -(R j)^p.val
  let k (j : ℕ) := 1/2 + 1/(2*(2:ℝ)^j)
  let l := -((1/2:ℝ)^p.val)
  obtain ⟨β, hβ, hThreshold⟩ := Internal.exists_deficit_sublevel_threshold n hn p hν hΛ
    1 (1/4) γ (8*K) one_pos (by norm_num) (by positivity) (by positivity)
  let D (j : ℕ) := quantitativePhysicalBall (0 : Space n) (R j)
  let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) 1) (-1) 0
  have hQm : MeasurableSet Q :=
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet.prod measurableSet_Ioo
  have hQf : volume Q ≠ ⊤ := ((FunctionSpaces.Internal.isBounded_quantitativePhysicalBall
    (0 : Space n) 1).prod (Metric.isBounded_Ioo (-1 : ℝ) 0)).measure_lt_top.ne
  let β₀ := min (1/2) (β / ((volume Q).toReal+1))
  have hβ₀ : 0 < β₀ := lt_min (by norm_num) (div_pos hβ (by positivity))
  have hβ₁ : β₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨β₀, ⟨hβ₀, hβ₁⟩, ?_⟩
  intro A _ u G Q' hu hfloor hsmall
  have hR₀ (j : ℕ) : (1/2 : ℝ) < R j := lt_add_of_pos_right _ (by positivity)
  have hR₁ (j : ℕ) : R j < 1 := by
    have hm : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have h := div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num)
      (show 0 < (4 : ℝ) by norm_num) (show (4:ℝ) ≤ 4*(2:ℝ)^j by linarith)
    dsimp only [R]
    linarith
  have hRgap (j : ℕ) : R j - R (j+1) = (1/8)/(2:ℝ)^j := by
    dsimp only [R]
    rw [pow_succ]
    field_simp
    ring
  have hRlt (j : ℕ) : R (j+1) < R j := sub_pos.mp (hRgap j ▸ (by positivity :
    (0 : ℝ) < (1/8)/(2:ℝ)^j))
  have hs₀ (j : ℕ) : -1 < s j := by
    dsimp only [s]
    have h := Real.rpow_lt_rpow (le_of_lt ((by norm_num : (0:ℝ)<1/2).trans (hR₀ j)))
      (hR₁ j) p.pos
    linarith only [show (1:ℝ)^p.val = 1 from Real.one_rpow _, h]
  have hs₁ (j : ℕ) : s j < l := neg_lt_neg
    (Real.rpow_lt_rpow (by norm_num) (hR₀ j) p.pos)
  have htime (j : ℕ) : γ/(2:ℝ)^j ≤ s (j+1) - s j := by
    have hv (r : ℝ) (hr : 0 ≤ r) : r^p.val = r*r^(p.val-1) := by
      calc
        r^p.val = r^(1+(p.val-1)) := by ring_nf
        _ = r*r^(p.val-1) := by rw [Real.rpow_add' hr (by linarith [p.pos]), Real.rpow_one]
    have H₀ := (by norm_num : (0:ℝ) < 1/2).trans (hR₀ j)
    have H₁ := (by norm_num : (0:ℝ) < 1/2).trans (hR₀ (j+1))
    have hmono := Real.rpow_le_rpow H₁.le (hRlt j).le (sub_nonneg.mpr p.one_lt.le)
    have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) (hR₀ (j+1)).le
      (sub_nonneg.mpr p.one_lt.le)
    calc
      _ = (R j - R (j+1))*(1/2:ℝ)^(p.val-1) := by rw [hRgap]; dsimp only [γ]; ring
      _ ≤ (R j - R (j+1))*(R (j+1))^(p.val-1) :=
        mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (hRlt j).le)
      _ ≤ _ := by
        dsimp only [s]
        rw [hv _ H₀.le, hv _ H₁.le, sub_mul, neg_sub_neg]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left hmono H₀.le) _
  have hlevel (j : ℕ) : (1/4)/(2:ℝ)^j ≤ k j - k (j+1) := by
    apply le_of_eq
    dsimp only [k]
    rw [pow_succ]
    field_simp
    ring
  have hk (j : ℕ) : k j ≤ 1 := by
    have hm : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have h := div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num)
      (show 0 < (2 : ℝ) by norm_num) (show (2:ℝ) ≤ 2*(2:ℝ)^j by linarith)
    dsimp only [k]
    linarith
  obtain ⟨η, hη⟩ := Classical.skolem.mp fun j =>
    hCut (0 : Space n) ((by norm_num : (0:ℝ) < 1/2).trans (hR₀ (j+1))) (hRlt j)
  have hKη (j : ℕ) (x : Space n) : ‖smoothSpatialGradient (η j) x‖ ≤ (8*K)*(2:ℝ)^j := by
    have h := (hη j).2.2.2.2.2 x
    rw [hRgap] at h
    convert h using 1
    field_simp
  have hD (j : ℕ) : IsOpen (D j) ∧ Bornology.IsBounded (D j) :=
    ⟨FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _,
      FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _⟩
  have hDD (j : ℕ) : D (j+1) ⊆ D j := quantitativePhysicalBall_mono _ (hRlt j).le
  have hβV : β₀ * (volume Q).toReal ≤ β := by
    have hβv : β₀ ≤ β / ((volume Q).toReal + 1) := min_le_right _ _
    have H := (le_div_iff₀ (by positivity : 0 < (volume Q).toReal+1)).mp hβv
    nlinarith only [H, hβ₀.le]
  have hw (τ : ℝ) (hτ : τ ∈ Ioo l 0) :
      volume {z ∈ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (1/2)) l τ | u z < 1/2} = 0 := by
    have H (j : ℕ) : closure (D j) ×ˢ Icc (s j) τ ⊆ Q := by
      intro z hz
      exact ⟨closure_quantitativePhysicalBall_subset (hR₁ j) hz.1,
        (hs₀ j).trans_le hz.2.1, hz.2.2.trans_lt hτ.2⟩
    have hq (j : ℕ) : spaceTimeCylinder (D j) (s j) τ ⊆ Q := fun z hz =>
      H j ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
    have ht (j : ℕ) : s j < τ := (hs₁ j).trans hτ.1
    have hu' (j : ℕ) := hu.restrict ((hD j).1.prod isOpen_Ioo) (hq j)
    have hE (j : ℕ) := hu.1.rawEnergy.2.2 (D j) (hD j).1 (hD j).2.isCompact_closure _ _ (ht j) (H j)
    have hf (j : ℕ) : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D j) (s j) τ), k j - 1 ≤ u z :=
      (hfloor.filter_mono (ae_mono (Measure.restrict_mono (hq j) le_rfl))).mono
        (fun z hz => (sub_nonpos.mpr (hk j)).trans hz)
    have hs' : (volume {z ∈ spaceTimeCylinder (D 0) (s 0) τ | u z < k 0}).toReal ≤ β := by
      have hh : {z ∈ spaceTimeCylinder (D 0) (s 0) τ | u z < k 0} ⊆ {z ∈ Q | u z < 1} :=
        fun z hz => ⟨hq 0 hz.1, hz.2.trans_le (hk 0)⟩
      have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQf)
        ((measure_mono hh).trans hsmall)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ₀.le] at H
      exact H.trans hβV
    exact hThreshold A D s k τ 1 u G η one_pos hD hDD ht
      (by simpa only [Real.one_rpow, mul_one] using htime) hlevel hu' hE hf
      (fun j => ⟨(hη j).1, (hη j).2.1, (hη j).2.2.1, (hη j).2.2.2.1,
        (hη j).2.2.2.2.1, by simpa only [div_one] using hKη j⟩)
      (by simpa only [Real.one_rpow, div_one] using hs') _ (fun j z hz => by
          refine ⟨⟨quantitativePhysicalBall_mono _ (hR₀ j).le hz.1.1,
            (hs₁ j).trans hz.1.2.1, hz.1.2.2⟩, ?_⟩
          exact hz.2.trans (lt_add_of_pos_right _ (by positivity)))
  let τ (j : ℕ) := l / ((j : ℝ)+2)
  have hl : l < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hτ (j : ℕ) : τ j ∈ Ioo l 0 := by
    refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_, div_neg_of_neg_of_pos hl (by positivity)⟩
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    nlinarith only [hl, mul_nonpos_of_nonpos_of_nonneg hl.le hj]
  have htlim : Tendsto τ atTop (𝓝 0) := by
    have hh := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hshift : Tendsto (fun j : ℕ => j+1) atTop atTop := tendsto_add_atTop_nat 1
    have h := (hh.comp hshift).const_mul l
    simpa only [τ, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1+1 : ℝ) = 2 by norm_num, mul_one_div, mul_zero] using h
  have hnull : volume {z ∈ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (1/2)) l 0 | u z < 1/2} = 0 := by
    apply measure_mono_null (t := ⋃ j, {z ∈ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (1/2)) l (τ j) | u z < 1/2}) _
      (measure_iUnion_null (fun j => hw _ (hτ j)))
    intro z hz
    obtain ⟨j, hj⟩ := (htlim.eventually (lt_mem_nhds hz.1.2.2)).exists
    exact mem_iUnion.mpr ⟨j, ⟨hz.1.1, hz.1.2.1, hj⟩, hz.2⟩
  have hD₀ : MeasurableSet (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (1/2)) l 0) :=
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).measurableSet.prod measurableSet_Ioo
  apply (ae_restrict_iff' hD₀).mpr
  rw [ae_iff]
  simpa only [Classical.not_imp, not_le] using hnull

open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCube measureToPointBackwardRadius measureToPointBackwardRadius_bounds
    measureToPointBackwardRadius_gap measureToPointBackwardRadius_antitone
    measureToPointBackwardCube_open_compact measureToPointBackwardLevel
    measureToPointBackwardCylinder measureToPointBackwardNestedCylinder measureToPointBackwardLowSet
    measureToPointCenteredFactor)
open Regularity.LocalEnergy.Degenerate (measureToPointCylinder)

/-- Structural backward-cube iteration on the cylinders of
`eq:weak-harnack`. The time top and shrinking levels are those of the
centered measure-to-point proof. -/
private theorem exists_backward_lower_iteration_on_backward (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (a M : ℝ) (_ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r k : ℝ), 0 < r →
      closure (measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ r p), k ≤ u z) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0) ≤
        ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), k+a*M ≤ u z := by
  obtain ⟨_, _, hcut⟩ :=
    Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_backward_cutoffs p
  obtain ⟨K, hK, hcut⟩ := hcut n hn
  let δ := (1-a)*M/2
  let γ := (3/4:ℝ)^(p.val-1)/8
  obtain ⟨β, hβ, hThreshold⟩ := Internal.exists_deficit_sublevel_threshold n hn p hν hΛ
    M δ γ K hM (by dsimp only [δ]; positivity) (by positivity) hK
  let β₀ := min (1/2) (β / (2:ℝ)^n)
  have hβ₀ : 0 < β₀ := lt_min (by norm_num) (by positivity)
  have hβ₁ := (min_le_left (1/2 : ℝ) (β / (2:ℝ)^n)).trans_lt (by norm_num : (1/2:ℝ)<1)
  refine ⟨β₀, hβ₀, hβ₁, ?_⟩
  intro A _ U hU x₀ t₀ r k hr hQ u G hu hfloor hsmall
  let R := measureToPointBackwardRadius
  let D (j : ℕ) := measureToPointBackwardCube x₀ (r*R j)
  let s (j : ℕ) := t₀-(r*R j)^p.val
  let L := measureToPointBackwardLevel k M a
  have hR (j : ℕ) : 0 < R j := (by norm_num : (0:ℝ)<3/4).trans_le
    (measureToPointBackwardRadius_bounds j).1
  have hs (j : ℕ) : s j < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos (mul_pos hr (hR j)) _)
  have hD (j : ℕ) : IsOpen (D j) ∧ IsCompact (closure (D j)) :=
    measureToPointBackwardCube_open_compact x₀ (mul_pos hr (hR j))
  have hb (j : ℕ) : Bornology.IsBounded (D j) := ((hD j).2.isBounded).subset subset_closure
  have hDsub (j : ℕ) : D (j+1) ⊆ D j := fun z hz i =>
    (hz i).trans_le (mul_le_mul_of_nonneg_left
      (measureToPointBackwardRadius_antitone (Nat.le_succ j)) hr.le)
  have hDlarge (j : ℕ) : D j ⊆ measureToPointBackwardCube x₀ r := fun x hx i =>
    (hx i).trans_le (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (measureToPointBackwardRadius_bounds j).2 hr.le)
  have htlarge (j : ℕ) : t₀-r^p.val ≤ s j := by
    apply sub_le_sub_left
    exact Real.rpow_le_rpow (mul_nonneg hr.le (hR j).le)
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (measureToPointBackwardRadius_bounds j).2 hr.le) p.pos.le
  have hclosed : closure (measureToPointBackwardCylinder x₀ t₀ r p) =
      closure (measureToPointBackwardCube x₀ r) ×ˢ Icc (t₀-r^p.val) t₀ := by
    rw [measureToPointBackwardCylinder, Real.rpow_eq_pow, closure_prod_eq, closure_Ioo
      (sub_lt_self t₀ (Real.rpow_pos_of_pos hr p.val)).ne]
  have hlocal (j : ℕ) : closure (D j) ×ˢ Icc (s j) t₀ ⊆ U := by
    rw [hclosed] at hQ
    exact (Set.prod_mono (closure_mono (hDlarge j)) (Icc_subset_Icc_left (htlarge j))).trans hQ
  have hE (j : ℕ) : HasEnergyOn p (D j) (s j) t₀ u G :=
    hu.1.rawEnergy.2.2 _ (hD j).1 (hD j).2 _ _ (hs j) (hlocal j)
  have hu' (j : ℕ) : IsWeakSupersolutionWith p A (spaceTimeCylinder (D j) (s j) t₀) u G :=
    hu.restrict ((hD j).1.prod isOpen_Ioo) (fun z hz =>
      hlocal j ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hkk (j : ℕ) : L j - M ≤ k := by
    have hh := div_le_self (mul_nonneg (sub_nonneg.mpr ha1.le) hM.le)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
    dsimp only [L, measureToPointBackwardLevel]
    linarith
  have hf (j : ℕ) : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D j) (s j) t₀), L j - M ≤ u z :=
    (hfloor.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono (hDlarge j) (Ioo_subset_Ioo_left (htlarge j))) le_rfl))).mono
      (fun z hz => (hkk j).trans hz)
  have hlevel (j : ℕ) : δ/(2:ℝ)^j ≤ L j - L (j+1) := by
    apply le_of_eq
    dsimp only [L, δ, measureToPointBackwardLevel]
    rw [pow_succ]
    field_simp
    ring
  have htime (j : ℕ) : γ*r^p.val/(2:ℝ)^j ≤ s (j+1) - s j := by
    have hgap : R j - R (j+1) = (1/8)/(2:ℝ)^j := by
      rw [measureToPointBackwardRadius_gap, show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,
        inv_pow]
      exact (div_eq_mul_inv _ _).symm
    have hmul {x : ℝ} (hx : 0 < x) : x^p.val = x*x^(p.val-1) := by
      calc
        x^p.val = x^(1+(p.val-1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
    have hgap' : (3/4:ℝ)^(p.val-1)*(R j - R (j+1)) ≤ (R j)^p.val - (R (j+1))^p.val := by
      have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3/4)
        (measureToPointBackwardRadius_bounds (j+1)).1 (sub_nonneg.mpr p.one_lt.le)
      have hm := Real.rpow_le_rpow (hR (j+1)).le
        (measureToPointBackwardRadius_antitone (Nat.le_succ j)) (sub_nonneg.mpr p.one_lt.le)
      rw [hmul (hR j), hmul (hR (j+1))]
      calc
        _ ≤ (R (j+1))^(p.val-1)*(R j-R (j+1)) :=
          mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (measureToPointBackwardRadius_antitone (Nat.le_succ j)))
        _ ≤ _ := by
          have hm' := mul_le_mul_of_nonneg_left hm (hR j).le
          linarith only [hm']
    have hh := mul_le_mul_of_nonneg_left hgap' (Real.rpow_nonneg hr.le p.val)
    rw [hgap, mul_sub] at hh
    dsimp only [γ, s]
    rw [Real.mul_rpow hr.le (hR j).le, Real.mul_rpow hr.le (hR (j+1)).le]
    calc
      _ = r^p.val*((3/4:ℝ)^(p.val-1)*((1/8)/(2:ℝ)^j)) := by ring
      _ ≤ _ := hh.trans_eq (by ring)
  obtain ⟨ζ, hζ⟩ := hcut x₀ t₀ r hr
  let η (j : ℕ) (x : Space n) := ζ j (x,(s (j+1)+t₀)/2)
  have hη (j : ℕ) : ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧ tsupport (η j) ⊆ D j ∧
        (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧ (∀ x ∈ D (j+1), η j x = 1) ∧
        (∀ x, ‖smoothSpatialGradient (η j) x‖ ≤ K * (2:ℝ)^j / r) := by
    obtain ⟨hζj, hc, h01, hsp, _, _, hOne, hgrad, _⟩ := hζ j
    refine ⟨hζj.comp (contDiff_id.prodMk contDiff_const),
      Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hc _,
      hsp _, fun x => h01 _, ?_, ?_⟩
    · intro x hx
      have ht₀ := hs (j+1)
      have ht : (s (j+1)+t₀)/2 ∈ Ioo (s (j+1)) t₀ := ⟨by linarith, by linarith⟩
      exact hOne (x,(s (j+1)+t₀)/2) ⟨hx, ht⟩
    · intro x
      have he : smoothSpatialGradient (η j) x = testSpatialGradient (ζ j) (x,(s (j+1)+t₀)/2) := by
        apply PiLp.ext
        intro i
        exact Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
          (hζj.differentiable (by simp)) x _ _
      rw [he]
      exact hgrad _
  have hfit : (volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0)).toReal /
      r^((n:ℝ)+p.val) ≤ β := by
    have htop : volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) ≠ ⊤ := by
      have hf : volume (spaceTimeCylinder (D 0) (s 0) t₀) < ⊤ :=
        ((hb 0).prod (Metric.isBounded_Ioo (s 0) t₀)).measure_lt_top
      exact hf.ne
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hsmall
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ₀.le] at h
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mpr (h.trans ?_)
    apply (mul_le_mul_of_nonneg_left
      (Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr 0).2.2
        hβ₀.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp (min_le_right _ _)) (by positivity)
  let Q' := measureToPointBackwardCylinder x₀ t₀ (3*r/4) p
  let Bad := {z ∈ Q' | u z < k+a*M}
  have hnull : volume Bad = 0 := by
    apply hThreshold A D s L t₀ r u G η hr (fun j => ⟨(hD j).1, hb j⟩)
      hDsub hs htime hlevel hu' hE hf hη hfit
    intro j z hz
    have hR' : (3/4 : ℝ) < R j :=
      lt_add_of_pos_right _ (pow_pos (by norm_num) _)
    have hwidth : 3*r/4 < r*R j := by linarith [mul_lt_mul_of_pos_left hR' hr]
    have hpow := Real.rpow_lt_rpow (by positivity : 0 ≤ 3*r/4) hwidth p.pos
    exact ⟨⟨fun i => (hz.1.1 i).trans hwidth, (sub_lt_sub_left hpow _).trans hz.1.2.1, hz.1.2.2⟩,
      hz.2.trans_le (le_add_of_nonneg_right (by positivity : 0 ≤ (1-a)*M/(2:ℝ)^j))⟩
  have hm : MeasurableSet Q' := (measureToPointBackwardCube_open_compact x₀ (by positivity : 0 < 3*r/4)).1.measurableSet.prod measurableSet_Ioo
  rw [ae_iff, Measure.restrict_apply' hm]
  have he : {z | ¬ k+a*M ≤ u z} ∩ Q' = Bad := by
    ext z
    simp only [Bad, mem_inter_iff, mem_ofPred_eq, not_le, and_comm]
  rw [he]
  exact hnull

/-- Structural backward-cube iteration on the cylinders of
`eq:weak-harnack`. The time top and shrinking levels are those of the
centered measure-to-point proof. -/
theorem exists_backward_lower_iteration (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (a M : ℝ) (_ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r k : ℝ), 0 < r →
      closure (measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (measureToPointCylinder x₀ t₀ r p), k ≤ u z) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0) ≤
        ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), k+a*M ≤ u z := by
  obtain ⟨β, hβ, hβ1, htest⟩ :=
    exists_backward_lower_iteration_on_backward n hn p hν hΛ a M _ha ha1 hM
  refine ⟨β, hβ, hβ1, ?_⟩
  intro A _ U hU x₀ t₀ r k hr hQ u G hu hfloor hsmall
  have hsub : measureToPointBackwardCylinder x₀ t₀ r p ⊆ measureToPointCylinder x₀ t₀ r p :=
    Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))
  exact htest A U hU x₀ t₀ r k hr ((closure_mono hsub).trans hQ) u G hu
    (ae_mono (Measure.restrict_mono hsub le_rfl) hfloor) hsmall

/-- The structural centered lower bound in the prototype geometry of `eq:weak-harnack`. -/


theorem exists_centered_lower_iteration (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (a M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A] (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (x₀ : PParabolic.Space n) (t₀ r μ : ℝ), 0 < r →
      closure (measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ y ∂volume.restrict (measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      volume {y | y ∈ measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} ≤
        ENNReal.ofReal β * volume (measureToPointCylinder x₀ t₀ r p) →
      ∀ᵐ y ∂volume.restrict
        (measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p), μ+a*M ≤ u y := by
  obtain ⟨νb,hνb,hνb1,hback⟩ := exists_backward_lower_iteration n hn p hν hΛ a M ha ha1 hM
  let ν := (1/2:ℝ)^((n:ℝ)+p.val)*νb/2
  have hd : 0 < (n:ℝ)+p.val := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) p.pos
  have hρ0 : 0 < (1/2:ℝ)^((n:ℝ)+p.val) := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : (1/2:ℝ)^((n:ℝ)+p.val) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd
  have hν : 0 < ν := div_pos (mul_pos hρ0 hνb) (by norm_num)
  have hν1 : ν < 1 := by
    have h := mul_le_of_le_one_left hνb.le hρ1.le
    dsimp only [ν]
    linarith only [h,hνb1]
  refine ⟨ν,hν,hν1,?_⟩
  intro A _ U hU x₀ t₀ r μ hr hQ u G hu hfloor hsmall
  let R := r/2
  let τ := t₀+Real.rpow (3*r/8) p.val/2
  have hR : 0 < R := div_pos hr (by norm_num)
  have houter : closure (measureToPointCylinder x₀ τ R p) ⊆ measureToPointCylinder x₀ t₀ r p :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_shifted_outer_closure_subset p x₀ t₀ hr
  have houter' : measureToPointCylinder x₀ τ R p ⊆ measureToPointCylinder x₀ t₀ r p :=
    subset_closure.trans houter
  have hQsmall : closure (measureToPointCylinder x₀ τ R p) ⊆ U :=
    houter.trans (subset_closure.trans hQ)
  have hfloorSmall : ∀ᵐ y ∂volume.restrict (measureToPointCylinder x₀ τ R p), μ ≤ u y :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume houter')).ae_le hfloor
  have hrad0 : measureToPointBackwardRadius 0 = 1 := by norm_num [measureToPointBackwardRadius]
  have hlevel0 : measureToPointBackwardLevel μ M a 0 = μ+M := by
    dsimp only [measureToPointBackwardLevel]
    simp only [pow_zero,div_one]
    ring
  have hQ0 : measureToPointBackwardNestedCylinder x₀ τ R p 0 =
      measureToPointBackwardCylinder x₀ τ R p := by
    simp only [measureToPointBackwardNestedCylinder,measureToPointBackwardCylinder,hrad0,mul_one]
  have hlow : measureToPointBackwardLowSet x₀ τ R p u μ M a 0 ⊆
      {y | y ∈ measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} := by
    intro y hy
    have hyQ : y ∈ measureToPointBackwardCylinder x₀ τ R p := by rw [← hQ0]; exact hy.1
    have hyCentered : y ∈ measureToPointCylinder x₀ τ R p :=
      ⟨hyQ.1,hyQ.2.1,hyQ.2.2.trans (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hR _))⟩
    have hlevel := hy.2
    rw [hlevel0] at hlevel
    exact ⟨houter' hyCentered,hlevel.le⟩
  have hratio : volume (measureToPointBackwardCylinder x₀ τ R p) =
      ENNReal.ofReal ((1/2:ℝ)^((n:ℝ)+p.val)/2) * volume (measureToPointCylinder x₀ t₀ r p) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_backward_centered_volume_ratio p x₀ t₀ τ hr (by norm_num : (0:ℝ)<1/2)
    simpa only [show r*(1/2:ℝ) = r/2 by ring,Real.rpow_eq_pow] using h
  have hmass : ENNReal.ofReal ν*volume (measureToPointCylinder x₀ t₀ r p) =
      ENNReal.ofReal νb*volume (measureToPointBackwardNestedCylinder x₀ τ R p 0) := by
    rw [hQ0,hratio,← mul_assoc,← ENNReal.ofReal_mul hνb.le]
    congr 1
    congr 1
    dsimp only [ν]
    ring
  have hsmallBack : volume (measureToPointBackwardLowSet x₀ τ R p u μ M a 0) ≤
      ENNReal.ofReal νb*volume (measureToPointBackwardNestedCylinder x₀ τ R p 0) :=
    (measure_mono hlow).trans (hsmall.trans_eq hmass)
  have h := hback A U hU x₀ τ R μ hR hQsmall u G hu hfloorSmall hsmallBack
  have hwidth : 3*R/4 = 3*r/8 := by dsimp only [R]; ring
  rw [hwidth] at h
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_centered_inner_subset p x₀ t₀ hr))).ae_le h


open Regularity.Internal.LocalEnergy.Degenerate
  (IsL2LebesgueSlice endpoint_comparison_of_interior_windows integrable_capped_quadratic_profile
    capped_energy_right_trace_on_source capped_energy_left_trace_on_source
    integral_time_derivative_localization)
open Equation.Internal.LocalEnergy.Weak
  (cappedEnergyTimeWindow cappedEnergyTimeWindow_admissible cappedEnergyTimeWindow_contDiff)

/-- In dimension at least two and for p > 2, a nonnegative structural weak supersolution on a slab
over a precompact open base, with a smooth compactly supported cutoff valued in [0, 1], a
right-averaged initial deficit and a left L² endpoint trace, has weighted final squared deficit
bounded by the initial contribution with coefficient one plus the cutoff error. -/
private theorem exists_quadratic_deficit_endpoint_of_trace (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      ∀ (D : Set (Space n)), IsOpen D → IsCompact (closure D) →
      ∀ (s t : ℝ), s < t → closure D ×ˢ Ioo s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), 0 ≤ u z) →
      ∀ (η : Space n → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) →
      ∀ k : ℝ, 0 < k → ∀ E₀ : ℝ,
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D,
          (min k (deficit k u (x,s+a)))^2 * (η x)^p.val)-E₀|) (𝓝[>] 0) (𝓝 0) →
      IsL2LebesgueSlice D u t (-1) →
      (∫ x in D, (min k (deficit k u (x,t)))^2 * (η x)^p.val) ≤
        E₀ +
          C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
  obtain ⟨C, hC, hY⟩ := exists_structural_cutoff_young_constant p hν hΛ
  refine ⟨2*(C+1), by positivity, ?_⟩
  intro A _ U u G hu D hD hcD s t hst hQ hnon η hη hcη hsη hη01 B hB hgrad k hk E₀ hER ht
  have hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  let μx := spatialMeasure D
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let w := deficit k u
  let H := deficitGradient k u G
  let E := fun r => ∫ x in D, (min k (w (x,r)))^2 * (η x)^p.val
  have hsub : spaceTimeCylinder D s t ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have hu₀ := hu.restrict (hD.prod isOpen_Ioo) hsub
  have hum := hu₀.1.rawEnergy.1
  have hum' : AEStronglyMeasurable u (cylinderMeasure D s t) := by
    rwa [show cylinderMeasure D s t = volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict _ _]
  have hEi : IntegrableOn E (Ioo s t) :=
    integrable_capped_quadratic_profile hb.measure_lt_top.ne hk.le p.pos.le u hum' η hη.continuous hη01
  have hηm : AEStronglyMeasurable (fun x => (η x)^p.val) μx :=
    (hη.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hηp : ∀ᵐ x ∂μx, 0 ≤ (η x)^p.val ∧ (η x)^p.val ≤ 1 := Eventually.of_forall fun x =>
    ⟨Real.rpow_nonneg (hη01 x).1 _, Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le⟩
  have hEL := capped_energy_left_trace_on_source D hD.measurableSet hb.measure_lt_top.ne
    hst hk.le u hum ht _ hηm hηp
  apply endpoint_comparison_of_interior_windows hst E hEi hER hEL
  intro ε hε hgap
  let a := s+ε/2
  let c := t-ε/2
  let e := t-3*ε/4
  let θ := cappedEnergyTimeWindow s (t-2*ε) ε
  have hae : a < e := by dsimp only [a,e]; linarith
  have hec : e < c := by dsimp only [e,c]; linarith
  have hsc : a < c := hae.trans hec
  have hθ : ContDiff ℝ ∞ θ := cappedEnergyTimeWindow_contDiff _ _ _
  obtain ⟨_, hcθ, hsθ, hθ01⟩ := cappedEnergyTimeWindow_admissible hε
    (show s+ε ≤ t-2*ε by linarith) (show t-2*ε+ε < t by linarith)
  have hsθ' : tsupport θ ⊆ Ioo a e := by
    have hh := Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support hε
      (show s+ε ≤ t-2*ε by linarith)
    intro r hr
    have hz := hh hr
    dsimp only [a, e]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let φ := fun z : Space n × ℝ => θ z.2 * (η z.1)^p.val
  have hφ : ContDiff ℝ 1 φ :=
    ((hθ.of_le (by simp)).comp contDiff_snd).mul
      (((hη.of_le (by simp)).comp contDiff_fst).rpow_const_of_le (by simpa using p.one_lt.le))
  have hsφ₀ : tsupport φ ⊆ tsupport η ×ˢ tsupport θ := by
    apply closure_minimal _ ((isClosed_tsupport η).prod (isClosed_tsupport θ))
    intro z hz
    refine ⟨subset_tsupport η ?_, subset_tsupport θ (mul_ne_zero_iff.mp hz).1⟩
    intro hηz
    exact (mul_ne_zero_iff.mp hz).2 (by rw [hηz, Real.zero_rpow p.pos.ne'])
  have hcφ : HasCompactSupport φ :=
    (hcη.isCompact.prod hcθ.isCompact).of_isClosed_subset (isClosed_tsupport φ) hsφ₀
  have hsφ : tsupport φ ⊆ spaceTimeCylinder D a e :=
    hsφ₀.trans (Set.prod_mono hsη hsθ')
  have hφ0 (z : Space n × ℝ) : 0 ≤ φ z := mul_nonneg (hθ01 _).1 (Real.rpow_nonneg (hη01 _).1 _)
  have hac : Icc a c ⊆ Ioo s t := fun r hr =>
    ⟨by dsimp only [a] at hr; linarith [hr.1], by dsimp only [c] at hr; linarith [hr.2]⟩
  have hlocal : closure D ×ˢ Icc a c ⊆ U := (Set.prod_mono subset_rfl hac).trans hQ
  have hu' := hu.restrict (hD.prod isOpen_Ioo)
    ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hlocal)
  have hw' := deficit_isWeakSubsolutionWith hn hp (ν := ν) (Λ := Λ) hD hsc hu' k
  have hE := hu.1.rawEnergy.2.2 D hD hcD a c hsc hlocal
  have hEw : HasEnergyOn p D a c w H := by
    have h := HasEnergyOn.Internal.add_const_bounded hb
      (HasEnergyOn.Internal.neg_value_gradient (HasEnergyOn.Internal.min_const hD hb hE k)) k
    have hw_eq : (fun z => -(min (u z) k) + k) = w := by
      funext z
      rcases le_total (u z) k with hz | hz
      · rw [min_eq_left hz]; simp only [w, deficit, max_eq_left (sub_nonneg.mpr hz)]; ring
      · rw [min_eq_right hz]; simp only [w, deficit, max_eq_right (sub_nonpos.mpr hz), neg_add_cancel]
    have hH_eq : (fun z => -(if u z < k then G z else 0)) = H := by
      funext z
      by_cases hz : u z < k <;> simp [H, deficitGradient, hz]
    rw [hw_eq, hH_eq] at h
    exact h
  have hμ {x y : ℝ} : cylinderMeasure D x y = volume.restrict (spaceTimeCylinder D x y) :=
    Measure.prod_restrict _ _
  have hwn : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ w z ∧ w z ≤ k := by
    rw [hμ]
    filter_upwards [ae_mono (Measure.restrict_mono
      (Set.prod_mono subset_rfl (Ioo_subset_Icc_self.trans hac)) le_rfl) hnon] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith) hk.le⟩
  let μ := cylinderMeasure D a e
  have hsig := Internal.quadratic_sub_nonpos (ν := ν) (Λ := Λ) hn hD hb le_rfl hae hec
    hw' hEw hk.le hwn hφ hcφ hsφ hφ0
  have hm : μ ≤ volume := by change cylinderMeasure D a e ≤ volume; rw [hμ]; exact Measure.restrict_le_self
  have hsubE : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hec.le) le_rfl)
  let dη := fun z : Space n × ℝ => η z.1
  have hdη : ContDiff ℝ ∞ dη := hη.comp contDiff_fst
  have hspace (z : Space n × ℝ) :
      testSpatialGradient φ z =
        (θ z.2*(p.val*η z.1^(p.val-1))) • smoothSpatialGradient η z.1 := by
    rw [Regularity.Internal.LocalEnergy.Power.testSpatialGradient_temporal_mul_power p
      (hdη.differentiable (by simp) z) (hθ.differentiable (by simp) z.2)]
    rw [(Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hη z).1]
  have htime (z : Space n × ℝ) :
      testTimeDerivative φ z = η z.1^p.val * deriv θ z.2 := by
    rw [Regularity.Internal.LocalEnergy.Power.testTimeDerivative_temporal_mul_power p
      (hdη.differentiable (by simp) z) (hθ.differentiable (by simp) z.2),
      (Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hη z).2,
      mul_zero, mul_zero, add_zero, mul_comm]
  have hF : ∀ᵐ z ∂μ, -(C*(w z)^p.val*‖smoothSpatialGradient η z.1‖^p.val*θ z.2) ≤
      inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) := by
    filter_upwards [ae_flux_bounds p (ν := ν) (Λ := Λ) A hm,
      ae_mono hsubE hwn, ae_mono hm (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hz hwz hgrowth
    have hc := (hz (H z) (smoothSpatialGradient η z.1)).1
    have hh := hY (A z (H z)) (H z) (smoothSpatialGradient η z.1) (w z) (η z.1)
      (hη01 _).1 (hgrowth (H z))
    have hh' : |(p.val * η z.1^(p.val-1)*w z)*inner ℝ (A z (H z)) (smoothSpatialGradient η z.1)| ≤
        (ν/2)*(η z.1^p.val*‖H z‖^p.val)+C*((w z)^p.val*‖smoothSpatialGradient η z.1‖^p.val) := by
      simpa only [abs_of_nonneg hwz.1] using hh
    rw [hspace, inner_add_right, smul_smul, real_inner_smul_right, real_inner_smul_right]
    change _ ≤ θ z.2 * η z.1^p.val * inner ℝ (A z (H z)) (H z) + _
    have h₁ := mul_le_mul_of_nonneg_left hc
      (mul_nonneg (hθ01 z.2).1 (Real.rpow_nonneg (hη01 z.1).1 p.val))
    have h₂ := mul_le_mul_of_nonneg_left ((neg_le_abs
      ((p.val * η z.1^(p.val-1)*w z)*inner ℝ (A z (H z)) (smoothSpatialGradient η z.1))).trans hh')
      (hθ01 z.2).1
    have h₃ : 0 ≤ θ z.2*(ν/2)*(η z.1^p.val*‖H z‖^p.val) :=
      mul_nonneg (mul_nonneg (hθ01 z.2).1 (by positivity))
        (mul_nonneg (Real.rpow_nonneg (hη01 z.1).1 _) (Real.rpow_nonneg (norm_nonneg _) _))
    linarith only [h₁, h₂, h₃]
  let : IsFiniteMeasure (volume.restrict (Ioo a e) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a e))))
  have hfini : Integrable (fun z => inner ℝ (A z (H z))
      (φ z • H z + w z • testSpatialGradient φ z)) μ := by
    have hφm : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
    have hdφm := memLp_testSpatialGradient_C1 hφ hcφ ⊤ μ
    exact Analysis.Internal.integrable_dual_inner p (memLp_flux p (ν := ν) (Λ := Λ) A hm
      (hEw.gradient_memLp.mono_measure hsubE))
      ((hφm.smul (hEw.gradient_memLp.mono_measure hsubE)).add
        ((hEw.value_memLp.mono_measure hsubE).smul hdφm))
  have hflux : -(C*k^p.val*B^p.val*(volume D).toReal*(t-s)) ≤
      ∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) ∂μ := by
    have H₀ : ∀ᵐ z ∂μ, -(C*k^p.val*B^p.val) ≤ inner ℝ (A z (H z))
        (φ z • H z + w z • testSpatialGradient φ z) := by
      filter_upwards [hF, ae_mono hsubE hwn] with z hz hzw
      apply le_trans _ hz
      apply neg_le_neg
      have h₁ := Real.rpow_le_rpow hzw.1 hzw.2 p.pos.le
      have h₂ := Real.rpow_le_rpow (norm_nonneg _) (hgrad z.1) p.pos.le
      have h₃ := mul_nonneg hC (Real.rpow_nonneg hzw.1 p.val)
      exact (mul_le_of_le_one_right (mul_nonneg h₃ (Real.rpow_nonneg (norm_nonneg _) p.val)) (hθ01 z.2).2).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC) h₂ (Real.rpow_nonneg (norm_nonneg _) p.val)
          (mul_nonneg hC (Real.rpow_nonneg hk.le p.val)))
    have H₁ := integral_mono_ae (integrable_const _) hfini H₀
    rw [integral_const, Measure.real] at H₁
    have heq : (μ univ).toReal = (volume D).toReal*(e-a) := by
      change ((μx.prod (volume.restrict (Ioo a e))) univ).toReal = _
      rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hae.le)]
    rw [show (μ univ).toReal = _ from heq, smul_eq_mul] at H₁
    apply le_trans _ H₁
    have he₁ : e-a ≤ t-s := by dsimp only [e,a]; linarith
    have h := mul_le_mul_of_nonneg_left he₁
      (show 0 ≤ C*k^p.val*B^p.val*(volume D).toReal by positivity)
    linarith only [h]
  have htime_eq : (∫ z, w z ^ 2 / 2 * testTimeDerivative φ z ∂μ) =
      (1/2 : ℝ) * (∫ r in Ioo s t, E r * deriv θ r) := by
    let W := fun z : Space n × ℝ => (min k (w z))^2*(η z.1)^p.val
    have hW : Integrable W μ := by
      have hv := (hEw.value_memLp.mono_measure hsubE).aestronglyMeasurable
      refine (integrable_const (k^2)).mono'
        ((((continuous_const.min continuous_id).comp_aestronglyMeasurable hv).pow 2).mul
          ((hη.continuous.rpow_const (fun _ => Or.inr p.pos.le)).comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards [ae_mono hsubE hwn] with z hz
      rw [Real.norm_of_nonneg (show 0 ≤ W z from mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hη01 z.1).1 _))]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one (hη01 z.1).1 (hη01 z.1).2 p.pos.le) |>.trans
        (pow_le_pow_left₀ (le_min hk.le hz.1) (min_le_left _ _) 2)
    have hθm : MemLp (deriv θ) ⊤ (volume.restrict (Ioo a e)) :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have hi : Integrable (fun z => W z * deriv θ z.2) μ := hW.mul_of_top_left (hθm.comp_snd μx)
    have heq : (fun z => w z^2/2*testTimeDerivative φ z) =ᵐ[μ]
        fun z => (1/2 : ℝ)*(W z*deriv θ z.2) := by
      filter_upwards [ae_mono hsubE hwn] with z hz
      simp only [htime, W, min_eq_right hz.2]
      ring
    rw [integral_congr_ae heq, integral_const_mul]
    congr 1
    change (∫ z, W z * deriv θ z.2 ∂μx.prod (volume.restrict (Ioo a e))) = _
    rw [integral_prod_symm _ hi]
    simp_rw [integral_mul_const]
    apply integral_time_derivative_localization E θ hsθ' hsθ
  change -(∫ z, w z^2/2 * testTimeDerivative φ z ∂μ) +
    (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) ∂μ) ≤ 0 at hsig
  rw [htime_eq] at hsig
  linarith only [hsig, hflux, show 0 ≤ k^p.val*B^p.val*(volume D).toReal*(t-s) by positivity]

/-- In dimension at least two and for p > 2, a nonnegative structural weak supersolution on a slab
over a precompact open base, with a smooth compactly supported cutoff valued in [0, 1] and the
one-sided L² traces at both endpoints, has weighted final squared deficit bounded by the initial
one plus the cutoff error. -/
theorem exists_quadratic_deficit_endpoint (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      ∀ (D : Set (Space n)), IsOpen D → IsCompact (closure D) →
      ∀ (s t : ℝ), s < t → closure D ×ˢ Ioo s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), 0 ≤ u z) →
      ∀ (η : Space n → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) →
      ∀ k : ℝ, 0 < k → IsL2LebesgueSlice D u s 1 → IsL2LebesgueSlice D u t (-1) →
      (∫ x in D, (min k (deficit k u (x,t)))^2 * (η x)^p.val) ≤
        (∫ x in D, (min k (deficit k u (x,s)))^2 * (η x)^p.val) +
          C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
  obtain ⟨C, hC, htest⟩ := exists_quadratic_deficit_endpoint_of_trace n hn p hp hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ U u G hu D hD hcD s t hst hQ hnon η hη hcη hsη hη01 B hB hgrad k hk hs ht
  have hsub : spaceTimeCylinder D s t ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have hum := (hu.restrict (hD.prod isOpen_Ioo) hsub).1.rawEnergy.1
  have hηm : AEStronglyMeasurable (fun x => (η x)^p.val) (volume.restrict D) :=
    (hη.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hηp : ∀ᵐ x ∂volume.restrict D, 0 ≤ (η x)^p.val ∧ (η x)^p.val ≤ 1 :=
    Eventually.of_forall fun x =>
      ⟨Real.rpow_nonneg (hη01 x).1 _, Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le⟩
  have hr := capped_energy_right_trace_on_source D hD.measurableSet
    (hcD.isBounded.subset subset_closure).measure_lt_top.ne hst hk.le u hum hs _ hηm hηp
  exact htest A U u G hu D hD hcD s t hst hQ hnon η hη hcη hsη hη01 B hB hgrad k hk _ hr ht

/-- In dimension at least two and for p > 2, a nonnegative structural weak supersolution on an
open domain containing the buffered cylinder persists from an initial right L² slice with a
fraction at least γ strictly above k to a fraction at least γ/8 strictly above γ*k/8 at each
later time in the early window with a left L² slice. -/
theorem exists_positive_fraction_persistence (n : ℕ) (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r k gamma s : ℝ) (y : Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (Aop : StructureOperator n) [IsPStructure p ν Λ Aop] (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n), IsOpen U →
      (quantitativePhysicalBall y (2*r) ×ˢ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
      IsWeakSupersolutionWith p Aop U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      IsL2LebesgueSlice (quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (quantitativePhysicalBall y r) ≤
        volume {x | x ∈ quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
      IsL2LebesgueSlice (quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      ENNReal.ofReal (gamma/8) * volume (quantitativePhysicalBall y r) ≤
        volume {x | x ∈ quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
  have hppos : 0 < p.val := lt_trans (by norm_num : (0:ℝ) < 2) hp
  have hendpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ (r k gamma s : ℝ) (y : Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (Aop : StructureOperator n) [IsPStructure p ν Λ Aop] (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n), IsOpen U →
      (quantitativePhysicalBall y (2*r) ×ˢ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
      IsWeakSupersolutionWith p Aop U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      IsL2LebesgueSlice (quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (quantitativePhysicalBall y r) ≤
        volume {x | x ∈ quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
      IsL2LebesgueSlice (quantitativePhysicalBall y (3*r/2)) u tau (-1) →
      (∫ x in quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
        (1-gamma/2)*k^2*(volume (quantitativePhysicalBall y r)).toReal := by
    have hcomparison :
      ∃ A : ℝ, 0 < A ∧ ∀ (r k gamma s : ℝ) (y : Space n),
        0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
        ∀ (Aop : StructureOperator n) [IsPStructure p ν Λ Aop] (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
          (G : Space n × ℝ → HilbertVec n), IsOpen U →
        (quantitativePhysicalBall y (2*r) ×ˢ
          Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val))) ⊆ U →
        IsWeakSupersolutionWith p Aop U u G →
        (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        IsL2LebesgueSlice (quantitativePhysicalBall y (3*r/2)) u s 1 →
        ∀ tau : ℝ, tau ∈ Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val)) →
        IsL2LebesgueSlice (quantitativePhysicalBall y (3*r/2)) u tau (-1) →
        (∫ x in quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (∫ x in quantitativePhysicalBall y ((1+gamma/(5*(n : ℝ)))*r), (max (k-u (x,s)) 0)^2) +
            A*k^p.val*(tau-s)/((gamma/(5*(n : ℝ)))*r)^p.val*
              (volume (quantitativePhysicalBall y r)).toReal := by
      obtain ⟨Ctest,hCtest,henergy⟩ := exists_quadratic_deficit_endpoint n hn p hp hν hΛ
      obtain ⟨K,hK,hcutoff⟩ := Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
      let A := (Ctest+1)*(K+1)^p.val*((2 : ℝ)^n+1)
      have hA : 0 < A := by dsimp only [A]; positivity
      refine ⟨A,hA,?_⟩
      intro r k gamma s y hr hk hg hg1 Aop _ U u G _hU hcover hu hnon hs tau ht hgood
      let D := quantitativePhysicalBall y (3*r/2)
      let eps := gamma/(5*(n : ℝ))
      let R := (1+eps)*r
      have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : 0 < 5*(n : ℝ) := by linarith only [hnR]
      have heps : 0 < eps := div_pos hg hn0
      have heps_small : eps < 1/2 := by
        apply (div_lt_iff₀ hn0).mpr
        linarith only [hg1,hnR]
      have hR : r < R := by dsimp only [R]; nlinarith only [heps,hr]
      have hRD : R < 3*r/2 := by dsimp only [R]; nlinarith only [heps_small,hr]
      have hBsub : quantitativePhysicalBall y r ⊆ D := by
        intro x hx
        exact (show PParabolic.spatialLength (x-y) < r from hx).trans (by linarith only [hr])
      have hRsub : quantitativePhysicalBall y R ⊆ D := by
        intro x hx
        exact (show PParabolic.spatialLength (x-y) < R from hx).trans hRD
      have hcl : closure D ⊆ quantitativePhysicalBall y (2*r) := by
        have hlen : Continuous (fun x : Space n => PParabolic.spatialLength (x-y)) := by
          simp only [PParabolic.Analysis.spatialLength_eq_norm]
          exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
        have hclosed : closure D ⊆ {x | PParabolic.spatialLength (x-y) ≤ 3*r/2} :=
          closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < 3*r/2 from hx).le)
            (isClosed_le hlen continuous_const)
        exact fun x hx => (hclosed hx).trans_lt (by linarith only [hr] : 3*r/2 < 2*r)
      have hQ : closure D ×ˢ Ioo s tau ⊆ U :=
        (Set.prod_mono hcl (Ioo_subset_Ioo le_rfl ht.2.le)).trans hcover
      have hDU : D ×ˢ Ioo s tau ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
      have hnsource : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s tau), 0 ≤ u z :=
        hnon.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
      obtain ⟨f,_L,hf,hcf,_hL,hf01,hfone,hsf,hgrad⟩ := hcutoff y r R hr hR
      have hB : 0 ≤ K/(R-r) := div_nonneg hK.le (sub_pos.mpr hR).le
      have hcompact : IsCompact (closure D) :=
        (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).isCompact_closure
      have henergy' := henergy Aop U u G hu D (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (3*r/2))
        hcompact s tau ht.1 hQ hnsource f hf hcf (hsf.trans hRsub) hf01
          (K/(R-r)) hB hgrad k hk hs hgood
      simp only [deficit] at henergy'
      have hDf : volume D ≠ ⊤ := (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).measure_lt_top.ne
      let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
      have hcS := Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,s)) hs.1.aestronglyMeasurable
      have hcT := Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic (volume.restrict D) hk.le (fun x => u (x,tau)) hgood.1.aestronglyMeasurable
      have hfzero : ∀ x ∉ quantitativePhysicalBall y R, f x = 0 := by
        intro x hx
        exact image_eq_zero_of_notMem_tsupport (fun ht => hx (hsf ht))
      have hsandT := (Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
        (quantitativePhysicalBall y r) (quantitativePhysicalBall y R)
        (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
        (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
        (fun x => (min k (max (k-u (x,tau)) 0))^2) f hppos hcT
        (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).1
      have hsandS := (Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich (volume.restrict D)
        (quantitativePhysicalBall y r) (quantitativePhysicalBall y R)
        (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet
        (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet
        (fun x => (min k (max (k-u (x,s)) 0))^2) f p.pos hcS
        (Eventually.of_forall fun _ => sq_nonneg _) hf.continuous.aestronglyMeasurable hf01 hfone hfzero).2
      rw [Measure.restrict_restrict (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet,
        inter_eq_left.mpr hBsub] at hsandT
      rw [Measure.restrict_restrict (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y R).measurableSet,
        inter_eq_left.mpr hRsub] at hsandS
      have hrightOrder : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,s) := by
        apply Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s tau ht.1 u hnsource hs.1
        simpa only [one_mul] using hs.2
      have hleftOrder : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,tau) := by
        apply Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s tau ht.1 u hnsource hgood.1
        simpa only [neg_one_mul,← sub_eq_add_neg] using hgood.2
      have htermEq : (∫ x in quantitativePhysicalBall y r, (min k (max (k-u (x,tau)) 0))^2) =
          ∫ x in quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2 := by
        apply integral_congr_ae
        filter_upwards [hleftOrder.filter_mono (ae_mono (Measure.restrict_mono hBsub le_rfl))] with x hx
        rw [min_eq_right (max_le (by linarith only [hx]) hk.le)]
      have hbotEq : (∫ x in quantitativePhysicalBall y R, (min k (max (k-u (x,s)) 0))^2) =
          ∫ x in quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2 := by
        apply integral_congr_ae
        filter_upwards [hrightOrder.filter_mono (ae_mono (Measure.restrict_mono hRsub le_rfl))] with x hx
        rw [min_eq_right (max_le (by linarith only [hx]) hk.le)]
      rw [htermEq] at hsandT
      rw [hbotEq] at hsandS
      have hcompare : (∫ x in quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
          (∫ x in quantitativePhysicalBall y R, (max (k-u (x,s)) 0)^2)+
            Ctest*k^p.val*(K/(R-r))^p.val*(volume D).toReal*(tau-s) := by
        linarith only [hsandT,hsandS,henergy']
      have herror : Ctest*k^p.val*(K/(R-r))^p.val*(volume D).toReal*(tau-s) ≤
          A*k^p.val*(tau-s)/(eps*r)^p.val*(volume (quantitativePhysicalBall y r)).toReal := by
        have hd : R-r = eps*r := by dsimp only [R]; ring
        have hVol : (volume D).toReal ≤ (2:ℝ)^n*(volume (quantitativePhysicalBall y r)).toReal := by
          calc
            _ ≤ (volume (quantitativePhysicalBall y (2*r))).toReal := ENNReal.toReal_mono
              (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (2*r)).measure_lt_top.ne
                (measure_mono (subset_closure.trans hcl))
            _ = _ := by
              rw [Regularity.Internal.LocalEnergy.Degenerate.volume_physical_ball_homothety y r (2:ℝ) (by norm_num),ENNReal.toReal_mul,
                ENNReal.toReal_ofReal (pow_nonneg (by norm_num) n)]
        have hcoeff : Ctest*K^p.val*(2:ℝ)^n ≤ A := by
          apply mul_le_mul
          · exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (Real.rpow_le_rpow hK.le (le_add_of_nonneg_right zero_le_one) p.pos.le)
                (Real.rpow_nonneg hK.le _) (by linarith only [hCtest])
          · exact le_add_of_nonneg_right zero_le_one
          · exact pow_nonneg (by norm_num) n
          · exact mul_nonneg (by linarith only [hCtest]) (Real.rpow_nonneg (by linarith only [hK]) _)
        have hfactor : 0 ≤ k^p.val*(tau-s)/(eps*r)^p.val*(volume (quantitativePhysicalBall y r)).toReal := by
          exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hk.le _)
            (sub_pos.mpr ht.1).le) (Real.rpow_nonneg (mul_pos heps hr).le _)) ENNReal.toReal_nonneg
        rw [hd,Real.div_rpow hK.le (mul_pos heps hr).le]
        calc
          _ ≤ Ctest*k^p.val*(K^p.val/(eps*r)^p.val)*
              ((2:ℝ)^n*(volume (quantitativePhysicalBall y r)).toReal)*(tau-s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hVol (mul_nonneg
                (mul_nonneg hCtest.le (Real.rpow_nonneg hk.le _))
                  (div_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (mul_pos heps hr).le _))))
              (sub_pos.mpr ht.1).le
          _ = (Ctest*K^p.val*(2:ℝ)^n)*(k^p.val*(tau-s)/(eps*r)^p.val*
              (volume (quantitativePhysicalBall y r)).toReal) := by ring
          _ ≤ A*(k^p.val*(tau-s)/(eps*r)^p.val*(volume (quantitativePhysicalBall y r)).toReal) :=
            mul_le_mul_of_nonneg_right hcoeff hfactor
          _ = _ := by ring
      exact hcompare.trans (add_le_add le_rfl herror)
    obtain ⟨A,hA,hcomp⟩ := hcomparison
    let C := 4*A*(5*(n : ℝ))^p.val
    have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have hC : 0 < C := mul_pos (mul_pos (by norm_num) hA)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn0)) _)
    refine ⟨C,hC,?_⟩
    intro r k gamma s y hr hk hg hg1 Aop _ U u G hU hcover hu hnon hs hdonor tau ht hgood
    have he := hcomp r k gamma s y hr hk hg hg1 Aop U u G hU hcover hu hnon hs tau ht hgood
    obtain ⟨_hi,hinit⟩ := Regularity.Internal.LocalEnergy.Degenerate.positive_level_initial_shell_energy hn r k gamma s
      (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) y hr hk hg hg1
      (ht.1.trans ht.2) U u hcover hnon hs hdonor
    have htime : tau-s ≤ k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val) := by
      have hh : tau < s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n : ℝ))^p.val) := ht.2
      linarith only [hh]
    have herror := Regularity.Internal.LocalEnergy.Degenerate.positive_level_intrinsic_error hn0 p.val A r k gamma (tau-s) hA hr hk hg htime
    have herr := mul_le_mul_of_nonneg_right herror
      (ENNReal.toReal_nonneg (a := volume (quantitativePhysicalBall y r)))
    linarith only [he,hinit,herr]
  obtain ⟨C,hC,hterminal⟩ := hendpoint
  refine ⟨C,hC,?_⟩
  intro r k gamma s y hr hk hg hg1 Aop _ U u G hU hcover hu hnon hs hdonor tau ht hgood
  have he := hterminal r k gamma s y hr hk hg hg1 Aop U u G hU hcover
    hu hnon hs hdonor tau ht hgood
  have havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,tau-a)-u (x,tau)) 2
        (volume.restrict (quantitativePhysicalBall y (3*r/2)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hgood.2
  obtain ⟨hm,hnon_tau⟩ := Regularity.Internal.LocalEnergy.Degenerate.positive_level_terminal_slice r s tau _ y hr ht.1 ht.2 U u
    hcover hnon hgood.1 havg
  let mu : Measure (Space n) := volume.restrict (quantitativePhysicalBall y r)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top.ne
  have h := Regularity.Internal.LocalEnergy.Degenerate.positive_level_measure_of_quadratic_energy mu (fun x => u (x,tau)) gamma k
    hg hg1 hk hm hnon_tau (by simpa only [mu, Measure.restrict_apply_univ] using he)
  have hmu : mu {x | gamma*k/8 < u (x,tau)} =
      volume {x | x ∈ quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
    dsimp only [mu]
    rw [Measure.restrict_apply' (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet]
    congr 1
    ext x
    exact and_comm
  simpa only [hmu, mu, Measure.restrict_apply_univ] using h

/-- A fixed cutoff for concentric cubes in `subsec:coefficient-equivalences` (forthcoming revision
of arXiv:2610.26466). -/
private theorem exists_cube_cutoff {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (η : Space n → ℝ) (B : ℝ), 0 < B ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball 0 R ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.ball 0 r, η x = 1) ∧ (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) := by
  let χ : ContDiffBump (0 : Space n) := ⟨r,(r+R)/2,hr,by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : Space n → ℝ) := χ.contDiff
  have hg := FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hχ.of_le (by simp))
  have hcg := FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient χ.hasCompactSupport
  obtain ⟨B,hB⟩ := hg.norm.bddAbove_range_of_hasCompactSupport hcg.norm
  refine ⟨χ, max 1 B, zero_lt_one.trans_le (le_max_left _ _), hχ, χ.hasCompactSupport, ?_,
    fun _ => ⟨χ.nonneg, χ.le_one⟩,
    fun x hx => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),
    fun x => (hB (mem_range_self x)).trans (le_max_right _ _)⟩
  rw [χ.tsupport_eq]
  exact Metric.closedBall_subset_ball (by dsimp only [χ]; linarith)

/-- For an integrable function on the cylinder and an integrable initial datum on a
finite-measure spatial set, vanishing real right averages of the absolute deviation
imply that the right-averaged L¹ norm tends to zero. -/
private theorem right_averaged_l1_trace_of_integral {n : ℕ} {D : Set (Space n)}
    (hDf : volume D ≠ ⊤) {s T : ℝ} (hsT : s < T) (u : Space n × ℝ → ℝ)
    (hu : IntegrableOn u (spaceTimeCylinder D s T))
    (f₀ : Space n → ℝ) (hf₀ : IntegrableOn f₀ D)
    (htrace : ∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
      (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-f₀ x|) < ε*h) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-f₀ x) 1 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0) := by
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo s T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hu' : Integrable u (μ.prod ν) := by
    rw [show μ.prod ν = volume.restrict (spaceTimeCylinder D s T) from Measure.prod_restrict _ _]
    exact hu
  let e := fun z : Space n × ℝ => u z - f₀ z.1
  let F := fun t => ∫ x, |e (x,t)| ∂μ
  have he : Integrable e (μ.prod ν) := hu'.sub (hf₀.comp_fst ν)
  have hFi : Integrable F ν := he.abs.integral_prod_right
  have hF0 (t : ℝ) : 0 ≤ F t := integral_nonneg (fun _ => abs_nonneg _)
  have hm (h : ℝ) (hh : 0 < h) (hhT : h < T-s) :
      (∫⁻ a in Ioo 0 h, eLpNorm (fun x => e (x,s+a)) 1 μ) =
        ENNReal.ofReal (∫ t in Ioo s (s+h), F t) := by
    have hc : MeasurePreserving (fun a : ℝ => s+a) (volume.restrict (Ioo 0 h))
        (volume.restrict (Ioo s (s+h))) := by
      simpa only [add_sub_cancel_left] using
        Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_right_collar s (s+h)
    have hν : volume.restrict (Ioo s (s+h)) ≤ ν :=
      Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith)) le_rfl
    have hFi' := hc.integrable_comp_of_integrable (hFi.mono_measure hν)
    have hs := hc.quasiMeasurePreserving.ae (ae_mono hν he.prod_left_ae)
    have hnorm :
        (fun a => eLpNorm (fun x => e (x,s+a)) 1 μ) =ᵐ[volume.restrict (Ioo 0 h)]
          fun a => ENNReal.ofReal (F (s+a)) := by
      filter_upwards [hs] with a ha
      change eLpNorm (fun x => e (x,s+a)) 1 μ =
        ENNReal.ofReal (∫ x, |e (x,s+a)| ∂μ)
      rw [eLpNorm_one_eq_lintegral_eNorm ha.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal ha.abs
        (Eventually.of_forall fun _ => abs_nonneg _)]
      exact lintegral_congr fun _ => Real.enorm_eq_ofReal_abs _
    have hFi'' : Integrable (fun a => F (s+a)) (volume.restrict (Ioo 0 h)) := hFi'
    rw [lintegral_congr_ae hnorm, ← ofReal_integral_eq_lintegral_ofReal hFi''
      (Eventually.of_forall fun _ => hF0 _)]
    congr 1
    exact hc.integral_comp (Homeomorph.addLeft s).measurableEmbedding F
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  let δ := (min ε 1).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hδε : ENNReal.ofReal δ ≤ ε := by
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  obtain ⟨d,hd,hsmall⟩ := htrace δ hδ
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr hsT)).filter_mono nhdsWithin_le_nhds] with h hh hhd hhT
  have hh0 : 0 < h := hh
  change ENNReal.ofReal h⁻¹ * (∫⁻ a in Ioo 0 h, eLpNorm (fun x => e (x,s+a)) 1 μ) ≤ ε
  rw [hm h hh0 hhT, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh0.le)]
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hδε
  rw [← div_eq_inv_mul, div_le_iff₀ hh0]
  exact (hsmall h hh0 hhd).le

/-- In dimension at least two and for p > 2, let a structural weak supersolution be nonnegative on
the buffered unit-ball cylinder, with an integrable initial datum identified by a raw
right-averaged trace and a fraction at least γ at or above k > 0 on the unit ball. A fraction at
least β of the radius-four ball then lies strictly above L*k for almost every time in the short
intrinsic interval. -/
theorem exists_donor_persistence_of_right_l1_trace (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ c L β : ℝ, 0 < c ∧ c < 1 ∧ 0 < L ∧ 0 < β ∧ β ≤ 1/2 ∧
      ∀ (k s : ℝ), 0 < k →
      let T := s+c*k^(2-p.val)
      let D := Metric.ball (0 : Space n) 1
      let K := Metric.ball (0 : Space n) 4
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f₀ : Space n → ℝ),
        closure D ×ˢ Icc s T ⊆ U →
        IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s T), 0 ≤ u z) →
        Integrable f₀ (volume.restrict D) →
        (∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-f₀ x|) < ε*h) →
        ENNReal.ofReal γ * volume D ≤ (volume.restrict D) {x | k ≤ f₀ x} →
        ∀ᵐ t ∂volume.restrict (Ioo s T),
          ENNReal.ofReal β * volume K ≤ volume {x | x ∈ K ∧ L*k < u (x,t)} := by
  obtain ⟨C, hC, henergy⟩ := exists_quadratic_deficit_endpoint_of_trace n hn p hp hν hΛ
  let D := Metric.ball (0 : Space n) 1
  let K := Metric.ball (0 : Space n) 4
  let r := 1-γ/(4*(n:ℝ))
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hε : 0 < γ/(4*(n:ℝ)) := by positivity
  have hr : 0 < r := by
    dsimp only [r]
    have h := (div_lt_one (show 0 < 4*(n:ℝ) by positivity)).2
      (show γ < 4*(n:ℝ) by linarith only [hγ1, hnR])
    linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let d := Metric.ball (0 : Space n) r
  let μ := volume.restrict D
  have hdD : d ⊆ D := Metric.ball_subset_ball hr1.le
  have hDK : D ⊆ K := Metric.ball_subset_ball (by norm_num)
  have hD : IsOpen D := Metric.isOpen_ball
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  let V := (volume D).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hvol (R : ℝ) (hR : 0 < R) : volume (Metric.ball (0 : Space n) R) =
      ENNReal.ofReal ((2*R)^n) := by
    simpa only [Fintype.card_fin] using Real.volume_pi_ball (0 : Space n) hR
  have hsmallShell : (volume d).toReal ≥ (1-γ/4)*V := by
    change (volume (Metric.ball (0 : Space n) r)).toReal ≥ (1-γ/4)*
      (volume (Metric.ball (0 : Space n) 1)).toReal
    rw [hvol r hr, hvol 1 one_pos,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) _),
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) _), mul_pow, mul_one]
    have hpow := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ r by linarith) n
    have hcoef : 1 + (n:ℝ)*(r-1) = 1-γ/4 := by dsimp only [r]; field_simp [ne_of_gt hn0]; ring
    rw [hcoef] at hpow
    simpa only [mul_comm (1-γ/4)] using mul_le_mul_of_nonneg_left hpow
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)
  obtain ⟨η, B, hB, hη, hcη, hsη, hη01, hηone, hgrad⟩ := exists_cube_cutoff (n := n) hr hr1
  let c := min (1/2) (γ/(4*C*B^p.val))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hbudget : C*B^p.val*c ≤ γ/4 := by
    have h := (le_div_iff₀ (show 0 < 4*C*B^p.val by positivity)).1
      (min_le_right (1/2 : ℝ) (γ/(4*C*B^p.val)))
    linarith only [show c*(4*C*B^p.val) = 4*(C*B^p.val*c) by ring, h]
  let β := (γ/8)/(4:ℝ)^n
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hβ1 : β ≤ 1/2 := by
    have hpow : 1 ≤ (4:ℝ)^n := one_le_pow₀ (by norm_num)
    exact (div_le_self (by positivity) hpow).trans (by linarith only [hγ1])
  have hVβ : ENNReal.ofReal β * volume K = ENNReal.ofReal (γ/8) * volume D := by
    change ENNReal.ofReal β * volume (Metric.ball (0 : Space n) 4) =
      ENNReal.ofReal (γ/8) * volume (Metric.ball (0 : Space n) 1)
    rw [hvol 4 (by norm_num), hvol 1 one_pos, ← ENNReal.ofReal_mul hβ.le,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ γ/8), mul_pow, mul_one]
    congr 1
    dsimp only [β]
    have hpow : (4:ℝ)^n ≠ 0 := by positivity
    field_simp
  refine ⟨c, γ/8, β, hc, hc1, by positivity, hβ, hβ1, ?_⟩
  intro k s hk T D' K' U A _ u G f₀ hQ hu hnon hf₀ htrace hdonor
  change closure D ×ˢ Icc s T ⊆ U at hQ
  change ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s T), 0 ≤ u z at hnon
  change Integrable f₀ μ at hf₀
  change ENNReal.ofReal γ * volume D ≤ μ {x | k ≤ f₀ x} at hdonor
  have hst : s < T := lt_add_of_pos_right _ (mul_pos hc (Real.rpow_pos_of_pos hk _))
  have hcD : IsCompact (closure D) :=
    Metric.isBounded_ball.isCompact_closure
  have hE := hu.1.rawEnergy.2.2 D hD hcD s T hst hQ
  have hμeq (a b : ℝ) : cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) :=
    Measure.prod_restrict _ _
  let : IsFiniteMeasure (volume.restrict (Ioo s T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D s T) := inferInstanceAs
    (IsFiniteMeasure (μ.prod (volume.restrict (Ioo s T))))
  have huInt : IntegrableOn u (spaceTimeCylinder D s T) := by
    change Integrable u (volume.restrict (spaceTimeCylinder D s T))
    rw [← hμeq]
    exact hE.value_memLp.integrable p.q_one_lt.le
  have htrace' := right_averaged_l1_trace_of_integral hDf hst u huInt f₀ hf₀ htrace
  have hpq : (2 : ℝ≥0∞) ≤ p.q := by
    rw [Exponent.q, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hgood := Regularity.Internal.LocalEnergy.Degenerate.ae_original_l2_lebesgue_slices
    D hDf s T u (hE.value_memLp.mono_exponent hpq)
  have hnonSlice : ∀ᵐ t ∂volume.restrict (Ioo s T), ∀ᵐ x ∂μ, 0 ≤ u (x,t) := by
    rw [← hμeq] at hnon
    have hswap : MeasurePreserving Prod.swap ((volume.restrict (Ioo s T)).prod μ)
        (μ.prod (volume.restrict (Ioo s T))) := Measure.measurePreserving_swap
    exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hnon)
  have htraceE (t : ℝ) (ht : t ∈ Ioo s T) :
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x in D,
          (min k (deficit k u (x,s+a)))^2 * (η x)^p.val)-
            (∫ x in D, (min k (max (k-f₀ x) 0))^2*(η x)^p.val)|) (𝓝[>] 0) (𝓝 0) := by
    refine Regularity.Internal.Resolutivity.Regularity.capped_energy_right_l1_trace_on_source
      D hDf ht.1 hk.le u ?_ f₀ (memLp_one_iff_integrable.mpr hf₀) htrace' _ ?_ ?_
    · change AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder D s t))
      rw [← hμeq]
      exact hE.value_memLp.aestronglyMeasurable.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
    · exact (hη.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
    · exact Eventually.of_forall fun x =>
        ⟨Real.rpow_nonneg (hη01 x).1 _, Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le⟩
  let q (f : Space n → ℝ) (x : Space n) := (min k (max (k-f x) 0))^2
  have hqb (f : Space n → ℝ) (x : Space n) : q f x ≤ k^2 :=
    pow_le_pow_left₀ (le_min hk.le (le_max_right _ _)) (min_le_left _ _) 2
  have he₀ : (∫ x, q f₀ x * (η x)^p.val ∂μ) ≤ (1-γ)*k^2*V := by
    let F : Set (Space n) := {x | k ≤ f₀ x}
    have hF : NullMeasurableSet F μ := nullMeasurableSet_le aemeasurable_const hf₀.1.aemeasurable
    have hqf := Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic μ hk.le f₀ hf₀.1
    have hηm : MemLp (fun x => (η x)^p.val) ⊤ μ :=
      memLp_top_of_bound ((hη.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable) 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hη01 x).1 _)]
          exact Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le)
    have hdom : ∀ᵐ x ∂μ, q f₀ x * (η x)^p.val ≤ Fᶜ.indicator (fun _ => k^2) x := by
      filter_upwards with x
      by_cases hx : x ∈ F
      · change k ≤ f₀ x at hx
        have hnx : x ∉ Fᶜ := fun h => h hx
        simp only [q, max_eq_right (sub_nonpos.mpr hx), min_eq_right hk.le, zero_pow (by decide : 2 ≠ 0),
          zero_mul, indicator_of_notMem hnx, le_refl]
      · rw [indicator_of_mem (mem_compl hx)]
        exact (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le)).trans
          (hqb f₀ x)
    have h := integral_mono_ae (hqf.mul_of_top_left hηm)
      ((integrable_const (k^2)).indicator₀ hF.compl) hdom
    rw [integral_indicator₀ hF.compl, integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at h
    have hMass := measureReal_add_measureReal_compl₀ hF
    simp only [Measure.real] at hMass
    rw [show μ univ = volume D from Measure.restrict_apply_univ D] at hMass
    have hγmass := (ENNReal.toReal_mono (measure_ne_top μ _) hdonor)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le] at hγmass
    apply h.trans
    have hV' : (volume D).toReal = V := rfl
    nlinarith only [hMass, hγmass, hV', sq_nonneg k,
      mul_le_mul_of_nonneg_right (show (μ (Fᶜ)).toReal ≤ (1-γ)*V by linarith) (sq_nonneg k)]
  filter_upwards [hgood, hnonSlice, ae_restrict_mem (μ := volume) (s := Ioo s T) measurableSet_Ioo]
    with t htgood htnon ht
  have hsub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2.le
  have htQ := (Set.prod_mono subset_rfl (Ioo_subset_Icc_self.trans hsub)).trans hQ
  have hin : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2.le)) le_rfl) hnon
  have hbound := henergy A U u G hu D hD hcD s t ht.1 htQ hin
    η hη hcη hsη hη01 B hB.le hgrad k hk _ (htraceE t ht) htgood.2
  have herror : C*k^p.val*B^p.val*V*(t-s) ≤ (γ/4)*k^2*V := by
    have hkcancel : k^p.val*k^(2-p.val) = k^2 := by
      rw [← Real.rpow_add hk, show p.val+(2-p.val) = 2 by ring, Real.rpow_two]
    calc
      _ ≤ C*k^p.val*B^p.val*V*(c*k^(2-p.val)) :=
        mul_le_mul_of_nonneg_left (by dsimp only [T] at ht; linarith [ht.2]) (by positivity)
      _ = (C*B^p.val*c)*(k^p.val*k^(2-p.val))*V := by ring
      _ ≤ _ := by
        rw [hkcancel]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbudget (sq_nonneg k)) hV
  let ft := fun x => u (x,t)
  have hqft := Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic μ hk.le ft htgood.2.1.aestronglyMeasurable
  have hdm : MeasurableSet d := Metric.isOpen_ball.measurableSet
  have hinner := (Regularity.Internal.LocalEnergy.Degenerate.cutoff_energy_sandwich μ d D hdm
    hD.measurableSet (q ft) η p.pos hqft (Eventually.of_forall fun _ => sq_nonneg _)
    hη.continuous.aestronglyMeasurable hη01 hηone
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsη h)))).1
  have hdiff : (μ (dᶜ)).toReal ≤ (γ/4)*V := by
    have hm := measure_add_measure_compl (μ := μ) hdm
    apply_fun ENNReal.toReal at hm
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      Measure.restrict_apply hdm, inter_eq_left.mpr hdD, Measure.restrict_apply_univ] at hm
    change (volume d).toReal + (μ (dᶜ)).toReal = V at hm
    linarith only [hm, hsmallShell]
  have hshell : (∫ x in dᶜ, q ft x ∂μ) ≤ (γ/4)*k^2*V := by
    calc
      _ ≤ ∫ _x in dᶜ, k^2 ∂μ :=
        integral_mono hqft.integrableOn (integrable_const _) (hqb ft)
      _ = k^2*(μ (dᶜ)).toReal := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hdiff (sq_nonneg k)]
  have heq : (∫ x, (max (k-ft x) 0)^2 ∂μ) = ∫ x, q ft x ∂μ := by
    apply integral_congr_ae
    filter_upwards [htnon] with x hx
    dsimp only [q, ft]
    rw [min_eq_right (max_le (by linarith) hk.le)]
  have he : (∫ x, (max (k-ft x) 0)^2 ∂μ) ≤ (1-γ/2)*k^2*(μ univ).toReal := by
    rw [heq, ← integral_add_compl hdm hqft, Measure.restrict_apply_univ]
    change _ ≤ (1-γ/2)*k^2*V
    change (∫ x, q ft x * (η x)^p.val ∂μ) ≤
      (∫ x, q f₀ x * (η x)^p.val ∂μ) + C*k^p.val*B^p.val*V*(t-s) at hbound
    linarith only [hinner, hbound, he₀, herror, hshell]
  have hfrac := Regularity.Internal.LocalEnergy.Degenerate.positive_level_measure_of_quadratic_energy
    μ ft γ k hγ hγ1 hk htgood.2.1.aestronglyMeasurable htnon he
  change ENNReal.ofReal β * volume K ≤ volume {x | x ∈ K ∧ γ/8*k < u (x,t)}
  rw [hVβ]
  rw [show μ univ = volume D from Measure.restrict_apply_univ D,
    show μ {x | γ*k/8 < ft x} = volume ({x | γ*k/8 < ft x} ∩ D) from
      Measure.restrict_apply' hD.measurableSet] at hfrac
  apply hfrac.trans
  apply measure_mono
  rintro x ⟨hx,hxD⟩
  exact ⟨hDK hxD, by
    change γ*k/8 < u (x,t) at hx
    rwa [show γ/8*k = γ*k/8 by ring]⟩

open Regularity.Internal (dr64ReceiverTarget dr64ReceiverLargeRegion dr64ReceiverRegion)

/-- In the normalized forward window of `subsec:coefficient-equivalences` (forthcoming revision of
arXiv:2610.26466), a small low set on the product cylinder gives the floor on a countable cover by
backward receivers. The local tests retain their actual cutoffs. -/
theorem exists_normalized_forward_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ δ > 0, ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 4) 1 8
      Q ⊆ U → IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
      volume (Q ∩ {z | u z ≤ 1}) < ENNReal.ofReal δ →
      (∃ I : Set (dr64ReceiverTarget n), I.Countable ∧
        dr64ReceiverTarget n ⊆ ⋃ q ∈ I, dr64ReceiverRegion p q ∧
        ∀ q ∈ I, closure (dr64ReceiverLargeRegion p q) ⊆ U ∧
          ∀ᵐ z ∂volume.restrict (dr64ReceiverRegion p q), (1/2:ℝ) ≤ u z) ∧
      ∀ᵐ z ∂volume.restrict (dr64ReceiverTarget n), (1/2:ℝ) ≤ u z := by
  obtain ⟨β, hβ, _, htest⟩ :=
    exists_backward_lower_iteration_on_backward n hn p hν hΛ (1/2) 1
      (by norm_num) (by norm_num) one_pos
  let r := min (1/4:ℝ) (4^(-1/p.val))
  have hr : 0 < r := by dsimp only [r]; positivity
  let δ := β*((2*r)^n*r^p.val)
  refine ⟨δ, by dsimp only [δ]; positivity, ?_⟩
  intro U A _ u G Q hQU hu hnon hsmall
  let R (q : dr64ReceiverTarget n) := dr64ReceiverRegion p q
  let L (q : dr64ReceiverTarget n) := dr64ReceiverLargeRegion p q
  let top (q : dr64ReceiverTarget n) := min (q.val.2+r^p.val*(3/4)^p.val/2) ((q.val.2+8)/2)
  have hcub := Regularity.Internal.dr64_coordinate_cube_eq_ball_export (n := n) 4 (by norm_num)
  have hgeom (q : dr64ReceiverTarget n) :
      closure (L q) ⊆ Q ∧ q.val ∈ R q := by
    obtain ⟨_, _, _, _, _, hcl, hpoint⟩ :=
      Regularity.Internal.dr64_step1_claim5_receiver_geometry p hp q.val.1 q.val.2
        q.property.1 q.property.2
    exact ⟨by simpa only [L, dr64ReceiverLargeRegion, r, hcub, Q, spaceTimeCylinder] using hcl,
      hpoint⟩
  have hopen (q : dr64ReceiverTarget n) : IsOpen (R q) := by
    apply (measureToPointBackwardCube_open_compact q.val.1 (show 0 < 3*r/4 by positivity)).1.prod isOpen_Ioo
  have hlocals (q : dr64ReceiverTarget n) :
      closure (L q) ⊆ U ∧ ∀ᵐ z ∂volume.restrict (R q), (1/2:ℝ) ≤ u z := by
    have hcl := (hgeom q).1.trans hQU
    have hsub := subset_closure.trans (hgeom q).1
    have hvol : volume (L q) = ENNReal.ofReal ((2*r)^n*r^p.val) :=
      Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume
        p q.val.1 (top q) hr.le
    have hlow :
        measureToPointBackwardLowSet q.val.1 (top q) r p u 0 1 (1/2) 0 ⊆ Q ∩ {z | u z ≤ 1} := by
      intro z hz
      have hrad : measureToPointBackwardRadius 0 = 1 := by norm_num [measureToPointBackwardRadius]
      have hlev : measureToPointBackwardLevel 0 1 (1/2) 0 = 1 := by norm_num [measureToPointBackwardLevel]
      change z ∈ measureToPointBackwardNestedCylinder q.val.1 (top q) r p 0 ∧
        u z < measureToPointBackwardLevel 0 1 (1/2) 0 at hz
      simp only [measureToPointBackwardNestedCylinder, hrad, mul_one, hlev] at hz
      exact ⟨hsub hz.1, hz.2.le⟩
    have hb :
        volume (measureToPointBackwardLowSet q.val.1 (top q) r p u 0 1 (1/2) 0) ≤
          ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder q.val.1 (top q) r p 0) := by
      have hrad : measureToPointBackwardRadius 0 = 1 := by norm_num [measureToPointBackwardRadius]
      have heq : measureToPointBackwardNestedCylinder q.val.1 (top q) r p 0 = L q := by
        simp only [measureToPointBackwardNestedCylinder, L, dr64ReceiverLargeRegion, r, top, hrad,
          mul_one, measureToPointBackwardCylinder]
      rw [heq, hvol, ← ENNReal.ofReal_mul hβ.le]
      exact (measure_mono hlow).trans hsmall.le
    refine ⟨hcl, ?_⟩
    simpa only [R, dr64ReceiverRegion, top, r, zero_add, mul_one] using
      htest A U hu.1.isOpen q.val.1 (top q) r 0 hr hcl u G hu
        (ae_mono (Measure.restrict_mono hsub le_rfl) hnon) hb
  have hcover : dr64ReceiverTarget n ⊆ ⋃ q, R q := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩, (hgeom ⟨z,hz⟩).2⟩
  obtain ⟨I, hI, hcov⟩ := (HereditarilyLindelofSpace.isLindelof (dr64ReceiverTarget n)).elim_countable_subcover
    R hopen hcover
  have hAE := (ae_restrict_biUnion_iff (μ := volume) R hI
    (fun z => (1/2:ℝ) ≤ u z)).mpr (fun q _ => (hlocals q).2)
  exact ⟨⟨I,hI,hcov,fun q _ => hlocals q⟩, ae_mono (Measure.restrict_mono hcov le_rfl) hAE⟩

/-- A compact exhaustion of the top of the forward window in
`subsec:coefficient-equivalences` (forthcoming revision of arXiv:2610.26466). -/
private theorem exists_forward_time_exhaustion {S : ℝ} (hS : 0 < S) :
    ∃ b : ℕ → ℝ, Monotone b ∧ (∀ j, S/8 < b j ∧ b j < S) ∧
      (⋃ j, Ioo (S/8) (b j)) = Ioo (S/8) S := by
  let b (j : ℕ) := S - S/2*(1/((j:ℝ)+1))
  have hb (j : ℕ) : S/8 < b j ∧ b j < S := by
    have hden : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpos : 0 < 1/((j:ℝ)+1) := by positivity
    have hle : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 hden
    dsimp only [b]
    exact ⟨by nlinarith only [hS, mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ S/2)],
      sub_lt_self _ (mul_pos (by positivity) hpos)⟩
  have hm : Monotone b := by
    intro i j hij
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) (by positivity)) _
  have ht : Tendsto b atTop (𝓝 S) := by
    simpa only [b, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := S)).sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (S/2))
  refine ⟨b,hm,hb,?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨hi.1,hi.2.trans (hb i).2⟩
  · intro h
    obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds h.2)).exists
    exact mem_iUnion.mpr ⟨i,h.1,hi⟩

/-- The spatial zero-set inequality on strict slices of the forward receiver in
`subsec:coefficient-equivalences` (forthcoming revision of arXiv:2610.26466). The cap uses the same
gradient as the raw energy. -/
private theorem strict_slice_band_bound {n : ℕ} (hn : 2 ≤ n) {p : Exponent} {a b k β L : ℝ}
    (hk : 0 < k) (hkL : k ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p (Metric.ball 0 4) a b u G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo a b),
      β*(volume (Metric.ball (0 : Space n) 4)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : Space n) 4 ∧ L < u (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k/2)*(volume.restrict (Metric.ball (0 : Space n) 4)).real {x | u (x,t) ≤ k/2} ≤
        (8*(1+β⁻¹)*(n:ℝ)) * ∫ x in {x | k/2 < u (x,t) ∧ u (x,t) < k}, ‖G (x,t)‖
          ∂volume.restrict (Metric.ball (0 : Space n) 4) := by
  have hcub := Regularity.Internal.dr64_coordinate_cube_eq_ball_export (n := n) 4 (by norm_num)
  rw [← hcub] at hE hfrac ⊢
  let D : Set (Space n) := {x | ∀ i, |x i| < 4}
  let μ := volume.restrict D
  have hDo : IsOpen D := by change IsOpen {x : Space n | ∀ i, |x i| < 4}; rw [hcub]; exact Metric.isOpen_ball
  have hDb : Bornology.IsBounded D := by
    change Bornology.IsBounded {x : Space n | ∀ i, |x i| < 4}
    rw [hcub]
    exact Metric.isBounded_ball
  have hD : MeasurableSet D := hDo.measurableSet
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  open Equation.Internal.LocalEnergy.Weak in
  let v : Space n × ℝ → ℝ := fun z => cappedPositivePart (k/2) (k-u z)
  let H : Space n × ℝ → HilbertVec n := fun z => if k/2 < u z ∧ u z < k then -G z else 0
  have hC : HasEnergyOn p D a b v H := by
    simpa only [v,H,show k-k/2 = k/2 by ring] using
      HasEnergyOn.Internal.capped_lower hE hDo hDb k (k/2) (by positivity)
  filter_upwards [hfrac, Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hC.weakGradient,
    Analysis.Internal.ae_memLp_sections p hC.value_memLp, Analysis.Internal.ae_memLp_sections p hC.gradient_memLp]
    with t ht hu hG hgrad hv hH
  let w := fun x => u (x,t)
  let w₀ := hu.aestronglyMeasurable.mk w
  have hw₀ : Measurable w₀ := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw : w =ᵐ[μ] w₀ := hu.aestronglyMeasurable.ae_eq_mk
  let E := {x | x ∈ D ∧ L < w₀ x}
  have hEm : MeasurableSet E := hD.inter (measurableSet_lt measurable_const hw₀)
  have hED : E ⊆ D := fun _ hx => hx.1
  have hvol : volume {x | x ∈ D ∧ L < w x} = volume E := by
    apply measure_congr
    filter_upwards [(ae_restrict_iff' hD).mp hw] with x hx
    change (x ∈ D ∧ L < w x) ↔ (x ∈ D ∧ L < w₀ x)
    by_cases h : x ∈ D
    · rw [hx h]
    · simp only [h, false_and]
  have hsize : β*(volume D).toReal ≤ (volume E).toReal := hvol ▸ ht
  let f : FunctionSpaces.Internal.W11Function D :=
    { toFun := fun x => v (x,t)
      grad := fun x => (H (x,t)).toVec
      memLp := hv.mono_exponent p.q_one_lt.le
      gradMemLp := fun i => (hH.eval_piLp i).mono_exponent p.q_one_lt.le
      hasWeakGradient := hgrad }
  have hzero : ∀ᵐ x ∂volume.restrict E, f x = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hED le_rfl) hw, ae_restrict_mem hEm]
      with x hx hxE
    have hw' : L < w x := hx.symm ▸ hxE.2
    change min (k/2) (max (k-w x) 0) = 0
    rw [max_eq_right (sub_nonpos.mpr (hkL.trans hw'.le)), min_eq_right (by positivity)]
  have hP : (∫ x, |v (x,t)| ∂μ) ≤
      8*(1+β⁻¹)*∑ i : Fin n, ∫ x, |H (x,t) i| ∂μ := by
    have := Regularity.Internal.dr6_1_zero_set_poincare (by omega : 1 ≤ n) (by norm_num : (0:ℝ)<4)
      hβ hβ1 f E hEm hED hsize hzero
    simpa only [f, D, μ, HilbertVec.toVec,
      show (2:ℝ)*4 = 8 by norm_num] using this
  let low := {x | w x ≤ k/2}
  let band := {x | k/2 < w x ∧ w x < k}
  have hmLow : NullMeasurableSet low μ := nullMeasurableSet_le hu.aemeasurable aemeasurable_const
  have hmBand : NullMeasurableSet band μ :=
    (nullMeasurableSet_lt aemeasurable_const hu.aemeasurable).inter
      (nullMeasurableSet_lt hu.aemeasurable aemeasurable_const)
  have hg1 := hG.integrable p.q_one_lt.le
  have hv1 := hv.integrable p.q_one_lt.le
  have hlow : (k/2)*μ.real low ≤ ∫ x, |v (x,t)| ∂μ := by
    calc
      _ = ∫ x in low, k/2 ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      _ = ∫ x, low.indicator (fun _ => k/2) x ∂μ := (integral_indicator₀ hmLow).symm
      _ ≤ _ := integral_mono ((integrable_const _).indicator₀ hmLow) hv1.abs (fun x => by
        by_cases hx : x ∈ low
        · rw [indicator_of_mem hx]
          change k/2 ≤ |min (k/2) (max (k-w x) 0)|
          rw [min_eq_left (le_max_of_le_left (by change w x ≤ k/2 at hx; linarith)),
            abs_of_nonneg (by positivity)]
        · rw [indicator_of_notMem hx]
          exact abs_nonneg _)
  have hcoord (i : Fin n) : (∫ x, |H (x,t) i| ∂μ) ≤ ∫ x in band, ‖G (x,t)‖ ∂μ := by
    rw [← integral_indicator₀ hmBand]
    apply integral_mono ((hH.eval_piLp i).integrable p.q_one_lt.le).abs (hg1.norm.indicator₀ hmBand)
    intro x
    by_cases hx : x ∈ band
    · rw [indicator_of_mem hx]
      have h := PiLp.norm_apply_le (G (x,t)) i
      change k/2 < u (x,t) ∧ u (x,t) < k at hx
      simpa only [H, if_pos hx, PiLp.neg_apply, abs_neg, Real.norm_eq_abs] using h
    · rw [indicator_of_notMem hx]
      change ¬ (k/2 < u (x,t) ∧ u (x,t) < k) at hx
      simp only [H, if_neg hx, PiLp.zero_apply, abs_zero, le_rfl]
  refine hlow.trans (hP.trans ?_)
  calc
    _ ≤ 8*(1+β⁻¹)*∑ _i : Fin n, (∫ x in band, ‖G (x,t)‖ ∂μ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcoord i) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Uniform forward truncated-gradient energy, with a spatial collar and a time collar before the
receiving window of `subsec:coefficient-equivalences` (forthcoming revision of arXiv:2610.26466). -/
private theorem exists_forward_band_energy (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C > 0, ∀ (S k : ℝ), 0 < S → 0 < k → k^2 ≤ k^p.val*S →
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
        let W := spaceTimeCylinder (Metric.ball (0 : Space n) 4) (S/8) S
        Q ⊆ U → IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        let g := fun z => ‖deficitGradient k u G z‖^p.val
        Integrable g (volume.restrict W) ∧ ∫ z in W, g z ≤ C*k^p.val*S := by
  obtain ⟨C, hC, henergy⟩ := Internal.exists_deficit_energy_after n hn p hν hΛ
  obtain ⟨η,B,hB,hη,hcη,hsη,hη01,hηone,hgrad⟩ := exists_cube_cutoff (n := n)
    (r := 4) (R := 8) (by norm_num) (by norm_num)
  let D := Metric.ball (0 : Space n) 8
  let V := (volume D).toReal
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hDf
  let C₁ := C*(1+B^p.val)*V
  refine ⟨C₁, by dsimp only [C₁]; positivity, ?_⟩
  intro S k hS hk hkS U A _ u G Q W hQU hu hnon g
  obtain ⟨b,hbMon,hb,hbUnion⟩ := exists_forward_time_exhaustion hS
  let D₄ := Metric.ball (0 : Space n) 4
  let a := S/16
  let c := S/8
  let f := fun z => ‖deficitGradient k u G z‖ₑ^p.val
  have hDcl : closure D ⊆ Metric.ball (0 : Space n) 16 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hac : a < c := by dsimp only [a,c]; linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hbound (j : ℕ) : ∫⁻ z in spaceTimeCylinder D₄ c (b j), f z ≤
      ENNReal.ofReal (C₁*k^p.val*S) := by
    let t := b j
    have hct : c < t := (hb j).1
    have htS : t < S := (hb j).2
    have hQt : closure D ×ˢ Icc a t ⊆ Q := by
      exact Set.prod_mono hDcl (fun r hr => ⟨ha.trans_le hr.1, hr.2.trans_lt htS⟩)
    have hsub : spaceTimeCylinder D a t ⊆ Q :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQt
    have hsup := hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (hsub.trans hQU)
    have hE := hu.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      a t (hac.trans hct) (hQt.trans hQU)
    have hW : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a t), 0 ≤ deficit k u z ∧ deficit k u z ≤ k := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hnon] with z hz
      exact ⟨le_max_right _ _, max_le (sub_le_self _ hz) hk.le⟩
    have hnon' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a t), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hnon
    have he := henergy A D a c t k k u G η Metric.isOpen_ball Metric.isBounded_ball hac hct
      hsup hE (by rwa [sub_self])
      hη hcη hsη hη01 hk.le
    have hden : 0 < c-a := sub_pos.mpr hac
    let μx := spatialMeasure D
    let μt := volume.restrict (Ioo a c)
    have hWac : ∀ᵐ z ∂μx.prod μt, 0 ≤ deficit k u z ∧ deficit k u z ≤ k := by
      rw [show μx.prod μt = volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict _ _]
      exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hct.le)) le_rfl) hW
    have hswap : MeasurePreserving Prod.swap (μt.prod μx) (μx.prod μt) := Measure.measurePreserving_swap
    have hWslice := Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hWac)
    have hA : (∫⁻ s in Ioo a c, weightedSliceMoment p D η (deficit k u) s) ≤
        ENNReal.ofReal (c-a)*(ENNReal.ofReal (k^2)*volume D) := by
      calc
        _ ≤ ∫⁻ _s in Ioo a c, ENNReal.ofReal (k^2)*volume D := by
          apply lintegral_mono_ae
          filter_upwards [hWslice] with s hs
          calc
            _ ≤ ∫⁻ _x, ENNReal.ofReal (k^2) ∂μx := by
              apply lintegral_mono_ae
              filter_upwards [hs] with x hx
              have hh : ‖η x‖ₑ ≤ 1 := by
                rw [Real.enorm_eq_ofReal (hη01 x).1]
                exact ENNReal.ofReal_le_one.mpr (hη01 x).2
              change 0 ≤ deficit k u (x,s) ∧ deficit k u (x,s) ≤ k at hx
              change ‖deficit k u (x,s)‖ₑ^(2:ℝ) * ‖η x‖ₑ^p.val ≤ _
              rw [Real.enorm_eq_ofReal hx.1, ENNReal.rpow_two, ← ENNReal.ofReal_pow hx.1]
              exact (mul_le_of_le_one_right' (ENNReal.rpow_le_one hh p.pos.le)).trans
                (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.1 hx.2 2))
            _ = _ := by simp only [lintegral_const, μx, spatialMeasure, Measure.restrict_apply_univ]
        _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]; ac_rfl
    have hInit : (ENNReal.ofReal (c-a))⁻¹ *
        (∫⁻ s in Ioo a c, weightedSliceMoment p D η (deficit k u) s) ≤
        ENNReal.ofReal (k^p.val*S*V) := by
      have hh := mul_le_mul' (a := (ENNReal.ofReal (c-a))⁻¹) le_rfl hA
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hden).ne'
        ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_toReal hDf,
        ← ENNReal.ofReal_mul (sq_nonneg k)] at hh
      exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkS hV.le))
    have hVt : volume (spaceTimeCylinder D a t) ≤ ENNReal.ofReal (V*S) := by
      change ((volume : Measure (Space n)).prod (volume : Measure ℝ)) (D ×ˢ Ioo a t) ≤ _
      rw [Measure.prod_prod, Real.volume_Ioo, ← ENNReal.ofReal_toReal hDf,
        ← ENNReal.ofReal_mul hV.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hV.le)
    have hErr : cutoffError p D a t ⟨η, hη⟩ (deficit k u) ≤ ENNReal.ofReal (k^p.val*B^p.val*V*S) := by
      calc
        _ ≤ ∫⁻ _z in spaceTimeCylinder D a t, ENNReal.ofReal (k^p.val*B^p.val) := by
          apply lintegral_mono_ae
          filter_upwards [hW] with z hz
          rw [Real.enorm_eq_ofReal hz.1, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg hz.1 p.pos.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hz.1 _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul
            (Real.rpow_le_rpow hz.1 hz.2 p.pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) (hgrad z.1) p.pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hk.le _))
        _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact (mul_le_mul' le_rfl hVt).trans_eq (by
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ k^p.val*B^p.val)]
            congr 1; ring)
    have hgradBound : weightedGradientMoment p D c t η (deficitGradient k u G) ≤
        ENNReal.ofReal (C₁*k^p.val*S) := by
      refine le_add_self.trans (he.trans ((mul_le_mul' le_rfl (add_le_add hInit hErr)).trans_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC.le]
      congr 1
      dsimp only [C₁]
      ring
    apply le_trans _ hgradBound
    have hsub₄ : spaceTimeCylinder D₄ c t ⊆ spaceTimeCylinder D c t :=
      Set.prod_mono (Metric.ball_subset_ball (by norm_num)) subset_rfl
    have heq : ∫⁻ z in spaceTimeCylinder D₄ c t, f z =
        ∫⁻ z in spaceTimeCylinder D₄ c t, ‖η z.1‖ₑ^p.val * f z := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := spaceTimeCylinder D₄ c t)
        (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)] with z hz
      rw [hηone z.1 hz.1, enorm_one, ENNReal.one_rpow, one_mul]
    rw [heq]
    exact lintegral_mono_set hsub₄
  have hUnion : (⋃ j, spaceTimeCylinder D₄ c (b j)) = W := by
    change (⋃ j, D₄ ×ˢ Ioo c (b j)) = D₄ ×ˢ Ioo c S
    rw [← prod_iUnion, hbUnion]
  have hmon : Monotone (fun j => spaceTimeCylinder D₄ c (b j)) :=
    fun i j hij => Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hbMon hij))
  have hfin : ∫⁻ z in W, f z ≤ ENNReal.ofReal (C₁*k^p.val*S) := by
    rw [← hUnion, setLIntegral_iUnion_of_directed _ hmon.directed_le]
    exact iSup_le hbound
  have hWU : W ⊆ U := (Set.prod_mono (Metric.ball_subset_ball (by norm_num : (4:ℝ) ≤ 16))
    (Ioo_subset_Ioo_left (by positivity : 0 ≤ S/8))).trans hQU
  have hraw := (hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) hWU).1.rawEnergy
  have hGm : AEStronglyMeasurable (deficitGradient k u G) (volume.restrict W) := by
    have hs := nullMeasurableSet_lt hraw.1.aemeasurable (aemeasurable_const (b := k))
    apply (hraw.2.1.neg.indicator₀ hs).congr
    exact Eventually.of_forall fun z => by
      by_cases hz : u z < k <;> simp [deficitGradient, hz, Pi.neg_apply]
  have hfg : (fun z => ENNReal.ofReal (g z)) = f := by
    funext z
    dsimp only [g,f]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hg0 : ∀ᵐ z ∂volume.restrict W, 0 ≤ g z := Eventually.of_forall fun z =>
    Real.rpow_nonneg (norm_nonneg _) _
  have hgi : Integrable g (volume.restrict W) :=
    ⟨(continuous_id.rpow_const (fun _ => Or.inr p.pos.le)).comp_aestronglyMeasurable hGm.norm, (hasFiniteIntegral_iff_ofReal hg0).mpr
      (by rw [hfg]; exact hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg0 hgi.1, hfg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Structural strict-band energy and the forward product low-set bound of
`subsec:coefficient-equivalences` (forthcoming revision of arXiv:2610.26466). All levels use the
original gradient. -/
theorem exists_forward_strict_band_low_set (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ L₀ : ℝ, 0 < L₀ →
      let k := L₀/(2:ℝ)^m
      let S := 8*k^(2-p.val)
      let D := Metric.ball (0 : Space n) 4
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
      let W := spaceTimeCylinder D (S/8) S
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        Q ⊆ U → IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo 0 S), β*(volume D).toReal ≤
          (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
        (∀ j < m, let l := L₀/(2:ℝ)^j
          let B := {z | l/2 < u z ∧ u z < l}
          Integrable (fun z => ‖G z‖^p.val) ((volume.restrict W).restrict B) ∧
          (∫ z in B, ‖G z‖^p.val ∂volume.restrict W) ≤ C*l^p.val*S) ∧
        volume (W ∩ {z | u z ≤ k}) ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-((p.val-1)/p.val))) := by
  obtain ⟨C₀,hC₀,henergy⟩ := exists_forward_band_energy n hn p hν hΛ
  let D := Metric.ball (0 : Space n) 4
  let V := (volume D).toReal
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hDf
  let H := 8*(1+β⁻¹)*(n:ℝ)
  let E := 8*C₀/(7*V)
  let K := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let C₁ := V*(1+(K*2)^((p.val-1)/p.val))
  have hH : 0 < H := by dsimp only [H]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁,K]; positivity
  refine ⟨C₀+C₁, add_pos hC₀ hC₁, ?_⟩
  intro m hm L₀ hL₀ k S D' Q W U A _ u G hQU hu hnon hfrac
  have hS : 0 < S := by dsimp only [S,k]; positivity
  have hSdef : S = 8*(L₀/(2:ℝ)^m)^(2-p.val) := rfl
  have hDcl : closure D ⊆ Metric.ball (0 : Space n) 16 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hDW : W ⊆ Q := Set.prod_mono (subset_closure.trans hDcl)
    (Ioo_subset_Ioo_left (by positivity : 0 ≤ S/8))
  have hraw := (hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (hDW.trans hQU)).1.rawEnergy
  have hnonW := ae_mono (Measure.restrict_mono hDW le_rfl) hnon
  have hvol : (volume.restrict W).real univ = V*(7/8)*S := by
    change (volume.restrict (spaceTimeCylinder D (S/8) S)).real univ = _
    rw [← show cylinderMeasure D (S/8) S = volume.restrict (spaceTimeCylinder D (S/8) S)
      from Measure.prod_restrict _ _]
    rw [Measure.real, Regularity.Internal.dr64_cylinderMeasure_univ_export,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ S-S/8)]
    change V*(S-S/8) = _
    ring
  have hEb (j : ℕ) (hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖deficitGradient l u G z‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖deficitGradient l u G z‖^p.val) ≤ C₀*l^p.val*S := by
    have hh := (Regularity.Internal.dr64_level_scale_export p.val L₀ hp hL₀ j m hj.le).2.2
    exact henergy S (L₀/(2:ℝ)^j) hS (by positivity) (by rwa [Real.rpow_two] at hh)
      U A u G hQU hu hnon
  have hSlice (j : ℕ) (_hj : j < m) :
      let l := L₀/(2:ℝ)^j
      ∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
        (l/2)*(spatialMeasure D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤
          H * ∫ x in {x | L₀/(2:ℝ)^(j+1) ≤ u (x,t) ∧ u (x,t) < l}, ‖G (x,t)‖ ∂spatialMeasure D := by
    let l := L₀/(2:ℝ)^j
    have hl : 0 < l := by dsimp only [l]; positivity
    have hlL : l ≤ L₀ := div_le_self hL₀.le (one_le_pow₀ (by norm_num))
    have hhalf : L₀/(2:ℝ)^(j+1) = l/2 := by rw [pow_succ, ← div_div]
    obtain ⟨b,_,hb,huni⟩ := exists_forward_time_exhaustion hS
    rw [← huni, ae_restrict_iUnion_iff]
    intro i
    have htSub : Icc (S/8) (b i) ⊆ Ioo (0:ℝ) S := fun t ht =>
      ⟨(by positivity : 0 < S/8).trans_le ht.1, ht.2.trans_lt (hb i).2⟩
    have hloc : closure D ×ˢ Icc (S/8) (b i) ⊆ U := (Set.prod_mono hDcl htSub).trans hQU
    let : IsFiniteMeasure (volume.restrict (Ioo (S/8) (b i))) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hEn := hu.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      (S/8) (b i) (hb i).1 hloc
    have hfrac' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (by positivity : 0 ≤ S/8)
      (hb i).2.le) le_rfl) hfrac
    filter_upwards [strict_slice_band_bound hn hl hlL hβ hβ1 hEn hfrac',
      Analysis.Internal.ae_memLp_sections p hEn.gradient_memLp] with t ht htG
    change (l/2)*(volume.restrict D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤ _
    rw [hhalf]
    have hLow : (volume.restrict D).real {x | u (x,t) < l/2} ≤
        (volume.restrict D).real {x | u (x,t) ≤ l/2} :=
      measureReal_mono (fun x (hx : u (x,t) < l/2) => hx.le) (measure_ne_top _ _)
    refine (mul_le_mul_of_nonneg_left hLow (by positivity)).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (htG.norm.integrable p.q_one_lt.le).integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun x (hx : l/2 < u (x,t) ∧ u (x,t) < l) => ⟨hx.1.le,hx.2⟩)) hH.le
  have hmass (j : ℕ) (hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖if u z < l then -G z else 0‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖if u z < l then -G z else 0‖^p.val) ≤
          E*l^p.val*(volume.restrict W).real univ := by
    let l := L₀/(2:ℝ)^j
    obtain ⟨hi,hb⟩ := hEb j hj
    refine ⟨hi, hb.trans_eq ?_⟩
    rw [hvol]
    dsimp only [E]
    field_simp [hV.ne']
  have hlow := Regularity.Internal.dr64_step1_claim3c_displayed_bound
    (by omega : 1 ≤ n) hp m hm L₀ H E S hL₀ hH hE hSdef u G hraw hnonW hSlice hmass
  refine ⟨?_, ?_⟩
  · intro j hj l B
    obtain ⟨hi, hb⟩ := hEb j hj
    have heq : ∀ᵐ z ∂(volume.restrict W).restrict B,
        ‖deficitGradient l u G z‖^p.val = ‖G z‖^p.val := by
      have hB : NullMeasurableSet B (volume.restrict W) :=
        (nullMeasurableSet_lt aemeasurable_const hraw.1.aemeasurable).inter
          (nullMeasurableSet_lt hraw.1.aemeasurable aemeasurable_const)
      filter_upwards [ae_restrict_mem₀ hB] with z hz
      have hz' : u z < l := hz.2
      simp only [deficitGradient, if_pos hz', norm_neg]
    refine ⟨(hi.mono_measure Measure.restrict_le_self).congr heq, ?_⟩
    rw [← integral_congr_ae heq]
    exact (setIntegral_le_integral hi (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans
      (hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁.le)
          (Real.rpow_nonneg (by positivity) _)) hS.le))
  · have hWm : MeasurableSet W := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
    have hfin : volume (W ∩ {z | u z ≤ k}) ≠ ⊤ :=
      ne_top_of_le_ne_top (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (S/8) S)).measure_lt_top.ne
        (measure_mono inter_subset_left)
    have hlow' : (volume (W ∩ {z | u z ≤ k})).toReal ≤ C₁*S*(m:ℝ)^(-((p.val-1)/p.val)) := by
      have h := hlow
      change (volume.restrict W).real {z | u z ≤ k} ≤ C₁*S*(m:ℝ)^(-((p.val-1)/p.val)) at h
      rw [Measure.real, Measure.restrict_apply' hWm, inter_comm] at h
      exact h
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hlow'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) hS.le) (by positivity)))

open Equation.LocalEnergy.Scaling (affineSpaceTime affineSpaceTimeHomeomorph)

/-- In dimension at least two and for p > 2, a nonnegative structural weak supersolution on the
buffered radius-sixteen cylinder with a uniform fraction above L₀ on almost every slice of the
radius-four ball has an almost-everywhere lower bound on the radius-two ball in the final
quarter of the forward window. The level is fixed before the field is supplied. -/
theorem exists_forward_strict_band_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ L₀ : ℝ, 0 < L₀ →
      ∃ k S : ℝ, k = L₀/(2:ℝ)^m ∧ S = 8*k^(2-p.val) ∧ 0 < k ∧ 0 < S ∧
        ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
          (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
          let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
          let D := Metric.ball (0 : Space n) 4
          Q ⊆ U → IsWeakSupersolutionWith p A U u G →
          (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
          (∀ᵐ t ∂volume.restrict (Ioo 0 S), β*(volume D).toReal ≤
            (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
          ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 2) (3*S/4) S), k/2 ≤ u z := by
  obtain ⟨C,hC,hband⟩ := exists_forward_strict_band_low_set n hn p hp hν hΛ β hβ hβ1
  obtain ⟨δ,hδ,hreceiver⟩ := exists_normalized_forward_receiver n hn p hp hν hΛ
  let r := (p.val-1)/p.val
  have hr : 0 < r := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hlim : Tendsto (fun m : ℕ => 8*C*(m:ℝ)^(-r)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop hr).comp
      tendsto_natCast_atTop_atTop).const_mul (8*C)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max 1 m₁, le_max_left _ _, ?_⟩
  intro m hm L₀ hL₀
  let k := L₀/(2:ℝ)^m
  let τ := k^(2-p.val)
  let S := 8*τ
  have hk : 0 < k := by dsimp only [k]; positivity
  have hτ : 0 < τ := Real.rpow_pos_of_pos hk _
  have hS : 0 < S := by dsimp only [S]; positivity
  have hmpos : 1 ≤ m := (le_max_left 1 m₁).trans hm
  refine ⟨k,S,rfl,rfl,hk,hS,?_⟩
  intro U A _ u G Q D hQU hu hnon hfrac
  let z₀ : Space n × ℝ := (0,0)
  let F := affineSpaceTime z₀.1 z₀.2 1 τ
  let A' := rescaledOperator p A z₀ 1 k one_pos hk
  let v := Equation.Internal.LocalEnergy.Scaling.scaledValue z₀.1 z₀.2 1 τ k u
  let G' := Equation.LocalEnergy.Scaling.scaledGradient z₀.1 z₀.2 1 τ k G
  let U' := F ⁻¹' U
  let W := spaceTimeCylinder (Metric.ball (0 : Space n) 4) (S/8) S
  let W' := spaceTimeCylinder (Metric.ball (0 : Space n) 4) 1 8
  let T := spaceTimeCylinder (Metric.ball (0 : Space n) 2) (3*S/4) S
  have hF (y : Space n × ℝ) : F y = (y.1, τ*y.2) := by
    simp [F, z₀, affineSpaceTime, Equation.LocalEnergy.Scaling.affineSpace,
      Equation.LocalEnergy.Scaling.affineTime]
  have hv (y : Space n × ℝ) : v y = k⁻¹*u (F y) := rfl
  have hpreW : F ⁻¹' W = W' := by
    ext y
    change F y ∈ W ↔ y ∈ W'
    rw [hF]
    change (y.1 ∈ Metric.ball 0 4 ∧ τ*y.2 ∈ Ioo (S/8) S) ↔ _
    rw [show S/8 = τ*1 by dsimp only [S]; ring, show S = τ*8 by dsimp only [S]; ring]
    simp only [W', spaceTimeCylinder, mem_prod, mem_Ioo, mul_lt_mul_iff_right₀ hτ]
  have hpreT : F ⁻¹' T = dr64ReceiverTarget n := by
    ext y
    change F y ∈ T ↔ (∀ i, |y.1 i| < 2) ∧ y.2 ∈ Ioo (6:ℝ) 8
    rw [hF]
    have hcub := Regularity.Internal.dr64_coordinate_cube_eq_ball_export (n := n) 2 (by norm_num)
    change (y.1 ∈ Metric.ball 0 2 ∧ τ*y.2 ∈ Ioo (3*S/4) S) ↔ _
    rw [← hcub, show 3*S/4 = τ*6 by dsimp only [S]; ring,
      show S = τ*8 by dsimp only [S]; ring]
    simp only [mem_ofPred_eq, mem_Ioo, mul_lt_mul_iff_right₀ hτ]
  have hWQ : W ⊆ Q := Set.prod_mono (Metric.ball_subset_ball (by norm_num))
    (Ioo_subset_Ioo_left (by positivity : 0 ≤ S/8))
  have hW'U' : W' ⊆ U' := by
    rw [← hpreW]
    exact preimage_mono (hWQ.trans hQU)
  have hvnon : ∀ᵐ y ∂volume.restrict W', 0 ≤ v y := by
    have hh := (ae_affine_preimage_iff z₀ one_pos hτ W (fun z => 0 ≤ u z)).2
      (ae_mono (Measure.restrict_mono hWQ le_rfl) hnon)
    change ∀ᵐ y ∂volume.restrict (F ⁻¹' W), 0 ≤ u (F y) at hh
    rw [hpreW] at hh
    exact hh.mono (fun y hy => hv y ▸ mul_nonneg (inv_nonneg.mpr hk.le) hy)
  let : IsPStructure p ν Λ A' :=
    isPStructure_rescaledOperator p ν Λ A z₀ 1 k one_pos hk
  have hweak : IsWeakSupersolutionWith p A' U' v G' := by
    have hSourceZero (s : ℝ) (hs : 0 < s) :
        positiveAffineSource z₀ 1 k s (0 : Space n × ℝ → ℝ) one_pos hk hs = 0 := by
      funext y
      simp only [positiveAffineSource_eq_affineSource, affineSource, Pi.zero_apply, mul_zero]
    simpa only [hSourceZero, Real.one_rpow, mul_one] using
      (isWeakSupersolutionWith_rescaled_iff (ν := ν) (Λ := Λ) z₀ one_pos hk).2 hu
  have hlow := (hband m hmpos L₀ hL₀ U A u G hQU hu hnon hfrac).2
  have hset : F ⁻¹' (W ∩ {z | u z ≤ k}) = W' ∩ {y | v y ≤ 1} := by
    rw [preimage_inter, hpreW]
    congr 1
    ext y
    change u (F y) ≤ k ↔ v y ≤ 1
    rw [hv, inv_mul_le_iff₀ hk, mul_one]
  let e := affineSpaceTimeHomeomorph z₀.1 z₀.2 one_pos hτ
  have himg : F '' (W' ∩ {y | v y ≤ 1}) = W ∩ {z | u z ≤ k} := by
    rw [← hset]
    exact e.image_preimage _
  have hvol := Regularity.Internal.LocalEnergy.Weak.affineSpaceTime_volume_image
    z₀.1 z₀.2 1 τ one_pos hτ (W' ∩ {y | v y ≤ 1})
  change volume (F '' _) = _ at hvol
  rw [himg, one_pow, one_mul] at hvol
  change volume (W ∩ {z | u z ≤ k}) ≤ ENNReal.ofReal (C*S*(m:ℝ)^(-r)) at hlow
  have hsmall : volume (W' ∩ {y | v y ≤ 1}) < ENNReal.ofReal δ := by
    have hm' := hm₁ m ((le_max_right 1 m₁).trans hm)
    have hlt : C*S*(m:ℝ)^(-r) < τ*δ := by
      calc
        _ = τ*(8*C*(m:ℝ)^(-r)) := by dsimp only [S]; ring
        _ < _ := mul_lt_mul_of_pos_left hm' hτ
    have hmain := hlow.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hτ hδ)).2 hlt)
    rw [hvol, ENNReal.ofReal_mul hτ.le] at hmain
    exact lt_of_not_ge (fun hh => (not_lt_of_ge (mul_le_mul' le_rfl hh)) hmain)
  have hvfloor := (hreceiver U' A' v G' hW'U' hweak hvnon hsmall).2
  have hfloor : ∀ᵐ y ∂volume.restrict (F ⁻¹' T), k/2 ≤ u (F y) := by
    rw [hpreT]
    filter_upwards [hvfloor] with y hy
    rw [hv, le_inv_mul_iff₀ hk] at hy
    linarith only [hy]
  exact (ae_affine_preimage_iff z₀ one_pos hτ T (fun z => k/2 ≤ u z)).1 hfloor

/-- Uniform exterior support for the extended weak carrier in `sec:coefficient-wiener` (forthcoming
revision of arXiv:2610.26466). The radius has strict room in the propagation clock. -/
theorem exists_uniform_exterior_radius (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    {R a s t : ℝ} (ha : 0 < a) (hst : s < t) :
    ∃ c : ℝ, R < c ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSubsolutionWith p A (spaceTimeCylinder (exterior R) s t) u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior R) s t), 0 ≤ u z ∧ u z ≤ a) →
      (∀ y ∈ exterior c, ∀ r, 0 < r → r < c-R → HasZeroInitialTrace (quantitativePhysicalBall y r) s t u) →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior c) s t), u z = 0 := by
  obtain ⟨κ, hκ, hprop⟩ := exists_finitePropagationAt n hn p hp hν hΛ
  obtain ⟨c, hc, hclock⟩ := exists_exterior_radius (p := p) (R := R) hκ ha hst
  refine ⟨c, hc, ?_⟩
  intro A _ u G hu hbound htrace
  have hEq : R + (c - R) = c := by ring
  simpa only [hEq] using Internal.exterior_zeros_of_propagation (hprop A) hst ha (sub_pos.mpr hc)
    hclock.le hu hbound (by simpa only [hEq] using htrace)

open FunctionSpaces.Evolution (Time timeMeasure)

/-- The vanishing extended state in `sec:coefficient-wiener` (forthcoming revision of
arXiv:2610.26466) has the zero pivot at every identified closed time. -/
theorem exterior_path_eq_zero {n : ℕ} {R s t : ℝ} (hst : s < t)
    {u : Space n × ℝ → ℝ} (P : HPath (exterior (n := n) R) s t)
    (hId : ∀ᵐ τ ∂timeMeasure s t, IsIdentifiedSlice u P (Time.toClosed τ))
    (hZero : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior R) s t), u z = 0) :
    P = 0 := by
  rw [← show cylinderMeasure (exterior (n := n) R) s t =
    volume.restrict (spaceTimeCylinder (exterior R) s t) from Measure.prod_restrict _ _] at hZero
  have hz := (ae_restrict_iff_subtype measurableSet_Ioo).mp
    (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hZero)
  apply Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hst P 0 (R := u)
  · exact hId.mono fun _ h => h.symm
  · filter_upwards [hz] with τ hτ
    filter_upwards [hτ, Lp.coeFn_zero ℝ 2 (spatialMeasure (exterior (n := n) R))] with x hx hzero
    exact hzero.trans hx.symm

/-- Spatial restriction preserves identification of each closed path slice
used in the exterior collar of `sec:coefficient-wiener` (forthcoming revision of arXiv:2610.26466). -/
private theorem identifiedSlice_spatialRestrict {n : ℕ} {D E : Set (Space n)} {s t : ℝ}
    (hED : E ⊆ D) {u : Space n × ℝ → ℝ} {P : HPath D s t} {τ : ClosedTime s t}
    (hId : IsIdentifiedSlice u P τ) :
    IsIdentifiedSlice u (Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hED P) τ :=
  (hId.filter_mono (ae_mono (Measure.restrict_mono hED le_rfl))).trans
    (Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hED (P τ)).symm

/-- Uniform exterior support for the all-space path in `sec:coefficient-wiener` (forthcoming
revision of arXiv:2610.26466), once its homogeneous exterior weak sign is available. -/
theorem exists_uniform_exterior_radius_of_path (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    {R a s t : ℝ} (ha : 0 < a) (hst : s < t) :
    ∃ c : ℝ, R < c ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (P : HPath (Set.univ : Set (Space n)) s t),
      IsWeakSubsolutionWith p A (spaceTimeCylinder (exterior R) s t) u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior R) s t), 0 ≤ u z ∧ u z ≤ a) →
      (∀ τ : ClosedTime s t, IsIdentifiedSlice u P τ) →
      P (FunctionSpaces.Evolution.initialTime hst) = 0 →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior c) s t), u z = 0) ∧
      ∀ τ : ClosedTime s t, ∀ᵐ x ∂spatialMeasure (exterior c), u (x,τ.val) = 0 := by
  obtain ⟨c,hc,hProp⟩ := exists_uniform_exterior_radius n hn p hp hν hΛ ha hst (R := R)
  refine ⟨c,hc,?_⟩
  intro A _ u G P hWeak hbound hId hinit
  have htrace (D : Set (Space n)) (hD : 0 < (volume : Measure (Space n)) D) :
      HasZeroInitialTrace D s t u := by
    let hsub := subset_univ D
    let P' := Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hsub P
    have hId' (τ : ClosedTime s t) : IsIdentifiedSlice u P' τ :=
      identifiedSlice_spatialRestrict hsub (hId τ)
    have h := (essential_l2_trace_of_hpath hD hst hst u P'
      (hId' (FunctionSpaces.Evolution.initialTime hst)) (Eventually.of_forall fun _ => hId' _)).2
    have hInit' : P' (FunctionSpaces.Evolution.initialTime hst) = 0 := by
      change Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hsub (P _) = 0
      rw [hinit, map_zero]
    have hz : (fun x => u (x,s)) =ᵐ[spatialMeasure D] (0 : Space n → ℝ) := by
      have hh := hId' (FunctionSpaces.Evolution.initialTime hst)
      change (fun x => u (x,s)) =ᵐ[spatialMeasure D]
        (P' (FunctionSpaces.Evolution.initialTime hst) : Space n → ℝ) at hh
      rw [hInit'] at hh
      exact hh.trans (Lp.coeFn_zero _ _ _)
    refine ⟨hD, hst, h.congr' ?_⟩
    exact Eventually.of_forall fun r => eLpNorm_congr_ae (hz.mono fun x hx => by
      change u (x,s) = 0 at hx
      change u (x,r) - u (x,s) = u (x,r)
      rw [hx, sub_zero])
  have hz := hProp A u G hWeak hbound (fun y _ r hr _ => htrace (quantitativePhysicalBall y r)
    ((FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measure_pos volume
      ⟨y, by simpa [quantitativePhysicalBall, Analysis.spatialLength_eq_norm] using hr⟩))
  let hsub := subset_univ (exterior (n := n) c)
  let P' := Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hsub P
  have hId' (τ : ClosedTime s t) : IsIdentifiedSlice u P' τ :=
    identifiedSlice_spatialRestrict hsub (hId τ)
  have hP' : P' = 0 := exterior_path_eq_zero hst P'
    (Eventually.of_forall fun _ => hId' _) hz
  refine ⟨hz, fun τ => ?_⟩
  have hh := hId' τ
  change (fun x => u (x,τ.val)) =ᵐ[spatialMeasure (exterior c)] (P' τ : Space n → ℝ) at hh
  rw [hP'] at hh
  exact hh.trans (Lp.coeFn_zero _ _ _)

/-- Finite reference collar for `sec:coefficient-wiener` (forthcoming revision of arXiv:2610.26466).
The indicator extension is applied to the original pair and the original closed pivot. -/
theorem Internal.exists_finite_reference_exterior_radius_of_weak_extension (n : ℕ) (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    {R a s t : ℝ} (ha : 0 < a) (hst : s < t) :
    ∃ c : ℝ, R < c ∧ ∀ (L : ℝ), c < L →
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let D := quantitativePhysicalBall (0 : Space n) L
      let u₀ : Space n × ℝ → ℝ := ((Prod.fst ⁻¹' D) : Set (Space n × ℝ)).indicator u
      let G₀ : Space n × ℝ → HilbertVec n := ((Prod.fst ⁻¹' D) : Set (Space n × ℝ)).indicator G
      ∀ (P : HPath D s t),
      IsWeakSubsolutionWith p A (spaceTimeCylinder (exterior R) s t) u₀ G₀ →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), 0 ≤ u z ∧ u z ≤ a) →
      (∀ τ : ClosedTime s t, IsIdentifiedSlice u P τ) →
      P (FunctionSpaces.Evolution.initialTime hst) = 0 →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior c) s t), u₀ z = 0) ∧
      ∀ τ : ClosedTime s t, ∀ᵐ x ∂spatialMeasure (exterior c), u₀ (x,τ.val) = 0 := by
  obtain ⟨c,hc,hProp⟩ := exists_uniform_exterior_radius_of_path n hn p hp hν hΛ ha hst (R := R)
  refine ⟨c,hc,?_⟩
  intro L _ A _ u G D u₀ G₀ P hWeak hbound hId hinit
  have hD := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) L
  let hsub := subset_univ D
  let P₀ := P.spatialZeroExtension hD hsub
  have hP₀ : P₀ (FunctionSpaces.Evolution.initialTime hst) = 0 := by
    change Obstacle.Internal.Evolution.valueZeroExtension hD hsub (P _) = 0
    rw [hinit, map_zero]
  have hId₀ (τ : ClosedTime s t) : IsIdentifiedSlice u₀ P₀ τ := by
    have hs : D.indicator (fun x => u (x,τ.val)) =ᵐ[volume]
        D.indicator (P τ : Space n → ℝ) :=
      (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp (hId τ)
    have he := Obstacle.Internal.Evolution.valueZeroExtension_ae hD hsub (P τ)
    change (fun x => u₀ (x,τ.val)) =ᵐ[spatialMeasure univ] (P₀ τ : Space n → ℝ)
    apply EventuallyEq.trans _ he.symm
    rw [spatialMeasure, Measure.restrict_univ]
    filter_upwards [hs] with x hx
    change u₀ (x,τ.val) = D.indicator (P τ : Space n → ℝ) x
    by_cases h : x ∈ D
    · simpa [u₀, h] using hx
    · simp [u₀, h]
  have hbound₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (exterior R) s t),
      0 ≤ u₀ z ∧ u₀ z ≤ a := by
    apply (ae_restrict_iff' ((isOpen_exterior R).measurableSet.prod measurableSet_Ioo)).mpr
    filter_upwards [(ae_restrict_iff' (hD.measurableSet.prod measurableSet_Ioo)).mp hbound]
      with z hz hzE
    by_cases h : z.1 ∈ D
    · simpa [u₀, h] using hz ⟨h,hzE.2⟩
    · have hnot : z ∉ Prod.fst ⁻¹' D := h
      simpa only [u₀, indicator_of_notMem hnot, le_refl, true_and] using ha.le
  exact hProp A u₀ G₀ P₀ hWeak hbound₀ hId₀ hP₀


/-- The buffered lower-truncation estimate for `eq:weak-harnack`. -/
theorem exists_deficit_energy (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (_hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (D : Set (Space n)) (s t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < t →
      closure D ×ˢ Icc s t ⊆ U →
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      ∃ good : Set ℝ, (∀ᵐ t' ∂volume.restrict (Ioo s t), t' ∈ good) ∧
        ∀ a' t', a' ∈ good → t' ∈ good → s < a' → a' < t' → t' < t →
          weightedSliceMoment p D η (deficit k u) t' +
            weightedGradientMoment p D a' t' η (deficitGradient k u G) ≤
          ENNReal.ofReal C * (weightedSliceMoment p D η (deficit k u) a' +
            cutoffError p D a' t' ⟨η, hη⟩ (deficit k u)) := by
  obtain ⟨C, hC, htest⟩ := Internal.exists_deficit_energy n hn p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ U D s t k M u G η hD hb hst hQ hu
  have hE := hu.1.rawEnergy.2.2 D hD hb.isCompact_closure s t hst hQ
  have hW := hu.restrict (hD.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact htest A D s t k M u G η hD hb hst hW hE

/-- The buffered integrated lower-truncation estimate for `eq:weak-harnack`. -/
theorem exists_deficit_energy_after (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (_hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (D : Set (Space n)) (s c t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < c → c < t →
      closure D ×ˢ Icc s t ⊆ U →
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      essSup (weightedSliceMoment p D η (deficit k u)) (volume.restrict (Ioo c t)) +
        weightedGradientMoment p D c t η (deficitGradient k u G) ≤
        ENNReal.ofReal C *
          ((ENNReal.ofReal (c-s))⁻¹ *
            (∫⁻ a in Ioo s c, weightedSliceMoment p D η (deficit k u) a) +
            cutoffError p D s t ⟨η, hη⟩ (deficit k u)) := by
  obtain ⟨C, hC, htest⟩ := Internal.exists_deficit_energy_after n hn p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ U D s c t k M u G η hD hb hsc hct hQ hu
  have hst := hsc.trans hct
  have hE := hu.1.rawEnergy.2.2 D hD hb.isCompact_closure s t hst hQ
  have hW := hu.restrict (hD.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact htest A D s c t k M u G η hD hb hsc hct hW hE

/-- The buffered lower De Giorgi sublevel estimate for `eq:weak-harnack`. -/
theorem exists_deficit_sublevel_step (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (_hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (D D' : Set (Space n)) (s c t k M d B : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → MeasurableSet D' → D' ⊆ D →
      s < c → c < t → 0 < d → 0 ≤ M → 0 ≤ B →
      closure D ×ˢ Icc s t ⊆ U →
      IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ x ∈ D', η x = 1) → (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) →
      let q := p.val * (n+2)/(n:ℝ)
      let Y := volume {z ∈ spaceTimeCylinder D s t | u z < k}
      let Z := volume {z ∈ spaceTimeCylinder D' c t | u z < k-d}
      ENNReal.ofReal (d^q) * Z ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (M^2/(c-s) + M^p.val*B^p.val)*Y)^(1+p.val/(n:ℝ)) := by
  obtain ⟨C, hC, htest⟩ := Internal.exists_deficit_sublevel_step n hn p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ U D D' s c t k M d B u G η hD hb hmD' hD' hsc hct hd hM hB hQ hu
  have hst := hsc.trans hct
  have hE := hu.1.rawEnergy.2.2 D hD hb.isCompact_closure s t hst hQ
  have hW := hu.restrict (hD.prod isOpen_Ioo) (fun z hz =>
    hQ ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  exact htest A D D' s c t k M d B u G η hD hb hmD' hD' hsc hct hd hM hB hW hE

/-- The full p-Laplace backward threshold used in `eq:weak-harnack`. -/
theorem exists_backward_lower_iteration_pLaplace (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (a M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r μ : ℝ), 0 < r →
      closure (measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict (measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u μ M a 0) ≤
        ENNReal.ofReal ν * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ y ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), μ+a*M ≤ u y := by
  obtain ⟨β, hβ, hβ₁, htest⟩ :=
    exists_backward_lower_iteration n hn p (ν := 1) (Λ := 1) one_pos one_pos a M ha ha1 hM
  refine ⟨β, hβ, hβ₁, ?_⟩
  intro U hU x₀ t₀ r k hr hQ u G hu
  exact htest (pLaplace p) U hU x₀ t₀ r k hr hQ u G
    ((isWeakSupersolutionWith_pLaplace_of_isOpen hU).mpr hu)

/-- The full p-Laplace centered threshold used in `sec:coefficient-wiener` (forthcoming revision of
arXiv:2610.26466). -/
theorem exists_centered_lower_iteration_pLaplace (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (a M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r μ : ℝ), 0 < r →
      closure (measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict (measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      volume {y | y ∈ measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} ≤
        ENNReal.ofReal ν * volume (measureToPointCylinder x₀ t₀ r p) →
      ∀ᵐ y ∂volume.restrict
        (measureToPointCylinder x₀ t₀ (measureToPointCenteredFactor p*r) p), μ+a*M ≤ u y := by
  obtain ⟨β, hβ, hβ₁, htest⟩ :=
    exists_centered_lower_iteration n hn p (ν := 1) (Λ := 1) one_pos one_pos a M ha ha1 hM
  refine ⟨β, hβ, hβ₁, ?_⟩
  intro U hU x₀ t₀ r k hr hQ u G hu
  exact htest (pLaplace p) U hU x₀ t₀ r k hr hQ u G
    ((isWeakSupersolutionWith_pLaplace_of_isOpen hU).mpr hu)

/-- A nonnegative p-Laplace weak supersolution on a slab over a precompact open base, with a smooth
Lipschitz cutoff supported in the base and valued in [0, 1], and the one-sided L² endpoint
traces, has later weighted squared deficit bounded by the initial one plus a cutoff error. The
constant depends only on p. -/
theorem exists_quadratic_deficit_endpoint_pLaplace (p : Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (Space n × ℝ))
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (Space n)), IsOpen D → IsCompact (closure D) →
      ∀ (s tau : ℝ), s < tau → closure D ×ˢ Ioo s tau ⊆ U →
      (∀ᵐ y ∂cylinderMeasure D s tau, 0 ≤ u y) →
      ∀ (f : Space n → ℝ) (L : NNReal), ContDiff ℝ (⊤ : ℕ∞) f →
      LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → tsupport f ⊆ D →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖FunctionSpaces.smoothSpatialGradient f x‖ ≤ B) →
      ∀ k : ℝ, 0 < k → IsL2LebesgueSlice D u s 1 → IsL2LebesgueSlice D u tau (-1) →
      (∫ x in D, (min k (max (k-u (x,tau)) 0))^2*(f x)^p.val) ≤
      (∫ x in D, (min k (max (k-u (x,s)) 0))^2*(f x)^p.val)+
        C*k^p.val*B^p.val*(volume D).toReal*(tau-s) :=
  Regularity.Internal.LocalEnergy.Degenerate.exists_negative_truncation_endpoint_constant p

end PParabolic.Coefficient.Harnack
