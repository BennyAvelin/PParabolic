/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod

public import PParabolic.Coefficient.Penalty.Definitions
import PParabolic.Equation.Weak.Testing.TestDerivatives
import PParabolic.Coefficient.Resolutivity.Compactness
import PParabolic.Analysis.TestFunctions.SmoothTestWeakConvergence
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphSpanDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointMemLpFromSections
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyPath
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Coefficient.Equation.EnergyPaths
import PParabolic.Coefficient.Equation.Evolution
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy

import PParabolic.Coefficient.Regularity.FamilyModulus
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore
public import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
import PParabolic.Regularity.Continuity.General.RegularityBackEnd
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Comparison.StoppedLocalization
import PParabolic.Coefficient.Regularity.Lateral
import PParabolic.Supersolutions.Continuation.ZeroTraceLimit
import PParabolic.Coefficient.Penalty.RieszBounds
import PParabolic.Regularity.Coefficient.Harnack.Plateau

/-! The penalty equation, clipped evolution, and comparison and Riesz limits of §4. -/


public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Internal

open FunctionSpaces
open FunctionSpaces.Evolution
open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox)

/-- The signed equation and the zero data on every finite horizon of `eq:penalty`. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyEquation {n : ℕ}
    (p : Exponent) (A : StructureOperator n) (Q : ReferenceCylinder n)
    (ψ : ObstacleDatum Q.domain Q.bottom) (k : PositiveIndex)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    HasPenaltyRay p A Q ψ k u G ↔ ∀ T (hT : Q.bottom < T),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder Q.domain.carrier Q.bottom T) u G
        (fun z => (k.val : ℝ) * max (ψ.function z - u z) 0) ∧
      HasZeroLateralProfile p Q.domain (Ioo Q.bottom T) u G ∧
      ∃ P : HPath Q.domain.carrier Q.bottom T, HasInitialTrace P hT.le 0 ∧
        ∀ᵐ t ∂timeMeasure Q.bottom T, IsIdentifiedSlice u P (Time.toClosed t) :=
  Iff.rfl

set_option linter.unusedVariables false in
/-- For a continuous obstacle bounded above by a nonnegative height and supported inside the
reference cylinder, the clipped reaction at a positive penalty index is measurable in space-time
for each constant input. At each point it is continuous, nonincreasing, and takes values between
zero and the index times the height. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyClippedReaction {n : ℕ}
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (k : PositiveIndex) :
    (∀ v : ℝ, Measurable (clippedSource k ψ.function (fun _ => v))) ∧
    ∀ z, Continuous (fun v => clippedSource k ψ.function (fun _ => v) z) ∧
      Antitone (fun v => clippedSource k ψ.function (fun _ => v) z) ∧
      ∀ v, clippedSource k ψ.function (fun _ => v) z ∈ Icc 0 ((k.val : ℝ) * a) := by
  refine ⟨?_, ?_⟩
  · intro v
    exact (continuous_const.mul
      ((hψ.sub continuous_const).max continuous_const)).measurable
  · intro z
    refine ⟨continuous_const.mul
      ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const),
      ?_, ?_⟩
    · intro v w hvw
      exact mul_le_mul_of_nonneg_left
        (max_le_max (sub_le_sub_left (max_le_max hvw le_rfl) _) le_rfl)
        (Nat.cast_nonneg k.val)
    · intro v
      exact ⟨mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _),
        mul_le_mul_of_nonneg_left
          (max_le ((sub_le_self _ (le_max_right v 0)).trans (hψa z)) ha)
          (Nat.cast_nonneg k.val)⟩

/-- The comparison boundary
is compact and contained in the closed box. -/
private theorem comparison_boundary_compact {n : ℕ} (a b : Space n) {s t : ℝ}
    (hst : s < t) :
    IsCompact (comparisonBoundary a b s t) ∧
      comparisonBoundary a b s t ⊆ closure (comparisonBox a b s t) := by
  rw [Equation.Internal.Comparison.comparisonBox_closure a b hst]
  have hsub : comparisonBoundary a b s t ⊆ closure (spatialBox a b) ×ˢ Icc s t := by
    rintro ⟨x, τ⟩ (⟨hx, hτ⟩ | ⟨hx, hτ⟩)
    · obtain rfl := mem_singleton_iff.mp hτ
      exact ⟨hx, le_rfl, hst.le⟩
    · exact ⟨frontier_subset_closure hx, hτ⟩
  refine ⟨((Equation.Internal.Comparison.spatialBox_closure_isCompact a b).prod
    isCompact_Icc).of_isClosed_subset ?_ hsub, hsub⟩
  exact (isClosed_closure.prod isClosed_singleton).union
    (isClosed_frontier.prod isClosed_Icc)

set_option linter.unusedVariables false in
/-- In dimension at least two in the Wiener exponent range, the pointwise supremum of a uniformly
bounded nonnegative increasing sequence of superparabolic functions for the same structural field
is superparabolic. -/
theorem _root_.PParabolic.Coefficient.Internal.monotoneSuperparabolicLimit {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (B : ℝ) (u : PositiveIndex → Space n × ℝ → ℝ)
    (hu : ∀ k, PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (u k z : EReal)))
    (hb : ∀ k z, z ∈ U → u k z ∈ Icc 0 B)
    (hm : ∀ z ∈ U, Monotone (fun k => u k z)) :
    PParabolic.Coefficient.IsSuperparabolic p A U (fun z => ((⨆ k, u k z : ℝ) : EReal)) := by
  let k₁ : PositiveIndex := ⟨1, by decide⟩
  let : Nonempty PositiveIndex := ⟨k₁⟩
  have hbounded (z : Space n × ℝ) (hz : z ∈ U) :
      BddAbove (range fun k => u k z) :=
    ⟨B, by
      rintro _ ⟨k, rfl⟩
      exact (hb k z hz).2⟩
  have hlsc (k : PositiveIndex) : LowerSemicontinuousOn (u k) U := by
    intro z hz r hr
    exact ((hu k).2.1 z hz (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)).mono
      (fun _ hy => EReal.coe_lt_coe_iff.mp hy)
  refine ⟨(hu k₁).1, ?_, ?_, ?_, ?_⟩
  · exact continuous_coe_real_ereal.comp_lowerSemicontinuousOn
      (lowerSemicontinuousOn_ciSup hbounded hlsc)
      (fun _ _ h => EReal.coe_le_coe_iff.mpr h)
  · exact fun z _ => EReal.coe_ne_bot _
  · exact fun z hz => subset_closure ⟨hz, EReal.coe_ne_top _⟩
  · intro a b s t hab hst hbox h hcont hpar hbd z hz
    have hzU := hbox (subset_closure hz)
    apply EReal.coe_le_coe_iff.mpr
    by_contra! hbad
    let ε := (h z - ⨆ k, u k z) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hbad)
    let w : Space n × ℝ → ℝ := fun y => h y - ε
    have hw : ContinuousOn w (closure (comparisonBox a b s t)) :=
      hcont.sub continuousOn_const
    let P := comparisonBoundary a b s t
    obtain ⟨hP, hPbox⟩ := comparison_boundary_compact a b hst
    have hPU : P ⊆ U := hPbox.trans hbox
    let : CompactSpace P := isCompact_iff_compactSpace.mp hP
    let O (k : PositiveIndex) : Set P := {y | w y.val < u k y.val}
    have hOopen (k : PositiveIndex) : IsOpen (O k) := by
      have hdiff : LowerSemicontinuousOn (fun y => u k y + -w y) P :=
        ((hlsc k).mono hPU).add ((hw.mono hPbox).neg.lowerSemicontinuousOn)
      convert (lowerSemicontinuous_restrict_iff.mpr hdiff).isOpen_preimage 0 using 1
      ext y
      change w y.val < u k y.val ↔ 0 < u k y.val + -w y.val
      rw [← sub_eq_add_neg, sub_pos]
    have hOcover : (univ : Set P) ⊆ ⋃ k, O k := by
      intro y _
      have hprev : h y.val ≤ ⨆ k, u k y.val := EReal.coe_le_coe_iff.mp (hbd y.val y.property)
      have hstrict : w y.val < ⨆ k, u k y.val := (sub_lt_self _ hε).trans_le hprev
      exact mem_iUnion.mpr ((lt_ciSup_iff (hbounded y.val (hPU y.property))).mp hstrict)
    have hOdir : Directed (· ⊆ ·) O := by
      intro i j
      refine ⟨max i j, ?_, ?_⟩
      · exact fun y hy => hy.trans_le (hm y.val (hPU y.property) (le_max_left i j))
      · exact fun y hy => hy.trans_le (hm y.val (hPU y.property) (le_max_right i j))
    obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover O hOopen hOcover hOdir
    have hwpar : Coefficient.IsParabolic p A (comparisonBox a b s t) w := by
      refine ⟨hw.mono subset_closure, ?_⟩
      simpa only [w, sub_eq_add_neg] using hpar.2.add_const (-ε)
    have hcmp := (hu k).2.2.2.2 a b s t hab hst hbox w hw hwpar
      (fun y hy => EReal.coe_le_coe_iff.mpr (hk (mem_univ (⟨y, hy⟩ : P))).le) z hz
    have hwle := (EReal.coe_le_coe_iff.mp hcmp).trans (le_ciSup (hbounded z hzU) k)
    dsimp [w, ε] at hwle
    linarith


noncomputable section
open scoped BoundedContinuousFunction CompactlySupported

open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)
open Regularity.Internal.LocalEnergy.Weak
open Equation.Internal.LocalEnergy.Weak.Raw (signedTruncation)
open Equation.Internal.LocalEnergy.Weak (signedTruncation_lipschitz)
open Equation.Internal.LocalEnergy.Weak.Density (HasSpatialDistributionGradient)

/-- Locally uniform value convergence makes the complete compact defect
small, by putting every point of the compact inside the signed band. -/
private theorem riesz_defect_tends_to_zero {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {U : Set (Internal.RieszPoint n)}
    {u : ℕ → Internal.RieszPoint n → ℝ} {v : Internal.RieszPoint n → ℝ}
    (hlim : TendstoLocallyUniformlyOn u v atTop U) (G : ℕ → Internal.RieszVectorField n)
    (hG : ∀ K, IsCompact K → K ⊆ U → ∀ i, MemLp (G i) p.q (volume.restrict K))
    (hband : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : ℕ) {e : ℝ}, 0 < e →
      (∫ z in K ∩ {z | |u i z - u j z| < e},
        inner ℝ (A z (G i z) - A z (G j z)) (G i z - G j z)) ≤ C * e)
    (K : Set (Internal.RieszPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun ij : ℕ × ℕ => ∫⁻ z in K, ENNReal.ofReal
      (inner ℝ (A z (G ij.1 z) - A z (G ij.2 z)) (G ij.1 z - G ij.2 z)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨C, hC, hCb⟩ := hband K hK hKU
  have hUlim := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hlim.mono hKU))
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨d, _, hd, hdε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  let e := d / (C + 1)
  have he : 0 < e := div_pos (ENNReal.ofReal_pos.mp hd) (by linarith)
  have heC : C * e ≤ d := by
    dsimp only [e]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < C + 1)]
    linarith only [ENNReal.ofReal_pos.mp hd]
  have hev := hUlim (e / 2) (half_pos he)
  filter_upwards [hev.prod_mk hev] with ij hij
  have hKeq : K ∩ {z | |u ij.1 z - u ij.2 z| < e} = K := by
    apply inter_eq_left.mpr
    intro z hz
    have h₁ := hij.1 z hz
    have h₂ := hij.2 z hz
    change dist (u ij.1 z) (u ij.2 z) < e
    calc
      _ ≤ dist (u ij.1 z) (v z) + dist (v z) (u ij.2 z) := dist_triangle _ _ _
      _ < e := by rw [dist_comm (u ij.1 z)]; linarith only [h₁, h₂]
  let m := (volume : Measure (Internal.RieszPoint n)).restrict K
  let F (i : ℕ) := fun z => A z (G i z)
  have hF (i : ℕ) := memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hG K hK hKU i)
  have hInt := Analysis.Internal.integrable_dual_inner p ((hF ij.1).sub (hF ij.2))
    ((hG K hK hKU ij.1).sub (hG K hK hKU ij.2))
  have hpos : 0 ≤ᵐ[m] (fun z => inner ℝ (F ij.1 z - F ij.2 z) (G ij.1 z - G ij.2 z)) := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s := K))
      (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    by_cases h : G ij.1 z = G ij.2 z
    · simp [F, h]
    · exact (hz _ _ h).le
  have hR := hCb ij.1 ij.2 he
  rw [hKeq] at hR
  change (∫⁻ z, ENNReal.ofReal (inner ℝ (F ij.1 z - F ij.2 z)
    (G ij.1 z - G ij.2 z)) ∂m) ≤ ε
  exact (ofReal_integral_eq_lintegral_ofReal hInt hpos).ge.trans
    ((ENNReal.ofReal_le_ofReal (hR.trans heC)).trans hdε.le)

/-- The locally uniform limit has a coherent gradient for the same field,
and its signed residual is the limit on each compact smooth test. -/
private theorem bounded_riesz_pairing_limit {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] {U : Set (Internal.RieszPoint n)} (hU : IsOpen U)
    (B : ℝ) (u : ℕ → Internal.RieszPoint n → ℝ) (G : ℕ → Internal.RieszVectorField n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i z, z ∈ U → u i z ∈ Icc 0 B) (v : Internal.RieszPoint n → ℝ)
    (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ∃ H, Coefficient.IsWeakSupersolutionWith p A U v H ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        Tendsto (fun i => ∫ z in U, weakIntegrand A (u i) (G i) φ z) atTop
          (𝓝 (∫ z in U, weakIntegrand A v H φ z)) := by
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb' (i : ℕ) : ∀ᵐ z ∂volume.restrict U, 0 ≤ u i z ∧ u i z ≤ M :=
    (ae_restrict_mem hU.measurableSet).mono
      (fun z hz => ⟨(hb i z hz).1, (hb i z hz).2.trans (le_max_left B 0)⟩)
  have hbn (i : ℕ) : ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ M :=
    (hb' i).mono fun _ hz => (Real.norm_of_nonneg hz.1).trans_le hz.2
  have hl : ∀ᵐ z ∂volume.restrict U, Tendsto (fun i => u i z) atTop (𝓝 (v z)) :=
    (ae_restrict_mem hU.measurableSet).mono fun _ hz => hlim.tendsto_at hz
  have hG := Internal.rieszGradientBound (ν := ν) (Λ := Λ) A hU hM u G μ hu hbn
  have hF := Internal.rieszFluxBounds p (ν := ν) (Λ := Λ) A G hG
  have hF' (K : Set (Internal.RieszPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ i, MemLp (fun z => A z (G i z)) p.dual.q (volume.restrict K) ∧
        eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal D := by
    obtain ⟨C, D, hC, hD, hbound⟩ := hF K hK hKU
    exact ⟨D, hD, fun i => ⟨(hbound i).1, (hbound i).2.2⟩⟩
  have hF₁ (K : Set (Internal.RieszPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ i, MemLp (fun z => A z (G i z)) 1 (volume.restrict K) ∧
        eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal D := by
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨D, hD, hbound⟩ := hF' K hK hKU
    exact ⟨D, hD, fun i => ⟨(hbound i).1.mono_exponent p.dual.q_one_lt.le, (hbound i).2⟩⟩
  have hmass := Internal.rieszMassBound hU hM u G μ hu hbn hF₁
  have hcap := Internal.rieszDefectBand p (ν := ν) (Λ := Λ) A hU hM u G μ hu hbn hF' hmass
  have hGmem K hK hKU i := ((Classical.choose_spec (hG K hK hKU)).2 i).1
  have hG' (K : Set (Internal.RieszPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ C : ℝ, ∀ i, MemLp (G i) p.q (volume.restrict K) ∧ lpNorm (G i) p.q (volume.restrict K) ≤ C := by
    obtain ⟨C,hC,hb⟩ := hG K hK hKU
    refine ⟨C, fun i => ⟨(hb i).1, ?_⟩⟩
    rw [← toReal_eLpNorm]
    exact ENNReal.toReal_le_of_le_ofReal hC (hb i).2
  have hAe := ae_mono (Measure.restrict_le_self (s := U))
    ((IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).and
      (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)))
  have hdiff := Coefficient.Internal.strict_mono_defect_cauchy_in_measure (by omega : 1 ≤ n)
    p U hU A (fun ξ => (IsPStructure.measurable (p := p) (ν := ν) (Λ := Λ) (𝒜 := A) ξ).aemeasurable)
    hAe G hG' (riesz_defect_tends_to_zero p (ν := ν) (Λ := Λ) A hlim G hGmem hcap)
  obtain ⟨H, hHm, hlocal⟩ := Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy p U hU G hG
    (fun K hK hKU δ hδ => by
      simpa only [Pi.zero_apply, Pi.sub_apply, sub_zero, prod_atTop_atTop_eq] using
        (tendstoInMeasure_iff_norm.mp (hdiff K hK hKU)) δ hδ)
  have hval := Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm p U M u v
    (fun i => (hu i).1.rawEnergy.1) hb' hl
  have henergy : HasEnergyOnOpen p U v H := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hu i).1.rawEnergy.1) hl, hHm, ?_⟩
    intro D hD hDc a b hab hQ
    let K := closure D ×ˢ Icc a b
    have hK : IsCompact K := hDc.prod isCompact_Icc
    have hm : Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict K := by
      rw [show Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
      apply Measure.restrict_mono _ le_rfl
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    obtain ⟨hHmem, hHlim, _⟩ := hlocal K hK hQ
    obtain ⟨hvmem, hvlim⟩ := hval K hK hQ
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit p D
      (hDc.isBounded.subset subset_closure) a b u G v H
      (fun i => (hu i).1.rawEnergy.2.2 D hD hDc a b hab hQ)
      (hvmem.mono_measure hm) (hHmem.mono_measure hm)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlim
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hm))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHlim
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hm))
  have htest (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun i => ∫ z in U, weakIntegrand A (u i) (G i) φ z) atTop
        (𝓝 (∫ z in U, weakIntegrand A v H φ z)) := by
    let K := tsupport φ.val
    let m := (volume : Measure (Internal.RieszPoint n)).restrict K
    have hK : IsCompact K := φ.property.2.1
    have hKU : K ⊆ U := φ.property.2.2
    let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    let F (i : ℕ) : Internal.RieszVectorField n := fun z => A z (G i z)
    let L : Internal.RieszVectorField n := fun z => A z (H z)
    obtain ⟨C, _, hC, _, hFm⟩ := hF K hK hKU
    have hfm : TendstoInMeasure m F atTop L := by
      apply (exists_seq_tendstoInMeasure_atTop_iff fun i => (hFm i).1.aestronglyMeasurable).mpr
      intro σ hσ
      obtain ⟨τ, hτ, hlimG⟩ := ((hlocal K hK hKU).2.2.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨τ, hτ, ?_⟩
      filter_upwards [hlimG, ae_mono (Measure.restrict_le_self (s := K))
        (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hc
      exact (hc.tendsto (H z)).comp hz
    obtain ⟨hL, hF1⟩ := Internal.tendsto_eLpNorm_one_of_bounded_eLpNorm m p.dual F L
      (fun i => (hFm i).1) C hC (fun i => (hFm i).2.1) hfm
    obtain ⟨hv, hvlim⟩ := hval K hK hKU
    have hui (i : ℕ) := ((hu i).1.rawEnergy.memLp_compact hU hK hKU).1
    let dt := testTimeDerivative φ.val
    let dx := testSpatialGradient φ.val
    have hdt : MemLp dt p.dual.q m :=
      Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q m
    have hdx : MemLp dx ∞ m :=
      Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 ∞ m
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have ht := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hdt hv hui hvlim
    obtain ⟨hFi, hLi, hs⟩ :=
      Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub m F L dx
        (fun i => (hFm i).1.integrable p.dual.q_one_lt.le) (hL.integrable p.dual.q_one_lt.le) hdx hF1
    have hsplit (w : Internal.RieszPoint n → ℝ) (J : Internal.RieszVectorField n) (hw : MemLp w p.q m)
        (hJ : Integrable (fun z => inner ℝ (A z (J z)) (dx z)) m) :
        (∫ z in U, weakIntegrand A w J φ z) =
          -(∫ z, dt z * w z ∂m) + ∫ z, inner ℝ (A z (J z)) (dx z) ∂m := by
      have hoff (z : Internal.RieszPoint n) (hz : z ∉ K) : weakIntegrand A w J φ z = 0 :=
        weakIntegrand_eq_zero_of_notMem_tsupport hz
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hoff z (fun hk => hz (hKU hk))),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
      have heq : weakIntegrand A w J φ = fun z =>
          -(dt z * w z) + inner ℝ (A z (J z)) (dx z) := by
        funext z
        simp only [weakIntegrand, dt, dx, neg_mul, mul_comm (w z)]
      rw [heq]
      have htInt : Integrable (fun z => -(dt z * w z)) m := (hdt.integrable_mul hw).neg
      calc
        _ = (∫ z, -(dt z * w z) ∂m) + ∫ z, inner ℝ (A z (J z)) (dx z) ∂m :=
          integral_add htInt hJ
        _ = _ := by rw [integral_neg]
    simp_rw [hsplit (u _) (G _) (hui _) (hFi _), hsplit v H hv hLi]
    exact ht.neg.add hs
  refine ⟨H, ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU henergy MemLp.zero, fun φ hφ => ?_⟩, htest⟩
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using ge_of_tendsto (htest φ)
    (Eventually.of_forall fun i => by
      rw [(hu i).2.2.2 φ]
      exact integral_nonneg (fun z : U => hφ z.val))

/-- Reindex the positive penalty indices by the natural numbers. -/
private def positiveIndexIso_local : ℕ ≃o PositiveIndex where
  toFun j := ⟨j + 1, Nat.zero_lt_succ j⟩
  invFun j := j.val - 1
  left_inv j := Nat.add_sub_cancel j 1
  right_inv j := Subtype.ext (Nat.sub_add_cancel j.property)
  map_rel_iff' := Nat.succ_le_succ_iff

/-- Reindex the positive penalty indices by the natural numbers. -/
abbrev _root_.PParabolic.Coefficient.Internal.positiveIndexIso : ℕ ≃o PositiveIndex where
  toFun j := ⟨j + 1, Nat.zero_lt_succ j⟩
  invFun j := j.val - 1
  left_inv j := Nat.add_sub_cancel j 1
  right_inv j := Subtype.ext (Nat.sub_add_cancel j.property)
  map_rel_iff' := Nat.succ_le_succ_iff


set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, the Riesz measures of a uniformly
bounded nonnegative increasing sequence for one structural field on an open set converge on
compact tests when the values converge locally uniformly to a continuous limit. The limiting
measure is a Riesz measure of that limit. -/
theorem _root_.PParabolic.Coefficient.Internal.boundedRieszConvergence {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (B : ℝ)
    (u : PositiveIndex → Space n × ℝ → ℝ) (v : Space n × ℝ → ℝ) (μ : PositiveIndex → Measure U)
    (hu : ∀ k, IsRieszMeasure p A U (u k) (μ k))
    (hb : ∀ k z, z ∈ U → u k z ∈ Icc 0 B) (hinc : ∀ z ∈ U, Monotone (fun k => u k z))
    (hv : ContinuousOn v U) (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ∃ m : Measure U, IsRieszMeasure p A U v m ∧ ConvergesOnCompactTests atTop μ m := by
  choose G hu using hu
  have hlim' : TendstoLocallyUniformlyOn (fun i : ℕ => u (positiveIndexIso_local i)) v atTop U := by
    intro W hW x hx
    obtain ⟨t, ht, h⟩ := hlim W hW x hx
    exact ⟨t, ht, positiveIndexIso_local.tendsto_atTop.eventually h⟩
  obtain ⟨H, hsuper, hpair⟩ := bounded_riesz_pairing_limit hn p (ν := ν) (Λ := Λ) A hU B
    (fun i => u (positiveIndexIso_local i)) (fun i => G (positiveIndexIso_local i)) (fun i => μ (positiveIndexIso_local i))
    (fun i => hu (positiveIndexIso_local i)) (fun i => hb (positiveIndexIso_local i)) v hlim'
  obtain ⟨m, hm, _⟩ := existsUnique_rieszMeasureWith hsuper
  let μ' (j : ℕ) := μ (positiveIndexIso_local j)
  let : ∀ j, IsLocallyFiniteMeasure (μ' j) := fun j => (hu (positiveIndexIso_local j)).2.1
  let : IsLocallyFiniteMeasure m := hm.2.1
  have hsmooth (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun j : ℕ => ∫ z : U, φ.val z.val ∂μ' j) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂m)) := by
    simpa only [hm.2.2.2 φ, fun j => (hu (positiveIndexIso_local j)).2.2.2 φ] using hpair φ
  have hmass (K : Set U) (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (μ' j).real K ≤ C := by
    obtain ⟨χ, hχ, hχK⟩ := Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU
      (hK.image continuous_subtype_val)
      (by rintro _ ⟨z, _, rfl⟩; exact z.property)
    obtain ⟨C, hC⟩ := (hsmooth χ).bddAbove_range
    refine ⟨max C 0, le_max_right _ _, fun j => ?_⟩
    have hle : (μ' j).real K ≤ ∫ z : U, χ.val z.val ∂μ' j := by
      calc
        (μ' j).real K = ∫ z in K, χ.val z.val ∂μ' j := by
          rw [setIntegral_congr_fun hK.measurableSet (g := fun _ => (1 : ℝ))]
          · simp
          · intro z hz
            exact (subset_of_mem_nhdsSet hχK) ⟨z, hz, rfl⟩
        _ ≤ ∫ z : U, χ.val z.val ∂μ' j :=
          integral_mono_measure Measure.restrict_le_self
            (ae_of_all _ fun z => (hχ z.val).1)
            (Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest (μ' j) χ)
    exact (hle.trans (hC (mem_range_self j))).trans (le_max_left _ _)
  have hc := Analysis.Internal.PotentialTheory.smooth_test_convergence_to_continuous_test
    U hU μ' m hmass hsmooth
  refine ⟨m, ⟨H, hm⟩, ?_⟩
  intro φ hφ hcφ
  let ψ : C_c(U, ℝ) := ⟨⟨φ, hφ⟩, hcφ⟩
  change Tendsto (fun k => ∫ z : U, ψ z ∂μ k) atTop (𝓝 (∫ z : U, ψ z ∂m))
  simpa only [Function.comp_def, μ', OrderIso.apply_symm_apply] using
    (hc ψ).comp positiveIndexIso_local.symm.tendsto_atTop

open PParabolic.Coefficient.Internal (carrier_slab_measure mixed_profile_of_bounded_slices
  carrier_gradient_memLp carrier_flux_memLp carrier_slice_dual slab_reaction_balance_of_bounded_slices)

section Showalter

open scoped ENNReal NNReal Topology ContDiff InnerProductSpace CompactlySupported

open FunctionSpaces FunctionSpaces.Evolution FunctionSpaces.Internal
open Equation.LocalEnergy.Weak (cylinderMeasure HasEnergyOn testTimeDerivative testSpatialGradient)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative)
open Equation.Internal.LocalEnergy.Weak (map_timeMeasure)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

open FunctionSpaces FunctionSpaces.Evolution FunctionSpaces.Internal
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff
  memLp_spaceTimeMeasure_iff)
open Equation.LocalEnergy.Weak (cylinderMeasure)

/-- Identify the product measure on the slab with restricted space–time volume. -/
theorem _root_.PParabolic.Coefficient.Internal.slab_measure {n : ℕ} (D : Set (Space n)) (b T : ℝ) :
    cylinderMeasure D b T = volume.restrict (spaceTimeCylinder D b T) :=
  carrier_slab_measure D b T

private theorem slab_pivot_memLp_top_local {n : ℕ} {D : Set (Space n)} {b T : ℝ}
    (P : HPath D b T) : MemLp P.interior ∞ (timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn P.continuous.continuousOn
  have hc : Continuous (Time.toClosed (b := b) (T := T)) := continuous_subtype_val.subtype_mk _
  exact MemLp.of_bound (P.continuous.comp hc).aestronglyMeasurable C
    (Eventually.of_forall fun t => hC (Time.toClosed t) (mem_univ _))

/-- The interior of a closed Hilbert path is essentially bounded on the time interval. -/
theorem _root_.PParabolic.Coefficient.Internal.slab_pivot_memLp_top
    {n : ℕ} {D : Set (Space n)} {b T : ℝ}
    (P : HPath D b T) : MemLp P.interior ∞ (timeMeasure b T) :=
  slab_pivot_memLp_top_local P

/-- Recover a mixed Sobolev profile from the lateral trace and Hilbert pivot. -/
theorem _root_.PParabolic.Coefficient.Internal.slab_mixed_profile
    {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G)
    (P : Time b T → ValueLp D.carrier) (hPm : MemLp P ∞ (timeMeasure b T))
    (hP : ∀ᵐ t ∂timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D.carrier]
      (P t : Space n → ℝ)) :
    ∃ Z : Time b T → MixedGraph p D.isOpen, MemLp Z p.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Z t) = P t) ∧
      (∀ᵐ t ∂timeMeasure b T,
        ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
          fun x => G (x,t.val)) :=
  mixed_profile_of_bounded_slices p D htrace P hPm hP

/-- The zero lateral trace gives global slab integrability of the gradient. -/
theorem _root_.PParabolic.Coefficient.Internal.slab_gradient_memLp {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G) :
    MemLp G p.q (cylinderMeasure D.carrier b T) :=
  carrier_gradient_memLp p (ν := ν) (Λ := Λ) D hu htrace

/-- The structural growth bound gives dual-exponent integrability of the slab flux. -/
theorem _root_.PParabolic.Coefficient.Internal.slab_flux_memLp {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G) :
    MemLp (fun z => A z (G z)) p.dual.q (cylinderMeasure D.carrier b T) :=
  carrier_flux_memLp p (ν := ν) (Λ := Λ) D hu htrace

/-- Realize the time derivative of the slab pivot as the source minus the flux pairing. -/
theorem _root_.PParabolic.Coefficient.Internal.slab_reaction_balance {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G)
    (P : Time b T → ValueLp D.carrier) (hp : MemLp P ∞ (timeMeasure b T))
    (hP : ∀ᵐ t ∂timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D.carrier]
      (P t : Space n → ℝ)) :
    ∃ d : Time b T → StrongDual ℝ (MixedGraph p D.isOpen),
      MemLp d p.dual.q (timeMeasure b T) ∧ (∀ (w : MixedGraph p D.isOpen) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t, inner ℝ (P t) (sourceMixedInclusion p D.isOpen w) * deriv φ t.val
          ∂timeMeasure b T) = -(∫ t, d t w * φ t.val ∂timeMeasure b T)) ∧
      ∀ᵐ t ∂timeMeasure b T, ∀ w : MixedGraph p D.isOpen,
        Integrable (fun x => inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x))
          (spatialMeasure D.carrier) ∧
        Integrable (fun x => f (x,t.val) * w.val.snd x) (spatialMeasure D.carrier) ∧
        d t w = (∫ x, f (x,t.val) * w.val.snd x ∂spatialMeasure D.carrier) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x) ∂spatialMeasure D.carrier) :=
  slab_reaction_balance_of_bounded_slices p (ν := ν) (Λ := Λ) D hu htrace P hp hP

set_option maxHeartbeats 2400000 in
/-- The uniqueness half of Showalter III.4.1 on the exact slab data. -/
private theorem zero_slab_reaction_unique_local {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [hA : IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ} (hT : b < T)
    (g : (Space n × ℝ) → ℝ → ℝ) (hg : ∀ z, Antitone (g z))
    {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hu : HasZeroSlabSolution p A D hT u G (fun z => g z (u z)))
    (hv : HasZeroSlabSolution p A D hT v H (fun z => g z (v z))) :
    v =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] u := by
  obtain ⟨huEq, huTrace, P, hP₀, hPu⟩ := hu
  obtain ⟨hvEq, hvTrace, Q, hQ₀, hQv⟩ := hv
  obtain ⟨Z, hZ, hZP, hZG⟩ :=
    mixed_profile_of_bounded_slices p D huTrace P.interior (slab_pivot_memLp_top_local P) hPu
  obtain ⟨Y, hY, hYQ, hYH⟩ :=
    mixed_profile_of_bounded_slices p D hvTrace Q.interior (slab_pivot_memLp_top_local Q) hQv
  obtain ⟨d, hd, hPd, hdu⟩ := slab_reaction_balance_of_bounded_slices p (ν := ν) (Λ := Λ)
    D huEq huTrace P.interior (slab_pivot_memLp_top_local P) hPu
  obtain ⟨e, he, hQe, hev⟩ := slab_reaction_balance_of_bounded_slices p (ν := ν) (Λ := Λ)
    D hvEq hvTrace Q.interior (slab_pivot_memLp_top_local Q) hQv
  let j := sourceMixedInclusion p D.isOpen
  let m := timeMeasure b T
  let W := fun t => Z t - Y t
  let k := fun t => d t - e t
  have hjW : (fun t => j (W t)) =ᵐ[m] (P - Q).interior := by
    filter_upwards [hZP, hYQ] with t hp hq
    change j (Z t - Y t) = P.interior t - Q.interior t
    rw [map_sub, hp, hq]
  have hPW : MemLp (P - Q).interior ∞ m := by
    have hc : Continuous (P - Q).interior :=
      (P - Q).continuous.comp (continuous_subtype_val.subtype_mk _)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (P - Q).continuous.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      (Eventually.of_forall fun t => hC (Time.toClosed t) (mem_univ _))
  have hk : MemLp k p.dual.q m := hd.sub he
  have hweak (w : MixedGraph p D.isOpen) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo b T) :
      (∫ t, inner ℝ (j (W t)) (j w) * deriv φ t.val ∂m) =
        -(∫ t, k t w * φ t.val ∂m) := by
    have hder := FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T)
      (hφ.continuous_deriv (by simp)) ∞
    have hphi := FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T)
      hφ.continuous ∞
    let J := sourceMixedAdjoint p D.isOpen
    let L := ContinuousLinearMap.apply ℝ ℝ w
    have hi (V : HPath D.carrier b T) :
        Integrable (fun t => inner ℝ (V.interior t) (j w) * deriv φ t.val) m := by
      have hc : Continuous V.interior := V.continuous.comp (continuous_subtype_val.subtype_mk _)
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn V.continuous.continuousOn
      have hV : MemLp V.interior 1 m := MemLp.of_bound hc.aestronglyMeasurable C
        (Eventually.of_forall fun t => hC (Time.toClosed t) (mem_univ _))
      exact (((L.comp J).comp_memLp' hV).integrable le_rfl).mul_of_top_left hder
    have hi' {r : Time b T → StrongDual ℝ (MixedGraph p D.isOpen)}
        (hr : MemLp r p.dual.q m) : Integrable (fun t => r t w * φ t.val) m :=
      ((L.comp_memLp' hr).integrable p.dual.q_one_lt.le).mul_of_top_left hphi
    have hleft : (∫ t, inner ℝ (j (W t)) (j w) * deriv φ t.val ∂m) =
        ∫ t, (inner ℝ (P.interior t) (j w) * deriv φ t.val -
          inner ℝ (Q.interior t) (j w) * deriv φ t.val) ∂m := by
      apply integral_congr_ae
      filter_upwards [hjW] with t ht
      rw [ht]
      change inner ℝ (P.interior t - Q.interior t) (j w) * _ = _
      rw [inner_sub_left, sub_mul]
    have hup : (∫ t, inner ℝ (P.interior t) (j w) * deriv φ t.val ∂m) =
        -(∫ t, d t w * φ t.val ∂m) := hPd w φ hφ hcφ hsφ
    have hvp : (∫ t, inner ℝ (Q.interior t) (j w) * deriv φ t.val ∂m) =
        -(∫ t, e t w * φ t.val ∂m) := hQe w φ hφ hcφ hsφ
    rw [hleft, integral_sub (hi P) (hi Q), hup, hvp]
    have hright : (∫ t, k t w * φ t.val ∂m) =
        ∫ t, (d t w * φ t.val - e t w * φ t.val) ∂m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change ((d t - e t) w) * φ t.val = _
        rw [sub_apply, sub_mul]
    rw [hright, integral_sub (hi' hd) (hi' he)]
    ring
  obtain ⟨B, ⟨hBW, _, _, hE, _⟩, _⟩ :=
    FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path j
      (sourceMixedInclusion_injective p D.isOpen) (sourceMixedInclusion_dense p D.isOpen D.isBounded)
      hT p (hZ.sub hY) hk (hPW.ae_eq hjW.symm) hweak
  have hB : B = P - Q := FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT B _
    (hBW.symm.trans hjW)
  have hM : ∀ᵐ t ∂m, ∀ᵐ x ∂spatialMeasure D.carrier,
      ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A (x,t.val) ξ - A (x,t.val) η) (ξ - η) := by
    have hmono : ∀ᵐ z ∂cylinderMeasure D.carrier b T,
        ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η) := by
      rw [carrier_slab_measure]
      exact ae_mono Measure.restrict_le_self hA.strictMono
    exact (ae_timeMeasure_iff (b := b) (T := T)).mpr
      (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hmono)
  have hsign : ∀ᵐ t ∂m, k t (W t) ≤ 0 := by
    filter_upwards [hdu, hev, hZG, hYH, hZP, hYQ, hPu, hQv, hM] with t hdt het hGt hHt hPt hQt hUt hVt hm
    let w := W t
    have huval : ((Z t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] fun x => u (x,t.val) := by
      change ((j (Z t) : ValueLp D.carrier) : Space n → ℝ) =ᵐ[_] _
      rw [hPt]
      exact hUt.symm
    have hvval : ((Y t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] fun x => v (x,t.val) := by
      change ((j (Y t) : ValueLp D.carrier) : Space n → ℝ) =ᵐ[_] _
      rw [hQt]
      exact hVt.symm
    have hwval : (w.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
        fun x => u (x,t.val) - v (x,t.val) := by
      change (((Z t).val.snd - (Y t).val.snd : ValueLp D.carrier) : Space n → ℝ) =ᵐ[_] _
      exact (Lp.coeFn_sub _ _).trans (huval.sub hvval)
    have hwgrad : (w.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
        fun x => G (x,t.val) - H (x,t.val) := by
      change (((Z t).val.fst.val.snd - (Y t).val.fst.val.snd :
        Lp (HilbertVec n) p.q (spatialMeasure D.carrier)) : Space n → HilbertVec n) =ᵐ[_] _
      exact (Lp.coeFn_sub _ _).trans (hGt.sub hHt)
    have hflux : 0 ≤ ∫ x, (inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x) -
        inner ℝ (A (x,t.val) (H (x,t.val))) (w.val.fst.val.snd x)) ∂spatialMeasure D.carrier := by
      apply integral_nonneg_of_ae
      filter_upwards [hm, hwgrad] with x hx hgrad
      rw [← inner_sub_left, hgrad]
      by_cases heq : G (x,t.val) = H (x,t.val)
      · simp [heq]
      · exact (hx _ _ heq).le
    have hsource : (∫ x, (g (x,t.val) (u (x,t.val)) * w.val.snd x -
        g (x,t.val) (v (x,t.val)) * w.val.snd x) ∂spatialMeasure D.carrier) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hwval] with x hx
      rw [← sub_mul, hx]
      rcases le_total (u (x,t.val)) (v (x,t.val)) with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hg _ h)) (sub_nonpos.mpr h)
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg _ h)) (sub_nonneg.mpr h)
    rw [integral_sub (hdt w).1 (het w).1] at hflux
    rw [integral_sub (hdt w).2.1 (het w).2.1] at hsource
    change (d t - e t) w ≤ 0
    rw [sub_apply, (hdt w).2.2, (het w).2.2]
    linarith only [hflux, hsource]
  have hdiff : P - Q = 0 := by
    apply ContinuousMap.ext
    intro t
    have h := hE (initialTime hT) t t.property.1
    rw [hB] at h
    change (1 / 2 : ℝ) * ‖(P - Q) t‖ ^ 2 - (1 / 2 : ℝ) * ‖P (initialTime hT) - Q (initialTime hT)‖ ^ 2 =
        ∫ τ, k τ (W τ) ∂timeSliceMeasure (initialTime hT) t at h
    change P (initialTime hT) = 0 at hP₀
    change Q (initialTime hT) = 0 at hQ₀
    rw [hP₀, hQ₀, sub_zero, norm_zero] at h
    have hnon := integral_nonpos_of_ae (ae_mono (show timeSliceMeasure (initialTime hT) t ≤ m
      from Measure.restrict_le_self) hsign)
    have hnorm : ‖(P - Q) t‖ = 0 := by nlinarith only [h, hnon, sq_nonneg ‖(P - Q) t‖]
    exact norm_eq_zero.mp hnorm
  have hPQ : P = Q := sub_eq_zero.mp hdiff
  have hmV : AEStronglyMeasurable v (cylinderMeasure D.carrier b T) := by
    rw [carrier_slab_measure]
    exact hvEq.1.rawEnergy.1
  have hmU : AEStronglyMeasurable u (cylinderMeasure D.carrier b T) := by
    rw [carrier_slab_measure]
    exact huEq.1.rawEnergy.1
  have hsec : ∀ᵐ t ∂m, ∀ᵐ x ∂spatialMeasure D.carrier, v (x,t.val) = u (x,t.val) := by
    rw [hPQ] at hPu
    filter_upwards [hPu, hQv] with t hp hq
    exact hq.trans hp.symm
  have hraw : v =ᵐ[cylinderMeasure D.carrier b T] u :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hmV hmU
      ((ae_timeMeasure_iff (b := b) (T := T) (P := fun t =>
      ∀ᵐ x ∂spatialMeasure D.carrier, v (x,t) = u (x,t))).mp hsec)
  rwa [carrier_slab_measure] at hraw

/-- The uniqueness half of Showalter III.4.1 on the exact slab data. -/
theorem _root_.PParabolic.Coefficient.Internal.zero_slab_reaction_unique {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n)
    [hA : IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ} (hT : b < T)
    (g : (Space n × ℝ) → ℝ → ℝ) (hg : ∀ z, Antitone (g z))
    {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hu : HasZeroSlabSolution p A D hT u G (fun z => g z (u z)))
    (hv : HasZeroSlabSolution p A D hT v H (fun z => g z (v z))) :
    v =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] u :=
  zero_slab_reaction_unique_local p (ν := ν) (Λ := Λ) A D hT g hg hu hv

private theorem bounded_scalar_primitive_lipschitz {f : ℝ → ℝ} {M : ℝ≥0}
    (hm : AEStronglyMeasurable f volume) (hM : ∀ t, ‖f t‖ ≤ M) (b : ℝ) :
    LipschitzWith M (fun t => ∫ s in b..max b t, f s) := by
  have hi (c d : ℝ) : IntervalIntegrable f volume c d := by
    refine ⟨?_, ?_⟩ <;>
      exact (integrable_const (M : ℝ)).mono' (hm.mono_measure Measure.restrict_le_self)
        (Eventually.of_forall hM)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq]
  have hsub := intervalIntegral.integral_add_adjacent_intervals
    (hi b (max b s)) (hi (max b s) (max b t))
  have heq : (∫ v in b..max b t, f v) - (∫ v in b..max b s, f v) =
      ∫ v in max b s..max b t, f v := by linarith only [hsub]
  rw [heq, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => hM x).trans
  gcongr
  rw [← Real.dist_eq]
  exact (LipschitzWith.id.const_max b).dist_le_mul t s |>.trans_eq (one_mul _)

private theorem exists_bounded_scalar_evolution {b T : ℝ} (hT : b < T)
    (g : ℝ → ℝ → ℝ) (M : ℝ≥0) (hm : ∀ r, AEStronglyMeasurable (fun t => g t r) volume)
    (hc : ∀ t, Continuous (g t)) (hM : ∀ t r, ‖g t r‖ ≤ M) :
    ∃ y : ℝ → ℝ, LipschitzWith M y ∧
      ∀ t ∈ Icc b T, y t = ∫ s in b..t, g s (y s) := by
  let step (h : ℝ) (y : ℝ → ℝ) (t : ℝ) :=
    ∫ s in b..max b t, g s (y (s - h))
  have hstep (h : ℝ) {y : ℝ → ℝ} (hy : Continuous y) : LipschitzWith M (step h y) :=
    bounded_scalar_primitive_lipschitz
      (Analysis.Internal.aestronglyMeasurable_superposition hm (Eventually.of_forall hc)
        (hy.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (fun t => hM _ _) b
  let iter (h : ℝ) : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun _ y => step h y)
  have hlip (h : ℝ) (k : ℕ) : LipschitzWith M (iter h k) := by
    induction k with
    | zero =>
        apply LipschitzWith.of_dist_le_mul
        intro x y
        change dist (0 : ℝ) 0 ≤ _
        rw [dist_self]
        positivity
    | succ k ih => exact hstep h ih.continuous
  have hzero (h : ℝ) (k : ℕ) {t : ℝ} (ht : t ≤ b) : iter h k t = 0 := by
    cases k with
    | zero => rfl
    | succ k =>
        change (∫ s in b..max b t, g s (iter h k (s - h))) = 0
        rw [max_eq_left ht, intervalIntegral.integral_same]
  have hstable (h : ℝ) (hh : 0 ≤ h) (k : ℕ) :
      ∀ t ≤ b + (k : ℝ) * h, iter h (k + 1) t = iter h k t := by
    induction k with
    | zero =>
        intro t ht
        simp only [Nat.cast_zero, zero_mul, add_zero] at ht
        exact (hzero h (0 + 1) ht).trans (hzero h 0 ht).symm
    | succ k ih =>
        intro t ht
        change step h (iter h (k + 1)) t = step h (iter h k) t
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (le_max_left b t)] at hs
        have hmax : max b t ≤ b + ((k + 1 : ℕ) : ℝ) * h :=
          max_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)) ht
        change g s (iter h (k + 1) (s - h)) = g s (iter h k (s - h))
        rw [ih (s - h) (by push_cast at hmax; linarith only [hs.2, hmax])]
  let delay (k : ℕ) : ℝ := (T - b) / ((k : ℝ) + 1)
  have hdelay (k : ℕ) : 0 < delay k := div_pos (sub_pos.mpr hT) (by positivity)
  have hdelayLim : Tendsto delay atTop (𝓝 0) := by
    have hcast : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h := tendsto_inv_atTop_zero.comp hcast
    simpa only [delay, div_eq_mul_inv, mul_zero, Function.comp_apply] using h.const_mul (T - b)
  let a (k : ℕ) : ℝ → ℝ := iter (delay k) (k + 1)
  have ha (k : ℕ) : LipschitzWith M (a k) := hlip (delay k) (k + 1)
  have hab (k : ℕ) : a k b = 0 := hzero (delay k) (k + 1) le_rfl
  have hfixed (k : ℕ) (t : Icc b T) : a k t = ∫ s in b..t, g s (a k (s - delay k)) := by
    have ht : t.val ≤ b + ((k + 1 : ℕ) : ℝ) * delay k := by
      have hlen : ((k + 1 : ℕ) : ℝ) * delay k = T - b := by
        simp only [delay, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hlen]
      linarith only [t.property.2]
    have h := hstable (delay k) (hdelay k).le (k + 1) t.val ht
    change step (delay k) (a k) t = a k t at h
    simpa only [step, max_eq_right t.property.1] using h.symm
  let A (k : ℕ) : BoundedContinuousFunction (Icc b T) ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun (t : Icc b T) => a k t.val, (ha k).continuous.comp continuous_subtype_val⟩
  have hA (k : ℕ) (t : Icc b T) : A k t = a k t := rfl
  have hAbound (k : ℕ) (t : Icc b T) : dist (A k t) 0 ≤ (M : ℝ) * (T - b) := by
    rw [hA, ← hab k]
    apply ((ha k).dist_le_mul t.val b).trans
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.property.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 _) M.coe_nonneg
  have hcompact : IsCompact (closure (range A)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ((M : ℝ) * (T - b)))
      (isCompact_closedBall _ _)
    · rintro _ x ⟨k, rfl⟩
      exact hAbound k x
    · apply UniformEquicontinuous.equicontinuous
      apply Metric.uniformEquicontinuous_iff.mpr
      intro ε hε
      let δ := ε / ((M : ℝ) + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      refine ⟨δ, hδ, ?_⟩
      intro x y hxy f
      obtain ⟨k, hk⟩ := f.property
      rw [← hk, hA, hA]
      apply ((ha k).dist_le_mul x.val y.val).trans_lt
      have hh : dist x.val y.val < δ := by simpa only [Subtype.dist_eq] using hxy
      have hle := mul_le_mul_of_nonneg_left hh.le M.coe_nonneg
      calc
        (M : ℝ) * dist x.val y.val ≤ (M : ℝ) * δ := hle
        _ < ((M : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
        _ = ε := by dsimp [δ]; field_simp
  obtain ⟨Y, _, j, hj, hlim⟩ := hcompact.isSeqCompact
    (fun k => subset_closure (mem_range_self k))
  have hpoint (t : Icc b T) : Tendsto (fun k => A (j k) t) atTop (𝓝 (Y t)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at t
  have hYL : LipschitzWith M Y := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply le_of_tendsto ((hpoint x).dist (hpoint y))
    exact Eventually.of_forall fun k => (ha (j k)).dist_le_mul x.val y.val
  let y (t : ℝ) : ℝ :=
    Y ⟨min T (max b t), le_min hT.le (le_max_left _ _), min_le_left _ _⟩
  have hyt (t : Icc b T) : y t.val = Y t := by
    exact congrArg Y (Subtype.ext (by
      simp only [max_eq_right t.property.1, min_eq_right t.property.2]))
  have hyl : LipschitzWith M y := by
    have hclamp := ((LipschitzWith.id.const_max b).const_min T).subtype_mk
      (fun t => (show min T (max b t) ∈ Icc b T from
        ⟨le_min hT.le (le_max_left _ _), min_le_left _ _⟩))
    simpa only [mul_one, y, Function.comp_def, id_eq] using hYL.comp hclamp
  refine ⟨y, hyl, fun t ht => ?_⟩
  have hshift (s : ℝ) (hs : s ∈ Ioc b t) :
      Tendsto (fun k => a (j k) (s - delay (j k))) atTop (𝓝 (y s)) := by
    have hs' : s ∈ Icc b T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hs0 : Tendsto (fun k => a (j k) s) atTop (𝓝 (y s)) := by
      simpa only [hA, hyt (⟨s, hs'⟩ : Icc b T)] using hpoint ⟨s, hs'⟩
    have hd := hdelayLim.comp hj.tendsto_atTop
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have hadd := (hd.const_mul (M : ℝ)).add (tendsto_iff_dist_tendsto_zero.mp hs0)
    simp only [mul_zero, zero_add] at hadd
    apply squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hadd
    refine (dist_triangle _ (a (j k) s) _).trans (add_le_add ?_ le_rfl)
    apply ((ha (j k)).dist_le_mul (s - delay (j k)) s).trans
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg (hdelay _).le, Function.comp_apply]
  have hconv : Tendsto (fun k => ∫ s in b..t, g s (a (j k) (s - delay (j k)))) atTop
      (𝓝 (∫ s in b..t, g s (y s))) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    refine tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun s => hM _ _) ?_
    · exact (Analysis.Internal.aestronglyMeasurable_superposition hm (Eventually.of_forall hc)
        ((ha (j k)).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      ).mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      exact (hc s).continuousAt.tendsto.comp (hshift s hs)
  have hv := hpoint (⟨t, ht⟩ : Icc b T)
  simp only [hA, ← hyt (⟨t, ht⟩ : Icc b T)] at hv
  apply tendsto_nhds_unique hv
  simpa only [← hfixed (j _) (⟨t, ht⟩ : Icc b T)] using hconv

open FunctionSpaces FunctionSpaces.Evolution
open Equation.LocalEnergy.Weak (cylinderMeasure testTimeDerivative testSpatialGradient)

private theorem zero_dim_integral_reduce (E : Set (Space 0)) {b T : ℝ}
    (f : Space 0 × ℝ → ℝ) :
    (∫ z in spaceTimeCylinder E b T, f z) =
      (volume E).toReal * ∫ t in Ioo b T, f (0, t) := by
  rw [spaceTimeCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heq : f = fun z => (1 : ℝ) * f (0, z.2) := by
    funext z
    rw [one_mul, ← Subsingleton.elim z.1 (0 : Space 0)]
  conv_lhs => rw [heq]
  rw [integral_prod_mul (f := fun _ : Space 0 => (1 : ℝ)) (g := fun t => f (0, t)),
    setIntegral_const, smul_eq_mul, mul_one]
  rfl

private theorem bounded_scalar_primitive_balance {b T : ℝ} (hT : b < T)
    {f y : ℝ → ℝ} {M : ℝ≥0} (hm : AEStronglyMeasurable f volume)
    (hM : ∀ t, ‖f t‖ ≤ M) (hy : LipschitzWith M y)
    (hprim : ∀ t ∈ Icc b T, y t = ∫ s in b..t, f s)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hb : φ b = 0) (hc : φ T = 0) :
    (∫ t in Ioo b T, -y t * deriv φ t) = ∫ t in Ioo b T, f t * φ t := by
  have hf : IntervalIntegrable f volume b T := by
    refine ⟨?_, ?_⟩ <;>
      exact (integrable_const (M : ℝ)).mono' (hm.mono_measure Measure.restrict_le_self)
        (Eventually.of_forall hM)
  have he : deriv y =ᵐ[volume.restrict (Ioo b T)] f := by
    filter_upwards [ae_mono Measure.restrict_le_self hf.ae_hasDerivAt_integral,
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htI
    rw [uIcc_of_le hT.le] at ht
    have hder := ht (Ioo_subset_Icc_self htI) b (left_mem_Icc.mpr hT.le)
    have hsame : y =ᶠ[𝓝 t] fun s => ∫ r in b..s, f r :=
      Filter.mem_of_superset (Ioo_mem_nhds htI.1 htI.2) (fun s hs => hprim s (Ioo_subset_Icc_self hs))
    exact (hder.congr_of_eventuallyEq hsame).deriv
  have hφac := hφ.contDiffOn.absolutelyContinuousOnInterval (a := b) (b := T)
  have hyl : LipschitzOnWith M y (uIcc b T) := hy.lipschitzOnWith
  have hyac := hyl.absolutelyContinuousOnInterval
  have hparts := hyac.integral_mul_deriv_eq_deriv_mul hφac
  simp only [hb, hc, mul_zero, sub_self, zero_sub, intervalIntegral.integral_of_le hT.le,
    ← restrict_Ioo_eq_restrict_Ioc] at hparts
  simp_rw [neg_mul, integral_neg, hparts, neg_neg]
  exact integral_congr_ae (he.mono fun t ht => congrArg (· * φ t) ht)

/-- The zero-dimensional mixed problem is the bounded scalar evolution. -/
private theorem showalter_zero_dimensional_existence (p : Exponent) (ν Λ : ℝ) (A : StructureOperator 0)
    [IsPStructure p ν Λ A] (D : ReferenceDomain 0) (b T : ℝ) (hT : b < T)
    (g : (Space 0 × ℝ) → ℝ → ℝ) (F : ℝ)
    (hgMeas : ∀ v, Measurable (fun z => g z v)) (hgCont : ∀ z, Continuous (g z))
    (hg : ∀ z v, 0 ≤ g z v ∧ g z v ≤ F) :
    ∃ (u : Space 0 × ℝ → ℝ) (G : Space 0 × ℝ → HilbertVec 0),
      HasZeroSlabSolution p A D hT u G (fun z => g z (u z)) := by
  let M : ℝ≥0 := ⟨F, (hg (0, b) 0).1.trans (hg (0, b) 0).2⟩
  let γ (t v : ℝ) := g (0, t) v
  have hm (r : ℝ) : AEStronglyMeasurable (fun t => γ t r) volume :=
    ((hgMeas r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hM (t r : ℝ) : ‖γ t r‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg (0,t) r).1]
    exact (hg (0,t) r).2
  obtain ⟨y, hy, hprim⟩ := exists_bounded_scalar_evolution hT γ M hm
    (fun t => hgCont (0,t)) hM
  let u : Space 0 × ℝ → ℝ := fun z => y z.2
  let f : Space 0 × ℝ → ℝ := fun z => g z (u z)
  have hu : Continuous u := hy.continuous.comp continuous_snd
  have hD : D.carrier = univ := by
    obtain ⟨x, hx⟩ := D.isConnected.nonempty
    exact eq_univ_of_forall fun z => Subsingleton.elim x z ▸ hx
  have hbounded (E : Set (Space 0)) : Bornology.IsBounded E :=
    isCompact_univ.isBounded.subset (subset_univ _)
  have hprofiles (c d : ℝ) : ∃ K : ℝ, ∀ t ∈ Icc c d, ‖y t‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn hy.continuous.continuousOn
  have henergy (E : Set (Space 0)) (hE : IsOpen E) (c d : ℝ) :
      Equation.LocalEnergy.Weak.HasEnergyOn p E c d u 0 := by
    let : IsFiniteMeasure (volume.restrict E : Measure (Space 0)) :=
      isFiniteMeasure_restrict.mpr (hbounded E).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo c d)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (cylinderMeasure E c d) := by
      unfold cylinderMeasure
      infer_instance
    obtain ⟨K, hK⟩ := hprofiles c d
    refine ⟨MemLp.of_bound hu.aestronglyMeasurable K ?_, MemLp.zero,
      Eventually.of_forall fun _ i => Fin.elim0 i⟩
    rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (μ := volume) (hE.prod isOpen_Ioo).measurableSet] with z hz
    exact hK z.2 (Ioo_subset_Icc_self hz.2)
  have hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (spaceTimeCylinder D.carrier b T) u 0 :=
    ⟨aestronglyMeasurable_zero, fun E hE c d _ _ _ => henergy E hE c d⟩
  have hloc : Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (spaceTimeCylinder D.carrier b T) u := by
    refine ⟨hu.aestronglyMeasurable, fun E hE c d _ _ _ => ?_⟩
    exact (Equation.Internal.SobolevFoundations.local_profile_iff_energy p hE
      (hbounded E) c d u hu.aestronglyMeasurable).mpr ⟨0, henergy E hE c d⟩
  let I := spaceTimeCylinder D.carrier b T
  have hI : IsOpen I := D.isOpen.prod isOpen_Ioo
  have htime : Bornology.IsBounded (Ioo b T) := isCompact_Icc.isBounded.subset Ioo_subset_Icc_self
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr ((D.isBounded.prod htime).measure_lt_top.ne)
  have hf : MemLp f ∞ (volume.restrict I) :=
    Analysis.Internal.memLp_superposition (fun r => (hgMeas r).aestronglyMeasurable)
      (Eventually.of_forall hgCont)
      (Eventually.of_forall fun z r => (abs_of_nonneg (hg z r).1).trans_le (hg z r).2)
      hu.aestronglyMeasurable ∞
  refine ⟨u, 0, ⟨⟨hI, hloc, hcoh, hasIntegrableTests_of_coherent (ν := ν) (Λ := Λ) hI hcoh, hf⟩, ?_⟩, ?_, ?_⟩
  · intro φ
    let φ₀ (s : ℝ) := φ.val (0, s)
    have hφ₀ : ContDiff ℝ 1 φ₀ :=
      (φ.property.1.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hder (t : ℝ) : deriv φ₀ t = testTimeDerivative φ.val (0, t) :=
      ((φ.property.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t (0 : Space 0)) (hasDerivAt_id t))).deriv
    have hφb : φ₀ b = 0 := by
      change φ.val (0, b) = 0
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => lt_irrefl b (φ.property.2.2 h).2.1
    have hφT : φ₀ T = 0 := by
      change φ.val (0, T) = 0
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => lt_irrefl T (φ.property.2.2 h).2.2
    have h := bounded_scalar_primitive_balance hT
      (Analysis.Internal.aestronglyMeasurable_superposition hm
        (Eventually.of_forall fun t => hgCont (0,t)) hy.continuous.aestronglyMeasurable)
      (fun t => hM t (y t)) hy hprim φ₀ hφ₀ hφb hφT
    have hgrad (t : ℝ) : testSpatialGradient φ.val (0,t) = 0 := Subsingleton.elim _ _
    rw [zero_dim_integral_reduce, zero_dim_integral_reduce]
    simp only [weakIntegrand, hgrad, inner_zero_right, add_zero, ← hder]
    exact congrArg ((volume D.carrier).toReal * ·) h
  · let η : Space 0 → ℝ := fun _ => 1
    have hcη : HasCompactSupport η :=
      isCompact_univ.of_isClosed_subset (isClosed_tsupport η) (subset_univ _)
    have hsη : tsupport η ⊆ D.carrier := by rw [hD]; exact subset_univ _
    let v := Comparison.Internal.supportedSmoothMixedGraph p D.isOpen η contDiff_const hcη hsη
    let w : ℝ → SobolevZero p D.isOpen := fun t => y t • v.val.1
    obtain ⟨K, hK⟩ := hprofiles b T
    let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hw : MemLp w p.q (volume.restrict (Ioo b T)) := by
      have hwc : Continuous w := hy.continuous.smul continuous_const
      let : SecondCountableTopologyEither ℝ (SobolevZero p D.isOpen) :=
        secondCountableTopologyEither_of_left _ _
      refine MemLp.of_bound hwc.aestronglyMeasurable
        (K * ‖v.val.1‖) ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right
        (hK t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
    refine ⟨w, hw, Eventually.of_forall fun t => ⟨?_, Eventually.of_forall fun _ =>
      Subsingleton.elim _ _⟩⟩
    have hv : (v.val.1.val.fst : Space 0 → ℝ) =ᵐ[spatialMeasure D.carrier] η :=
      ((show Continuous η from continuous_const).memLp_of_hasCompactSupport hcη |>.restrict D.carrier).coeFn_toLp
    filter_upwards [Lp.coeFn_smul (y t) v.val.1.val.fst, hv] with x hx hxe
    change (↑(y t • v.val.1.val.fst) : Space 0 → ℝ) x = y t
    rw [hx, Pi.smul_apply, hxe]
    exact mul_one _
  · let η : Space 0 → ℝ := fun _ => 1
    let : IsFiniteMeasure (spatialMeasure D.carrier) :=
      isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
    let hη : MemLp η 2 (spatialMeasure D.carrier) := memLp_const _
    let e := hη.toLp η
    let P : HPath D.carrier b T :=
      ⟨fun t => y t.val • e, (hy.continuous.comp continuous_subtype_val).smul continuous_const⟩
    have hyb : y b = 0 := (hprim b (left_mem_Icc.mpr hT.le)).trans
      intervalIntegral.integral_same
    refine ⟨P, ?_, Eventually.of_forall fun t => ?_⟩
    · change y b • e = 0
      rw [hyb, zero_smul]
    · change (fun _ : Space 0 => y t.val) =ᵐ[spatialMeasure D.carrier] (↑(y t.val • e) : Space 0 → ℝ)
      filter_upwards [hη.coeFn_toLp, Lp.coeFn_smul (y t.val) e] with x hx hxe
      exact (hxe.trans (by rw [Pi.smul_apply, hx]; exact mul_one _)).symm

set_option maxHeartbeats 1200000 in
/-- A compact smooth space–time test gives an actual mixed graph test. Its pairing with the dual
derivative equals the physical time pairing with the raw value identified by the pivot (forthcoming
revision of arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem exists_mixed_smooth_test {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (S : Time b c → MixedGraph p hD) (P : HPath D b c)
    (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hS : MemLp S p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hP : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (S t) = P.interior t)
    (hder : HasDD2GraphDerivative p hD P d)
    (u : (Space n × ℝ) → ℝ)
    (hu : ∀ᵐ t ∂timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
    (φ : Analysis.smoothTestSubmodule (D ×ˢ Ioo b c)) :
    ∃ ψ : Time b c → MixedGraph p hD,
      MemLp ψ p.q (timeMeasure b c) ∧
      (∀ t, (sourceMixedInclusion p hD (ψ t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => φ.val (x,t.val)) ∧
      (∀ t, ((ψ t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∧
      (∫ t, d t (ψ t) ∂timeMeasure b c) =
        -(∫ t : Time b c, ∫ x,
          u (x,t.val) * Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val)
          ∂spatialMeasure D ∂timeMeasure b c) := by
  obtain ⟨H, rfl⟩ : ∃ H, c = b + H := ⟨c - b, by ring⟩
  have hH : 0 < H := by linarith
  let c := b + H
  obtain ⟨ψ, hψ, hψv, hψg⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X p hD hDb φ
  obtain ⟨Q, hQc, hQ, hQd⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 hDb φ
  obtain ⟨e, he, heval, heTest⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual
      p hD (a := b) (H := H) Q hQc
  let V : HPath D b c := ⟨fun t => Q t.val, hQc.continuous.comp continuous_subtype_val⟩
  have hV : HasDD2GraphDerivative p hD V e := ⟨heTest⟩
  have hVψ : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (ψ t) = V.interior t :=
    ae_of_all _ fun t => Lp.ext ((hψv t).trans (hQ t.val).symm)
  have hzero (t : ℝ) (ht : t = b ∨ t = c) : Q t = 0 := by
    apply Lp.ext
    filter_upwards [hQ t, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hzx
    rw [hx, hzx]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have htz : b < t ∧ t < c := (φ.property.2.2 hz).2
    rcases ht with ht | ht <;> linarith
  let b₀ := initialTime hbc
  let c₀ := terminalTime hbc
  have hm : timeSliceMeasure b₀ c₀ = timeMeasure b c := by
    change (timeMeasure b c).restrict (FunctionSpaces.Internal.Evolution.timeSlice b₀ c₀) = _
    rw [show FunctionSpaces.Internal.Evolution.timeSlice b₀ c₀ = univ by
      ext t
      exact iff_true_intro ⟨t.property.1, t.property.2.le⟩, Measure.restrict_univ]
  have hp := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product
    p hD hH S ψ P V d e hS hψ hd he hP hVψ hder hV b₀ c₀ hbc.le
  have hbV : V b₀ = 0 := hzero b (Or.inl rfl)
  have hcV : V c₀ = 0 := hzero c (Or.inr rfl)
  simp only [hbV, hcV, hm, inner_zero_right, sub_self] at hp
  have hPair : (∫ t, e t (S t) ∂timeMeasure b c) =
      ∫ t : Time b c, ∫ x, u (x,t.val) *
        Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val)
        ∂spatialMeasure D ∂timeMeasure b c := by
    apply integral_congr_ae
    filter_upwards [hP, hu] with t ht hut
    calc
      e t (S t) = inner ℝ (deriv Q t.val) (P.interior t) :=
        (heval t (S t)).trans (congrArg (fun y : ValueLp D => inner ℝ (deriv Q t.val) y) ht)
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hQd t.val, hut] with x hx hux
        simp only [hx, hux, Real.inner_apply, mul_comm]
  refine ⟨ψ, hψ, hψv, hψg, ?_⟩
  rw [← hPair]
  linarith only [hp]

open Equation.Internal.LocalEnergy.Weak
  (memLp_testTimeDerivative memLp_testSpatialGradient)

set_option maxHeartbeats 1000000 in
/-- The spatial sections and the finite time pairing in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) give the full signed spacetime equation by Fubini. -/
private theorem mixed_balance_integral_smooth_test_of_pairing {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (u f : (Space n × ℝ) → ℝ) (F : (Space n × ℝ → HilbertVec n))
    (hu : MemLp u p.q (cylinderMeasure D b c))
    (hf : Integrable f (cylinderMeasure D b c))
    (hF : MemLp F p.dual.q (cylinderMeasure D b c))
    (hbal : ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
      d t ψ + (∫ x in D, inner ℝ (F (x,t.val)) (ψ.val.fst.val.snd x)) =
        ∫ x in D, f (x,t.val) * sourceMixedInclusion p hD ψ x)
    (φ : Analysis.smoothTestSubmodule (D ×ˢ Ioo b c))
    (ψ : Time b c → MixedGraph p hD)
    (hψv : ∀ t, (sourceMixedInclusion p hD (ψ t) : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => φ.val (x,t.val))
    (hψg : ∀ t, ((ψ t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      fun x => testSpatialGradient φ.val (x,t.val))
    (hψi : Integrable (fun t => d t (ψ t)) (timeMeasure b c))
    (htime : (∫ t, d t (ψ t) ∂timeMeasure b c) = -(∫ t : Time b c, ∫ x,
      u (x,t.val) * testTimeDerivative φ.val (x,t.val) ∂spatialMeasure D ∂timeMeasure b c)) :
    (∫ z in D ×ˢ Ioo b c, -u z * testTimeDerivative φ.val z +
      inner ℝ (F z) (testSpatialGradient φ.val z)) = ∫ z in D ×ˢ Ioo b c, f z * φ.val z := by
  let μ := spatialMeasure D
  let η := volume.restrict (Ioo b c)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) := inferInstanceAs (IsFiniteMeasure (μ.prod η))
  have hm : μ.prod η = volume.restrict (D ×ˢ Ioo b c) := Measure.prod_restrict _ _
  let T (z : (Space n × ℝ)) := u z * testTimeDerivative φ.val z
  let B (z : (Space n × ℝ)) := inner ℝ (F z) (testSpatialGradient φ.val z)
  let L (z : (Space n × ℝ)) := f z * φ.val z
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hT : Integrable T (μ.prod η) :=
    hu.integrable_mul (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q _)
  have hB : Integrable B (μ.prod η) := Analysis.Internal.integrable_dual_inner p hF
    (memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  let ψc : C_c((Space n × ℝ), ℝ) := ⟨⟨φ.val, φ.property.1.continuous⟩, φ.property.2.1⟩
  let hφ := ψc.toBoundedContinuousFunction
  have hL : Integrable L (μ.prod η) := by
    have hφBound : MemLp φ.val ∞ (μ.prod η) := MemLp.of_bound
      φ.property.1.continuous.aestronglyMeasurable ‖hφ‖
      (ae_of_all _ fun z => hφ.norm_coe_le_norm z)
    exact (hf.mul_of_top_right hφBound).congr (ae_of_all _ fun _ => mul_comm _ _)
  have hFub (g : (Space n × ℝ) → ℝ) (hg : Integrable g (μ.prod η)) :
      (∫ z, g z ∂μ.prod η) = ∫ t : Time b c, ∫ x, g (x,t.val) ∂μ ∂timeMeasure b c := by
    rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => ∫ x, g (x,t) ∂μ)]
    exact integral_prod_symm g hg
  have hdiff : ∀ᵐ t ∂timeMeasure b c,
      d t (ψ t) + (∫ x, B (x,t.val) ∂μ) = ∫ x, L (x,t.val) ∂μ := by
    filter_upwards [hbal] with t ht
    have hflux : (∫ x in D, inner ℝ (F (x,t.val)) ((ψ t).val.fst.val.snd x)) =
        ∫ x, B (x,t.val) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hψg t] with x hx
      simp only [B, hx]
    have hload : (∫ x in D, f (x,t.val) * sourceMixedInclusion p hD (ψ t) x) =
        ∫ x, L (x,t.val) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hψv t] with x hx
      simp only [L, hx]
    exact hflux ▸ hload ▸ ht (ψ t)
  have hBtime : Integrable (fun t : Time b c => ∫ x, B (x,t.val) ∂μ) (timeMeasure b c) := by
    have he : MeasurableEmbedding (Subtype.val : Time b c → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioo
    have hmap : Integrable (fun t : ℝ => ∫ x, B (x,t) ∂μ)
        (Measure.map Subtype.val (timeMeasure b c)) := by
      rw [map_timeMeasure]
      exact hB.integral_prod_right
    exact he.integrable_map_iff.mp hmap
  have hint := integral_congr_ae hdiff
  rw [integral_add hψi hBtime, htime, ← hFub T hT, ← hFub B hB, ← hFub L hL] at hint
  rw [← hm]
  simp only [neg_mul]
  change (∫ z, (-T) z + B z ∂μ.prod η) = ∫ z, L z ∂μ.prod η
  rw [integral_add hT.neg hB, integral_neg']
  exact hint

set_option maxHeartbeats 1000000 in
/-- An actual mixed slice balance yields the signed distributional balance on the full bounded-open
cylinder (forthcoming revision of arXiv:2610.26466, `thm:coefficient-comparison`). -/
theorem _root_.PParabolic.Coefficient.Internal.mixed_balance_integral_smooth_test
    {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (S : Time b c → MixedGraph p hD) (P : HPath D b c)
    (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hS : MemLp S p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hP : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (S t) = P.interior t)
    (hder : HasDD2GraphDerivative p hD P d)
    (u f : (Space n × ℝ) → ℝ) (F : (Space n × ℝ → HilbertVec n))
    (hu : MemLp u p.q (cylinderMeasure D b c))
    (hf : Integrable f (cylinderMeasure D b c))
    (hF : MemLp F p.dual.q (cylinderMeasure D b c))
    (huP : ∀ᵐ t ∂timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
    (hbal : ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
      d t ψ + (∫ x in D, inner ℝ (F (x,t.val)) (ψ.val.fst.val.snd x)) =
        ∫ x in D, f (x,t.val) * sourceMixedInclusion p hD ψ x)
    (φ : Analysis.smoothTestSubmodule (D ×ˢ Ioo b c)) :
    (∫ z in D ×ˢ Ioo b c, -u z * testTimeDerivative φ.val z +
      inner ℝ (F z) (testSpatialGradient φ.val z)) = ∫ z in D ×ˢ Ioo b c, f z * φ.val z := by
  obtain ⟨ψ, hψ, hψv, hψg, htime⟩ :=
    exists_mixed_smooth_test p hD hDb hbc S P d hS hd hP hder u huP φ
  exact mixed_balance_integral_smooth_test_of_pairing p hD hDb d u f F hu hf hF hbal φ
    ψ hψv hψg (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hψ) htime

/-- The specialized mixed evolution output gives the zero-data slab predicate. -/
private theorem showalter_slab_of_mixed_output {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : ReferenceDomain n) {b T : ℝ} (hT : b < T)
    (f : Space n × ℝ → ℝ)
    (hf : MemLp f ∞ (volume.restrict (spaceTimeCylinder D.carrier b T)))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (P : HPath D.carrier b T) (Z : Time b T → MixedGraph p D.isOpen)
    (hZm : MemLp Z p.q (timeMeasure b T))
    (hstart : P (initialTime hT) = 0)
    (hE : HasEnergyOn p D.carrier b T u G)
    (hZ : ∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Z t) = P.interior t)
    (hrep : ∀ᵐ t ∂timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[spatialMeasure D.carrier] (P.interior t : Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[spatialMeasure D.carrier] ((Z t).val.fst.val.snd : Space n → HilbertVec n))
    (htest : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D.carrier b T),
      (∫ z in spaceTimeCylinder D.carrier b T, -u z * testTimeDerivative φ.val z +
        inner ℝ (A z (G z)) (testSpatialGradient φ.val z)) =
      ∫ z in spaceTimeCylinder D.carrier b T, f z * φ.val z) :
    HasZeroSlabSolution p A D hT u G f := by
  let U := spaceTimeCylinder D.carrier b T
  have hμ : cylinderMeasure D.carrier b T = volume.restrict U := carrier_slab_measure _ _ _
  have hU : IsOpen U := D.isOpen.prod isOpen_Ioo
  have hraw : HasEnergyOnOpen p U u G := by
    refine ⟨hμ ▸ hE.value_memLp.aestronglyMeasurable,
      hμ ▸ hE.gradient_memLp.aestronglyMeasurable, fun E _ _ c e hce hsub => ?_⟩
    rcases E.eq_empty_or_nonempty with hE0 | ⟨x, hx⟩
    · subst E
      have hμ0 : cylinderMeasure (∅ : Set (Space n)) c e = 0 := by
        simp only [cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
      refine ⟨by rw [hμ0]; exact memLp_measure_zero, by rw [hμ0]; exact memLp_measure_zero, ?_⟩
      filter_upwards with τ
      intro i φ _
      simp
    · have hspace : E ⊆ D.carrier := fun y hy =>
        (hsub (show (y,c) ∈ closure E ×ˢ Icc c e from
          ⟨subset_closure hy, left_mem_Icc.mpr hce.le⟩)).1
      have htime : Ioo c e ⊆ Ioo b T := fun t ht =>
        (hsub (show (x,t) ∈ closure E ×ˢ Icc c e from
          ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩)).2
      exact HasEnergyOn.Internal.restrict hE hspace htime
  refine ⟨⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hraw hf, htest⟩, ?_, ?_⟩
  · let Q : MixedGraph p D.isOpen →L[ℝ] SobolevZero p D.isOpen :=
      (WithLp.fstL 1 ℝ _ _).comp (MixedGraph p D.isOpen).subtypeL
    let W (t : ℝ) : SobolevZero p D.isOpen :=
      if ht : t ∈ Ioo b T then Q (Z ⟨t, ht⟩) else 0
    have hW (t : Time b T) : W t.val = (Z t).val.fst := by
      simp only [W, dif_pos t.property]
      rfl
    refine ⟨W, memLp_timeMeasure_iff.mp ?_, ae_timeMeasure_iff.mp ?_⟩
    · exact MemLp.ae_eq (Eventually.of_forall fun t => (hW t).symm) (Q.comp_memLp' hZm)
    · filter_upwards [hZ, hrep] with t ht hrs
      rw [hW t]
      have hmatch := (Z t).property
      change ((Z t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
        (sourceMixedInclusion p D.isOpen (Z t) : Space n → ℝ) at hmatch
      rw [ht] at hmatch
      exact ⟨hmatch.trans hrs.1.symm, hrs.2.symm⟩
  · exact ⟨P, hstart, hrep.mono fun _ ht => ht.1⟩

private theorem showalter_positive_dimensional_existence {n : ℕ} (hn : 1 ≤ n)
    (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : ReferenceDomain n) {b T : ℝ} (hT : b < T)
    (g : (Space n × ℝ) → ℝ → ℝ) (F : ℝ)
    (hgMeas : ∀ v, Measurable (fun z => g z v)) (hgCont : ∀ z, Continuous (g z))
    (hg : ∀ z, Antitone (g z) ∧ ∀ v, 0 ≤ g z v ∧ g z v ≤ F) :
    ∃ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      HasZeroSlabSolution p A D hT u G (fun z => g z (u z)) := by
  let U := spaceTimeCylinder D.carrier b T
  have hm : cylinderMeasure D.carrier b T = volume.restrict U := carrier_slab_measure _ _ _
  have hbounded : Bornology.IsBounded U :=
    D.isBounded.prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  have habs (z : Space n × ℝ) (v : ℝ) : |g z v| ≤ F :=
    (abs_of_nonneg ((hg z).2 v).1).trans_le ((hg z).2 v).2
  obtain ⟨W, hW, hstart⟩ := Internal.bounded_reaction_mixed_energy_evolution hn p ν Λ A
    D.carrier D.isOpen D.isBounded b T hT 0 0 MemLp.zero MemLp.zero 0 MemLp.zero
    (fun z v => -g z v) (fun v => (hgMeas v).neg) (fun z => (hgCont z).neg)
    (fun z _ _ h => neg_le_neg ((hg z).1 h)) F
    (fun z v => (abs_neg (g z v)).trans_le (habs z v)) 0 le_rfl 0
  let f := fun z => g z (W.value z)
  have hf : MemLp f ∞ (volume.restrict U) :=
    Analysis.Internal.memLp_superposition (fun r => (hgMeas r).aestronglyMeasurable)
      (Eventually.of_forall hgCont) (Eventually.of_forall habs)
      (hm ▸ W.energy.value_memLp.aestronglyMeasurable) ∞
  have hA0 : ∀ᵐ z ∂cylinderMeasure D.carrier b T, A z 0 = 0 := by
    rw [hm]
    exact ae_mono Measure.restrict_le_self (ae_flux_zero p (ν := ν) (Λ := Λ) A)
  have hA0slice := ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hA0)
  have hW' : ∀ᵐ t ∂timeMeasure b T, ∀ ψ : MixedGraph p D.isOpen,
      W.derivative t ψ +
        (∫ x in D.carrier, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) (ψ.val.fst.val.snd x)) =
        ∫ x in D.carrier, f (x,t.val) * sourceMixedInclusion p D.isOpen ψ x := by
    unfold Internal.MixedSlabBalance at hW
    filter_upwards [hW, hA0slice] with t ht ht0
    intro ψ
    have hflux : (∫ x in D.carrier,
        inner ℝ (A (x,t.val) (W.gradient (x,t.val)) - A (x,t.val) 0) (ψ.val.fst.val.snd x)) =
        ∫ x in D.carrier, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) (ψ.val.fst.val.snd x) := by
      apply integral_congr_ae
      filter_upwards [ht0] with x hx
      rw [hx, sub_zero]
    have hb := (ht ψ).2.2
    change W.derivative t ψ +
        (∫ x in D.carrier, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) (ψ.val.fst.val.snd x)) =
        ∫ x in D.carrier, g (x,t.val) (W.value (x,t.val)) * ψ.val.snd x
    simpa only [Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero, zero_sub, neg_neg, hflux] using hb
  have hFlux : MemLp (fun z => A z (W.gradient z)) p.dual.q (cylinderMeasure D.carrier b T) := by
    rw [hm]
    exact memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hm ▸ W.energy.gradient_memLp)
  have hfInt : Integrable f (cylinderMeasure D.carrier b T) := hm.symm ▸ hf.integrable le_top
  refine ⟨W.value, W.gradient, showalter_slab_of_mixed_output p (ν := ν) (Λ := Λ) A D hT f hf W.value W.gradient W.path W.profile W.profile_memLp hstart
    W.energy W.profile_eq (W.value_eq.and W.gradient_eq) ?_⟩
  exact Coefficient.Internal.mixed_balance_integral_smooth_test
    p D.isOpen D.isBounded hT W.profile W.path W.derivative
    W.profile_memLp W.derivative_memLp W.profile_eq W.derivative_eq W.value f
    (fun z => A z (W.gradient z)) W.energy.value_memLp hfInt hFlux W.value_eq hW'

/-- The clipped equation has a zero-data energy solution, unique almost everywhere. -/
theorem _root_.PParabolic.Coefficient.Internal.showalterClippedEvolution {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A] (D : ReferenceDomain n) (b T : ℝ) (hT : b < T) (g : (Space n × ℝ) → ℝ → ℝ) (F : ℝ) (hgMeas : ∀ v, Measurable (fun z => g z v)) (hgCont : ∀ z, Continuous (g z)) (hg : ∀ z, Antitone (g z) ∧ ∀ v, 0 ≤ g z v ∧ g z v ≤ F) : ∃ u : Space n × ℝ → ℝ, (∃ G, HasZeroSlabSolution p A D hT u G (fun z => g z (u z))) ∧ ∀ v, (∃ G, HasZeroSlabSolution p A D hT v G (fun z => g z (v z))) → v =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] u := by
  have hex : ∃ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      HasZeroSlabSolution p A D hT u G (fun z => g z (u z)) := by
    cases n with
    | zero =>
        exact showalter_zero_dimensional_existence p ν Λ A D b T hT g F hgMeas hgCont
          (fun z => (hg z).2)
    | succ n =>
        exact showalter_positive_dimensional_existence (Nat.succ_pos n) p ν Λ A D hT
          g F hgMeas hgCont hg
  obtain ⟨u, G, hu⟩ := hex
  refine ⟨u, ⟨G, hu⟩, fun v ⟨H, hv⟩ => ?_⟩
  exact zero_slab_reaction_unique_local p (ν := ν) (Λ := Λ) A D hT g (fun z => (hg z).1) hu hv

set_option linter.unusedVariables false in
/-- The finite-horizon clipped penalty equation has a unique zero-data solution. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyBoundedReaction {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) (T : ℝ) (hT : Q.bottom < T) : ∃ u : Space n × ℝ → ℝ, (∃ G, HasZeroSlabSolution p A Q.domain hT u G (clippedSource k ψ.function u)) ∧ ∀ v, (∃ G, HasZeroSlabSolution p A Q.domain hT v G (clippedSource k ψ.function v)) → v =ᵐ[volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T)] u := by
  obtain ⟨hmeas, hreaction⟩ := penaltyClippedReaction Q a ha ψ hψ hψa hψQ k
  exact showalterClippedEvolution p ν Λ A Q.domain Q.bottom T hT
    (fun z v => clippedSource k ψ.function (fun _ => v) z) ((k.val : ℝ) * a)
    hmeas (fun z => (hreaction z).1)
    (fun z => ⟨(hreaction z).2.1, (hreaction z).2.2⟩)

open Existence.Internal.Resolutivity.Dirichlet
  (dd2_graphDerivative_sub source_orderedLift_positivePart_graph_export)
open Analysis.Internal.Analysis (constantThreshold coeFn_constantThreshold positivePartEnergy
  positivePartEnergy_eq_integral_max positivePartEnergy_eq_zero_iff positivePartEnergy_nonneg)
open FunctionSpaces.Internal.Replacement.Order
  (positivePartClass positivePartClass_value_ae positivePartClass_gradient_ae)
open FunctionSpaces.Internal.LocalEnergy.Caccioppoli (ae_spatial_sections ae_eq_of_spatial_sections)
open PParabolic.Coefficient.Internal
  (CorrectionSlab MixedSlabBalance monotone_mixed_energy_evolution
    mixed_positive_part_closed_energy_identity shiftedField)

set_option maxHeartbeats 900000 in
/-- The nonnegative part of a zero-trace mixed profile above a nonnegative time drift. -/
private theorem short_slab_drift_test {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b H : ℝ} (hb : b < b + H) (m : ℝ) (hm : 0 ≤ m)
    (S : Time b (b + H) → MixedGraph p hD) (hS : MemLp S p.q (timeMeasure b (b + H)))
    (P : HPath D b (b + H))
    (hSP : ∀ᵐ t ∂timeMeasure b (b + H), sourceMixedInclusion p hD (S t) = P.interior t) :
    ∃ (L : HPath D b (b + H)) (s : Time b (b + H) → MixedGraph p hD)
      (e : Time b (b + H) → StrongDual ℝ (MixedGraph p hD)),
      MemLp e p.dual.q (timeMeasure b (b + H)) ∧ HasDD2GraphDerivative p hD L e ∧
      (∀ t ψ, e t ψ = ∫ x in D, m * (ψ.val.snd x)) ∧
      (∀ t : ClosedTime b (b + H), (L t : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun _ => m * (t.val - b)) ∧ L (initialTime hb) = 0 ∧
      MemLp s p.q (timeMeasure b (b + H)) ∧
      (∀ᵐ t ∂timeMeasure b (b + H),
        (sourceMixedInclusion p hD (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
          fun x => max ((P - L).interior t x) 0) ∧
      (∀ᵐ t ∂timeMeasure b (b + H), ∀ᵐ x ∂spatialMeasure D,
        (s t).val.fst.val.snd x = if 0 < (P - L).interior t x then (S t).val.fst.val.snd x else 0) := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let c : ValueLp D := constantThreshold (1 : ℝ)
  let Q : ℝ → ValueLp D := fun t => (m * (t - b)) • c
  have hQ : ContDiff ℝ 1 Q :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).smul contDiff_const
  let L : HPath D b (b + H) :=
    ⟨fun t => Q t.val, hQ.continuous.comp continuous_subtype_val⟩
  obtain ⟨e, he, heval, heTest⟩ := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual p hD (a := b) (H := H) Q hQ
  have heval' (t : Time b (b + H)) (ψ : MixedGraph p hD) :
      e t ψ = ∫ x in D, m * (ψ.val.snd x) := by
    have hder : deriv Q t.val = m • c :=
      (((hasDerivAt_id t.val).sub_const b).const_mul m |>.smul_const c).deriv.trans (by simp)
    rw [heval, hder, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul m c, coeFn_constantThreshold (μ := spatialMeasure D) (1 : ℝ)] with x hx h1
    change (ψ.val.snd x) * ((m • c : ValueLp D) x) = _
    rw [hx, Pi.smul_apply, show c x = 1 from h1, smul_eq_mul, mul_one, mul_comm]
  let F : Existence.Replacement.SmoothLifting D b (b + H) :=
    ⟨fun z => -(m * (z.2 - b)), univ, isOpen_univ, subset_univ _,
      (contDiff_const.mul (contDiff_snd.sub contDiff_const)).neg.contDiffOn⟩
  have hL (t : ClosedTime b (b + H)) : (L t : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun _ => m * (t.val - b) := by
    filter_upwards [Lp.coeFn_smul (m * (t.val - b)) (constantThreshold (1 : ℝ) : ValueLp D),
      coeFn_constantThreshold (μ := spatialMeasure D) (1 : ℝ)] with x hx h1
    change (↑((m * (t.val - b)) • (constantThreshold (1 : ℝ) : ValueLp D)) : Space n → ℝ) x = _
    rw [hx, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  have hneg (t : ClosedTime b (b + H)) : ((-L) t : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => F.toFun (x,t.val) := by
    filter_upwards [Lp.coeFn_neg (L t), hL t] with x hx h1
    change ((↑(-L t) : Space n → ℝ) x) = _
    rw [hx, Pi.neg_apply, h1]
  obtain ⟨s, _, hs, _, hsp, _, _, _⟩ :=
    source_orderedLift_positivePart_graph_export hn hD hDb hb p F S hS
      (fun t _ _ => neg_nonpos.mpr (mul_nonneg hm (sub_nonneg.mpr t.property.1))) (-L) hneg
  have hspos : ∀ᵐ t ∂timeMeasure b (b + H),
      (sourceMixedInclusion p hD (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => max ((P - L).interior t x) 0 := by
    filter_upwards [hSP] with t ht
    change ((s t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [hsp t, ht]
    have heq : P.interior t + (-L).interior t = (P - L).interior t := by
      change P.interior t + -L.interior t = P.interior t - L.interior t
      exact (sub_eq_add_neg _ _).symm
    rw [heq]
    exact Lp.coeFn_posPart _
  refine ⟨L, s, e, he, ⟨heTest⟩, heval', hL, ?_, hs, hspos, ?_⟩
  · change (m * (b - b)) • (constantThreshold (1 : ℝ) : ValueLp D) = 0
    rw [sub_self, mul_zero, zero_smul]
  filter_upwards [hSP, hspos] with t ht hp
  let r := -(m * (t.val - b))
  let hr : MemLp (fun _ : Space n => r) p.q (spatialMeasure D) := memLp_const r
  let l : SobolevLpPair p D := WithLp.toLp p.q (hr.toLp _, 0)
  have hlv : (l.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => r := hr.coeFn_toLp
  have hlg : ∀ᵐ x ∂spatialMeasure D, l.snd x = (0 : HilbertVec n) :=
    (Lp.coeFn_zero (HilbertVec n) p.q (spatialMeasure D)).mono fun x hx => hx
  have hl : l ∈ sobolevGraph p hD := by
    apply HasWeakGradientOn.Internal.congr_ae
      (hu := Equation.Internal.LocalEnergy.Weak.weakGradient_const D r) hlv.symm
    intro i
    exact hlg.mono fun x hx => by simp [hx]
  let U : Sobolev p hD := ZeroTraceClass.toSobolev p hD (S t).val.fst + ⟨l, hl⟩
  have hUv : (U.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      ((P - L).interior t : Space n → ℝ) := by
    have hmatch : ((S t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        (sourceMixedInclusion p hD (S t) : Space n → ℝ) := (S t).property
    rw [ht] at hmatch
    filter_upwards [Lp.coeFn_add (S t).val.fst.val.fst l.fst, hmatch, hlv,
      hL (Time.toClosed t), Lp.coeFn_sub (P.interior t) (L.interior t)] with x hx h1 h2 h3 h4
    change ((S t).val.fst.val.fst + l.fst) x = (P.interior t - L.interior t) x
    change L.interior t x = _ at h3
    rw [hx, h4, Pi.add_apply, Pi.sub_apply, h1, h2, h3]
    rfl
  have hUg : (U.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      ((S t).val.fst.val.snd : Space n → HilbertVec n) := by
    filter_upwards [Lp.coeFn_add (S t).val.fst.val.snd l.snd, hlg] with x hx h0
    change ((S t).val.fst.val.snd + l.snd) x = _
    calc
      _ = (S t).val.fst.val.snd x + l.snd x := hx
      _ = _ := congrArg (fun y : HilbertVec n => (S t).val.fst.val.snd x + y) h0 |>.trans (add_zero _)
  have heq : ZeroTraceClass.toSobolev p hD (s t).val.fst = positivePartClass U := by
    apply Sobolev.value_injective p hD
    have hmatch : ((s t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        (sourceMixedInclusion p hD (s t) : Space n → ℝ) := (s t).property
    exact Lp.ext (hmatch.trans
      (hp.trans ((hUv.symm.fun_comp (fun a : ℝ => max a 0)).trans
        (positivePartClass_value_ae U).symm)))
  have hg := positivePartClass_gradient_ae U
  rw [← heq] at hg
  filter_upwards [hg, hUv, hUg] with x hx hv hg
  change (s t).val.fst.val.snd x = _ at hx
  rw [hx]
  simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hv, hg]

set_option maxHeartbeats 900000 in
/-- The shifted weak comparison tests against the positive part above a spatially constant drift. -/
private theorem short_slab_drift_comparison {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b H : ℝ} (hb : b < b + H) (m : ℝ) (hm : 0 ≤ m)
    (S : Time b (b + H) → MixedGraph p hD) (hS : MemLp S p.q (timeMeasure b (b + H)))
    (P : HPath D b (b + H)) (hP : P (initialTime hb) = 0)
    (hSP : ∀ᵐ t ∂timeMeasure b (b + H), sourceMixedInclusion p hD (S t) = P.interior t)
    (d : Time b (b + H) → StrongDual ℝ (MixedGraph p hD))
    (hd : MemLp d p.dual.q (timeMeasure b (b + H))) (hder : HasDD2GraphDerivative p hD P d)
    (J : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (hbal : ∀ᵐ t ∂timeMeasure b (b + H), ∀ ψ : MixedGraph p hD,
      Integrable (fun x => q (x,t.val) * ψ.val.snd x) (spatialMeasure D) ∧
      d t ψ + (∫ x in D, inner ℝ (J (x,t.val)) (ψ.val.fst.val.snd x)) =
        ∫ x in D, q (x,t.val) * ψ.val.snd x)
    (hflux : ∀ᵐ t ∂timeMeasure b (b + H), ∀ᵐ x ∂spatialMeasure D,
      0 ≤ inner ℝ (J (x,t.val)) ((S t).val.fst.val.snd x))
    (hq : ∀ᵐ t ∂timeMeasure b (b + H), ∀ᵐ x ∂spatialMeasure D, q (x,t.val) ≤ m) :
    ∀ t : ClosedTime b (b + H), ∀ᵐ x ∂spatialMeasure D, P t x ≤ m * (t.val - b) := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨L, s, e, he, heder, heval, hLv, hL0, hs, hspos, hsg⟩ :=
    short_slab_drift_test hn p hD hDb hb m hm S hS P hSP
  have hde := dd2_graphDerivative_sub p hD P L d e hd he hder heder
  have hsign : ∀ᵐ t ∂timeMeasure b (b + H), (d - e) t (s t) ≤ 0 := by
    filter_upwards [hbal, hspos, hsg, hflux, hq] with t hbt hpt hgt hft hqt
    have hF : 0 ≤ ∫ x in D, inner ℝ (J (x,t.val)) ((s t).val.fst.val.snd x) := by
      apply integral_nonneg_of_ae
      filter_upwards [hgt, hft] with x hx hfx
      rw [hx]
      split_ifs
      · exact hfx
      · exact (inner_zero_right (𝕜 := ℝ) (J (x,t.val))).ge
    have hR : (∫ x in D, q (x,t.val) * (s t).val.snd x) ≤ e t (s t) := by
      rw [heval]
      apply integral_mono_ae (hbt (s t)).1 _ _
      · exact ((Lp.memLp (s t).val.snd).integrable (by norm_num)).const_mul m
      · filter_upwards [hqt, hpt] with x hx hpx
        exact mul_le_mul_of_nonneg_right hx (hpx.symm ▸ le_max_right _ _)
    change d t (s t) - e t (s t) ≤ 0
    linarith only [(hbt (s t)).2, hR, hF]
  obtain ⟨_, Φ, _, hΦ, _, hinc⟩ :=
    mixed_positive_part_closed_energy_identity p D hD hDb b (b + H) hb (P - L) (d - e)
      (hd.sub he) hde s hs hspos
  have hinit : (P - L) (initialTime hb) = 0 := by
    change P (initialTime hb) - L (initialTime hb) = 0
    rw [hP, hL0, sub_zero]
  have henergy (t : ClosedTime b (b + H)) :
      positivePartEnergy ((P - L) t) 0 = Φ t.val := by
    rw [hΦ, positivePartEnergy_eq_integral_max, ← integral_div]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx
    change (0 : ValueLp D) x = 0 at hx
    rw [hx, sub_zero]
    ring
  have hΦ0 : Φ b = 0 := by
    change Φ (initialTime hb).val = 0
    rw [← henergy, hinit]
    exact (positivePartEnergy_eq_zero_iff _ _).mpr (Eventually.of_forall fun _ => le_rfl)
  intro t
  have hinc' := hinc (initialTime hb) t t.property.1
  have hnonpos : Φ t.val ≤ 0 := by
    rw [show (initialTime hb).val = b from rfl, hΦ0, sub_zero] at hinc'
    rw [hinc']
    exact integral_nonpos_of_ae (ae_mono Measure.restrict_le_self hsign)
  have hz := (positivePartEnergy_eq_zero_iff ((P - L) t) 0).mp
    (le_antisymm ((henergy t).trans_le hnonpos) (positivePartEnergy_nonneg _ _))
  filter_upwards [hz, hLv t, Lp.coeFn_sub (P t) (L t), Lp.coeFn_zero ℝ 2 (spatialMeasure D)]
    with x hx hl hd hx0
  change (P t - L t : ValueLp D) x ≤ (0 : ValueLp D) x at hx
  rw [hd, Pi.sub_apply, hl, show (0 : ValueLp D) x = 0 from hx0] at hx
  exact sub_nonpos.mp hx

set_option maxHeartbeats 900000 in
/-- The shifted increment for source `-f` stays between the two time barriers. -/
private theorem short_slab_correction_bounds {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b H : ℝ} (hb : b < b + H) (F : ℝ) (hF : 0 ≤ F)
    (a : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hfbd : ∀ᵐ z ∂cylinderMeasure D b (b + H), 0 ≤ f z ∧ f z ≤ F)
    (W : CorrectionSlab p hD b (b + H))
    (hW : W.Solves A a (-f)) (hW0 : W.path (initialTime hb) = 0) :
    ∀ᵐ z ∂cylinderMeasure D b (b + H), -(F * (z.2 - b)) ≤ W.value z ∧ W.value z ≤ 0 := by
  let J := fun z => A z (a z + W.gradient z) - A z (a z)
  have hflux : ∀ᵐ t ∂timeMeasure b (b + H), ∀ᵐ x ∂spatialMeasure D,
      0 ≤ inner ℝ (J (x,t.val)) ((W.profile t).val.fst.val.snd x) := by
    have hmono : ∀ᵐ z ∂cylinderMeasure D b (b + H), ∀ ξ η, ξ ≠ η →
        0 < inner ℝ (A z ξ - A z η) (ξ - η) := by
      rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_mono Measure.restrict_le_self hA.strictMono
    filter_upwards [W.gradient_eq, ae_timeMeasure_iff.mpr (ae_spatial_sections hmono)]
      with t ht ht'
    filter_upwards [ht, ht'] with x hx hmono
    let z := (x,t.val)
    change 0 ≤ inner ℝ (A z (a z + W.gradient z) - A z (a z)) ((W.profile t).val.fst.val.snd x)
    change W.gradient z = _ at hx
    rw [← hx]
    by_cases h : a z + W.gradient z = a z
    · rw [h, sub_self, inner_zero_left]
    · simpa only [add_sub_cancel_left] using (hmono (a z + W.gradient z) (a z) h).le
  have hfsec := ae_timeMeasure_iff.mpr (ae_spatial_sections hfbd)
  have hupper := short_slab_drift_comparison hn p hD hDb hb 0 le_rfl W.profile W.profile_memLp
    W.path hW0 W.profile_eq W.derivative W.derivative_memLp W.derivative_eq J (-f)
    (hW.mono fun t ht ψ => ⟨(ht ψ).2.1, (ht ψ).2.2⟩) hflux
    (hfsec.mono fun _ ht => ht.mono fun _ hx => neg_nonpos.mpr hx.1)
  have hd0 : HasDD2GraphDerivative p hD
      (0 : HPath D b (b + H)) (0 : Time b (b + H) → StrongDual ℝ (MixedGraph p hD)) := by
    constructor
    intro ψ η _ _ _
    simp [HPath.interior]
  have hd0mem : MemLp (0 : Time b (b + H) → StrongDual ℝ (MixedGraph p hD))
      p.dual.q (timeMeasure b (b + H)) := memLp_const _
  have hder : HasDD2GraphDerivative p hD (-W.path) (-W.derivative) := by
    simpa only [zero_sub] using dd2_graphDerivative_sub p hD 0 W.path 0 W.derivative
      hd0mem W.derivative_memLp hd0 W.derivative_eq
  have hnegprofile : ∀ᵐ t ∂timeMeasure b (b + H),
      sourceMixedInclusion p hD ((-W.profile) t) = (-W.path).interior t := by
    filter_upwards [W.profile_eq] with t ht
    change sourceMixedInclusion p hD (-(W.profile t)) = -W.path.interior t
    rw [map_neg, ht]
  have hnegbal : ∀ᵐ t ∂timeMeasure b (b + H), ∀ ψ : MixedGraph p hD,
      Integrable (fun x => f (x,t.val) * ψ.val.snd x) (spatialMeasure D) ∧
      (-W.derivative) t ψ + (∫ x in D, inner ℝ ((-J) (x,t.val)) (ψ.val.fst.val.snd x)) =
        ∫ x in D, f (x,t.val) * ψ.val.snd x := by
    filter_upwards [hW] with t ht
    intro ψ
    have hi : Integrable (fun x => f (x,t.val) * ψ.val.snd x) (spatialMeasure D) := by
      convert (ht ψ).2.1.neg using 1
      funext x
      simp only [Pi.neg_apply, neg_mul, neg_neg]
    have he := congrArg Neg.neg (ht ψ).2.2
    change -(W.derivative t ψ +
        ∫ x in D, inner ℝ (J (x,t.val)) (ψ.val.fst.val.snd x)) =
          -(∫ x in D, -f (x,t.val) * ψ.val.snd x) at he
    rw [neg_add, ← integral_neg, ← integral_neg] at he
    simpa only [Pi.neg_apply, neg_mul, neg_neg, neg_apply, inner_neg_left] using And.intro hi he
  have hnegflux : ∀ᵐ t ∂timeMeasure b (b + H), ∀ᵐ x ∂spatialMeasure D,
      0 ≤ inner ℝ ((-J) (x,t.val)) (((-W.profile) t).val.fst.val.snd x) := by
    filter_upwards [hflux] with t ht
    filter_upwards [ht, Lp.coeFn_neg (W.profile t).val.fst.val.snd] with x hx hg
    change 0 ≤ inner ℝ (-J (x,t.val)) ((-(W.profile t).val.fst.val.snd) x)
    rw [hg, Pi.neg_apply, inner_neg_neg]
    exact hx
  have hneginit : (-W.path) (initialTime hb) = 0 := by
    change -W.path (initialTime hb) = 0
    rw [hW0, neg_zero]
  have hlower := short_slab_drift_comparison hn p hD hDb hb F hF (-W.profile) W.profile_memLp.neg
    (-W.path) hneginit hnegprofile (-W.derivative) W.derivative_memLp.neg hder (-J) f hnegbal
    hnegflux (hfsec.mono fun _ ht => ht.mono fun _ hx => hx.2)
  have hsec : ∀ᵐ t ∂timeMeasure b (b + H), ∀ᵐ x ∂spatialMeasure D,
      max (-(F * (t.val - b)) - W.value (x,t.val)) 0 = 0 ∧ max (W.value (x,t.val)) 0 = 0 := by
    filter_upwards [W.value_eq] with t ht
    filter_upwards [ht, hupper (Time.toClosed t), hlower (Time.toClosed t),
      Lp.coeFn_neg (W.path.interior t)] with x hx hu hl hn
    change ((-W.path.interior t : ValueLp D) : Space n → ℝ) x ≤ F * (t.val - b) at hl
    rw [hn, Pi.neg_apply] at hl
    rw [hx]
    change W.path.interior t x ≤ 0 * (t.val - b) at hu
    exact ⟨max_eq_right (by linarith only [hl]), max_eq_right (by simpa only [zero_mul] using hu)⟩
  have hm := W.energy.value_memLp.aestronglyMeasurable
  have hdrift : AEStronglyMeasurable (fun z : Space n × ℝ => -(F * (z.2 - b)))
      (cylinderMeasure D b (b + H)) :=
    (continuous_const.mul (continuous_snd.sub continuous_const)).neg.aestronglyMeasurable
  have hparts : ∀ᵐ t ∂volume.restrict (Ioo b (b + H)), ∀ᵐ x ∂spatialMeasure D,
      max (-(F * (t - b)) - W.value (x,t)) 0 = 0 ∧ max (W.value (x,t)) 0 = 0 :=
    (ae_timeMeasure_iff (P := fun t => ∀ᵐ x ∂spatialMeasure D,
      max (-(F * (t - b)) - W.value (x,t)) 0 = 0 ∧ max (W.value (x,t)) 0 = 0)).mp hsec
  have hlo : (fun z => max (-(F * (z.2 - b)) - W.value z) 0) =ᵐ[cylinderMeasure D b (b + H)] 0 :=
    ae_eq_of_spatial_sections (((hdrift.sub hm).aemeasurable.max aemeasurable_const).aestronglyMeasurable)
      aestronglyMeasurable_const (hparts.mono fun _ ht => ht.mono fun _ hx => hx.1)
  have hhi : (fun z => max (W.value z) 0) =ᵐ[cylinderMeasure D b (b + H)] 0 :=
    ae_eq_of_spatial_sections ((hm.aemeasurable.max aemeasurable_const).aestronglyMeasurable)
      aestronglyMeasurable_const (hparts.mono fun _ ht => ht.mono fun _ hx => hx.2)
  filter_upwards [hlo, hhi] with z h1 h2
  change max (-(F * (z.2 - b)) - W.value z) 0 = 0 at h1
  change max (W.value z) 0 = 0 at h2
  exact ⟨sub_nonpos.mp ((le_max_left _ _).trans_eq h1), (le_max_left _ _).trans_eq h2⟩

set_option maxHeartbeats 900000 in
/-- A bounded local source can be removed by a uniformly small same-field correction. -/
private theorem short_slab_homogeneous_correction {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b H : ℝ} (hb : b < b + H)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b (b + H)) u G f)
    (hEu : HasEnergyOn p D b (b + H) u G)
    (M F : ℝ) (hF : 0 ≤ F)
    (hbd : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b (b + H)),
      |u z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F) :
    ∃ W : CorrectionSlab p hD b (b + H),
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b (b + H))
        (u + W.value) (G + W.gradient) ∧
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b (b + H)),
        |u z - (u + W.value) z| ≤ F * H ∧ |(u + W.value) z| ≤ M + F * H) := by
  let V := spaceTimeCylinder D b (b + H)
  have hμ : cylinderMeasure D b (b + H) = volume.restrict V := carrier_slab_measure _ _ _
  have hV : IsOpen V := hD.prod isOpen_Ioo
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b (b + H))) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b (b + H)) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b (b + H)))))
  let : IsFiniteMeasure (volume.restrict V) := hμ ▸ inferInstanceAs (IsFiniteMeasure (cylinderMeasure D b (b + H)))
  have ha : MemLp G p.q (volume.restrict V) := hμ ▸ hEu.gradient_memLp
  obtain ⟨W, hW, hW0⟩ := monotone_mixed_energy_evolution hn p ν Λ A D hD hDb b (b + H) hb
    G 0 ha MemLp.zero (-f) hu.1.source_memLp.neg 0 le_rfl 0
  have hW' : W.Solves A G (-f) := by
    simpa only [MixedSlabBalance, CorrectionSlab.Solves, shiftedField, Pi.zero_apply,
      sub_zero, zero_mul, add_zero] using hW
  have hbounds := short_slab_correction_bounds hn p (ν := ν) (Λ := Λ) A hD hDb hb F hF G f
    (hμ.symm ▸ hbd.mono fun _ hz => hz.2) W hW' hW0
  let J := fun z => A z (G z + W.gradient z) - A z (G z)
  have hJ : MemLp J p.dual.q (cylinderMeasure D b (b + H)) := by
    rw [hμ]
    exact (memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self
      (ha.add (hμ ▸ W.energy.gradient_memLp))).sub
      (memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self ha)
  have hfint : Integrable (-f) (cylinderMeasure D b (b + H)) :=
    hμ.symm ▸ hu.1.source_memLp.neg.integrable le_top
  let v := fun z => u z + W.value z
  let Gv := fun z => G z + W.gradient z
  have hEv : HasEnergyOn p D b (b + H) v Gv :=
    HasEnergyOn.Internal.add_raw hD hDb hEu W.energy
  have hvData : WeakData p A V v Gv 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hV (HasEnergyOn.Internal.toRawHasEnergyOnOpen hEv) MemLp.zero
  refine ⟨W, ⟨hvData, ?_⟩, ?_⟩
  · intro φ
    have hc := Coefficient.Internal.mixed_balance_integral_smooth_test
      p hD hDb hb W.profile W.path W.derivative
      W.profile_memLp W.derivative_memLp W.profile_eq W.derivative_eq W.value (-f) J
      W.energy.value_memLp hfint hJ W.value_eq (hW'.mono fun t ht ψ => (ht ψ).2.2) φ
    let B : (Space n × ℝ) → ℝ := fun z =>
      -W.value z * testTimeDerivative φ.val z + inner ℝ (J z) (testSpatialGradient φ.val z)
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hB : Integrable B (volume.restrict V) := hμ ▸
      (W.energy.value_memLp.neg.integrable_mul
        (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q _)).add
        (Analysis.Internal.integrable_dual_inner p hJ
          (memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _))
    have hadd (z : Space n × ℝ) :
        weakIntegrand A v Gv φ z = weakIntegrand A u G φ z + B z := by
      simp only [weakIntegrand, v, Gv, B, J, inner_sub_left]
      ring
    change (∫ z in V, weakIntegrand A v Gv φ z) = ∫ z in V, (0 : Space n × ℝ → ℝ) z * φ.val z
    calc
      _ = ∫ z in V, weakIntegrand A u G φ z + B z :=
        integral_congr_ae (Eventually.of_forall hadd)
      _ = 0 := by
        rw [integral_add (hu.1.integrableTests φ) hB, hu.2 φ, show (∫ z in V, B z) =
          ∫ z in V, (-f) z * φ.val z from hc]
        simp only [Pi.neg_apply, neg_mul, integral_neg]
        change (∫ z in V, f z * φ.val z) + -(∫ z in V, f z * φ.val z) = 0
        exact add_neg_cancel _
      _ = _ := by simp
  · filter_upwards [hμ ▸ hbounds, hbd, ae_restrict_mem (μ := volume) hV.measurableSet]
      with z hw hz hzV
    have htime : z.2 - b ≤ H := by
      have hzT : z.2 < b + H := hzV.2.2
      linarith only [hzT]
    have hsize : |W.value z| ≤ F * H := by
      rw [abs_of_nonpos hw.2]
      exact (show -W.value z ≤ F * (z.2 - b) by linarith only [hw.1]).trans
        (mul_le_mul_of_nonneg_left htime hF)
    have hdiff : u z - v z = -W.value z := by dsimp only [v]; ring
    refine ⟨?_, (abs_add_le _ _).trans (add_le_add hz.1 hsize)⟩
    change |u z - v z| ≤ F * H
    rwa [hdiff, abs_neg]

/-- Arbitrarily close local continuous replacements suffice for an a.e. continuous representative. -/
private theorem exists_continuous_representative_of_local_ae_approximation {n : ℕ}
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hApprox : ∀ x ∈ U, ∀ ε > (0 : ℝ),
      ∃ (V : Set (Space n × ℝ)) (v : Space n × ℝ → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContinuousOn v V ∧
        ∀ᵐ z ∂volume.restrict V, |u z - v z| ≤ ε) :
    ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict U, v z = u z) ∧ ContinuousOn v U := by
  let δ (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hδ (j : ℕ) : 0 < δ j := inv_pos.mpr (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have hcast : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hcast
  have hstage (y : U) (j : ℕ) :
      ∃ C : Set (Space n × ℝ), IsOpen C ∧ y.val ∈ C ∧
        ∃ a b : ℝ, b - a = 4 * δ j ∧ ∀ᵐ z ∂volume.restrict C, a ≤ u z ∧ u z ≤ b := by
    obtain ⟨V, v, hV, hyV, _, hcont, hclose⟩ := hApprox y.val y.property (δ j) (hδ j)
    have hnear : ∀ᶠ z in 𝓝 y.val, |v z - v y.val| < δ j := by
      have hh := (hcont y.val hyV).continuousAt (hV.mem_nhds hyV)
      have hb : ∀ᶠ z in 𝓝 y.val, v z ∈ Metric.ball (v y.val) (δ j) :=
        hh (Metric.ball_mem_nhds (v y.val) (hδ j))
      exact hb.mono (fun z hz => by simpa only [Metric.mem_ball, Real.dist_eq] using hz)
    have hVmem : ∀ᶠ z in 𝓝 y.val, z ∈ V := hV.mem_nhds hyV
    obtain ⟨W, hWV, hWopen, hyW⟩ := mem_nhds_iff.mp (hVmem.and hnear)
    refine ⟨W, hWopen, hyW, v y.val - 2 * δ j, v y.val + 2 * δ j, by ring, ?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) hWopen.measurableSet,
      ae_mono (Measure.restrict_mono_set _ fun z hz => (hWV hz).1) hclose] with z hz hclosez
    have hvz := (abs_lt.mp (hWV hz).2)
    have huz := abs_le.mp hclosez
    constructor <;> linarith only [hvz.1, hvz.2, huz.1, huz.2]
  choose C hC hyC hinterval using hstage
  have hω : Tendsto (fun j => 4 * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul 4
  obtain ⟨v, hcv, hv⟩ := Regularity.exists_continuous_representative_of_ae_interval_bounds
    U hU C hC hyC (fun _ j => 4 * δ j) (fun _ => hω) u hinterval
  exact ⟨v, hv, hcv⟩

set_option maxHeartbeats 900000 in
/-- For a structural field in the Wiener exponent range and dimension at least two, a bounded weak
solution on an open set with bounded nonnegative source has an almost-everywhere equal
continuous representative. -/
private theorem short_slab_forced_interior {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (M F : ℝ)
    (hbd : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G f) :
    ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict U, v z = u z) ∧ ContinuousOn v U := by
  apply exists_continuous_representative_of_local_ae_approximation U hU u
  intro z hz ε hε
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU z hz
  let F' := max F 0
  have hF' : 0 ≤ F' := le_max_right _ _
  let r := min (ρ / 2) (ε / (2 * (F' + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith only [hρ])
  let D := Metric.ball z.1 r
  let b := z.2 - r
  let H := 2 * r
  have hb : b < b + H := lt_add_of_pos_right _ (by positivity)
  have hDb : Bornology.IsBounded D := Metric.isBounded_ball
  let V := spaceTimeCylinder D b (b + H)
  have hV : IsOpen V := Metric.isOpen_ball.prod isOpen_Ioo
  have hclosed : closure D ×ˢ Icc b (b + H) ⊆ U := by
    intro w hw
    apply hρU
    have hx : dist w.1 z.1 ≤ r :=
      Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hw.1)
    have ht : dist w.2 z.2 ≤ r := by
      rw [Real.dist_eq]
      apply abs_le.mpr
      have ha : b ≤ w.2 := hw.2.1
      have hc : w.2 ≤ b + H := hw.2.2
      dsimp only [b, H] at ha hc
      constructor <;> linarith only [ha, hc]
    exact Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (hx.trans_lt hrρ) (ht.trans_lt hrρ))
  have hVU : V ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hclosed
  have hzV : z ∈ V := ⟨Metric.mem_ball_self hr, by
    change z.2 - r < z.2 ∧ z.2 < z.2 - r + 2 * r
    constructor <;> linarith only [hr]⟩
  have hEu : HasEnergyOn p D b (b + H) u G :=
    hu.1.rawEnergy.2.2 D Metric.isOpen_ball hDb.isCompact_closure b (b + H) hb hclosed
  have hbdV : ∀ᵐ w ∂volume.restrict V, |u w| ≤ M ∧ 0 ≤ f w ∧ f w ≤ F' := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hVU) hbd] with w hw
    exact ⟨hw.1, hw.2.1, hw.2.2.trans (le_max_left _ _)⟩
  obtain ⟨W, hw, hclose⟩ := short_slab_homogeneous_correction (by omega : 1 ≤ n) p (ν := ν) (Λ := Λ) A
    Metric.isOpen_ball hDb hb u G f (hu.restrict hV hVU) hEu M F' hF' hbdV
  obtain ⟨_, _, _, _, _, hholder⟩ := sourceFreeInteriorHolder hn p hp ν Λ V ∅
    hV isCompact_empty (empty_subset _) (M + F' * H)
  obtain ⟨v, hvc, hvw, _⟩ := hholder A (u + W.value) ⟨G + W.gradient, hw⟩ (hclose.mono fun _ hw' => hw'.2)
  have hsmall : F' * H ≤ ε := by
    have hrbound : r ≤ ε / (2 * (F' + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (F' + 1))).mp hrbound
    dsimp only [H]
    nlinarith only [hmul, hr]
  refine ⟨V, v, hV, hzV, hVU, hvc, ?_⟩
  filter_upwards [hvw, hclose] with x hx herror
  rw [hx]
  exact herror.1.trans hsmall

set_option linter.unusedVariables false in
/-- In dimension at least two, a bounded weak solution for a degenerate structural field with
bounded nonnegative source has an almost-everywhere equal continuous representative on the open
slab. -/
theorem _root_.PParabolic.Coefficient.Internal.degenerateForcedInterior {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (T : ℝ) (hT : Q.bottom < T) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (M F : ℝ) (hb : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), |u z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder Q.domain.carrier Q.bottom T) u G f) : ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), v z = u z) ∧ ContinuousOn v (spaceTimeCylinder Q.domain.carrier Q.bottom T) := by
  exact short_slab_forced_interior hn p (Or.inr hp) ν Λ A _
    (Q.domain.isOpen.prod isOpen_Ioo) u G f M F hb hu

set_option linter.unusedVariables false in
/-- In dimension at least two, a bounded weak solution for a structural field in the singular
Wiener range with bounded nonnegative source has an almost-everywhere equal continuous
representative on the open slab. -/
theorem _root_.PParabolic.Coefficient.Internal.singularForcedInterior {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (T : ℝ) (hT : Q.bottom < T) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (M F : ℝ) (hb : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), |u z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder Q.domain.carrier Q.bottom T) u G f) : ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), v z = u z) ∧ ContinuousOn v (spaceTimeCylinder Q.domain.carrier Q.bottom T) := by
  exact short_slab_forced_interior hn p (Or.inl hp) ν Λ A _
    (Q.domain.isOpen.prod isOpen_Ioo) u G f M F hb hu

/-- A bounded solution with its full zero trace has energy on the whole time slab. -/
private theorem energy_of_zero_lateral_local {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G) (M : ℝ)
    (hb : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier b T), |u z| ≤ M) :
    HasEnergyOn p D.carrier b T u G := by
  have hm := carrier_slab_measure D.carrier b T
  let : IsFiniteMeasure (spatialMeasure D.carrier) :=
    isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D.carrier b T) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D.carrier).prod (volume.restrict (Ioo b T))))
  have hval : MemLp u p.q (cylinderMeasure D.carrier b T) :=
    (MemLp.of_bound (hm.symm ▸ hu.1.rawEnergy.1) M
      (hm.symm ▸ hb.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)).mono_exponent le_top
  refine ⟨hval, carrier_gradient_memLp p (ν := ν) (Λ := Λ) D hu htrace, ?_⟩
  obtain ⟨w, _, hws⟩ := htrace
  filter_upwards [hws] with t ht
  have hgrad := (ZeroTraceClass.toSobolev p D.isOpen (w t)).property
  exact FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hgrad)
    ht.1 (fun i => ht.2.fun_comp fun v => v i)

/-- A bounded solution with its full zero trace has energy on the whole time slab. -/
theorem _root_.PParabolic.Coefficient.Internal.energy_of_zero_lateral {n : ℕ}
    (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G) (M : ℝ)
    (hb : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier b T), |u z| ≤ M) :
    HasEnergyOn p D.carrier b T u G :=
  energy_of_zero_lateral_local p D (ν := ν) (Λ := Λ) hu htrace M hb

set_option maxHeartbeats 850000 in
/-- The finite slab retains a zero-trace mixed profile and a bounded Hilbert pivot. -/
private theorem bounded_slab_mixed_profile {n : ℕ} (p : Exponent)
    (D : ReferenceDomain n) {b T : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G)
    (hm : AEStronglyMeasurable u (cylinderMeasure D.carrier b T)) (M : ℝ)
    (hbound : ∀ᵐ z ∂cylinderMeasure D.carrier b T, |u z| ≤ M) :
    ∃ Z : Time b T → MixedGraph p D.isOpen, MemLp Z p.q (timeMeasure b T) ∧
      MemLp (fun t => sourceMixedInclusion p D.isOpen (Z t)) ∞ (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D.carrier]
        (sourceMixedInclusion p D.isOpen (Z t) : Space n → ℝ)) := by
  let μ := spatialMeasure D.carrier
  let m := timeMeasure b T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D.carrier b T) :=
    inferInstanceAs (IsFiniteMeasure (μ.prod (volume.restrict (Ioo b T))))
  let p₂ : Exponent := ⟨2, by norm_num⟩
  have hu₂ : MemLp u p₂.q (cylinderMeasure D.carrier b T) :=
    (MemLp.of_bound hm M (hbound.mono fun z hz => by
      simpa only [Real.norm_eq_abs] using hz)).mono_exponent le_top
  let HasSections (q : {q : ℝ≥0∞ // 1 ≤ q}) : Prop :=
    letI : Fact (1 ≤ q.val) := ⟨q.property⟩
    ∃ Y : ℝ → Lp ℝ q.val μ,
      MemLp Y q.val ((volume : Measure ℝ).restrict (Ioo b T)) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo b T),
        (Y t : Space n → ℝ) =ᵐ[μ] fun x => u (x,t)
  have hex : HasSections ⟨p₂.q, p₂.q_one_lt.le⟩ := Analysis.Internal.exists_lp_sections p₂ u hu₂
  have hp₂ : (⟨p₂.q, p₂.q_one_lt.le⟩ : {q : ℝ≥0∞ // 1 ≤ q}) = ⟨2, by norm_num⟩ :=
    Subtype.ext (by norm_num [p₂, Exponent.q])
  obtain ⟨Y, hY, hYu⟩ : HasSections ⟨2, by norm_num⟩ := hp₂ ▸ hex
  let P : Time b T → ValueLp D.carrier := fun t => Y t.val
  have hPu := (ae_timeMeasure_iff (b := b) (T := T)).mpr hYu
  have hP₂ : MemLp P 2 m := (memLp_timeMeasure_iff (b := b) (T := T)).mpr hY
  have hP : MemLp P ∞ m := by
    refine MemLp.of_bound hP₂.aestronglyMeasurable ((μ univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal M).toReal) ?_
    filter_upwards [hPu, (ae_timeMeasure_iff (b := b) (T := T)).mpr (ae_spatial_sections hbound)]
      with t htu htbound
    rw [Lp.norm_def]
    apply ENNReal.toReal_mono (by finiteness)
    have hsec : ∀ᵐ x ∂μ, ‖P t x‖ ≤ M := by
      filter_upwards [htu, htbound] with x hx hxb
      change P t x = u (x,t.val) at hx
      simpa only [hx, Real.norm_eq_abs] using hxb
    simpa only [ENNReal.toReal_ofNat] using eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable (P t)) hsec
  obtain ⟨Z, hZ, hinc, _⟩ := mixed_profile_of_bounded_slices p D htrace P hP
    (hPu.mono fun _ ht => ht.symm)
  refine ⟨Z, hZ, MemLp.ae_eq (Filter.EventuallyEq.symm hinc) hP, ?_⟩
  filter_upwards [hinc, hPu] with t ht htu
  change sourceMixedInclusion p D.isOpen (Z t) = P t at ht
  rw [ht]
  exact htu.symm

/-- Recover the closed Hilbert path from the equation and the same-gradient trace. -/
private theorem bounded_slab_pivot_local {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} (hT : b < T) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G) (M : ℝ)
    (hbound : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier b T), |u z| ≤ M) :
    ∃ P : HPath D.carrier b T,
      ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t) := by
  have hm := carrier_slab_measure D.carrier b T
  obtain ⟨Z, hZ, hP, hPu⟩ := bounded_slab_mixed_profile p D htrace
    (hm.symm ▸ hu.1.rawEnergy.1) M (hm.symm ▸ hbound)
  let j := sourceMixedInclusion p D.isOpen
  obtain ⟨d, hd, hweak, _⟩ := slab_reaction_balance_of_bounded_slices p D (ν := ν) (Λ := Λ)
    hu htrace (fun t => j (Z t)) hP hPu
  obtain ⟨P, ⟨hPZ, _, _, _, _⟩, _⟩ :=
    @FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path
      (MixedGraph p D.isOpen) (ValueLp D.carrier)
      (mixedGraph_normedAddCommGroup p D.isOpen) (mixedGraph_timeNormedSpace p D.isOpen)
      inferInstance inferInstance b T inferInstance
      j (sourceMixedInclusion_injective p D.isOpen) (sourceMixedInclusion_dense p D.isOpen D.isBounded)
      hT p Z d hZ hd hP hweak
  refine ⟨P, ?_⟩
  filter_upwards [hPZ, hPu] with t ht htu
  change j (Z t) = P (Time.toClosed t) at ht
  change (fun x => u (x,t.val)) =ᵐ[spatialMeasure D.carrier] (P (Time.toClosed t) : Space n → ℝ)
  exact ht ▸ htu

/-- Recover the closed Hilbert path from the equation and the same-gradient trace. -/
theorem _root_.PParabolic.Coefficient.Internal.bounded_slab_pivot {n : ℕ}
    (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} (hT : b < T) {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G) (M : ℝ)
    (hbound : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier b T), |u z| ≤ M) :
    ∃ P : HPath D.carrier b T,
      ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t) :=
  bounded_slab_pivot_local p D hT (ν := ν) (Λ := Λ) hu htrace M hbound

/-- Change only the exceptional time slices so that the representative realizes its pivot. -/
private theorem realize_lateral_pivot {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G)
    (hE : HasEnergyOn p D.carrier b T u G)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G)
    (P : HPath D.carrier b T)
    (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t)) :
    ∃ v, v =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] u ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) v G ∧
      HasZeroLateralProfile p D (Ioo b T) v G ∧
      ∀ t : ClosedTime b T, IsIdentifiedSlice v P t := by
  classical
  let v : Space n × ℝ → ℝ := fun z =>
    if h : z.2 ∈ Icc b T then
      if IsIdentifiedSlice u P ⟨z.2,h⟩ then u z else P ⟨z.2,h⟩ z.1
    else u z
  have ht : ∀ᵐ τ ∂(volume : Measure ℝ).restrict (Ioo b T),
      ∀ h : τ ∈ Icc b T, IsIdentifiedSlice u P ⟨τ,h⟩ := by
    apply ae_timeMeasure_iff.mp
    exact hP.mono fun t ht _ => ht
  have hv : v =ᵐ[cylinderMeasure D.carrier b T] u := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ht] with z hz
    by_cases hzI : z.2 ∈ Icc b T
    · simp only [v, dif_pos hzI, if_pos (hz hzI)]
    · simp only [v, dif_neg hzI]
  have hs (t : ClosedTime b T) : IsIdentifiedSlice v P t := by
    by_cases ht : IsIdentifiedSlice u P t
    · filter_upwards [ht] with x hx
      simpa only [v, dif_pos t.property, if_pos ht] using hx
    · exact Eventually.of_forall fun x => by
        change v (x,t.val) = P t x
        simp only [v, dif_pos t.property, if_neg ht]
  have hV : IsOpen (spaceTimeCylinder D.carrier b T) := D.isOpen.prod isOpen_Ioo
  have hve := (carrier_slab_measure _ _ _) ▸ hv
  have hVE := HasEnergyOn.Internal.congr_ae hE hv.symm (EventuallyEq.refl _ _)
  refine ⟨v, hve, ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hV
    (HasEnergyOn.Internal.toRawHasEnergyOnOpen hVE) MemLp.zero, ?_⟩, ?_, hs⟩
  · intro φ
    rw [← hu.2 φ]
    apply integral_congr_ae
    filter_upwards [hve] with z hz
    simp only [weakIntegrand, hz]
  · obtain ⟨w, hw, hws⟩ := htrace
    refine ⟨w, hw, ?_⟩
    filter_upwards [hws, ae_spatial_sections hv] with t ht hvt
    change (fun x => v (x,t)) =ᵐ[spatialMeasure D.carrier] (fun x => u (x,t)) at hvt
    exact ⟨ht.1.trans hvt.symm, ht.2⟩
/-- Relative essential decay gives the zero-lateral extension of the interior representative. -/
private theorem exists_zero_lateral_representative_of_local_ae_decay {n : ℕ}
    (D : ReferenceDomain n) (b T : ℝ) (u v : Space n × ℝ → ℝ)
    (hv : v =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] u)
    (hc : ContinuousOn v (spaceTimeCylinder D.carrier b T))
    (hdecay : ∀ x ∈ frontier D.carrier, ∀ t ∈ Ioo b T, ∀ ε > (0 : ℝ),
      ∃ V : Set (Space n × ℝ), IsOpen V ∧ (x,t) ∈ V ∧
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier b T ∩ V), |u z| ≤ ε) :
    ∃ w : Space n × ℝ → ℝ,
      w =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] u ∧
      ContinuousOn w (closure D.carrier ×ˢ Ioo b T) ∧
      ∀ x ∈ frontier D.carrier, ∀ t ∈ Ioo b T, w (x,t) = 0 := by
  classical
  let U := spaceTimeCylinder D.carrier b T
  have hU : IsOpen U := D.isOpen.prod isOpen_Ioo
  let w := U.indicator v
  have hw : w =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet, hv] with z hz h
    simpa only [w, indicator_of_mem hz] using h
  have hfront : ∀ x ∈ frontier D.carrier, ∀ t ∈ Ioo b T, w (x,t) = 0 := by
    intro x hx t ht
    change U.indicator v (x,t) = 0
    rw [indicator_of_notMem]
    exact fun h => (show x ∉ interior D.carrier from hx.2) (D.isOpen.interior_eq.symm ▸ h.1)
  refine ⟨w, hw, ?_, hfront⟩
  intro z hz
  by_cases hzU : z ∈ U
  · have heq : w =ᶠ[𝓝 z] v :=
      Filter.mem_of_superset (hU.mem_nhds hzU) (fun _ hz' => indicator_of_mem hz' _)
    exact ((hc z hzU).continuousAt (hU.mem_nhds hzU)).congr_of_eventuallyEq heq |>.continuousWithinAt
  · have hzfront : z.1 ∈ frontier D.carrier := by
      rw [frontier, D.isOpen.interior_eq]
      exact ⟨hz.1, fun h => hzU ⟨h, hz.2⟩⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨V, hV, hzV, hvbd⟩ := hdecay z.1 hzfront z.2 hz.2 (ε / 2) (half_pos hε)
    have hV' : IsOpen (U ∩ V) := hU.inter hV
    have hh : ∀ᵐ y ∂volume.restrict (U ∩ V), |v y| ≤ ε / 2 := by
      filter_upwards [ae_mono (Measure.restrict_mono_set _ inter_subset_left) hv, hvbd] with y hy hby
      exact hy.symm ▸ hby
    have hclamp : EqOn (fun y => min (|v y|) (ε / 2)) (fun y => |v y|) (U ∩ V) := by
      apply Measure.eqOn_open_of_ae_eq (hh.mono fun _ hy => min_eq_left hy) hV'
      · have hk : Continuous (fun q : ℝ => min q (ε / 2)) := continuous_id.min continuous_const
        exact hk.comp_continuousOn (hc.mono (show U ∩ V ⊆ U from inter_subset_left)).abs
      · exact (hc.mono inter_subset_left).abs
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hV.mem_nhds hzV)
    refine ⟨δ, hδ, fun y _ hy => ?_⟩
    change dist (U.indicator v y) (U.indicator v z) < ε
    rw [indicator_of_notMem hzU, Real.dist_eq, sub_zero]
    by_cases hyU : y ∈ U
    · have hsmall := (min_eq_left_iff).mp (hclamp ⟨hyU, hnear hy⟩)
      rw [indicator_of_mem hyU]
      exact hsmall.trans_lt (half_lt_self hε)
    · rw [indicator_of_notMem hyU, abs_zero]
      exact hε

/-- The homogeneous correction has its own zero-lateral profile, with the same gradient. -/
private theorem correction_zero_trace {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} (W : CorrectionSlab p D.isOpen b T) :
    HasZeroLateralProfile p D (Ioo b T) W.value W.gradient := by
  classical
  let J : MixedGraph p D.isOpen →L[ℝ] SobolevZero p D.isOpen :=
    (WithLp.fstL 1 ℝ _ _).comp (MixedGraph p D.isOpen).subtypeL
  let w (t : ℝ) : SobolevZero p D.isOpen :=
    if ht : t ∈ Ioo b T then J (W.profile ⟨t, ht⟩) else 0
  have hw (t : Time b T) : w t.val = (W.profile t).val.fst := dif_pos t.property
  refine ⟨w, memLp_timeMeasure_iff.mp ?_, ae_timeMeasure_iff.mp ?_⟩
  · exact MemLp.ae_eq (Eventually.of_forall fun t => (hw t).symm)
      (J.comp_memLp' W.profile_memLp)
  · filter_upwards [W.profile_eq, W.value_eq, W.gradient_eq] with t hp hv hg
    rw [hw t]
    have hmatch := (W.profile t).property
    change ((W.profile t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
      (sourceMixedInclusion p D.isOpen (W.profile t) : Space n → ℝ) at hmatch
    exact ⟨hmatch.trans (hp ▸ hv.symm), hg.symm⟩

private theorem add_zero_trace {n : ℕ} (p : Exponent) (D : ReferenceDomain n) {I : Set ℝ}
    {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hu : HasZeroLateralProfile p D I u G) (hv : HasZeroLateralProfile p D I v H) :
    HasZeroLateralProfile p D I (u + v) (G + H) := by
  obtain ⟨w, hw, hwu⟩ := hu
  obtain ⟨s, hs, hsv⟩ := hv
  refine ⟨w + s, hw.add hs, ?_⟩
  filter_upwards [hwu, hsv] with t ht ht'
  constructor
  · change ((w t).val.fst + (s t).val.fst : Lp ℝ p.q (spatialMeasure D.carrier)) =ᵐ[_]
      (fun x => u (x,t) + v (x,t))
    filter_upwards [Lp.coeFn_add (w t).val.fst (s t).val.fst, ht.1, ht'.1] with x hx h1 h2
    simpa only [Pi.add_apply, h1, h2] using hx
  · change ((w t).val.snd + (s t).val.snd : Lp (HilbertVec n) p.q (spatialMeasure D.carrier)) =ᵐ[_]
      (fun x => G (x,t) + H (x,t))
    filter_upwards [Lp.coeFn_add (w t).val.snd (s t).val.snd, ht.2, ht'.2] with x hx h1 h2
    simpa only [Pi.add_apply, h1, h2] using hx

set_option maxHeartbeats 1300000 in
/-- Removing the source on arbitrarily short collars reduces lateral decay to the
homogeneous Lipschitz-boundary theorem. -/
private theorem short_slab_forced_lateral {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : ReferenceDomain n) (a T : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ) (M F : ℝ)
    (hbd : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier a T), |u z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier a T) u G f)
    (hz : HasZeroLateralProfile p D (Ioo a T) u G)
    (v : Space n × ℝ → ℝ) (hvu : v =ᵐ[volume.restrict (spaceTimeCylinder D.carrier a T)] u)
    (hvc : ContinuousOn v (spaceTimeCylinder D.carrier a T)) :
    ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier a T), v z = u z) ∧
      ContinuousOn v (closure D.carrier ×ˢ Ioo a T) ∧ ∀ x ∈ frontier D.carrier, ∀ t ∈ Ioo a T, v (x,t) = 0 := by
  apply exists_zero_lateral_representative_of_local_ae_decay D a T u v hvu hvc
  intro x hx t ht ε hε
  let F' := max F 0
  have hF' : 0 ≤ F' := le_max_right _ _
  let r := min ((min (t - a) (T - t)) / 2) (ε / (4 * (F' + 1)))
  have hr : 0 < r :=
    lt_min (half_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))) (by positivity)
  let b := t - r
  let H := 2 * r
  have hb : b < b + H := lt_add_of_pos_right _ (by positivity)
  have htI : t ∈ Ioo b (b + H) := by
    change t-r < t ∧ t < t-r+2*r
    constructor <;> linarith only [hr]
  have hI : Ioo b (b + H) ⊆ Ioo a T := by
    have hr₁ := (min_le_left _ _ : r ≤ min (t-a) (T-t) / 2)
    have h₁ := min_le_left (t-a) (T-t)
    have h₂ := min_le_right (t-a) (T-t)
    intro s hs
    change t-r < s ∧ s < t-r+2*r at hs
    exact ⟨by linarith only [hs.1, hr₁, h₁, hr], by linarith only [hs.2, hr₁, h₂, hr]⟩
  let U := spaceTimeCylinder D.carrier a T
  let V := spaceTimeCylinder D.carrier b (b + H)
  have hV : IsOpen V := D.isOpen.prod isOpen_Ioo
  have hVU : V ⊆ U := prod_mono Subset.rfl hI
  have hbdV : ∀ᵐ z ∂volume.restrict V, |u z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F' := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hVU) hbd] with z h
    exact ⟨h.1, h.2.1, h.2.2.trans (le_max_left _ _)⟩
  have huV := hu.restrict hV hVU
  have hzV := hz.restrict hI
  have hEu := energy_of_zero_lateral_local p D (ν := ν) (Λ := Λ) huV hzV M (hbdV.mono fun _ hz => hz.1)
  obtain ⟨W, hw, hclose⟩ := short_slab_homogeneous_correction (by omega : 1 ≤ n) p
    (ν := ν) (Λ := Λ) A D.isOpen D.isBounded hb u G f huV hEu M F' hF' hbdV
  have hWtrace := add_zero_trace p D hzV (correction_zero_trace p D W)
  have hWbound := hclose.mono fun _ hz => hz.2
  obtain ⟨P, hP⟩ := bounded_slab_pivot_local p D hb (ν := ν) (Λ := Λ) hw hWtrace (M + F' * H) hWbound
  obtain ⟨w, hww, hwsol, hwtrace, hwslice⟩ := realize_lateral_pivot p D (ν := ν) (Λ := Λ) hw
    (HasEnergyOn.Internal.add_raw D.isOpen D.isBounded hEu W.energy) hWtrace P hP
  have hg0 : testSpatialGradient (0 : Space n × ℝ → ℝ) = 0 := by
    funext z
    apply PiLp.ext
    intro i
    change fderiv ℝ (Function.const (Space n × ℝ) (0 : ℝ)) z (basisVec i, 0) = 0
    simp only [fderiv_const, Pi.zero_apply, zero_apply]
  obtain ⟨w', hw'w, _, hlat⟩ :=
    PParabolic.Coefficient.Internal.structural_lipschitz_lateral_continuity hn p hp ν Λ A
      D.carrier D.isOpen D.isBounded (smoothBoundary_hasLipschitzBoundary D)
      b (b + H) hb 0 w (G + W.gradient) P
      ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ (M + F' * H)
      (by filter_upwards [hww, hWbound] with z h1 h2; simpa only [h1] using h2)
      hwsol (by simpa only [sub_zero, hg0] using hwtrace) (by simpa only [sub_zero] using hwslice)
  have htend : Tendsto w' (𝓝[V] (x,t)) (𝓝 (0 : ℝ)) :=
    hlat (x,t) ⟨hx, htI⟩
  obtain ⟨δ, hδ, hδbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (ε/2) (half_pos hε)
  let N := Metric.ball (x,t) δ ∩ (univ : Set (Space n)) ×ˢ Ioo b (b + H)
  have hNV : U ∩ N ⊆ V := fun _ hz => ⟨hz.1.1, hz.2.2.2⟩
  have hsmall : F' * H ≤ ε / 2 := by
    have hrbound : r ≤ ε / (4 * (F' + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (F' + 1))).mp hrbound
    dsimp only [H]
    nlinarith only [hmul, hr]
  refine ⟨N, Metric.isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo),
    ⟨Metric.mem_ball_self hδ, mem_univ _, htI⟩, ?_⟩
  have hrestr := Measure.restrict_mono_set (volume : Measure (Space n × ℝ)) hNV
  filter_upwards [ae_mono hrestr hclose, ae_mono hrestr (hw'w.trans hww),
    ae_restrict_mem (μ := volume) ((D.isOpen.prod isOpen_Ioo).inter
      (Metric.isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo))).measurableSet]
    with z hclose hrep hz
  have hnear := hδbound (hNV hz) (Metric.mem_ball.mp hz.2.1)
  rw [Real.dist_eq, sub_zero, hrep] at hnear
  calc
    |u z| = |(u z - (u + W.value) z) + (u + W.value) z| := by rw [sub_add_cancel]
    _ ≤ |u z - (u + W.value) z| + |(u + W.value) z| := abs_add_le _ _
    _ ≤ ε := by linarith only [hclose.1, hnear, hsmall]

/-- The bounded-source lateral continuity used in the degenerate penalty branch. -/
theorem _root_.PParabolic.Coefficient.Internal.degenerateForcedLateral {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (T : ℝ) (hT : Q.bottom < T) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (M F : ℝ) (hb : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), |u z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder Q.domain.carrier Q.bottom T) u G f) (hz : HasZeroLateralProfile p Q.domain (Ioo Q.bottom T) u G) : ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), v z = u z) ∧ ContinuousOn v (closure Q.domain.carrier ×ˢ Ioo Q.bottom T) ∧ ∀ x ∈ frontier Q.domain.carrier, ∀ t ∈ Ioo Q.bottom T, v (x,t) = 0 := by
  obtain ⟨v, hv, hvc⟩ := degenerateForcedInterior hn p hp ν Λ ν₁ A Q T hT u G f M F hb hu
  exact short_slab_forced_lateral hn p (Or.inr hp) ν Λ A Q.domain Q.bottom T u G f M F hb hu hz
    v hv hvc

/-- The bounded-source lateral continuity used in the singular penalty branch. -/
theorem _root_.PParabolic.Coefficient.Internal.singularForcedLateral {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (T : ℝ) (hT : Q.bottom < T) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (M F : ℝ) (hb : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), |u z| ≤ M ∧ 0 ≤ f z ∧ f z ≤ F) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder Q.domain.carrier Q.bottom T) u G f) (hz : HasZeroLateralProfile p Q.domain (Ioo Q.bottom T) u G) : ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), v z = u z) ∧ ContinuousOn v (closure Q.domain.carrier ×ˢ Ioo Q.bottom T) ∧ ∀ x ∈ frontier Q.domain.carrier, ∀ t ∈ Ioo Q.bottom T, v (x,t) = 0 := by
  obtain ⟨v, hv, hvc⟩ := singularForcedInterior hn p hp ν Λ ν₁ A Q T hT u G f M F hb hu
  exact short_slab_forced_lateral hn p (Or.inl hp) ν Λ A Q.domain Q.bottom T u G f M F hb hu hz
    v hv hvc

/-- The zero value and zero gradient solve the actual homogeneous equation. -/
private theorem weak_zero_solution_local {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U 0 0 := by
  apply (isWeakSolutionWith_iff_raw (ν := ν) (Λ := Λ) hU).mpr
  refine ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩, MemLp.zero, ?_⟩
  · intro E _ hE a t _ _
    exact Equation.Internal.Comparison.constant_energy p
      (hE.isBounded.subset subset_closure) a t 0
  · intro φ
    have hzero : weakIntegrand A 0 0 φ =ᵐ[volume.restrict U] 0 := by
      filter_upwards [ae_mono (Measure.restrict_le_self (s := U))
        (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
      simp [weakIntegrand, hz]
    rw [integral_congr_ae hzero]
    simp

/-- The zero value and zero gradient solve the actual homogeneous equation. -/
theorem _root_.PParabolic.Coefficient.Internal.weak_zero_solution {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U 0 0 :=
  weak_zero_solution_local p (ν := ν) (Λ := Λ) A hU

set_option linter.unusedVariables false in
/-- The zero-height penalty ray and its balayage and Riesz data vanish. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyZeroHeight {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (ha₀ : a = 0) (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n) (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k)) (hc : ∀ k T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T (u k)) : ψ.function = 0 ∧ (∀ k z, z ∈ continuation Q.domain Q.bottom → u k z = 0 ∧ penaltySource k ψ.function (u k) z = 0) ∧ IsObstaclePotential p A Q ψ 0 ∧ IsRieszMeasure p A (continuation Q.domain Q.bottom) 0 0 := by
  have hψ₀ : ψ.function = 0 := by
    funext z
    change ψ.function z = 0
    exact le_antisymm (by simpa only [ha₀] using hψa z) (ψ.nonneg z)
  have hz0 : ∀ k z, z ∈ continuation Q.domain Q.bottom →
      u k z = 0 ∧ penaltySource k ψ.function (u k) z = 0 := by
    intro k z hz
    let T := z.2 + 1
    have hT : Q.bottom < T := hz.2.trans (lt_add_one _)
    let g : (Space n × ℝ) → ℝ → ℝ := fun y r =>
      (k.val : ℝ) * max (ψ.function y - r) 0
    have hg : ∀ y, Antitone (g y) := fun y _ _ hrs =>
      mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hrs _) le_rfl) (Nat.cast_nonneg _)
    have hzero : HasZeroSlabSolution p A Q.domain hT 0 0 (fun y => g y 0) := by
      have hsource : (fun y => g y 0) = 0 := by funext y; simp [g, hψ₀]
      rw [hsource]
      refine ⟨weak_zero_solution_local p (ν := ν) (Λ := Λ) A
        (Q.domain.isOpen.prod isOpen_Ioo), ?_, 0, ?_, ?_⟩
      · refine ⟨0, MemLp.zero, Eventually.of_forall fun _ => ?_⟩
        exact ⟨Lp.coeFn_zero _ _ _, Lp.coeFn_zero _ _ _⟩
      · rfl
      · exact Eventually.of_forall fun _ => (Lp.coeFn_zero ℝ 2 (spatialMeasure Q.domain.carrier)).symm
    have hae := zero_slab_reaction_unique_local p (ν := ν) (Λ := Λ) A Q.domain hT g hg
      hzero (hu k T hT)
    let U := spaceTimeCylinder Q.domain.carrier Q.bottom T
    have hU : IsOpen U := Q.domain.isOpen.prod isOpen_Ioo
    have hcu := (hc k T hT).1.mono
      (prod_mono subset_closure Ioo_subset_Icc_self : U ⊆ closure Q.domain.carrier ×ˢ Icc Q.bottom T)
    have heq : u k z = 0 :=
      Measure.eqOn_open_of_ae_eq hae hU hcu continuousOn_const
        (show z ∈ U from ⟨hz.1, hz.2, lt_add_one _⟩)
    exact ⟨heq, by simp [penaltySource, hψ₀, heq]⟩
  let U := continuation Q.domain Q.bottom
  have hU : IsOpen U := isOpen_continuation Q.domain Q.bottom
  have hw := weak_zero_solution_local p (ν := ν) (Λ := Λ) A hU
  refine ⟨hψ₀, hz0, ?_, ⟨0, hw.1, inferInstance, inferInstance, ?_⟩⟩
  · have hb : Coefficient.Internal.locallyBoundedValues U (0 : Space n × ℝ → ℝ) := by
      intro z hz
      exact ⟨0, Eventually.of_forall fun _ => by simp⟩
    have hcomp := (PParabolic.Coefficient.Internal.weakToComparison hn p hp ν Λ ν₁ A U hU 0 hb).1
      ⟨0, hw.to_super_and_sub.1⟩
    classical
    have hcan (z : U) : essLiminf U 0 z = 0 := by
      change essLiminf U (fun _ => (0 : ℝ)) z = 0
      simpa only [EReal.coe_zero] using Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt U hU
        (fun _ => (0 : ℝ)) z continuousAt_const
    have hzeroPar : Coefficient.IsSuperparabolic p A U (fun _ => 0) := by
      convert hcomp using 1
      ext z
      by_cases hz : z ∈ U
      · simp only [dif_pos hz, hcan]
      · simp only [dif_neg hz]
    let w : Coefficient.Internal.pointwiseMajorants p A U ψ.function :=
      ⟨fun _ => 0, hzeroPar.2, fun _ _ => by simp [hψ₀]⟩
    intro z
    change (0 : EReal) = balayage p A Q.domain Q.bottom ψ z
    refine le_antisymm (balayage_nonneg p A ψ z) ?_
    have hminor := (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU
      (Coefficient.Internal.pointwiseReduction p A U ψ.function)).2.1 z.val z.property
    exact hminor.trans (iInf_le
      (fun v : Coefficient.Internal.pointwiseMajorants p A U ψ.function => v.val z.val) w)
  · intro φ
    simpa using hw.2 φ

/-- The Sobolev gradient of the mixed positive-part test on a time slice. -/
private theorem penalty_order_test_gradient_local {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {hD : IsOpen D}
    (w : MixedGraph p hD) (L R : Sobolev p hD) (u v : Space n → ℝ)
    (Gu Gv : Space n → HilbertVec n)
    (hL : (L.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] u)
    (hR : (R.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] v)
    (hGu : (L.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] Gu)
    (hGv : (R.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] Gv)
    (hw : (w.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => max (u x - v x) 0) :
    ∀ᵐ x ∂spatialMeasure D, w.val.fst.val.snd x = if v x < u x then Gu x - Gv x else 0 := by
  have hval : ((L - R).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u x - v x :=
    (Lp.coeFn_sub L.val.fst R.val.fst).trans (hL.sub hR)
  have hgrad : ((L - R).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      fun x => Gu x - Gv x :=
    (Lp.coeFn_sub L.val.snd R.val.snd).trans (hGu.sub hGv)
  have heq : ZeroTraceClass.toSobolev p hD w.val.fst = positivePartClass (L - R) := by
    apply Sobolev.value_injective p hD
    have hmatch : (w.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] w.val.snd := w.property
    exact Lp.ext (hmatch.trans (hw.trans
      ((hval.fun_comp (fun a : ℝ => max a 0)).symm.trans (positivePartClass_value_ae _).symm)))
  have hg := positivePartClass_gradient_ae (L - R)
  rw [← heq] at hg
  filter_upwards [hg, hval, hgrad] with x hx hv hG
  change w.val.fst.val.snd x = _ at hx
  simpa only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq,
    hv, hG, sub_pos] using hx

/-- Identify the gradient of the positive-part test for penalty order. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_order_test_gradient {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {hD : IsOpen D}
    (w : MixedGraph p hD) (L R : Sobolev p hD) (u v : Space n → ℝ)
    (Gu Gv : Space n → HilbertVec n)
    (hL : (L.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] u)
    (hR : (R.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] v)
    (hGu : (L.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] Gu)
    (hGv : (R.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] Gv)
    (hw : (w.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => max (u x - v x) 0) :
    ∀ᵐ x ∂spatialMeasure D, w.val.fst.val.snd x = if v x < u x then Gu x - Gv x else 0 :=
  penalty_order_test_gradient_local p w L R u v Gu Gv hL hR hGu hGv hw

set_option maxHeartbeats 1300000 in
/-- Recover raw slab order from the signed balance on the actual positive-part test. -/
private theorem penalty_order_from_balance {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [hA : IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ} (hT : b < T)
    (u v f g : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
    (P V : HPath D.carrier b T)
    (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t))
    (hV : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice v V (Time.toClosed t))
    (hm : AEStronglyMeasurable u (cylinderMeasure D.carrier b T))
    (hm' : AEStronglyMeasurable v (cylinderMeasure D.carrier b T))
    (L R : Time b T → Sobolev p D.isOpen)
    (hL : ∀ᵐ t ∂timeMeasure b T,
      ((L t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] (fun x => u (x,t.val)))
    (hR : ∀ᵐ t ∂timeMeasure b T,
      ((R t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] (fun x => v (x,t.val)))
    (hGu : ∀ᵐ t ∂timeMeasure b T,
      ((L t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] (fun x => Gu (x,t.val)))
    (hGv : ∀ᵐ t ∂timeMeasure b T,
      ((R t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] (fun x => Gv (x,t.val)))
    (d e : Time b T → StrongDual ℝ (MixedGraph p D.isOpen))
    (hd : MemLp d p.dual.q (timeMeasure b T)) (he : MemLp e p.dual.q (timeMeasure b T))
    (hdP : HasDD2GraphDerivative p D.isOpen P d) (heV : HasDD2GraphDerivative p D.isOpen V e)
    (w : Time b T → MixedGraph p D.isOpen) (hw : MemLp w p.q (timeMeasure b T))
    (hplus : ∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (w t) =
      Lp.posPart ((P - V) (Time.toClosed t)))
    (hinit : (P (initialTime hT) : Space n → ℝ) ≤ᵐ[spatialMeasure D.carrier] V (initialTime hT))
    (hbalance : ∀ᵐ t ∂timeMeasure b T,
      (d t - e t) (w t) = ∫ x in D.carrier, (f (x,t.val) - g (x,t.val)) * (w t).val.snd x -
        inner ℝ (A (x,t.val) (Gu (x,t.val)) - A (x,t.val) (Gv (x,t.val))) ((w t).val.fst.val.snd x))
    (hsource : ∀ z, v z < u z → f z ≤ g z) :
    u ≤ᵐ[cylinderMeasure D.carrier b T] v := by
  let μ := spatialMeasure D.carrier
  let m := timeMeasure b T
  have hmono : ∀ᵐ z ∂cylinderMeasure D.carrier b T,
      ∀ ξ η, 0 ≤ inner ℝ (A z ξ - A z η) (ξ - η) := by
    rw [carrier_slab_measure]
    filter_upwards [ae_mono (Measure.restrict_le_self (s :=
      spaceTimeCylinder D.carrier b T)) hA.strictMono] with z hz ξ η
    by_cases h : ξ = η
    · simp [h]
    · exact (hz ξ η h).le
  have hvalue : ∀ᵐ t ∂m, (fun x => (w t).val.snd x) =ᵐ[μ]
      fun x => max (u (x,t.val) - v (x,t.val)) 0 := by
    filter_upwards [hplus, hP, hV] with t ht hu hv
    change (fun x => u (x,t.val)) =ᵐ[μ] (P.interior t : Space n → ℝ) at hu
    change (fun x => v (x,t.val)) =ᵐ[μ] (V.interior t : Space n → ℝ) at hv
    change ((sourceMixedInclusion p D.isOpen (w t) : ValueLp D.carrier) : Space n → ℝ) =ᵐ[μ] _
    rw [ht]
    exact (Lp.coeFn_posPart _).trans (((Lp.coeFn_sub _ _).trans (hu.symm.sub hv.symm)).fun_comp
      (fun r : ℝ => max r 0))
  have hsign : ∀ᵐ t ∂m, (d t - e t) (w t) ≤ 0 := by
    filter_upwards [hbalance, hvalue, hL, hR, hGu, hGv,
      ae_timeMeasure_iff.mpr (ae_spatial_sections hmono)] with t hbal hwt hl hr hgu hgv hmt
    rw [hbal]
    apply integral_nonpos_of_ae
    filter_upwards [hwt, penalty_order_test_gradient_local p (w t) (L t) (R t) _ _ _ _ hl hr hgu hgv hwt,
      hmt] with x hx hg hmx
    rw [hx, hg]
    by_cases h : v (x,t.val) < u (x,t.val)
    · rw [if_pos h]
      exact sub_nonpos_of_le ((mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hsource _ h)) (le_max_right _ _)).trans (hmx _ _))
    · rw [if_neg h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero, inner_zero_right, sub_zero]
      exact le_rfl
  let Z : HPath D.carrier b T := P - V
  have hder : HasPivotDerivative (sourceMixedInclusion p D.isOpen) Z (d - e) :=
    (dd2_graphDerivative_sub p D.isOpen P V d e hd he hdP heV).test
  have hDL := smoothBoundary_hasLipschitzBoundary D
  obtain ⟨E, j, hEj, hj, hjd, hjv, htransport⟩ :=
    mixedEmbeddedCarrier hn p (IsWienerExponent.isEnergyExponent hn p hp)
      D.carrier D.isOpen D.isBounded hDL
  let wE := fun t => E (w t)
  let dE := fun t => ((d - e) t).comp E.symm.toContinuousLinearMap
  obtain ⟨hwE, hdE, hderE, _, hpair⟩ := htransport b T hT Z w (d - e)
  have hplusE : ∀ᵐ t ∂m, j (wE t) = Lp.posPart (Z (Time.toClosed t)) := by
    filter_upwards [hplus] with t ht
    exact (hEj (w t)).2.trans ht
  have hinc := (truncatedChainRule p D.carrier D.isOpen D.isBounded hDL b T hT j hj hjd hjv
    Z dE (hdE.mp (hd.sub he)) (hderE.mp hder) wE (hwE.mp hw) hplusE).2
  have hzero (a : ValueLp D.carrier) (ha : a ≤ᵐ[μ] (0 : ValueLp D.carrier)) : Lp.posPart a = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart a, ha, Lp.coeFn_zero ℝ 2 μ] with x hx hax hz
    change (0 : ValueLp D.carrier) x = 0 at hz
    rw [hx, hz]
    exact max_eq_right (hax.trans_eq hz)
  have hinitZ : Z (initialTime hT) ≤ᵐ[μ] (0 : ValueLp D.carrier) := by
    filter_upwards [hinit, Lp.coeFn_sub (P (initialTime hT)) (V (initialTime hT)),
      Lp.coeFn_zero ℝ 2 μ] with x hx hsub hz
    change (P (initialTime hT) - V (initialTime hT)) x ≤ (0 : ValueLp D.carrier) x
    rw [hsub, Pi.sub_apply, hz]
    exact sub_nonpos.mpr hx
  have hZ (t : ClosedTime b T) : Lp.posPart (Z t) = 0 := by
    have H := hinc (initialTime hT) t t.property.1
    rw [hzero _ hinitZ, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at H
    have hnon : (∫ τ, dE τ (wE τ) ∂timeSliceMeasure (initialTime hT) t) ≤ 0 := by
      apply integral_nonpos_of_ae
      exact ae_mono Measure.restrict_le_self (hsign.mono fun τ hτ => (hpair τ).trans_le hτ)
    have hnorm : ‖Lp.posPart (Z t)‖ = 0 := by nlinarith only [H, hnon, sq_nonneg ‖Lp.posPart (Z t)‖]
    exact norm_eq_zero.mp hnorm
  have hsec : ∀ᵐ t ∂m, ∀ᵐ x ∂μ, max (u (x,t.val) - v (x,t.val)) 0 = 0 := by
    filter_upwards [hplus, hvalue] with t ht hwt
    change (sourceMixedInclusion p D.isOpen (w t) : ValueLp D.carrier) = _ at ht
    rw [hZ (Time.toClosed t)] at ht
    have h0 : ((w t).val.snd : Space n → ℝ) =ᵐ[μ] fun _ => 0 := by
      change ((sourceMixedInclusion p D.isOpen (w t) : ValueLp D.carrier) : Space n → ℝ) =ᵐ[μ] _
      rw [ht]
      exact Lp.coeFn_zero ℝ 2 μ
    exact hwt.symm.trans h0
  have hmpos : AEStronglyMeasurable (fun z => max (u z - v z) 0) (cylinderMeasure D.carrier b T) :=
    (LipschitzWith.id.max_const (0 : ℝ)).continuous.comp_aestronglyMeasurable (hm.sub hm')
  have hraw := ae_eq_of_spatial_sections hmpos
    (aestronglyMeasurable_const (b := (0 : ℝ)))
    ((ae_timeMeasure_iff (b := b) (T := T) (P := fun t =>
      ∀ᵐ x ∂μ, max (u (x,t) - v (x,t)) 0 = 0)).mp hsec)
  exact hraw.mono fun z hz => sub_nonpos.mp ((le_max_left (u z - v z) 0).trans_eq hz)

set_option maxHeartbeats 800000 in
/-- A spatial constant has a stationary pivot and a full Sobolev profile. -/
private theorem penalty_order_constant {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} (hT : b < T) (c : ℝ) :
    ∃ (C : HPath D.carrier b T) (S : Sobolev p D.isOpen),
      (∀ t, (C t : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] fun _ => c) ∧
      HasDD2GraphDerivative p D.isOpen C 0 ∧
      ((S.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] fun _ => c) ∧
      ((S.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] fun _ => 0) := by
  let : IsFiniteMeasure (spatialMeasure D.carrier) := isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let C : HPath D.carrier b T := ContinuousMap.const _ (constantThreshold c)
  let hc : MemLp (fun _ : Space n => c) p.q (spatialMeasure D.carrier) := memLp_const c
  let z : SobolevLpPair p D.carrier := WithLp.toLp p.q (hc.toLp _, 0)
  have hz : (z.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] fun _ => 0 :=
    Lp.coeFn_zero _ _ _
  have hS : z ∈ sobolevGraph p D.isOpen := by
    apply HasWeakGradientOn.Internal.congr_ae
      (hu := Equation.Internal.LocalEnergy.Weak.weakGradient_const D.carrier c) hc.coeFn_toLp.symm
    intro i
    exact hz.mono fun x hx => by simp [hx]
  refine ⟨C, ⟨z, hS⟩, fun _ => coeFn_constantThreshold c, ⟨?_⟩, hc.coeFn_toLp, hz⟩
  intro w φ hφ _ hsφ
  change (∫ t : Time b T, inner ℝ (constantThreshold c : ValueLp D.carrier)
    (sourceMixedInclusion p D.isOpen w) * deriv φ t.val ∂timeMeasure b T) = _
  rw [integral_const_mul, FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ.differentiable (by simp) x)
      ((hφ.continuous_deriv (by simp)).intervalIntegrable b T)]
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (hsφ hx).1.false)
  have ht : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (hsφ hx).2.false)
  simp [hb, ht]

private theorem penalty_order_sub_balance {n : ℕ} {D : Set (Space n)} {p : Exponent}
    {hD : IsOpen D} (w : MixedGraph p hD) {f g : Space n → ℝ} {F J : Space n → HilbertVec n}
    {d e : ℝ}
    (hd : d = ∫ x in D, f x * w.val.snd x - inner ℝ (F x) (w.val.fst.val.snd x))
    (he : e = ∫ x in D, g x * w.val.snd x - inner ℝ (J x) (w.val.fst.val.snd x))
    (hdi : Integrable (fun x => f x * w.val.snd x - inner ℝ (F x) (w.val.fst.val.snd x))
      (spatialMeasure D))
    (hei : Integrable (fun x => g x * w.val.snd x - inner ℝ (J x) (w.val.fst.val.snd x))
      (spatialMeasure D)) :
    d - e = ∫ x in D, (f x - g x) * w.val.snd x - inner ℝ (F x - J x) (w.val.fst.val.snd x) := by
  rw [hd, he, ← integral_sub hdi hei]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [sub_mul, inner_sub_left]
    abel

set_option maxHeartbeats 2100000 in
/-- Order of successive clipped penalty paths and identification of the original reaction. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyOrder {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) (T : ℝ) (hT : Q.bottom < T) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n) (hu : HasZeroSlabSolution p A Q.domain hT u Gu (clippedSource k ψ.function u)) (hv : HasZeroSlabSolution p A Q.domain hT v Gv (clippedSource (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) ψ.function v)) : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), 0 ≤ u z ∧ u z ≤ v z ∧ v z ≤ a ∧ clippedSource k ψ.function u z = penaltySource k ψ.function u z := by
  let D := Q.domain
  let b := Q.bottom
  let m := timeMeasure b T
  let μ := spatialMeasure D.carrier
  let l : PositiveIndex := ⟨k.val + 1, Nat.succ_pos k.val⟩
  let f := clippedSource k ψ.function u
  let g := clippedSource l ψ.function v
  obtain ⟨P, hP₀, hP⟩ := hu.2.2
  obtain ⟨V, hV₀, hV⟩ := hv.2.2
  obtain ⟨d, hd, hdP, hdval, hpair, _, hlower⟩ :=
    penaltyEnergyTestCarrier hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k T hT u Gu f
      (Or.inl rfl) hu P hP
  obtain ⟨e, he, heV, heval, _, hupper, _⟩ :=
    penaltyEnergyTestCarrier hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ l T hT v Gv g
      (Or.inl rfl) hv V hV
  obtain ⟨w, hw, hwpos⟩ := hpair v Gv l hv V hV
  obtain ⟨s, hs, hspos⟩ := hlower 0 le_rfl
  obtain ⟨r, hr, hrpos⟩ := hupper a ha
  obtain ⟨C₀, S₀, hC₀, hC₀d, hS₀v, hS₀g⟩ := penalty_order_constant p D hT 0
  obtain ⟨Cₐ, Sₐ, hCₐ, hCₐd, hSₐv, hSₐg⟩ := penalty_order_constant p D hT a
  obtain ⟨Zu, _, hZu⟩ := hu.2.1
  obtain ⟨Zv, _, hZv⟩ := hv.2.1
  let L := fun t : Time b T => ZeroTraceClass.toSobolev p D.isOpen (Zu t.val)
  let R := fun t : Time b T => ZeroTraceClass.toSobolev p D.isOpen (Zv t.val)
  have hL : ∀ᵐ t ∂m, ((L t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => u (x,t.val) :=
    (ae_timeMeasure_iff.mpr hZu).mono fun _ ht => ht.1
  have hR : ∀ᵐ t ∂m, ((R t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => v (x,t.val) :=
    (ae_timeMeasure_iff.mpr hZv).mono fun _ ht => ht.1
  have hGu : ∀ᵐ t ∂m, ((L t).val.snd : Space n → HilbertVec n) =ᵐ[μ] fun x => Gu (x,t.val) :=
    (ae_timeMeasure_iff.mpr hZu).mono fun _ ht => ht.2
  have hGv : ∀ᵐ t ∂m, ((R t).val.snd : Space n → HilbertVec n) =ᵐ[μ] fun x => Gv (x,t.val) :=
    (ae_timeMeasure_iff.mpr hZv).mono fun _ ht => ht.2
  have hmu : AEStronglyMeasurable u (cylinderMeasure D.carrier b T) :=
    (carrier_slab_measure _ _ _).symm ▸ hu.1.1.rawEnergy.1
  have hmv : AEStronglyMeasurable v (cylinderMeasure D.carrier b T) :=
    (carrier_slab_measure _ _ _).symm ▸ hv.1.1.rawEnergy.1
  obtain ⟨_, _, hdi⟩ := carrier_slice_dual p D
    (carrier_flux_memLp p (ν := ν) (Λ := Λ) D hu.1 hu.2.1)
    ((carrier_slab_measure _ _ _).symm ▸ hu.1.1.source_memLp)
  obtain ⟨_, _, hei⟩ := carrier_slice_dual p D
    (carrier_flux_memLp p (ν := ν) (Λ := Λ) D hv.1 hv.2.1)
    ((carrier_slab_measure _ _ _).symm ▸ hv.1.1.source_memLp)
  have hdi' : ∀ᵐ t ∂m, ∀ w' : MixedGraph p D.isOpen,
      Integrable (fun x => f (x,t.val) * w'.val.snd x -
        inner ℝ (A (x,t.val) (Gu (x,t.val))) (w'.val.fst.val.snd x)) μ :=
    hdi.mono fun _ ht w' => (ht w').2.1.sub (ht w').1
  have hei' : ∀ᵐ t ∂m, ∀ w' : MixedGraph p D.isOpen,
      Integrable (fun x => g (x,t.val) * w'.val.snd x -
        inner ℝ (A (x,t.val) (Gv (x,t.val))) (w'.val.fst.val.snd x)) μ :=
    hei.mono fun _ ht w' => (ht w').2.1.sub (ht w').1
  have hzero : ∀ᵐ z ∂cylinderMeasure D.carrier b T, A z 0 = 0 := by
    rw [carrier_slab_measure]
    exact ae_mono Measure.restrict_le_self (ae_flux_zero p (ν := ν) (Λ := Λ) A)
  have hzeroSec : ∀ᵐ t ∂m, ∀ w' : MixedGraph p D.isOpen,
      (fun x => (0 : ℝ) * w'.val.snd x - inner ℝ (A (x,t.val) 0) (w'.val.fst.val.snd x)) =ᵐ[μ] 0 := by
    filter_upwards [ae_timeMeasure_iff.mpr (ae_spatial_sections hzero)] with t ht w'
    filter_upwards [ht] with x hx
    simp [hx]
  have hCval : ∀ᵐ t ∂m, ∀ w' : MixedGraph p D.isOpen,
      (0 : ℝ) = ∫ x in D.carrier, (0 : ℝ) * w'.val.snd x -
        inner ℝ (A (x,t.val) 0) (w'.val.fst.val.snd x) :=
    hzeroSec.mono fun _ ht w' => by rw [integral_congr_ae (ht w')]; simp
  have hCi : ∀ᵐ t ∂m, ∀ w' : MixedGraph p D.isOpen,
      Integrable (fun x => (0 : ℝ) * w'.val.snd x -
        inner ℝ (A (x,t.val) 0) (w'.val.fst.val.snd x)) μ :=
    hzeroSec.mono fun _ ht w' => (integrable_zero _ _ _).congr (ht w').symm
  have hinitUV : (P (initialTime hT) : Space n → ℝ) ≤ᵐ[μ] V (initialTime hT) := by
    change P (initialTime hT) = 0 at hP₀
    change V (initialTime hT) = 0 at hV₀
    rw [hP₀, hV₀]
  have hinit₀ : (C₀ (initialTime hT) : Space n → ℝ) ≤ᵐ[μ] P (initialTime hT) := by
    change P (initialTime hT) = 0 at hP₀
    rw [hP₀]
    filter_upwards [hC₀ (initialTime hT), Lp.coeFn_zero ℝ 2 μ] with x hx hz
    exact hx.trans hz.symm |>.le
  have hinitₐ : (V (initialTime hT) : Space n → ℝ) ≤ᵐ[μ] Cₐ (initialTime hT) := by
    change V (initialTime hT) = 0 at hV₀
    rw [hV₀]
    filter_upwards [hCₐ (initialTime hT), Lp.coeFn_zero ℝ 2 μ] with x hx hz
    exact hz.trans_le (ha.trans_eq hx.symm)
  have hsplus : ∀ᵐ t ∂m, sourceMixedInclusion p D.isOpen (s t) =
      Lp.posPart ((C₀ - P) (Time.toClosed t)) := by
    filter_upwards [hspos] with t ht
    apply Lp.ext
    have hsub := (Lp.coeFn_sub (C₀ (Time.toClosed t)) (P (Time.toClosed t))).trans
      ((hC₀ (Time.toClosed t)).sub (EventuallyEq.rfl))
    exact ht.trans ((Lp.coeFn_posPart _).trans (hsub.fun_comp (fun y : ℝ => max y 0))).symm
  have hrplus : ∀ᵐ t ∂m, sourceMixedInclusion p D.isOpen (r t) =
      Lp.posPart ((V - Cₐ) (Time.toClosed t)) := by
    filter_upwards [hrpos] with t ht
    apply Lp.ext
    have hsub := (Lp.coeFn_sub (V (Time.toClosed t)) (Cₐ (Time.toClosed t))).trans
      (EventuallyEq.rfl.sub (hCₐ (Time.toClosed t)))
    exact ht.trans ((Lp.coeFn_posPart _).trans (hsub.fun_comp (fun y : ℝ => max y 0))).symm
  have h0 : MemLp (0 : Time b T → StrongDual ℝ (MixedGraph p D.isOpen)) p.dual.q m := memLp_const _
  have hlower' := penalty_order_from_balance hn p hp (ν := ν) (Λ := Λ) A D hT
    (fun _ => 0) u (fun _ => 0) f (fun _ => 0) Gu C₀ P
    (ae_of_all _ fun t => (hC₀ (Time.toClosed t)).symm) hP aestronglyMeasurable_const hmu
    (fun _ => S₀) L (ae_of_all _ fun _ => hS₀v) hL (ae_of_all _ fun _ => hS₀g) hGu
    0 d h0 hd hC₀d ⟨hdP⟩ s hs hsplus hinit₀
    (by
      filter_upwards [hCval, hdval, hCi, hdi'] with t hc hdt hci hit
      exact penalty_order_sub_balance (s t) (hc (s t)) (hdt (s t)) (hci (s t)) (hit (s t)))
    (fun z _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  have hupper' := penalty_order_from_balance hn p hp (ν := ν) (Λ := Λ) A D hT
    v (fun _ => a) g (fun _ => 0) Gv (fun _ => 0) V Cₐ hV
    (ae_of_all _ fun t => (hCₐ (Time.toClosed t)).symm) hmv aestronglyMeasurable_const
    R (fun _ => Sₐ) hR (ae_of_all _ fun _ => hSₐv) hGv (ae_of_all _ fun _ => hSₐg)
    e 0 he h0 ⟨heV⟩ hCₐd r hr hrplus hinitₐ
    (by
      filter_upwards [heval, hCval, hei', hCi] with t het hc hit hci
      exact penalty_order_sub_balance (r t) (het (r t)) (hc (r t)) (hit (r t)) (hci (r t)))
    (by
      intro z hz
      have hz' : ψ.function z ≤ max (v z) 0 := (hψa z).trans (hz.le.trans (le_max_left _ _))
      exact (mul_eq_zero_of_right _ (max_eq_right (sub_nonpos.mpr hz'))).le)
  have hordered := penalty_order_from_balance hn p hp (ν := ν) (Λ := Λ) A D hT
    u v f g Gu Gv P V hP hV hmu hmv L R hL hR hGu hGv
    d e hd he ⟨hdP⟩ ⟨heV⟩ w hw hwpos hinitUV
    (by
      filter_upwards [hdval, heval, hdi', hei'] with t hdt het hdit heit
      exact penalty_order_sub_balance (w t) (hdt (w t)) (het (w t)) (hdit (w t)) (heit (w t)))
    (by
      intro z hz
      have hkl : (k.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast Nat.le_succ k.val
      exact (mul_le_mul_of_nonneg_left
        (max_le_max (sub_le_sub_left (max_le_max hz.le le_rfl) _) le_rfl) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hkl (le_max_right _ _)))
  rw [← carrier_slab_measure]
  filter_upwards [hlower', hordered, hupper'] with z hz₀ hzuv hza
  refine ⟨hz₀, hzuv, hza, ?_⟩
  simp only [clippedSource, penaltySource, max_eq_left hz₀]

end Showalter

section Continuation

open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)
open Equation.LocalEnergy.Weak.Trace (restrictPath)
open Equation.Internal.LocalEnergy.Weak.Trace
  (quasiMeasurePreserving_timeWindowInclusion)
open Coefficient (smoothTestOfSubset integral_weakIntegrand_of_subset integral_source_of_subset)
open Equation.Internal.LocalEnergy.Weak (ae_spatial_sections)

private theorem penalty_slab_subset_local {n : ℕ} (D : ReferenceDomain n)
    {b S T : ℝ} (hST : S ≤ T) :
    spaceTimeCylinder D.carrier b S ⊆ spaceTimeCylinder D.carrier b T :=
  Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hST)

/-- A larger upper time contains the smaller slab. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_slab_subset {n : ℕ} (D : ReferenceDomain n)
    {b S T : ℝ} (hST : S ≤ T) :
    spaceTimeCylinder D.carrier b S ⊆ spaceTimeCylinder D.carrier b T :=
  penalty_slab_subset_local D hST

private theorem penalty_slab_cover_local {n : ℕ} (D : ReferenceDomain n) (b : ℝ) :
    (⋃ j : ℕ, spaceTimeCylinder D.carrier b (b + (j : ℝ) + 1)) = continuation D b := by
  ext z
  constructor
  · intro hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact ⟨hj.1, hj.2.1⟩
  · intro hz
    obtain ⟨j, hj⟩ := exists_nat_gt (z.2 - b)
    exact mem_iUnion.mpr ⟨j, hz.1, hz.2, by linarith⟩

/-- The increasing finite slabs cover the continuation. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_slab_cover
    {n : ℕ} (D : ReferenceDomain n) (b : ℝ) :
    (⋃ j : ℕ, spaceTimeCylinder D.carrier b (b + (j : ℝ) + 1)) = continuation D b :=
  penalty_slab_cover_local D b

private theorem penalty_weak_congr_local {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)}
    {u v f g : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (h : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G f)
    (hu : u =ᵐ[volume.restrict U] v) (hG : G =ᵐ[volume.restrict U] H)
    (hf : f =ᵐ[volume.restrict U] g) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U v H g := by
  have he := h.1.rawEnergy
  have hraw : HasEnergyOnOpen p U v H := by
    refine ⟨he.1.congr hu, he.2.1.congr hG, ?_⟩
    intro E hE hc b T hT hsub
    have hm : Equation.LocalEnergy.Weak.cylinderMeasure E b T ≤ volume.restrict U := by
      rw [carrier_slab_measure]
      exact Measure.restrict_mono_set _ ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hsub)
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (he.2.2 E hE hc b T hT hsub) (ae_mono hm hu) (ae_mono hm hG)
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) h.1.isOpen hraw
    (h.1.source_memLp.ae_eq hf), fun φ => ?_⟩
  calc
    _ = ∫ z in U, Coefficient.weakIntegrand A u G φ.val z := by
      apply integral_congr_ae
      filter_upwards [hu, hG] with z hz hgz
      simp only [Coefficient.weakIntegrand, hz, hgz]
    _ = ∫ z in U, f z * φ.val z := h.2 φ
    _ = _ := integral_congr_ae (hf.mono fun z hz => congrArg (· * φ.val z) hz)

/-- Transfer the weak equation across almost-everywhere equal representatives. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_weak_congr {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)}
    {u v f g : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (h : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G f)
    (hu : u =ᵐ[volume.restrict U] v) (hG : G =ᵐ[volume.restrict U] H)
    (hf : f =ᵐ[volume.restrict U] g) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U v H g :=
  penalty_weak_congr_local (ν := ν) (Λ := Λ) h hu hG hf

private theorem penalty_path_restrict {n : ℕ} {D : Set (Space n)}
    {b S T : ℝ} (hST : S ≤ T) {u : Space n × ℝ → ℝ} {P : HPath D b T}
    (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t)) :
    ∀ᵐ t ∂timeMeasure b S, IsIdentifiedSlice u (restrictPath P le_rfl hST) (Time.toClosed t) :=
  (quasiMeasurePreserving_timeWindowInclusion (b := b) le_rfl hST).ae hP

private theorem penalty_slab_restrict_local {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {D : ReferenceDomain n} {b S T : ℝ} {hbT : b < T} (hbS : b < S) (hST : S ≤ T)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : HasZeroSlabSolution p A D hbT u G f) :
    HasZeroSlabSolution p A D hbS u G f := by
  obtain ⟨he, htrace, P, hP₀, hP⟩ := h
  exact ⟨he.restrict (D.isOpen.prod isOpen_Ioo) (penalty_slab_subset_local D hST),
    htrace.restrict (Ioo_subset_Ioo_right hST), restrictPath P le_rfl hST,
    hP₀.restrict hbS.le hST, penalty_path_restrict hST hP⟩

/-- Restrict a zero-data penalty solution to a shorter slab. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_slab_restrict
    {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {D : ReferenceDomain n} {b S T : ℝ} {hbT : b < T} (hbS : b < S) (hST : S ≤ T)
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : HasZeroSlabSolution p A D hbT u G f) :
    HasZeroSlabSolution p A D hbS u G f :=
  penalty_slab_restrict_local hbS hST h

private theorem penalty_slab_sections_local {n : ℕ} {D : Set (Space n)} {b T : ℝ}
    {E : Type*} {u v : Space n × ℝ → E}
    (h : u =ᵐ[volume.restrict (spaceTimeCylinder D b T)] v) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => u (x,t)) =ᵐ[spatialMeasure D] fun x => v (x,t) := by
  rw [← carrier_slab_measure] at h
  exact ae_spatial_sections h

/-- Almost-everywhere equality on a slab gives equality of almost every spatial slice. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_slab_sections
    {n : ℕ} {D : Set (Space n)} {b T : ℝ}
    {E : Type*} {u v : Space n × ℝ → E}
    (h : u =ᵐ[volume.restrict (spaceTimeCylinder D b T)] v) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => u (x,t)) =ᵐ[spatialMeasure D] fun x => v (x,t) :=
  penalty_slab_sections_local h

private theorem penalty_slab_congr_local {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : ReferenceDomain n} {b T : ℝ} {hT : b < T}
    {u v f g : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (h : HasZeroSlabSolution p A D hT u G f)
    (hu : u =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] v)
    (hG : G =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] H)
    (hf : f =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] g) :
    HasZeroSlabSolution p A D hT v H g := by
  obtain ⟨he, ⟨w, hw, hwrep⟩, P, hP₀, hP⟩ := h
  have hv := penalty_slab_sections_local hu
  have hH := penalty_slab_sections_local hG
  refine ⟨penalty_weak_congr_local (ν := ν) (Λ := Λ) he hu hG hf, ⟨w, hw, ?_⟩, P, hP₀, ?_⟩
  · filter_upwards [hwrep, hv, hH] with t ht htV htH
    exact ⟨ht.1.trans htV, ht.2.trans htH⟩
  · filter_upwards [hP, ae_timeMeasure_iff.mpr hv] with t ht htV
    exact htV.symm.trans ht

/-- Transfer a zero-data slab solution across almost-everywhere equality. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_slab_congr {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : ReferenceDomain n} {b T : ℝ} {hT : b < T}
    {u v f g : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (h : HasZeroSlabSolution p A D hT u G f)
    (hu : u =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] v)
    (hG : G =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] H)
    (hf : f =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] g) :
    HasZeroSlabSolution p A D hT v H g :=
  penalty_slab_congr_local (ν := ν) (Λ := Λ) h hu hG hf

/-- Select on a countable cover whose representatives agree on the overlaps. -/
private theorem penalty_glue_local {X E : Type*} [MeasurableSpace X] [Zero E]
    (μ : Measure X) (C : ℕ → Set X) (hC : ∀ j, MeasurableSet (C j))
    (F : ℕ → X → E)
    (hcompat : ∀ i j, F i =ᵐ[μ.restrict (C i ∩ C j)] F j) :
    ∃ V : X → E, ∀ j, V =ᵐ[μ.restrict (C j)] F j := by
  classical
  let V (x : X) := if hx : ∃ i, x ∈ C i then F hx.choose x else 0
  refine ⟨V, fun j => ?_⟩
  have hh : ∀ᵐ x ∂μ, ∀ i, x ∈ C j ∩ C i → F j x = F i x :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' ((hC j).inter (hC i))).mp (hcompat j i)
  apply (ae_restrict_iff' (hC j)).mpr
  filter_upwards [hh] with x hx hxj
  have hi : ∃ i, x ∈ C i := ⟨j, hxj⟩
  exact (dif_pos hi).trans (hx hi.choose ⟨hxj, hi.choose_spec⟩).symm

/-- Glue representatives that agree almost everywhere on the overlaps. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_glue {X E : Type*} [MeasurableSpace X] [Zero E]
    (μ : Measure X) (C : ℕ → Set X) (hC : ∀ j, MeasurableSet (C j))
    (F : ℕ → X → E)
    (hcompat : ∀ i j, F i =ᵐ[μ.restrict (C i ∩ C j)] F j) :
    ∃ V : X → E, ∀ j, V =ᵐ[μ.restrict (C j)] F j :=
  penalty_glue_local μ C hC F hcompat

/-- Compact test supports and compact interior cylinders fit in finite horizons. -/
private theorem penalty_homogeneous_ray_local {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] (D : ReferenceDomain n) (b : ℝ)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : ∀ T, b < T → _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation D b) u G := by
  have htop (j : ℕ) : b < b + (j : ℝ) + 1 := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hraw : HasEnergyOnOpen p (continuation D b) u G := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← penalty_slab_cover_local D b, aestronglyMeasurable_iUnion_iff]
      exact fun j => (h _ (htop j)).1.rawEnergy.1
    · rw [← penalty_slab_cover_local D b, aestronglyMeasurable_iUnion_iff]
      exact fun j => (h _ (htop j)).1.rawEnergy.2.1
    · intro E hE hc s t hst hsub
      let T := max b t + 1
      have hbT : b < T := (le_max_left b t).trans_lt (lt_add_one _)
      have htT : t < T := (le_max_right b t).trans_lt (lt_add_one _)
      exact (h T hbT).1.rawEnergy.2.2 E hE hc s t hst
        (fun z hz => ⟨(hsub hz).1, (hsub hz).2, hz.2.2.trans_lt htT⟩)
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ)
    (isOpen_continuation D b) hraw MemLp.zero, fun φ => ?_⟩
  obtain ⟨M, hM⟩ := (φ.property.2.1.isCompact.image continuous_snd).bddAbove
  let T := max b M + 1
  have hbT : b < T := (le_max_left b M).trans_lt (lt_add_one _)
  have hMT : M < T := (le_max_right b M).trans_lt (lt_add_one _)
  let φ' : Analysis.smoothTestSubmodule (spaceTimeCylinder D.carrier b T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, fun z hz => ⟨(φ.property.2.2 hz).1,
      (φ.property.2.2 hz).2, (hM ⟨z, hz, rfl⟩).trans_lt hMT⟩⟩
  have hsub : spaceTimeCylinder D.carrier b T ⊆ continuation D b :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  have he : smoothTestOfSubset hsub φ' = φ := Subtype.ext rfl
  rw [← he, ← integral_weakIntegrand_of_subset hsub, ← integral_source_of_subset hsub]
  exact (h T hbT).2 φ'

/-- Assemble homogeneous finite-slab solutions on the continuation. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_homogeneous_ray {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] (D : ReferenceDomain n) (b : ℝ)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : ∀ T, b < T → _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation D b) u G :=
  penalty_homogeneous_ray_local (ν := ν) (Λ := Λ) D b h

private theorem penalty_measure_support {n : ℕ} (Q : ReferenceCylinder n)
    {f ψ : Space n × ℝ → ℝ} (hf : ∀ z ∉ tsupport ψ, f z = 0) :
    (penaltyMeasure Q f).support ⊆ Subtype.val ⁻¹' tsupport ψ := by
  let S : Set (continuation Q.domain Q.bottom) := Subtype.val ⁻¹' tsupport ψ
  have hS : IsClosed S := isClosed_closure.preimage continuous_subtype_val
  apply Measure.support_subset_of_isClosed hS
  let μ : Measure (continuation Q.domain Q.bottom) := volume.comap Subtype.val
  change (μ.withDensity fun z => ENNReal.ofReal (f z.val)) Sᶜ = 0
  rw [withDensity_apply _ hS.measurableSet.compl]
  calc
    _ = ∫⁻ _ in Sᶜ, (0 : ℝ≥0∞) ∂μ := by
      apply setLIntegral_congr_fun hS.measurableSet.compl
      intro z hz
      simp only [hf z.val hz, ENNReal.ofReal_zero]
    _ = 0 := lintegral_zero

private theorem penalty_path_zero_at_local {n : ℕ} {D : Set (Space n)} {b τ T : ℝ}
    {u : Space n × ℝ → ℝ} (hbτ : b < τ) (hτT : τ ≤ T) (P : HPath D b T)
    (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t))
    (hu : u =ᵐ[volume.restrict (spaceTimeCylinder D b τ)] 0) :
    P ⟨τ, hbτ.le, hτT⟩ = 0 := by
  have hmatch := penalty_path_restrict hτT hP
  have hz := ae_timeMeasure_iff.mpr (penalty_slab_sections_local hu)
  have hp : restrictPath P le_rfl hτT = (0 : HPath D b τ) := by
    apply FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbτ
    filter_upwards [hmatch, hz] with t ht ht0
    exact Lp.ext (ht.symm.trans (ht0.trans (Lp.coeFn_zero _ _ _).symm))
  exact congrArg (fun V : HPath D b τ => V ⟨τ, hbτ.le, le_rfl⟩) hp

/-- A path representing zero on the initial slab vanishes at its upper time. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_path_zero_at
    {n : ℕ} {D : Set (Space n)} {b τ T : ℝ}
    {u : Space n × ℝ → ℝ} (hbτ : b < τ) (hτT : τ ≤ T) (P : HPath D b T)
    (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t))
    (hu : u =ᵐ[volume.restrict (spaceTimeCylinder D b τ)] 0) :
    P ⟨τ, hbτ.le, hτT⟩ = 0 :=
  penalty_path_zero_at_local hbτ hτT P hP hu

/-- Finite-slab uniqueness identifies the values, and weak gradient uniqueness
identifies the gradients on the same overlaps. -/
private theorem penalty_glue_slabs {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] (D : ReferenceDomain n) (b : ℝ)
    (g : (Space n × ℝ) → ℝ → ℝ) (hg : ∀ z, Antitone (g z))
    (hfind : ∀ (T : ℝ) (hT : b < T), ∃ (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n),
      HasZeroSlabSolution p A D hT u G (fun z => g z (u z)) ∧
        ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier b T), 0 ≤ u z) :
    ∃ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      (∀ z, 0 ≤ u z) ∧ ∀ (T : ℝ) (hT : b < T),
        HasZeroSlabSolution p A D hT u G (fun z => g z (u z)) := by
  classical
  choose v F hsol hnonneg using hfind
  let C := spaceTimeCylinder D.carrier b
  have hmatch {S T : ℝ} (hS : b < S) (hT : b < T) (hST : S ≤ T) :
      v T hT =ᵐ[volume.restrict (C S)] v S hS ∧
        F T hT =ᵐ[volume.restrict (C S)] F S hS := by
    have hshort := penalty_slab_restrict_local hS hST (hsol T hT)
    have hu := zero_slab_reaction_unique_local p (ν := ν) (Λ := Λ) A D hS g hg (hsol S hS) hshort
    have he := penalty_weak_congr_local (ν := ν) (Λ := Λ) hshort.1 hu
      (Filter.EventuallyEq.rfl : F T hT =ᵐ[volume.restrict (C S)] F T hT)
      (hu.mono fun z hz => congrArg (g z) hz)
    exact ⟨hu, he.1.gradient_ae_eq (hsol S hS).1.1.coherent⟩
  let top (j : ℕ) := b + (j : ℝ) + 1
  have htop (j : ℕ) : b < top j := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp [top]
    linarith
  have hcompat (i j : ℕ) :
      v (top i) (htop i) =ᵐ[volume.restrict (C (top i) ∩ C (top j))] v (top j) (htop j) ∧
      F (top i) (htop i) =ᵐ[volume.restrict (C (top i) ∩ C (top j))] F (top j) (htop j) := by
    rcases le_total (top i) (top j) with hij | hji
    · have he := hmatch (htop i) (htop j) hij
      have hm := Measure.restrict_mono_set volume (inter_subset_left :
        C (top i) ∩ C (top j) ⊆ C (top i))
      exact ⟨ae_mono hm he.1.symm, ae_mono hm he.2.symm⟩
    · have he := hmatch (htop j) (htop i) hji
      have hm := Measure.restrict_mono_set volume (inter_subset_right :
        C (top i) ∩ C (top j) ⊆ C (top j))
      exact ⟨ae_mono hm he.1, ae_mono hm he.2⟩
  have hC (j : ℕ) : MeasurableSet (C (top j)) :=
    D.isOpen.measurableSet.prod measurableSet_Ioo
  obtain ⟨w, hw⟩ := penalty_glue_local volume (fun j => C (top j)) hC
    (fun j => v (top j) (htop j)) (fun i j => (hcompat i j).1)
  obtain ⟨G, hG⟩ := penalty_glue_local volume (fun j => C (top j)) hC
    (fun j => F (top j) (htop j)) (fun i j => (hcompat i j).2)
  -- Each slab is nonnegative a.e., so this selects a nonnegative representative.
  let u := fun z => max (w z) 0
  refine ⟨u, G, fun _ => le_max_right _ _, fun T hT => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (T - b)
  have hTj : T ≤ top j := by dsimp [top]; linarith
  have hm := Measure.restrict_mono_set volume (penalty_slab_subset_local D (b := b) hTj)
  have he := hmatch hT (htop j) hTj
  have hu : v T hT =ᵐ[volume.restrict (C T)] u := by
    filter_upwards [he.1.symm.trans (Filter.EventuallyEq.symm (ae_mono hm (hw j))), hnonneg T hT] with z hz hp
    change v T hT z = max (w z) 0
    rw [← hz, max_eq_left hp]
  exact penalty_slab_congr_local (ν := ν) (Λ := Λ) (hsol T hT) hu
    (he.2.symm.trans (Filter.EventuallyEq.symm (ae_mono hm (hG j))))
    (hu.mono fun z hz => congrArg (g z) hz)

private theorem penalty_slab_zero_local {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : ReferenceDomain n} {b T : ℝ} {hT : b < T}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : HasZeroSlabSolution p A D hT u G f)
    (hf : f =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] 0) :
    u =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] 0 := by
  have hzero : HasZeroSlabSolution p A D hT 0 0 0 := by
    refine ⟨weak_zero_solution_local p (ν := ν) (Λ := Λ) A
      (D.isOpen.prod isOpen_Ioo), ?_, 0, ?_, ?_⟩
    · refine ⟨0, MemLp.zero, Eventually.of_forall fun _ => ?_⟩
      exact ⟨Lp.coeFn_zero _ _ _, Lp.coeFn_zero _ _ _⟩
    · rfl
    · exact Eventually.of_forall fun _ => (Lp.coeFn_zero ℝ 2 (spatialMeasure D.carrier)).symm
  have hu : HasZeroSlabSolution p A D hT u G 0 :=
    ⟨penalty_weak_congr_local (ν := ν) (Λ := Λ) h.1 .rfl .rfl hf, h.2⟩
  exact zero_slab_reaction_unique_local p (ν := ν) (Λ := Λ) A D hT
    (fun _ _ => 0) (fun _ _ _ _ => le_rfl) hzero hu

/-- A zero-data slab solution with zero source vanishes almost everywhere. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_slab_zero {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : ReferenceDomain n} {b T : ℝ} {hT : b < T}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : HasZeroSlabSolution p A D hT u G f)
    (hf : f =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] 0) :
    u =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] 0 :=
  penalty_slab_zero_local (ν := ν) (Λ := Λ) h hf

/-- The compatible finite-horizon penalizations give one solution and gradient on the
continuation. The initial source-free interval retains its closed zero endpoint. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyContinuation {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) : ∃ u : Space n × ℝ → ℝ, ∃ G : Space n × ℝ → HilbertVec n, HasPenaltyRay p A Q ψ k u G ∧ (∀ v, (∃ H, HasPenaltyRay p A Q ψ k v H) → v =ᵐ[volume.restrict (continuation Q.domain Q.bottom)] u) ∧ (∀ᵐ z ∂volume.restrict (continuation Q.domain Q.bottom), 0 ≤ penaltySource k ψ.function u z ∧ penaltySource k ψ.function u z ≤ (k.val : ℝ) * ψ.function z ∧ (k.val : ℝ) * ψ.function z ≤ (k.val : ℝ) * a) ∧ (penaltyMeasure Q (penaltySource k ψ.function u)).support ⊆ Subtype.val ⁻¹' tsupport ψ.function ∧ (∀ (τ : ℝ) (hbτ : Q.bottom < τ), (∀ z ∈ tsupport ψ.function, τ ≤ z.2) → (∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom τ), u z = 0) ∧ ∀ (T : ℝ) (hτT : τ ≤ T), ∃ P : HPath Q.domain.carrier Q.bottom T, (∀ᵐ t ∂timeMeasure Q.bottom T, IsIdentifiedSlice u P (Time.toClosed t)) ∧ P ⟨τ, hbτ.le, hτT⟩ = 0) ∧ (∀ τ : ℝ, Q.bottom ≤ τ → (∀ z ∈ tsupport ψ.function, z.2 < τ) → _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation Q.domain τ) u G) := by
  let l : PositiveIndex := ⟨k.val + 1, Nat.succ_pos k.val⟩
  let g : (Space n × ℝ) → ℝ → ℝ := fun z r => clippedSource k ψ.function (fun _ => r) z
  have hg (z : Space n × ℝ) : Antitone (g z) :=
    ((penaltyClippedReaction Q a ha ψ hψ hψa hψQ k).2 z).2.1
  obtain ⟨u, G, hu₀, hslab⟩ := penalty_glue_slabs p (ν := ν) (Λ := Λ) A
    Q.domain Q.bottom g hg (fun T hT => by
      obtain ⟨u, ⟨Gu, hu⟩, _⟩ := penaltyBoundedReaction hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k T hT
      obtain ⟨v, ⟨Gv, hv⟩, _⟩ := penaltyBoundedReaction hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ l T hT
      have horder := penaltyOrder hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k T hT u v Gu Gv hu hv
      exact ⟨u, Gu, hu, horder.mono fun _ hz => hz.1⟩)
  let f := penaltySource k ψ.function u
  have hsource : (fun z => g z (u z)) = f := by
    funext z
    simp only [g, f, clippedSource, penaltySource, max_eq_left (hu₀ z)]
  have hray : HasPenaltyRay p A Q ψ k u G := by
    apply (penaltyEquation p A Q ψ k u G).2
    intro T hT
    have hs := hslab T hT
    rw [hsource] at hs
    exact hs
  have hf0 (z : Space n × ℝ) (hz : z ∉ tsupport ψ.function) : f z = 0 := by
    rw [show f z = (k.val : ℝ) * max (ψ.function z - u z) 0 from rfl,
      image_eq_zero_of_notMem_tsupport hz]
    simp only [zero_sub, max_eq_right (neg_nonpos.mpr (hu₀ z)), mul_zero]
  refine ⟨u, G, hray, ?_, ?_, penalty_measure_support Q hf0, ?_, ?_⟩
  · intro v ⟨H, hv⟩
    change ∀ᵐ z ∂volume.restrict (continuation Q.domain Q.bottom), v z = u z
    rw [← penalty_slab_cover_local Q.domain Q.bottom, ae_restrict_iUnion_iff]
    intro j
    let T := Q.bottom + (j : ℝ) + 1
    have hT : Q.bottom < T := by
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      dsimp [T]
      linarith
    let r : (Space n × ℝ) → ℝ → ℝ := fun z s => (k.val : ℝ) * max (ψ.function z - s) 0
    have hr : ∀ z, Antitone (r z) := fun z _ _ hst =>
      mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hst (ψ.function z)) le_rfl)
        (Nat.cast_nonneg _)
    exact zero_slab_reaction_unique_local p (ν := ν) (Λ := Λ) A Q.domain hT r hr
      (hray T hT) (hv T hT)
  · refine Eventually.of_forall fun z => ⟨?_, ?_, ?_⟩
    · exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_left
        (max_le (sub_le_self _ (hu₀ z)) (ψ.nonneg z)) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hψa z) (Nat.cast_nonneg _)
  · intro τ hbτ hτ
    have hz : f =ᵐ[volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom τ)] 0 :=
      (ae_restrict_iff' (Q.domain.isOpen.prod isOpen_Ioo).measurableSet).mpr
        (Eventually.of_forall fun z hz => hf0 z fun hm => (not_lt_of_ge (hτ z hm)) hz.2.2)
    have hu := penalty_slab_zero_local (ν := ν) (Λ := Λ) (hray τ hbτ) hz
    refine ⟨hu, fun T hτT => ?_⟩
    obtain ⟨P, _, hP⟩ := (hray T (hbτ.trans_le hτT)).2.2
    exact ⟨P, hP, penalty_path_zero_at_local hbτ hτT P hP hu⟩
  · intro τ hbτ hτ
    apply penalty_homogeneous_ray_local (ν := ν) (Λ := Λ) Q.domain τ
    intro T hT
    have hw := (hray T (hbτ.trans_lt hT)).1.restrict (Q.domain.isOpen.prod isOpen_Ioo)
      (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left hbτ))
    apply penalty_weak_congr_local (ν := ν) (Λ := Λ) hw .rfl .rfl
    exact (ae_restrict_iff' (Q.domain.isOpen.prod isOpen_Ioo).measurableSet).mpr
      (Eventually.of_forall fun z hz => hf0 z fun hm => (lt_asymm (hτ z hm)) hz.2.1)

open FunctionSpaces.Internal (sourceMixedInclusion sourceMixedInclusion_injective
  sourceMixedInclusion_dense)
open Equation.LocalEnergy.Weak (cylinderMeasure)

private theorem penalty_ray_source_bounds {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (k : PositiveIndex) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : HasPenaltyRay p A Q ψ k u G) :
    ∀ᵐ z ∂volume.restrict (continuation Q.domain Q.bottom),
      0 ≤ penaltySource k ψ.function u z ∧
        penaltySource k ψ.function u z ≤ (k.val : ℝ) * ψ.function z := by
  obtain ⟨v, _, _, huniq, hb, _⟩ :=
    penaltyContinuation hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k
  filter_upwards [huniq u ⟨G, hu⟩, hb] with z hz hbound
  have h : 0 ≤ penaltySource k ψ.function v z ∧
      penaltySource k ψ.function v z ≤ (k.val : ℝ) * ψ.function z :=
    ⟨hbound.1, hbound.2.1⟩
  simpa only [penaltySource, hz] using h

private theorem penalty_ray_slab_bounds_local {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (k : PositiveIndex) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {T : ℝ} (hT : Q.bottom < T)
    (hu : HasZeroSlabSolution p A Q.domain hT u G (penaltySource k ψ.function u))
    (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T),
      penaltySource k ψ.function u z ≤ (k.val : ℝ) * ψ.function z) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), 0 ≤ u z ∧ u z ≤ a := by
  have hk : (0 : ℝ) < k.val := by exact_mod_cast k.property
  have hclip : penaltySource k ψ.function u =ᵐ[volume.restrict
      (spaceTimeCylinder Q.domain.carrier Q.bottom T)] clippedSource k ψ.function u := by
    filter_upwards [hf] with z hz
    have hz' : max (ψ.function z - u z) 0 ≤ ψ.function z := le_of_mul_le_mul_left hz hk
    have hdiff : ψ.function z - u z ≤ ψ.function z := (le_max_left _ _).trans hz'
    have hu₀ : 0 ≤ u z := by linarith only [hdiff]
    simp only [penaltySource, clippedSource, max_eq_left hu₀]
  have hu' := penalty_slab_congr_local (ν := ν) (Λ := Λ) hu .rfl .rfl hclip
  let l : PositiveIndex := ⟨k.val + 1, Nat.succ_pos k.val⟩
  obtain ⟨v, ⟨J, hv⟩, _⟩ :=
    penaltyBoundedReaction hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ l T hT
  exact (penaltyOrder hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k T hT u v G J hu' hv).mono
    fun _ hz => ⟨hz.1, hz.2.1.trans hz.2.2.1⟩

/-- Bound the penalty on a finite slab using the pointwise source bound. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_ray_slab_bounds
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (k : PositiveIndex) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {T : ℝ} (hT : Q.bottom < T)
    (hu : HasZeroSlabSolution p A Q.domain hT u G (penaltySource k ψ.function u))
    (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T),
      penaltySource k ψ.function u z ≤ (k.val : ℝ) * ψ.function z) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), 0 ≤ u z ∧ u z ≤ a :=
  penalty_ray_slab_bounds_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hT hu hf

/-- Bounded-source interior continuity on every finite horizon of the penalty ray. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyForcedInterior {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (hu : HasPenaltyRay p A Q ψ k u G) (T : ℝ) (hT : Q.bottom < T) : ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), v z = u z) ∧ ContinuousOn v (spaceTimeCylinder Q.domain.carrier Q.bottom T) := by
  have hsub : spaceTimeCylinder Q.domain.carrier Q.bottom T ⊆ continuation Q.domain Q.bottom :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  have hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T),
      0 ≤ penaltySource k ψ.function u z ∧
        penaltySource k ψ.function u z ≤ (k.val : ℝ) * ψ.function z :=
    ae_mono (Measure.restrict_mono_set _ hsub)
      (penalty_ray_source_bounds hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hu)
  have hslab := hu T hT
  have hvalue := penalty_ray_slab_bounds_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hT hslab
    (hf.mono fun _ hz => hz.2)
  have hbounds : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T),
      |u z| ≤ a ∧ 0 ≤ penaltySource k ψ.function u z ∧
        penaltySource k ψ.function u z ≤ (k.val : ℝ) * a := by
    filter_upwards [hvalue, hf] with z hz hfz
    exact ⟨(abs_of_nonneg hz.1).trans_le hz.2, hfz.1,
      hfz.2.trans (mul_le_mul_of_nonneg_left (hψa z) (Nat.cast_nonneg _))⟩
  rcases (isWienerExponent_iff n p).mp hp with hs | hd
  · exact singularForcedInterior hn p hs ν Λ ν₁ A Q T hT u G _ a _ hbounds hslab.1
  · exact degenerateForcedInterior hn p hd ν Λ ν₁ A Q T hT u G _ a _ hbounds hslab.1

set_option maxHeartbeats 1500000 in
set_option linter.unusedVariables false in
/-- The finite-horizon energy estimate obtained by testing with the penalty path. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyFiniteEnergy {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (haPos : 0 < a) (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (hu : HasPenaltyRay p A Q ψ k u G) (T : ℝ) (hT : Q.bottom < T) (P : HPath Q.domain.carrier Q.bottom T) (hP : ∀ᵐ t ∂timeMeasure Q.bottom T, IsIdentifiedSlice u P (Time.toClosed t)) : (1 / 2 : ℝ) * ‖P (terminalTime hT)‖ ^ 2 + ν * gradientEnergy p (spaceTimeCylinder Q.domain.carrier Q.bottom T) G ≤ a * (∫ z in continuation Q.domain Q.bottom, penaltySource k ψ.function u z) := by
  let D := Q.domain
  let b := Q.bottom
  let U := spaceTimeCylinder D.carrier b T
  let m := timeMeasure b T
  let μ := spatialMeasure D.carrier
  let η := volume.restrict (Ioo b T)
  let Ω := continuation D b
  let f := penaltySource k ψ.function u
  let B (z : Space n × ℝ) := inner ℝ (A z (G z)) (G z)
  let L (z : Space n × ℝ) := f z * u z
  let j := sourceMixedInclusion p D.isOpen
  have hUΩ : U ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hfΩ := penalty_ray_source_bounds hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hu
  have hfU : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z ∧ f z ≤ (k.val : ℝ) * ψ.function z :=
    ae_mono (Measure.restrict_mono_set _ hUΩ) hfΩ
  have hslab := hu T hT
  have hvalue := penalty_ray_slab_bounds_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hT hslab
    (hfU.mono fun _ hz => hz.2)
  have hfmeas : AEStronglyMeasurable f (volume.restrict Ω) := by
    rw [show Ω = continuation D b from rfl, ← penalty_slab_cover_local D b,
      aestronglyMeasurable_iUnion_iff]
    intro i
    have hi : b < b + (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact (hu _ hi).1.1.source_memLp.aestronglyMeasurable
  have hfint : Integrable f (volume.restrict Ω) := by
    have hψint := (hψ.integrable_of_hasCompactSupport ψ.compactSupport :
      Integrable ψ.function volume).const_mul (k.val : ℝ)
    apply (hψint.mono_measure Measure.restrict_le_self).mono' hfmeas
    exact hfΩ.mono fun z hz => (Real.norm_of_nonneg hz.1).trans_le hz.2
  obtain ⟨P₀, hP₀, hP₀u⟩ := hslab.2.2
  have hstart : P (initialTime hT) = 0 := by
    have hEq : P = P₀ := FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT P P₀
      (by
        filter_upwards [hP, hP₀u] with t ht ht₀
        exact Lp.ext (ht.symm.trans ht₀))
    rw [hEq]
    exact hP₀
  have hPm := slab_pivot_memLp_top_local P
  obtain ⟨Z, hZ, hZP, hZG⟩ := mixed_profile_of_bounded_slices p D hslab.2.1 P.interior hPm hP
  obtain ⟨d, hd, hPd, hbal, _⟩ :=
    penaltyEnergyTestCarrier hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k T hT u G f
      (Or.inr rfl) hslab P hP
  have hZeq : (fun t => j (Z t)) =ᵐ[m] P.interior := hZP
  have hweak (w : MixedGraph p D.isOpen) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo b T) :
      (∫ t, inner ℝ (j (Z t)) (j w) * deriv φ t.val ∂m) =
        -(∫ t, d t w * φ t.val ∂m) := by
    calc
      _ = ∫ t, inner ℝ (P.interior t) (j w) * deriv φ t.val ∂m := by
        apply integral_congr_ae
        filter_upwards [hZP] with t ht
        rw [show j (Z t) = P.interior t from ht]
      _ = _ := hPd w φ hφ hcφ hsφ
  obtain ⟨V, ⟨hV, _, _, hE, _⟩, _⟩ :=
    FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path j
      (sourceMixedInclusion_injective p D.isOpen) (sourceMixedInclusion_dense p D.isOpen D.isBounded)
      hT p hZ hd (hPm.ae_eq hZeq.symm) hweak
  have hVP : V = P := FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT V P
    (hV.symm.trans hZeq)
  have henergy := hE (initialTime hT) (terminalTime hT) hT.le
  rw [hVP, hstart, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
    timeSliceMeasure_initialTime_terminalTime] at henergy
  have hmeasure : μ.prod η = volume.restrict U := carrier_slab_measure D.carrier b T
  have hG : MemLp G p.q (μ.prod η) :=
    carrier_gradient_memLp p (ν := ν) (Λ := Λ) D hslab.1 hslab.2.1
  have hflux := carrier_flux_memLp p (ν := ν) (Λ := Λ) D hslab.1 hslab.2.1
  have hBi : Integrable B (μ.prod η) := Analysis.Internal.integrable_dual_inner p hflux hG
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hfTop : MemLp f ∞ (μ.prod η) := hmeasure.symm ▸ hslab.1.1.source_memLp
  have huTop : MemLp u ∞ (μ.prod η) :=
    MemLp.of_bound (hmeasure.symm ▸ hslab.1.1.rawEnergy.1) a
      (hmeasure.symm ▸ hvalue.mono fun _ hz => (Real.norm_of_nonneg hz.1).trans_le hz.2)
  have hLi : Integrable L (μ.prod η) := (hfTop.integrable le_top).mul_of_top_left huTop
  have hsigned : ∀ᵐ t ∂m, d t (Z t) = ∫ x, L (x,t.val) - B (x,t.val) ∂μ := by
    filter_upwards [hbal, hZP, hP, hZG] with t ht hzt hpt hgt
    rw [ht (Z t)]
    apply integral_congr_ae
    have hval : ((Z t).val.snd : Space n → ℝ) =ᵐ[μ] fun x => u (x,t.val) := by
      change ((j (Z t) : ValueLp D.carrier) : Space n → ℝ) =ᵐ[μ] _
      rw [show j (Z t) = P.interior t from hzt]
      exact hpt.symm
    filter_upwards [hval, hgt] with x hx hg
    simp only [L, B, hx, hg]
  rw [integral_congr_ae hsigned,
    FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
      (fun t => ∫ x, L (x,t) - B (x,t) ∂μ),
    ← integral_prod_symm (fun z => L z - B z) (hLi.sub hBi), integral_sub hLi hBi] at henergy
  have hgrad : Integrable (fun z => ‖G z‖ ^ p.val) (μ.prod η) := by
    simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hco : ν * (∫ z, ‖G z‖ ^ p.val ∂μ.prod η) ≤ ∫ z, B z ∂μ.prod η := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hgrad.const_mul ν) hBi
    rw [hmeasure]
    have hcoercive : ∀ᵐ z ∂volume.restrict U, ∀ ξ,
        ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ :=
      ae_mono Measure.restrict_le_self (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    exact hcoercive.mono fun z hz => hz (G z)
  have hwork : (∫ z, L z ∂μ.prod η) ≤ a * ∫ z, f z ∂μ.prod η := by
    rw [← integral_const_mul]
    apply integral_mono_ae hLi ((hfTop.integrable le_top).const_mul a)
    rw [hmeasure]
    filter_upwards [hfU, hvalue] with z hz hza
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left hza.2 hz.1
  have hmass : (∫ z in U, f z) ≤ ∫ z in Ω, f z :=
    setIntegral_mono_set hfint (hfΩ.mono fun _ hz => hz.1) (Eventually.of_forall hUΩ)
  change (1 / 2 : ℝ) * ‖P (terminalTime hT)‖ ^ 2 +
    ν * (∫ z in U, ‖G z‖ ^ p.val) ≤ a * ∫ z in Ω, f z
  rw [← hmeasure]
  have hmass' := mul_le_mul_of_nonneg_left hmass ha
  rw [← hmeasure] at hmass'
  linarith only [henergy, hco, hwork, hmass']


/-- The penalty representative extends by zero to the lateral boundary on each horizon. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyForcedLateral {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (hu : HasPenaltyRay p A Q ψ k u G) (T : ℝ) (hT : Q.bottom < T) : ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), v z = u z) ∧ ContinuousOn v (closure Q.domain.carrier ×ˢ Ioo Q.bottom T) ∧ (∀ x ∈ frontier Q.domain.carrier, ∀ t ∈ Ioo Q.bottom T, v (x,t) = 0) := by
  have hsub : spaceTimeCylinder Q.domain.carrier Q.bottom T ⊆ continuation Q.domain Q.bottom :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  have hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T),
      0 ≤ penaltySource k ψ.function u z ∧
        penaltySource k ψ.function u z ≤ (k.val : ℝ) * ψ.function z :=
    ae_mono (Measure.restrict_mono_set _ hsub)
      (penalty_ray_source_bounds hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hu)
  have hslab := hu T hT
  have hvalue := penalty_ray_slab_bounds_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hT hslab
    (hf.mono fun _ hz => hz.2)
  have hbounds : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T),
      |u z| ≤ a ∧ 0 ≤ penaltySource k ψ.function u z ∧
        penaltySource k ψ.function u z ≤ (k.val : ℝ) * a := by
    filter_upwards [hvalue, hf] with z hz hfz
    exact ⟨(abs_of_nonneg hz.1).trans_le hz.2, hfz.1,
      hfz.2.trans (mul_le_mul_of_nonneg_left (hψa z) (Nat.cast_nonneg _))⟩
  obtain ⟨v, hv, hvc⟩ := penaltyForcedInterior hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k u G hu T hT
  exact short_slab_forced_lateral hn p ((isWienerExponent_iff n p).mp hp) ν Λ A
    Q.domain Q.bottom T u G _ a _ hbounds hslab.1 hslab.2.1 v hv hvc
/-- Compatible zero-trace classes on finite slabs retain the same value and gradient on the
ray. The integrable ray gradient controls the norm of the glued class by Poincaré. -/
private theorem penalty_ray_zero_lateral {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (D : ReferenceDomain n) (b : ℝ) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hG : MemLp G p.q (volume.restrict (continuation D b)))
    (hfinite : ∀ T, b < T → HasZeroLateralProfile p D (Ioo b T) u G) :
    HasZeroLateralProfile p D (Ioi b) u G := by
  let T (j : ℕ) := b + (j : ℝ) + 1
  let I (j : ℕ) := Ioo b (T j)
  have hT (j : ℕ) : b < T j := by
    dsimp [T]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcover : (⋃ j, I j) = Ioi b := by
    ext t
    constructor
    · intro ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      exact hj.1
    · intro ht
      obtain ⟨j, hj⟩ := exists_nat_gt (t - b)
      exact mem_iUnion.mpr ⟨j, ht, by dsimp [T]; linarith⟩
  choose v hv hrep using fun j => hfinite (T j) (hT j)
  have hcompat (i j : ℕ) : v i =ᵐ[volume.restrict (I i ∩ I j)] v j := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ inter_subset_left) (hrep i),
      ae_mono (Measure.restrict_mono_set _ inter_subset_right) (hrep j)] with t hi hj
    exact ZeroTraceClass.value_injective p D.isOpen (Lp.ext (hi.1.trans hj.1.symm))
  obtain ⟨V, hV⟩ := penalty_glue_local volume I (fun _ => measurableSet_Ioo) v hcompat
  let μ := spatialMeasure D.carrier
  let m := (volume : Measure ℝ).restrict (Ioi b)
  have hVm : AEStronglyMeasurable V m := by
    rw [show m = volume.restrict (Ioi b) from rfl, ← hcover, aestronglyMeasurable_iUnion_iff]
    exact fun j => (hv j).aestronglyMeasurable.congr (hV j).symm
  have hVa : ∀ᵐ t ∂m,
      ((V t).val.fst : Space n → ℝ) =ᵐ[μ] (fun x => u (x,t)) ∧
      ((V t).val.snd : Space n → HilbertVec n) =ᵐ[μ] (fun x => G (x,t)) := by
    rw [show m = volume.restrict (Ioi b) from rfl, ← hcover, ae_restrict_iUnion_iff]
    intro j
    filter_upwards [hV j, hrep j] with t he hr
    exact he ▸ hr
  have hprod : μ.prod m = volume.restrict (continuation D b) := Measure.prod_restrict _ _
  let F (t : ℝ) := (V t).val.snd
  have hF : MemLp F p.q m := by
    have hGp : MemLp G p.q (μ.prod m) := hprod.symm ▸ hG
    have he := Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
      hGp.aestronglyMeasurable F (hVa.mono fun _ ht => ht.2)
    rw [memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero, ← he]
    exact hGp.eLpNorm_lt_top
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C, _, hnorm⟩ := ZeroTraceClass.exists_graph_gradient_bound p D.isOpen D.isBounded
  exact ⟨V, hF.of_le_mul hVm (Eventually.of_forall fun t => hnorm (V t)), hVa⟩

set_option linter.unusedVariables false in
/-- A fixed cutoff gives a common source mass and gradient budget on the continuation. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyUniformMassEnergy {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (haPos : 0 < a) (η : Space n × ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hηQ : tsupport η ⊆ cylinder Q) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) : ∃ C : ℝ, ∀ (ψ : ObstacleDatum Q.domain Q.bottom), Continuous ψ.function → (∀ z, ψ.function z ≤ a) → tsupport ψ.function ⊆ interior {z | η z = 1} → ∀ (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n), HasPenaltyRay p A Q ψ k u G → IntegrableOn (penaltySource k ψ.function u) (continuation Q.domain Q.bottom) ∧ (∫ z in continuation Q.domain Q.bottom, penaltySource k ψ.function u z) ≤ C ∧ IntegrableOn (fun z => ‖G z‖ ^ p.val) (continuation Q.domain Q.bottom) ∧ gradientEnergy p (continuation Q.domain Q.bottom) G ≤ C ∧ HasZeroLateralProfile p Q.domain (Ioi Q.bottom) u G := by
  let D := Q.domain
  let b := Q.bottom
  let U := cylinder Q
  let Ω := continuation D b
  let e := ν / (2 * a)
  let dη := testTimeDerivative η
  let Jη := testSpatialGradient η
  let K := ((p.dual.val * e) ^ (-p.val / p.dual.val) / p.val) * Λ ^ p.val
  let B := a * (∫ z in U, |dη z|) + K * (∫ z in U, ‖Jη z‖ ^ p.val)
  refine ⟨max (2 * B) (a / ν * (2 * B)), ?_⟩
  intro ψ hψ hψa hψη k u G hu
  let f := penaltySource k ψ.function u
  let g (z : Space n × ℝ) := ‖G z‖ ^ p.val
  let M := ∫ z in Ω, f z
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have he : 0 < e := div_pos hν (mul_pos (by norm_num) haPos)
  have hηone : interior {z | η z = 1} ⊆ {z | η z = 1} := interior_subset
  have hψQ : tsupport ψ.function ⊆ U := by
    intro z hz
    have hzη : η z = 1 := hηone (hψη hz)
    exact hηQ (subset_tsupport η (show η z ≠ 0 by rw [hzη]; exact one_ne_zero))
  have hfΩ := penalty_ray_source_bounds hn p hp ν Λ ν₁ A Q a haPos.le ψ hψ hψa hψQ k hu
  have hT (j : ℕ) : b < b + (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  -- The obstacle dominates the actual source on the whole continuation.
  have hfmeas : AEStronglyMeasurable f (volume.restrict Ω) := by
    rw [show Ω = continuation D b from rfl, ← penalty_slab_cover_local D b,
      aestronglyMeasurable_iUnion_iff]
    exact fun j => (hu _ (hT j)).1.1.source_memLp.aestronglyMeasurable
  have hfint : IntegrableOn f Ω := by
    have hψint := (hψ.integrable_of_hasCompactSupport ψ.compactSupport :
      Integrable ψ.function volume).const_mul (k.val : ℝ)
    apply (hψint.mono_measure Measure.restrict_le_self).mono' hfmeas
    exact hfΩ.mono fun z hz => (Real.norm_of_nonneg hz.1).trans_le hz.2
  have hGmeas : AEStronglyMeasurable G (volume.restrict Ω) := by
    rw [show Ω = continuation D b from rfl, ← penalty_slab_cover_local D b,
      aestronglyMeasurable_iUnion_iff]
    exact fun j => (hu _ (hT j)).1.1.rawEnergy.2.1
  have hg₀ : ∀ z, 0 ≤ g z := fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hgmeas : AEStronglyMeasurable g (volume.restrict Ω) :=
    (continuous_norm.rpow_const (fun _ => Or.inr p.pos.le)).comp_aestronglyMeasurable hGmeas
  have hU (T : ℝ) (hT : b < T) :
      IntegrableOn g (spaceTimeCylinder D.carrier b T) ∧
        (∫ z in spaceTimeCylinder D.carrier b T, g z) ≤ a / ν * M := by
    have hslab := hu T hT
    have hG := carrier_gradient_memLp p (ν := ν) (Λ := Λ) D hslab.1 hslab.2.1
    obtain ⟨P, _, hP⟩ := hslab.2.2
    have hE := penaltyFiniteEnergy hn p hp ν Λ ν₁ A Q a haPos.le ψ hψ hψa hψQ haPos
      k u G hu T hT P hP
    have hP₀ : 0 ≤ (1 / 2 : ℝ) * ‖P (terminalTime hT)‖ ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · change Integrable g (volume.restrict (spaceTimeCylinder D.carrier b T))
      rw [← carrier_slab_measure]
      simpa only [g, p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    · change (1 / 2 : ℝ) * ‖P (terminalTime hT)‖ ^ 2 +
          ν * (∫ z in spaceTimeCylinder D.carrier b T, g z) ≤ a * M at hE
      rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm _ ν]
      linarith only [hE, hP₀]
  -- Exhaust the ray with finite slabs before taking the real-valued energy integral.
  have hdir : Directed (· ⊆ ·) (fun j : ℕ => spaceTimeCylinder D.carrier b (b + (j : ℝ) + 1)) := by
    apply Monotone.directed_le
    intro i j hij
    exact penalty_slab_subset_local D (by gcongr)
  have hgL : (∫⁻ z in Ω, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal (a / ν * M) := by
    rw [show Ω = continuation D b from rfl, ← penalty_slab_cover_local D b,
      setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun j => ?_
    have hj := hU _ (hT j)
    rw [← ofReal_integral_eq_lintegral_ofReal hj.1 (Eventually.of_forall hg₀)]
    exact ENNReal.ofReal_le_ofReal hj.2
  have hgint : IntegrableOn g Ω :=
    ⟨hgmeas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg₀)).mpr
      (hgL.trans_lt ENNReal.ofReal_lt_top)⟩
  have hgE : (∫ z in Ω, g z) ≤ a / ν * M := by
    have hM : 0 ≤ M := integral_nonneg_of_ae (hfΩ.mono fun _ hz => hz.1)
    have hB : 0 ≤ a / ν * M := mul_nonneg (div_nonneg haPos.le hν.le) hM
    rw [← ofReal_integral_eq_lintegral_ofReal hgint (Eventually.of_forall hg₀)] at hgL
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hgL
  have hG : MemLp G p.q (volume.restrict Ω) := by
    apply (integrable_norm_rpow_iff hGmeas p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using (show Integrable g (volume.restrict Ω) from hgint)
  have hside := penalty_ray_zero_lateral hn p D b hG (fun T hT => (hu T hT).2.1)
  have hUΩ : U ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hslab := hu Q.top Q.bottom_lt_top
  have hfU : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z ∧ f z ≤ (k.val : ℝ) * ψ.function z := ae_mono (Measure.restrict_mono_set _ hUΩ) hfΩ
  have huU := penalty_ray_slab_bounds_local hn p hp ν Λ ν₁ A Q a haPos.le ψ hψ hψa hψQ k
    Q.bottom_lt_top hslab (hfU.mono fun _ hz => hz.2)
  -- The cutoff equals one on the source support, so its signed test gives the full mass.
  let φ : Analysis.smoothTestSubmodule U := ⟨η, hη, hηc, hηQ⟩
  have hplateau : f =ᵐ[volume.restrict Ω] (fun z => f z * η z) := by
    filter_upwards [hfΩ] with z hz
    by_cases hzψ : z ∈ tsupport ψ.function
    · rw [show η z = 1 from hηone (hψη hzψ), mul_one]
    · have hzero := image_eq_zero_of_notMem_tsupport hzψ
      rw [hzero, mul_zero] at hz
      have hz0 : f z = 0 := le_antisymm hz.2 hz.1
      rw [hz0, zero_mul]
  have hmass : M = ∫ z in U, weakIntegrand A u G φ z := by
    have hweak : (∫ z in U, weakIntegrand A u G φ z) = ∫ z in U, f z * η z :=
      hslab.1.2 φ
    rw [hweak]
    change (∫ z in Ω, f z) = ∫ z in U, f z * η z
    calc
      _ = ∫ z in Ω, f z * η z := integral_congr_ae hplateau
      _ = ∫ z, f z * η z := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hUΩ (hηQ h))), mul_zero])
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hηQ h)), mul_zero])).symm
  have htcont : Continuous dη := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have htint : IntegrableOn (fun z => |dη z|) U :=
    (htcont.abs.integrable_of_hasCompactSupport
      (hηc.fderiv_apply ℝ (0,1)).abs).integrableOn
  have hgcont : Continuous Jη :=
    Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hη.of_le (by simp))
  have hJint : IntegrableOn (fun z => ‖Jη z‖ ^ p.val) U :=
    ((hgcont.norm.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
      ((Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient
        hηc).norm.rpow_const p.pos.ne')).integrableOn
  have hgU : IntegrableOn g U := hgint.mono_set hUΩ
  have hmajor : ∀ᵐ z ∂volume.restrict U,
      weakIntegrand A u G φ z ≤ a * |dη z| + (e * g z + K * ‖Jη z‖ ^ p.val) := by
    have hgrowth : ∀ᵐ z ∂volume.restrict U, ∀ ξ,
        ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1) :=
      ae_mono Measure.restrict_le_self (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    filter_upwards [huU, hgrowth] with z hz hgz
    have ht : -u z * dη z ≤ a * |dη z| := by
      calc
        _ ≤ |(-u z) * dη z| := le_abs_self _
        _ = u z * |dη z| := by rw [abs_mul, abs_neg, abs_of_nonneg hz.1]
        _ ≤ _ := mul_le_mul_of_nonneg_right hz.2 (abs_nonneg _)
    have hy := Analysis.Internal.young_epsilon_reciprocal_power p.dual.val p.val e
      (‖G z‖ ^ (p.val - 1)) (Λ * ‖Jη z‖) p.real_holder_conjugate.symm he
      (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hΛ.le (norm_nonneg _))
    have hpdual : (p.val - 1) * p.dual.val = p.val :=
      p.real_holder_conjugate.sub_one_mul_conj
    rw [← Real.rpow_mul (norm_nonneg _), hpdual,
      Real.mul_rpow hΛ.le (norm_nonneg _)] at hy
    have hflux : inner ℝ (A z (G z)) (Jη z) ≤ e * g z + K * ‖Jη z‖ ^ p.val := by
      calc
        _ ≤ ‖A z (G z)‖ * ‖Jη z‖ := real_inner_le_norm _ _
        _ ≤ (Λ * ‖G z‖ ^ (p.val - 1)) * ‖Jη z‖ :=
          mul_le_mul_of_nonneg_right (hgz (G z)) (norm_nonneg _)
        _ = ‖G z‖ ^ (p.val - 1) * (Λ * ‖Jη z‖) := by ring
        _ ≤ _ := by simpa only [g, K, mul_assoc] using hy
    exact add_le_add ht hflux
  have hc : M ≤ B + e * (∫ z in U, g z) := by
    have hcut : (∫ z in U, weakIntegrand A u G φ z) ≤
        ∫ z in U, a * |dη z| + (e * g z + K * ‖Jη z‖ ^ p.val) :=
      integral_mono_ae (hslab.1.1.integrableTests φ)
        ((htint.const_mul a).add ((hgU.const_mul e).add (hJint.const_mul K))) hmajor
    have hsplit : (∫ z in U, a * |dη z| + (e * g z + K * ‖Jη z‖ ^ p.val)) =
        (∫ z in U, a * |dη z|) + ((∫ z in U, e * g z) + (∫ z in U, K * ‖Jη z‖ ^ p.val)) := by
      simpa only [Pi.add_apply, integral_add (hgU.const_mul e) (hJint.const_mul K)] using
        (integral_add (htint.const_mul a) ((hgU.const_mul e).add (hJint.const_mul K)))
    rw [← hmass, hsplit, integral_const_mul, integral_const_mul, integral_const_mul] at hcut
    dsimp only [B]
    linarith only [hcut]
  have hgsmall : (∫ z in U, g z) ≤ a / ν * M :=
    (setIntegral_mono_set hgint (Eventually.of_forall hg₀) (Eventually.of_forall hUΩ)).trans hgE
  -- The Young coefficient and the finite energy bound give half the source mass.
  have heq : e * (a / ν * M) = M / 2 := by
    dsimp only [e]
    field_simp
  have hM : M ≤ 2 * B := by
    have habsorb := hc.trans (add_le_add (le_refl B) (mul_le_mul_of_nonneg_left hgsmall he.le))
    rw [heq] at habsorb
    linarith only [habsorb]
  exact ⟨hfint, hM.trans (le_max_left _ _), hgint,
    hgE.trans ((mul_le_mul_of_nonneg_left hM (div_nonneg haPos.le hν.le)).trans
      (le_max_right _ _)), hside⟩

/-- Joint continuity on a compact cylinder gives a continuous path of L² slices. -/
theorem _root_.PParabolic.Coefficient.Internal.continuous_slice_path_of_compact_closure
    {n : ℕ} {D : Set (Space n)}
    (hD : IsOpen D) (hc : IsCompact (closure D)) {a b : ℝ}
    {v : Space n × ℝ → ℝ} (hv : ContinuousOn v (closure D ×ˢ Icc a b)) :
    ∃ R : HPath D a b, ∀ t, IsIdentifiedSlice v R t := by
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let K := closure D ×ˢ Icc a b
  have hK : IsCompact K := hc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hv
  have hLp (t : ClosedTime a b) : MemLp (fun x => v (x,t.val)) 2 μ := by
    have hslice : ContinuousOn (fun x => v (x,t.val)) D :=
      hv.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨subset_closure hx,t.property⟩)
    exact MemLp.of_bound (hslice.aestronglyMeasurable hD.measurableSet) B
      ((ae_restrict_mem hD.measurableSet).mono fun x hx => hB (x,t.val) ⟨subset_closure hx,t.property⟩)
  let R (t : ClosedTime a b) := (hLp t).toLp _
  have hcont : Continuous R := by
    rw [Metric.continuous_iff]
    intro t ε hε
    let C : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let η := ε / (C + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hv) η hη
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hbound : ∀ᵐ x ∂μ, ‖(R s - R t : ValueLp D) x‖ ≤ η := by
      filter_upwards [(hLp s).coeFn_toLp, (hLp t).coeFn_toLp, Lp.coeFn_sub (R s) (R t),
        ae_restrict_mem hD.measurableSet] with x hsx htx hsub hx
      rw [hsub, Pi.sub_apply, hsx, htx, ← dist_eq_norm]
      apply (hδ' (x,s.val) (show (x,s.val) ∈ K from ⟨subset_closure hx,s.property⟩)
        (x,t.val) (show (x,t.val) ∈ K from ⟨subset_closure hx,t.property⟩) ?_).le
      change dist s.val t.val < δ at hs
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hs
    calc
      ‖R s - R t‖ ≤ C * η := Lp.norm_le_of_ae_bound hη.le hbound
      _ < (C + 1) * η := mul_lt_mul_of_pos_right (lt_add_of_pos_right C one_pos) hη
      _ = ε := by rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  exact ⟨⟨R,hcont⟩, fun t => (hLp t).coeFn_toLp.symm⟩

/-- A continuous representative on a closed slab determines its Hilbert path. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_continuous_slice_path
    {n : ℕ} (D : ReferenceDomain n)
    {b T : ℝ} {v : Space n × ℝ → ℝ}
    (hv : ContinuousOn v (closure D.carrier ×ˢ Icc b T)) :
    ∃ R : HPath D.carrier b T, ∀ t, IsIdentifiedSlice v R t :=
  Internal.continuous_slice_path_of_compact_closure D.isOpen
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure D.isBounded.closure) hv

/-- Initial and lateral zero values and all closed-slab traces of the penalty representative. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyClosedHorizonContinuity {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (hu : HasPenaltyRay p A Q ψ k u G) (T : ℝ) (hT : Q.bottom < T) : ∃ v : Space n × ℝ → ℝ, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom T), v z = u z) ∧ HasClosedZeroValues Q.domain Q.bottom T v ∧ (∀ z ∈ closure Q.domain.carrier ×ˢ Icc Q.bottom T, 0 ≤ v z ∧ v z ≤ a) ∧ (∀ (P : HPath Q.domain.carrier Q.bottom T), (∀ᵐ t ∂timeMeasure Q.bottom T, IsIdentifiedSlice u P (Time.toClosed t)) → ∀ t, IsIdentifiedSlice v P t) := by
  let D := Q.domain
  let b := Q.bottom
  let H := T + 1
  have hTH : T < H := lt_add_one T
  have hbH : b < H := hT.trans hTH
  obtain ⟨w, hw, hwc, hwside⟩ :=
    penaltyForcedLateral hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k u G hu H hbH
  obtain ⟨τ, hbτ, hτT, hτψ⟩ : ∃ τ : ℝ, b < τ ∧ τ ≤ T ∧
      ∀ z ∈ tsupport ψ.function, τ ≤ z.2 := by
    by_cases hne : (tsupport ψ.function).Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := ψ.compactSupport.isCompact.exists_isMinOn hne
        continuous_snd.continuousOn
      exact ⟨min T z₀.2, lt_min hT (hψQ hz₀).2.1, min_le_left _ _,
        fun z hz => (min_le_right _ _).trans (hmin hz)⟩
    · exact ⟨T, hT, le_rfl, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨u₀, _, _, huniq, _, _, hstart, _⟩ :=
    penaltyContinuation hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k
  have hτH : τ ≤ H := hτT.trans hTH.le
  have hτray : spaceTimeCylinder D.carrier b τ ⊆ continuation D b :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  have hw₀ : w =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b τ)] 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ (penalty_slab_subset_local D hτH)) hw,
      ae_mono (Measure.restrict_mono_set _ hτray) (huniq u ⟨G, hu⟩),
      (hstart τ hbτ hτψ).1] with z hwu huu₀ hu₀
    exact hwu.trans (huu₀.trans hu₀)
  have heq₀ : EqOn w 0 (closure D.carrier ×ˢ Ioo b τ) := by
    have hsub : spaceTimeCylinder D.carrier b τ ⊆ closure D.carrier ×ˢ Ioo b τ :=
      Set.prod_mono subset_closure Subset.rfl
    have hc : ContinuousOn w (closure D.carrier ×ˢ Ioo b τ) :=
      hwc.mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hτH))
    refine (Measure.eqOn_open_of_ae_eq hw₀ (D.isOpen.prod isOpen_Ioo) (hc.mono hsub)
      continuousOn_const).of_subset_closure hc continuousOn_const hsub ?_
    rw [show spaceTimeCylinder D.carrier b τ = D.carrier ×ˢ Ioo b τ from rfl,
      closure_prod_eq, closure_Ioo hbτ.ne]
    exact Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  -- Freeze the representative at an interior time of its initial zero interval.
  let r := (b + τ) / 2
  have hbr : b < r := by dsimp [r]; linarith only [hbτ]
  have hrτ : r < τ := by dsimp [r]; linarith only [hbτ]
  let v : Space n × ℝ → ℝ := fun z => w (z.1, max z.2 r)
  have hvc : ContinuousOn v (closure D.carrier ×ˢ Icc b T) :=
    hwc.comp (continuous_fst.prodMk (continuous_snd.max continuous_const)).continuousOn
      (fun z hz => ⟨hz.1, hbr.trans_le (le_max_right _ _),
        max_lt (hz.2.2.trans_lt hTH) (hrτ.trans_le hτH)⟩)
  have hbase (x : Space n) (hx : x ∈ closure D.carrier) : v (x,b) = 0 := by
    change w (x,max b r) = 0
    rw [max_eq_right hbr.le]
    exact heq₀ ⟨hx, hbr, hrτ⟩
  have hside (x : Space n) (hx : x ∈ frontier D.carrier) (t : ℝ) (ht : t ∈ Icc b T) :
      v (x,t) = 0 :=
    hwside x hx _ ⟨hbr.trans_le (le_max_right _ _),
      max_lt (ht.2.trans_lt hTH) (hrτ.trans_le hτH)⟩
  let U := spaceTimeCylinder D.carrier b T
  have hU : IsOpen U := D.isOpen.prod isOpen_Ioo
  have hUT : U ⊆ spaceTimeCylinder D.carrier b H := penalty_slab_subset_local D hTH.le
  have hvae : v =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_mono (Measure.restrict_mono_set _ hUT) hw] with z hz hwu
    by_cases hrz : r ≤ z.2
    · change w (z.1, max z.2 r) = u z
      rw [max_eq_left hrz]
      exact hwu
    · have hzr : z.2 < r := lt_of_not_ge hrz
      have hwz : w z = 0 := heq₀ ⟨subset_closure hz.1, hz.2.1, hzr.trans hrτ⟩
      change w (z.1, max z.2 r) = u z
      have hwr : w (z.1,r) = 0 := heq₀ (x := (z.1,r)) ⟨subset_closure hz.1, hbr, hrτ⟩
      rw [max_eq_right hzr.le, hwr]
      exact hwz.symm.trans hwu
  have hsource := penalty_ray_source_bounds hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hu
  have hUray : U ⊆ continuation D b := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hub := penalty_ray_slab_bounds_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hT (hu T hT)
    (ae_mono (Measure.restrict_mono_set _ hUray) (hsource.mono fun _ hz => hz.2))
  have hvb : ∀ᵐ z ∂volume.restrict U, v z ∈ Icc (0 : ℝ) a := by
    filter_upwards [hvae, hub] with z he hz
    exact he.symm ▸ hz
  have hcl : closure U = closure D.carrier ×ˢ Icc b T := by
    change closure (D.carrier ×ˢ Ioo b T) = _
    rw [closure_prod_eq, closure_Ioo hT.ne]
  have hvU : ContinuousOn v U := hvc.mono (Set.prod_mono subset_closure Ioo_subset_Icc_self)
  have heq : EqOn v (fun z => min (max (v z) 0) a) U :=
    Measure.eqOn_open_of_ae_eq
      (hvb.mono fun z hz => by
        change v z = min (max (v z) 0) a
        rw [max_eq_left hz.1, min_eq_left hz.2])
      hU hvU ((hvU.sup continuousOn_const).inf continuousOn_const)
  have hbound : MapsTo v U (Icc 0 a) := fun z hz => by
    rw [heq hz]
    exact ⟨le_min (le_max_right _ _) ha, min_le_right _ _⟩
  refine ⟨v, hvae, ⟨hvc, hbase, hside⟩, ?_, ?_⟩
  · have hc : ContinuousOn v (closure U) := hcl ▸ hvc
    have hcBound := hbound.closure_of_continuousOn hc
    rw [hcl, isClosed_Icc.closure_eq] at hcBound
    exact fun z hz => hcBound hz
  · intro P hP
    obtain ⟨R, hR⟩ := Internal.penalty_continuous_slice_path D hvc
    have hs := ae_timeMeasure_iff.mpr (penalty_slab_sections_local hvae)
    have hRP : R = P := by
      apply FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT
      filter_upwards [hs, hP] with t ht htP
      have ht' : (fun x => v (x,t.val)) =ᵐ[spatialMeasure D.carrier]
          (fun x => u (x,t.val)) := ht
      exact Lp.ext ((hR (Time.toClosed t)).symm.trans (ht'.trans htP))
    rw [← hRP]
    exact hR

/-- Uniform source mass controls the deficit, and the increasing supremum dominates the obstacle. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyDeficitToZero {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (haPos : 0 < a) (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n) (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k)) : (∀ k, (∫ z in continuation Q.domain Q.bottom, max (ψ.function z - u k z) 0) = (∫ z in continuation Q.domain Q.bottom, penaltySource k ψ.function (u k) z) / (k.val : ℝ)) ∧ Tendsto (fun k => ∫ z in continuation Q.domain Q.bottom, max (ψ.function z - u k z) 0) atTop (𝓝 0) ∧ (∀ᵐ z ∂volume.restrict (continuation Q.domain Q.bottom), ψ.function z ≤ (fun z => ⨆ k, u k z) z) := by
  let D := Q.domain
  let b := Q.bottom
  let Ω := continuation D b
  let μ := volume.restrict Ω
  let d (k : PositiveIndex) (z : Space n × ℝ) := max (ψ.function z - u k z) 0
  let f (k : PositiveIndex) := penaltySource k ψ.function (u k)
  let U (z : Space n × ℝ) := ⨆ k, u k z
  let dLimit (z : Space n × ℝ) := max (ψ.function z - U z) 0
  have hk (k : PositiveIndex) : (0 : ℝ) < k.val := by exact_mod_cast k.property
  -- A single plateau around the obstacle support bounds every source mass.
  obtain ⟨η, hη, hηc, hηQ, hη01, hηone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff ψ.compactSupport.isCompact (isOpen_cylinder Q) hψQ
  obtain ⟨V, hVo, hψV, hV⟩ := mem_nhdsSet_iff_exists.mp hηone
  have hψη : tsupport ψ.function ⊆ interior {z | η z = 1} :=
    hψV.trans (interior_maximal hV hVo)
  obtain ⟨C, hC⟩ := penaltyUniformMassEnergy hn p hp ν Λ ν₁ A Q a haPos η hη hηc hηQ hη01
  have hm (k : PositiveIndex) := hC ψ hψ hψa hψη k (u k) (G k) (hu k)
  have hscale (k : PositiveIndex) : (∫ z, d k z ∂μ) = (∫ z, f k z ∂μ) / (k.val : ℝ) := by
    change (∫ z, d k z ∂μ) = (∫ z, (k.val : ℝ) * d k z ∂μ) / (k.val : ℝ)
    rw [integral_const_mul, mul_div_cancel_left₀ _ (hk k).ne']
  have hkTop : Tendsto (fun k : PositiveIndex => k.val) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    exact (eventually_ge_atTop (⟨m + 1, Nat.succ_pos m⟩ : PositiveIndex)).mono
      fun k h => (Nat.le_succ m).trans h
  have hlimit : Tendsto (fun k => ∫ z, d k z ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_div_atTop_nhds_zero_nat (C := C)).comp hkTop)
      (fun k => integral_nonneg fun z => le_max_right _ _) (fun k => ?_)
    rw [hscale]
    exact div_le_div_of_nonneg_right (hm k).2.1 (hk k).le
  refine ⟨hscale, hlimit, ?_⟩
  have hsource (k : PositiveIndex) := penalty_ray_source_bounds
    hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k (hu k)
  have haeslab (j : ℕ) : b < b + (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hUray (S : ℝ) : spaceTimeCylinder D.carrier b S ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hbslab (k : PositiveIndex) (S : ℝ) (hS : b < S) :
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier b S), 0 ≤ u k z ∧ u k z ≤ a :=
    penalty_ray_slab_bounds_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k hS (hu k S hS)
      (ae_mono (Measure.restrict_mono_set _ (hUray S)) ((hsource k).mono fun _ hz => hz.2))
  have hbounded (k : PositiveIndex) : ∀ᵐ z ∂μ, 0 ≤ u k z ∧ u k z ≤ a := by
    change ∀ᵐ z ∂volume.restrict Ω, 0 ≤ u k z ∧ u k z ≤ a
    rw [show Ω = continuation D b from rfl, ← penalty_slab_cover_local D b, ae_restrict_iUnion_iff]
    exact fun j => hbslab k _ (haeslab j)
  -- On each slab the nonnegative values identify the literal and clipped reactions.
  let next (k : PositiveIndex) : PositiveIndex := ⟨k.val + 1, Nat.succ_pos k.val⟩
  have hstep (k : PositiveIndex) : ∀ᵐ z ∂μ, u k z ≤ u (next k) z := by
    change ∀ᵐ z ∂volume.restrict Ω, u k z ≤ u (next k) z
    rw [show Ω = continuation D b from rfl, ← penalty_slab_cover_local D b, ae_restrict_iUnion_iff]
    intro j
    let S := b + (j : ℝ) + 1
    have hS : b < S := haeslab j
    have hclip (i : PositiveIndex) :
        HasZeroSlabSolution p A D hS (u i) (G i) (clippedSource i ψ.function (u i)) := by
      apply penalty_slab_congr_local (ν := ν) (Λ := Λ) (hu i S hS) .rfl .rfl
      filter_upwards [hbslab i S hS] with z hz
      simp only [penaltySource, clippedSource, max_eq_left hz.1]
    exact (penaltyOrder hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k S hS
      (u k) (u (next k)) (G k) (G (next k)) (hclip k) (hclip (next k))).mono fun _ hz => hz.2.1
  have hpoint : ∀ᵐ z ∂μ, Tendsto (fun k => d k z) atTop (𝓝 (dLimit z)) := by
    filter_upwards [ae_all_iff.2 hbounded, ae_all_iff.2 hstep] with z hz hnext
    let i (j : ℕ) : PositiveIndex := ⟨j + 1, Nat.succ_pos j⟩
    have hmono : Monotone (fun k : PositiveIndex => u k z) := by
      have hmnat : Monotone (fun j => u (i j) z) :=
        monotone_nat_of_le_succ fun j => hnext (i j)
      intro k l hkl
      have hi (k : PositiveIndex) : i (k.val - 1) = k :=
        Subtype.ext (Nat.sub_add_cancel k.property)
      simpa only [hi] using hmnat (Nat.sub_le_sub_right hkl 1)
    have hupper : BddAbove (range fun k : PositiveIndex => u k z) := by
      refine ⟨a, ?_⟩
      rintro y ⟨k, hk⟩
      exact hk ▸ (hz k).2
    have ht : Tendsto (fun k => u k z) atTop (𝓝 (U z)) :=
      tendsto_atTop_ciSup hmono hupper
    exact ((continuous_const.sub continuous_id).max continuous_const).continuousAt.tendsto.comp ht
  have hdint (k : PositiveIndex) : Integrable (d k) μ := by
    have heq : (fun z => (k.val : ℝ)⁻¹ * f k z) = d k := by
      funext z
      change (k.val : ℝ)⁻¹ * ((k.val : ℝ) * d k z) = d k z
      rw [inv_mul_cancel_left₀ (hk k).ne']
    exact heq ▸ (hm k).1.const_mul _
  have hdom (k : PositiveIndex) : ∀ᵐ z ∂μ, ‖d k z‖ ≤ ψ.function z := by
    filter_upwards [(hbounded k)] with z hz
    rw [Real.norm_of_nonneg (le_max_right _ _ : 0 ≤ d k z)]
    exact max_le (sub_le_self _ hz.1) (ψ.nonneg z)
  have hψint : Integrable ψ.function μ :=
    (hψ.integrable_of_hasCompactSupport ψ.compactSupport).mono_measure Measure.restrict_le_self
  -- The obstacle is an integrable majorant on the whole continuation.
  have hDCT := tendsto_integral_filter_of_dominated_convergence ψ.function
    (Eventually.of_forall fun k => (hdint k).aestronglyMeasurable)
    (Eventually.of_forall hdom) hψint hpoint
  have hzero : (∫ z, dLimit z ∂μ) = 0 := tendsto_nhds_unique hDCT hlimit
  have hdLimitmeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hdint k).aestronglyMeasurable) hpoint
  have hdLimitint : Integrable dLimit μ := by
    apply hψint.mono' hdLimitmeas
    filter_upwards [hpoint, ae_all_iff.2 hdom] with z hz hbound
    exact le_of_tendsto' hz.norm hbound
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => le_max_right _ _ : 0 ≤ᵐ[μ] dLimit) hdLimitint).mp hzero] with z hz
  exact sub_nonpos.mp ((le_max_left (ψ.function z - U z) 0).trans_eq hz)

private theorem penalty_weak_supersolution {n : ℕ} (p : Exponent) (A : StructureOperator n)
    {Q : Set (Space n × ℝ)} {ψ u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {N : PositiveIndex} (hw : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q u G (penaltySource N ψ u)) :
    _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q u G := by
  refine ⟨⟨hw.1.isOpen, hw.1.localBochnerSobolev, hw.1.coherent, hw.1.integrableTests, MemLp.zero⟩,
    fun φ hφ => ?_⟩
  rw [hw.2 φ]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  exact integral_nonneg fun z =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N.val) (le_max_right (ψ z - u z) 0)) (hφ z)

/-- The order on a finite slab passes to the continuous representatives. -/
private theorem penalty_order_on_slab_local {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n)
    (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k))
    {T : ℝ} (hT : Q.bottom < T)
    (hc : ∀ k, ContinuousOn (u k) (spaceTimeCylinder Q.domain.carrier Q.bottom T))
    (h₀ : ∀ k z, z ∈ spaceTimeCylinder Q.domain.carrier Q.bottom T → 0 ≤ u k z)
    (z : Space n × ℝ) (hz : z ∈ spaceTimeCylinder Q.domain.carrier Q.bottom T) :
    Monotone (fun k => u k z) := by
  let S := spaceTimeCylinder Q.domain.carrier Q.bottom T
  have hS : IsOpen S := Q.domain.isOpen.prod isOpen_Ioo
  have hclip (k : PositiveIndex) :
      HasZeroSlabSolution p A Q.domain hT (u k) (G k) (clippedSource k ψ.function (u k)) := by
    apply penalty_slab_congr_local (ν := ν) (Λ := Λ) (hu k T hT) .rfl .rfl
    filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
    simp only [penaltySource, clippedSource, max_eq_left (h₀ k y hy)]
  let i (j : ℕ) : PositiveIndex := ⟨j + 1, Nat.succ_pos j⟩
  have hm : Monotone (fun j => u (i j) z) := monotone_nat_of_le_succ fun j => by
    have hae : (fun y => max (u (i j) y) (u (i (j + 1)) y)) =ᵐ[volume.restrict S] u (i (j + 1)) := by
      filter_upwards [penaltyOrder hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ (i j) T hT
        (u (i j)) (u (i (j + 1))) (G (i j)) (G (i (j + 1))) (hclip (i j)) (hclip (i (j + 1)))] with y hy
      exact max_eq_right hy.2.1
    have heq := Measure.eqOn_open_of_ae_eq hae hS
      ((hc (i j)).sup (hc (i (j + 1)))) (hc (i (j + 1)))
    exact max_eq_right_iff.mp (heq hz)
  have hi (k : PositiveIndex) : i (k.val - 1) = k :=
    Subtype.ext (Nat.sub_add_cancel k.property)
  intro k l hkl
  simpa only [hi] using hm (Nat.sub_le_sub_right hkl 1)

/-- The penalty rays are ordered by their indices on each slab. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_order_on_slab {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n)
    (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k))
    {T : ℝ} (hT : Q.bottom < T)
    (hc : ∀ k, ContinuousOn (u k) (spaceTimeCylinder Q.domain.carrier Q.bottom T))
    (h₀ : ∀ k z, z ∈ spaceTimeCylinder Q.domain.carrier Q.bottom T → 0 ≤ u k z)
    (z : Space n × ℝ) (hz : z ∈ spaceTimeCylinder Q.domain.carrier Q.bottom T) :
    Monotone (fun k => u k z) :=
  penalty_order_on_slab_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ u G hu hT hc h₀ z hz

private theorem penalty_ray_superparabolic_local {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ψ : ObstacleDatum Q.domain Q.bottom)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G)
    (hc : ContinuousOn u (continuation Q.domain Q.bottom))
    (hb : ∀ z ∈ continuation Q.domain Q.bottom, u z ∈ Icc 0 a) :
    Coefficient.IsSuperparabolic p A (continuation Q.domain Q.bottom) (fun z => (u z : EReal)) := by
  let Ω := continuation Q.domain Q.bottom
  let S (T : ℝ) := spaceTimeCylinder Q.domain.carrier Q.bottom T
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  have hS (T : ℝ) : IsOpen (S T) := Q.domain.isOpen.prod isOpen_Ioo
  have hSΩ (T : ℝ) : S T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hcont (T : ℝ) : ContinuousOn u (S T) := hc.mono (hSΩ T)
  refine ⟨hΩ, (continuous_coe_real_ereal.comp_continuousOn hc).lowerSemicontinuousOn, fun z _ => EReal.coe_ne_bot _,
    fun z hz => subset_closure ⟨hz, EReal.coe_ne_top _⟩, ?_⟩
  intro lo hi s t hbox hst hfit h hhc hpar hbd z hz
  -- Every closed comparison box lies in a finite horizon of the original ray.
  let T := max Q.bottom t + 1
  have hbT : Q.bottom < T := (le_max_left _ _).trans_lt (lt_add_one _)
  have htT : t < T := (le_max_right _ _).trans_lt (lt_add_one _)
  have hfitS : closure (comparisonBox lo hi s t) ⊆ S T := by
    intro y hy
    have hyΩ := hfit hy
    rw [Equation.Internal.Comparison.comparisonBox_closure lo hi hst] at hy
    exact ⟨hyΩ.1, hyΩ.2, hy.2.2.trans_lt htT⟩
  have hlocal : Coefficient.Internal.locallyBoundedValues (S T) u := by
    intro y _
    refine ⟨a, mem_of_superset self_mem_nhdsWithin fun w hw => ?_⟩
    have hw' := hb w (hSΩ T hw)
    exact (abs_of_nonneg hw'.1).trans_le hw'.2
  have hweak : Coefficient.IsWeakSupersolution p A (S T) u :=
    ⟨G, penalty_weak_supersolution p A (hu T hbT).1⟩
  have hcompare := (Internal.weakToComparison hn p hp ν Λ ν₁ A (S T) (hS T)
    u hlocal).1 hweak
  have hcan (y : Space n × ℝ) (hy : y ∈ S T) :
      essLiminf (S T) u ⟨y, hy⟩ = (u y : EReal) :=
    Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt _ (hS T) _ _
      ((hcont T y hy).continuousAt ((hS T).mem_nhds hy))
  have horder := hcompare.2.2.2.2 lo hi s t hbox hst hfitS h hhc hpar
    (fun y hy => by
      have hyS := hfitS ((comparison_boundary_compact lo hi hst).2 hy)
      simpa only [dif_pos hyS, hcan y hyS] using hbd y hy) z hz
  have hzS := hfitS (subset_closure hz)
  simpa only [dif_pos hzS, hcan z hzS] using horder

/-- A bounded continuous penalty ray is superparabolic on the continuation. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_ray_superparabolic
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ψ : ObstacleDatum Q.domain Q.bottom)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G)
    (hc : ContinuousOn u (continuation Q.domain Q.bottom))
    (hb : ∀ z ∈ continuation Q.domain Q.bottom, u z ∈ Icc 0 a) :
    Coefficient.IsSuperparabolic p A (continuation Q.domain Q.bottom) (fun z => (u z : EReal)) :=
  penalty_ray_superparabolic_local hn p hp ν Λ ν₁ A Q a ψ k u G hu hc hb

/-- The bounded increasing supremum of continuous penalty rays is superparabolic. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyMonotoneSuperparabolicLimit {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n) (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k)) (hc : ∀ k, ContinuousOn (u k) (continuation Q.domain Q.bottom)) : (∀ z ∈ continuation Q.domain Q.bottom, (fun z => ⨆ k, u k z) z ∈ Icc 0 a) ∧ PParabolic.Coefficient.IsSuperparabolic p A (continuation Q.domain Q.bottom) (fun z => ((fun z => ⨆ k, u k z) z : EReal)) := by
  classical
  let Ω := continuation Q.domain Q.bottom
  let S (T : ℝ) := spaceTimeCylinder Q.domain.carrier Q.bottom T
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  have hS (T : ℝ) : IsOpen (S T) := Q.domain.isOpen.prod isOpen_Ioo
  have hSΩ (T : ℝ) : S T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hcont (k : PositiveIndex) (T : ℝ) : ContinuousOn (u k) (S T) :=
    (hc k).mono (hSΩ T)
  -- The closed-horizon representative agrees with the supplied values on the open slab.
  have hb (k : PositiveIndex) (z : Space n × ℝ) (hz : z ∈ Ω) : u k z ∈ Icc 0 a := by
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    obtain ⟨v, hvae, hv, hvb, _⟩ := penaltyClosedHorizonContinuity
      hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k (u k) (G k) (hu k) T (hz.2.trans hzT)
    have hclosed : S T ⊆ closure Q.domain.carrier ×ˢ Icc Q.bottom T :=
      Set.prod_mono subset_closure Ioo_subset_Icc_self
    have heq := Measure.eqOn_open_of_ae_eq hvae (hS T) (hv.1.mono hclosed) (hcont k T)
    have hzS : z ∈ S T := ⟨hz.1, hz.2, hzT⟩
    rw [← heq hzS]
    exact hvb z (hclosed hzS)
  have hm (z : Space n × ℝ) (hz : z ∈ Ω) : Monotone (fun k => u k z) := by
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    exact penalty_order_on_slab_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ u G hu
      (hz.2.trans hzT) (fun k => hcont k T)
      (fun k y hy => (hb k y (hSΩ T hy)).1) z ⟨hz.1, hz.2, hzT⟩
  have hsuper (k : PositiveIndex) : Coefficient.IsSuperparabolic p A Ω (fun z => (u k z : EReal)) :=
    penalty_ray_superparabolic_local hn p hp ν Λ ν₁ A Q a ψ k (u k) (G k) (hu k) (hc k) (hb k)
  refine ⟨?_, monotoneSuperparabolicLimit hn p hp ν Λ ν₁ A Ω a u hsuper hb hm⟩
  intro z hz
  let k₁ : PositiveIndex := ⟨1, Nat.one_pos⟩
  let : Nonempty PositiveIndex := ⟨k₁⟩
  have hupper : BddAbove (range fun k => u k z) := ⟨a, by
    rintro _ ⟨k, rfl⟩
    exact (hb k z hz).2⟩
  exact ⟨(hb k₁ z hz).1.trans (le_ciSup hupper k₁), ciSup_le fun k => (hb k z hz).2⟩

private theorem penalty_profile_norm_bound {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    (b C P : ℝ) (G : Space n × ℝ → HilbertVec n)
    (hGmeas : AEStronglyMeasurable G (volume.restrict (continuation D b)))
    (hGint : IntegrableOn (fun z => ‖G z‖ ^ p.val) (continuation D b))
    (henergy : gradientEnergy p (continuation D b) G ≤ C)
    (w : ℝ → SobolevZero p D.isOpen)
    (hw : AEStronglyMeasurable w (volume.restrict (Ioi b)))
    (hrep : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] fun x => G (x,t))
    (hP : ∀ v : SobolevZero p D.isOpen, ‖v‖ ≤ P * ‖v.val.snd‖) :
    eLpNorm w p.q (volume.restrict (Ioi b)) ≤ ENNReal.ofReal P * ENNReal.ofReal (C ^ p.val⁻¹) := by
  let μ := volume.restrict (continuation D b)
  let m := (volume : Measure ℝ).restrict (Ioi b)
  let F (t : ℝ) := (w t).val.snd
  have hG : MemLp G p.q μ := by
    apply (integrable_norm_rpow_iff hGmeas p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using (show Integrable (fun z => ‖G z‖ ^ p.val) μ from hGint)
  have hprod : (spatialMeasure D.carrier).prod m = μ := Measure.prod_restrict _ _
  have hF : eLpNorm G p.q μ = eLpNorm F p.q m := by
    rw [← hprod]
    exact Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne (hprod.symm ▸ hGmeas) F hrep
  have hbound : eLpNorm G p.q μ ≤ ENNReal.ofReal (C ^ p.val⁻¹) := by
    rw [hG.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, p.q_toReal]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (G z)) _) henergy
      (inv_nonneg.mpr p.pos.le))
  calc
    eLpNorm w p.q m ≤ ENNReal.ofReal P * eLpNorm F p.q m := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw _ p.q
      exact Eventually.of_forall fun t => hP (w t)
    _ = ENNReal.ofReal P * eLpNorm G p.q μ := by rw [hF]
    _ ≤ _ := mul_le_mul_right hbound (ENNReal.ofReal P)

private theorem penalty_initial_average_of_zero_slab_local {n : ℕ} (D : ReferenceDomain n)
    {b c : ℝ} (hbc : b < c) (U : Space n × ℝ → ℝ)
    (hzero : ∀ z ∈ spaceTimeCylinder D.carrier b c, U z = 0) :
    Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D.carrier b U δ δ.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (0 : ℝ≥0∞)) := by
  have hsmall : ∀ᶠ δ : {δ : ℝ // 0 < δ} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      δ.val < c - b :=
    ((show ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < c - b from Iio_mem_nhds (sub_pos.mpr hbc)).filter_mono
      nhdsWithin_le_nhds).comap Subtype.val
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hsmall] with δ hδ
  symm
  rw [positiveInitialSquareAverage_eq_initialSquareAverage, initialSquareAverage]
  have houter : ∫⁻ t in Ioo b (b + δ.val), ∫⁻ x in D.carrier,
      ENNReal.ofReal ((U (x,t)) ^ 2) = 0 := by
    rw [← lintegral_zero (μ := volume.restrict (Ioo b (b + δ.val)))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← lintegral_zero (μ := volume.restrict D.carrier)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [hzero (x,t) ⟨hx, ht.1, by linarith only [ht.2, hδ]⟩]
    simp
  rw [houter, mul_zero]

/-- An initial zero slab gives a vanishing square average. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_initial_average_of_zero_slab
    {n : ℕ} (D : ReferenceDomain n)
    {b c : ℝ} (hbc : b < c) (U : Space n × ℝ → ℝ)
    (hzero : ∀ z ∈ spaceTimeCylinder D.carrier b c, U z = 0) :
    Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D.carrier b U δ δ.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (0 : ℝ≥0∞)) :=
  penalty_initial_average_of_zero_slab_local D hbc U hzero

private theorem penalty_ordered_limit_profile_local {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (D : ReferenceDomain n) (b C : ℝ) (u : ℕ → Space n × ℝ → ℝ)
    (G : ℕ → Space n × ℝ → HilbertVec n)
    (hside : ∀ j, HasZeroLateralProfile p D (Ioi b) (u j) (G j))
    (hGmeas : ∀ j, AEStronglyMeasurable (G j) (volume.restrict (continuation D b)))
    (hGint : ∀ j, IntegrableOn (fun z => ‖G j z‖ ^ p.val) (continuation D b))
    (henergy : ∀ j, gradientEnergy p (continuation D b) (G j) ≤ C)
    (a : ℝ) (ha : 0 ≤ a) (U : Space n × ℝ → ℝ)
    (hUmeas : AEStronglyMeasurable U (volume.restrict (continuation D b)))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict (continuation D b), 0 ≤ u j z ∧ u j z ≤ a)
    (hlim : ∀ᵐ z ∂volume.restrict (continuation D b),
      Tendsto (fun j => u j z) atTop (𝓝 (U z))) :
    ∃ w : ℝ → SobolevZero p D.isOpen, MemLp w p.q (volume.restrict (Ioi b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi b),
        ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] fun x => U (x,t) := by
  choose w hw hrep using hside
  let : NeZero n := ⟨by omega⟩
  obtain ⟨P, _, hP⟩ := ZeroTraceClass.exists_graph_gradient_bound p D.isOpen D.isBounded
  let K : ℝ≥0∞ := ENNReal.ofReal P * ENNReal.ofReal (C ^ p.val⁻¹)
  have hK : K < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hwnorm (j : ℕ) : eLpNorm (w j) p.q (volume.restrict (Ioi b)) ≤ K :=
    penalty_profile_norm_bound p D b C P (G j) (hGmeas j)
      (hGint j) (henergy j) (w j) (hw j).aestronglyMeasurable ((hrep j).mono fun _ ht => ht.2) hP
  have hfinite (j : ℕ) (T : ℝ) :
      eLpNorm (w j) p.q (volume.restrict (Ioo b T)) ≤ K :=
    (eLpNorm_mono_measure (w j)
      (Measure.restrict_mono_set volume Ioo_subset_Ioi_self)).trans (hwnorm j)
  exact Supersolutions.Internal.Continuation.exists_zeroTrace_profile_of_ordered_limit
    p D.toSolverDomain ha u U hUmeas hbound hlim w hw
    (fun j => (hrep j).mono fun _ ht => ht.1) K hK (fun j T _ => hfinite j T)

/-- Recover the zero-trace spatial profile of the ordered penalty limit. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_ordered_limit_profile
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (D : ReferenceDomain n) (b C : ℝ) (u : ℕ → Space n × ℝ → ℝ)
    (G : ℕ → Space n × ℝ → HilbertVec n)
    (hside : ∀ j, HasZeroLateralProfile p D (Ioi b) (u j) (G j))
    (hGmeas : ∀ j, AEStronglyMeasurable (G j) (volume.restrict (continuation D b)))
    (hGint : ∀ j, IntegrableOn (fun z => ‖G j z‖ ^ p.val) (continuation D b))
    (henergy : ∀ j, gradientEnergy p (continuation D b) (G j) ≤ C)
    (a : ℝ) (ha : 0 ≤ a) (U : Space n × ℝ → ℝ)
    (hUmeas : AEStronglyMeasurable U (volume.restrict (continuation D b)))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict (continuation D b), 0 ≤ u j z ∧ u j z ≤ a)
    (hlim : ∀ᵐ z ∂volume.restrict (continuation D b),
      Tendsto (fun j => u j z) atTop (𝓝 (U z))) :
    ∃ w : ℝ → SobolevZero p D.isOpen, MemLp w p.q (volume.restrict (Ioi b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi b),
        ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] fun x => U (x,t) :=
  penalty_ordered_limit_profile_local hn p D b C u G hside hGmeas hGint henergy a ha U hUmeas hbound hlim

private theorem penalty_zero_on_source_free_start_local {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    {c : ℝ} (hbc : Q.bottom < c) (hcψ : ∀ z ∈ tsupport ψ.function, c ≤ z.2)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G)
    (hc : ContinuousOn u (continuation Q.domain Q.bottom)) :
    EqOn u 0 (spaceTimeCylinder Q.domain.carrier Q.bottom c) := by
  let S := spaceTimeCylinder Q.domain.carrier Q.bottom c
  have hS : IsOpen S := Q.domain.isOpen.prod isOpen_Ioo
  have hSΩ : S ⊆ continuation Q.domain Q.bottom := fun _ hz => ⟨hz.1, hz.2.1⟩
  obtain ⟨v, _, _, huniq, _, _, hstart, _⟩ :=
    penaltyContinuation hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k
  have hae : u =ᵐ[volume.restrict S] 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hSΩ) (huniq u ⟨G, hu⟩),
      (hstart c hbc hcψ).1] with z hz hv
    exact hz.trans hv
  exact Measure.eqOn_open_of_ae_eq hae hS (hc.mono hSΩ) continuousOn_const

/-- A continuous penalty ray vanishes on an initial source-free slab. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_zero_on_source_free_start
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    {c : ℝ} (hbc : Q.bottom < c) (hcψ : ∀ z ∈ tsupport ψ.function, c ≤ z.2)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G)
    (hc : ContinuousOn u (continuation Q.domain Q.bottom)) :
    EqOn u 0 (spaceTimeCylinder Q.domain.carrier Q.bottom c) :=
  penalty_zero_on_source_free_start_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ hbc hcψ k u G hu hc

/-- The pointwise penalty limit retains global zero-lateral data and a common initial zero slab. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyLimitZeroData {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (haPos : 0 < a) (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n) (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k)) (hc : ∀ k, ContinuousOn (u k) (continuation Q.domain Q.bottom)) (horder : (∀ k z, z ∈ continuation Q.domain Q.bottom → 0 ≤ u k z ∧ u k z ≤ u (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) z ∧ u (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) z ≤ a)) : HasZeroReferenceValues p Q.domain Q.bottom (fun z => ⨆ k, u k z) ∧ ∃ b, Q.bottom < b ∧ ∀ z ∈ spaceTimeCylinder Q.domain.carrier Q.bottom b, (fun z => ⨆ k, u k z) z = 0 := by
  classical
  let D := Q.domain
  let b := Q.bottom
  let Ω := continuation D b
  let μ := volume.restrict Ω
  let U (z : Space n × ℝ) : ℝ := ⨆ k, u k z
  let index (j : ℕ) : PositiveIndex := ⟨j + 1, Nat.succ_pos j⟩
  have hindex : Function.Surjective index := fun k =>
    ⟨k.val - 1, Subtype.ext (Nat.sub_add_cancel k.property)⟩
  have hΩ : IsOpen Ω := isOpen_continuation D b
  have hbound (k : PositiveIndex) (z : Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ u k z ∧ u k z ≤ a :=
    ⟨(horder k z hz).1, (horder k z hz).2.1.trans (horder k z hz).2.2⟩
  have hpoint : ∀ᵐ z ∂μ, Tendsto (fun j => u (index j) z) atTop (𝓝 (U z)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    have hmono : Monotone (fun j => u (index j) z) :=
      monotone_nat_of_le_succ fun j => (horder (index j) z hz).2.1
    have hupper : BddAbove (range fun j => u (index j) z) :=
      ⟨a, by rintro _ ⟨j, rfl⟩; exact (hbound (index j) z hz).2⟩
    change Tendsto _ _ (𝓝 (sSup (range fun k => u k z)))
    rw [← hindex.range_comp (fun k => u k z), Function.comp_def]
    exact tendsto_atTop_ciSup hmono hupper
  have hUmeas : AEStronglyMeasurable U μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hc (index j)).aestronglyMeasurable hΩ.measurableSet) hpoint
  -- One cutoff around the obstacle support gives a uniform energy bound for the actual rays.
  obtain ⟨η, hη, hηc, hηQ, hη01, hηone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff ψ.compactSupport.isCompact (isOpen_cylinder Q) hψQ
  obtain ⟨V, hVo, hψV, hV⟩ := mem_nhdsSet_iff_exists.mp hηone
  have hψη : tsupport ψ.function ⊆ interior {z | η z = 1} :=
    hψV.trans (interior_maximal hV hVo)
  obtain ⟨C, hC⟩ := penaltyUniformMassEnergy hn p hp ν Λ ν₁ A Q a haPos η hη hηc hηQ hη01
  have henergy (j : ℕ) := hC ψ hψ hψa hψη (index j) (u (index j)) (G (index j)) (hu (index j))
  have hGmeas (j : ℕ) : AEStronglyMeasurable (G (index j)) μ := by
    rw [show μ = volume.restrict (continuation D b) from rfl, ← penalty_slab_cover_local D b,
      aestronglyMeasurable_iUnion_iff]
    intro i
    have hb : b < b + (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact (hu (index j) _ hb).1.1.rawEnergy.2.1
  have hprofile := penalty_ordered_limit_profile_local hn p D b C
    (fun j => u (index j)) (fun j => G (index j)) (fun j => (henergy j).2.2.2.2)
    hGmeas (fun j => (henergy j).2.2.1) (fun j => (henergy j).2.2.2.1)
    a ha U hUmeas
    (fun j => (ae_restrict_mem hΩ.measurableSet).mono fun z hz => hbound (index j) z hz) hpoint
  -- The time minimum of the obstacle support is independent of the penalty index.
  obtain ⟨c, hbc, hcψ⟩ : ∃ c : ℝ, b < c ∧ ∀ z ∈ tsupport ψ.function, c ≤ z.2 := by
    by_cases hne : (tsupport ψ.function).Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := ψ.compactSupport.isCompact.exists_isMinOn hne
        continuous_snd.continuousOn
      exact ⟨z₀.2, (hψQ hz₀).2.1, hmin⟩
    · exact ⟨Q.top, Q.bottom_lt_top, fun z hz => (hne ⟨z, hz⟩).elim⟩
  have hUzero : ∀ z ∈ spaceTimeCylinder D.carrier b c, U z = 0 := by
    intro z hz
    have hzall (k : PositiveIndex) : u k z = 0 :=
      penalty_zero_on_source_free_start_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ hbc hcψ
        k (u k) (G k) (hu k) (hc k) hz
    let : Nonempty PositiveIndex := ⟨index 0⟩
    simp only [U, hzall, ciSup_const]
  exact ⟨⟨hUmeas, hprofile, penalty_initial_average_of_zero_slab_local D hbc U hUzero⟩, c, hbc, hUzero⟩


/-- The noncontact region below a finite horizon satisfies the stopped comparison hypotheses. -/
private theorem penalty_noncontact_comparison_data {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n)
    (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G) (T : ℝ) (hbT : Q.bottom < T)
    (hcT : HasClosedZeroValues Q.domain Q.bottom T u)
    (v : Space n × ℝ → EReal)
    (hv : Coefficient.IsSuperparabolic p A (continuation Q.domain Q.bottom) v)
    (hψv : ∀ z ∈ continuation Q.domain Q.bottom, 0 ≤ v z ∧ (ψ.function z : EReal) ≤ v z) :
    let U := spaceTimeCylinder Q.domain.carrier Q.bottom T ∩ {y | ψ.function y < u y}
    IsOpen U ∧ Bornology.IsBounded U ∧ Coefficient.IsSuperparabolic p A U v ∧
      ∃ w : Space n × ℝ → EReal, Coefficient.IsSubparabolic p A U w ∧
        EqOn w (fun z => (u z : EReal)) U ∧
        ∀ y ∈ frontier U, y.2 < T →
          (⊥ : EReal) < liminf v (𝓝[U] y) ∧ limsup w (𝓝[U] y) < ⊤ ∧
            limsup w (𝓝[U] y) ≤ liminf v (𝓝[U] y) := by
  classical
  let S := spaceTimeCylinder Q.domain.carrier Q.bottom T
  let C := closure Q.domain.carrier ×ˢ Icc Q.bottom T
  let U := S ∩ {y | ψ.function y < u y}
  have hS : IsOpen S := Q.domain.isOpen.prod isOpen_Ioo
  have hSC : S ⊆ C := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hSΩ : S ⊆ continuation Q.domain Q.bottom := fun _ hy => ⟨hy.1, hy.2.1⟩
  have hUS : U ⊆ S := inter_subset_left
  have hUΩ := hUS.trans hSΩ
  have huS : ContinuousOn u S := hcT.1.mono hSC
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact inter_mem (hS.mem_nhds hy.1)
      (hψ.continuousAt.eventually_lt ((huS y hy.1).continuousAt (hS.mem_nhds hy.1)) hy.2)
  have hCclosed : IsClosed C := isClosed_closure.prod isClosed_Icc
  have hUC : closure U ⊆ C := closure_minimal (hUS.trans hSC) hCclosed
  have hUbdd : Bornology.IsBounded U :=
    (Q.domain.isBounded.closure.prod isCompact_Icc.isBounded).subset (subset_closure.trans hUC)
  obtain ⟨w₀, hw₀, hw₀c, hw₀b, _⟩ :=
    penaltyClosedHorizonContinuity hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k u G hu T hbT
  have heq := Measure.eqOn_open_of_ae_eq hw₀ hS (hw₀c.1.mono hSC) huS
  have hlocal : Coefficient.Internal.locallyBoundedValues U u := by
    intro y _
    refine ⟨a, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    have hb := hw₀b x (hSC (hUS hx))
    rw [← heq (hUS hx)]
    exact (abs_of_nonneg hb.1).trans_le hb.2
  -- Restrict the original equation and gradient to the open noncontact region.
  have he := ((hu T hbT).1).restrict hU hUS
  have hsub : Coefficient.IsWeakSubsolution p A U u := by
    refine ⟨G, ⟨he.1.isOpen, he.1.localBochnerSobolev, he.1.coherent,
      he.1.integrableTests, MemLp.zero⟩, fun φ _ => ?_⟩
    rw [he.2 φ]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    have hgap : ψ.function y ≤ u y := le_of_lt hy.2
    simp only [penaltySource, max_eq_right (sub_nonpos.mpr hgap), Pi.zero_apply,
      mul_zero, zero_mul]
  let w (y : Space n × ℝ) : EReal :=
    @dite EReal (y ∈ U) (Classical.propDecidable _)
      (fun hy => -essLiminf U (fun x => -u x) ⟨y, hy⟩) (fun _ => 0)
  have hw : Coefficient.IsSubparabolic p A U w :=
    (Internal.weakToComparison hn p hp ν Λ ν₁ A U hU u hlocal).2 hsub
  have hwEq (y : Space n × ℝ) (hy : y ∈ U) : w y = (u y : EReal) := by
    have hneg : ContinuousAt (fun x => -u x) y :=
      (huS y (hUS hy)).neg.continuousAt (hS.mem_nhds (hUS hy))
    have hlim := Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      U hU (fun x => -u x) ⟨y, hy⟩ hneg
    simp only [w, dif_pos hy, hlim, EReal.coe_neg, neg_neg]
  have hboundary (y : Space n × ℝ) (hy : y ∈ frontier U) (hyT : y.2 < T) :
      (⊥ : EReal) < liminf v (𝓝[U] y) ∧ limsup w (𝓝[U] y) < ⊤ ∧
        limsup w (𝓝[U] y) ≤ liminf v (𝓝[U] y) := by
    have hyC := hUC (frontier_subset_closure hy)
    have hupper : limsup w (𝓝[U] y) ≤ (u y : EReal) := by
      rw [limsup_congr (eventually_mem_nhdsWithin.mono fun x hx => hwEq x hx)]
      exact upperSemicontinuousWithinAt_iff_limsup_le.mp
        (((continuous_coe_real_ereal.comp_continuousOn hcT.1).upperSemicontinuousOn
          y hyC).mono (hUS.trans hSC))
    have hlower : (u y : EReal) ≤ liminf v (𝓝[U] y) := by
      by_cases hyS : y ∈ S
      · have hyU : y ∉ U := ((hU.frontier_eq ▸ hy).2)
        have hyψ : u y ≤ ψ.function y :=
          le_of_not_gt fun hlt => hyU ⟨hyS, hlt⟩
        have hvlim : v y ≤ liminf v (𝓝[U] y) :=
          lowerSemicontinuousWithinAt_iff_le_liminf.mp
            ((hv.2.1 y (hSΩ hyS)).mono hUΩ)
        exact (EReal.coe_le_coe_iff.mpr hyψ).trans ((hψv y (hSΩ hyS)).2.trans hvlim)
      · have hzero : u y = 0 := by
          rcases eq_or_lt_of_le hyC.2.1 with htime | htime
          · have heq : y = (y.1, Q.bottom) := Prod.ext rfl htime.symm
            rw [heq]
            exact hcT.2.1 y.1 hyC.1
          · have hyD : y.1 ∉ Q.domain.carrier := fun hyD => hyS ⟨hyD, htime, hyT⟩
            have hyfront : y.1 ∈ frontier Q.domain.carrier := by
              rw [Q.domain.isOpen.frontier_eq]
              exact ⟨hyC.1, hyD⟩
            exact hcT.2.2 y.1 hyfront y.2 hyC.2
        rw [hzero, EReal.coe_zero]
        exact le_liminf_of_le (h := eventually_mem_nhdsWithin.mono
          fun x hx => (hψv x (hUΩ hx)).1)
    exact ⟨(EReal.bot_lt_coe (u y)).trans_le hlower,
      hupper.trans_lt (EReal.coe_lt_top (u y)), hupper.trans hlower⟩
  exact ⟨hU, hUbdd, hv.restrict hU hUΩ, w, hw, fun y hy => hwEq y hy, hboundary⟩

/-- Every penalized ray lies below each nonnegative superparabolic obstacle majorant. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyNoncontactComparison {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (hu : HasPenaltyRay p A Q ψ k u G) (hc : ∀ T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T u) (v : Space n × ℝ → EReal) (hv : PParabolic.Coefficient.IsSuperparabolic p A (continuation Q.domain Q.bottom) v) (hψv : ∀ z ∈ continuation Q.domain Q.bottom, 0 ≤ v z ∧ (ψ.function z : EReal) ≤ v z) : ∀ z ∈ continuation Q.domain Q.bottom, (u z : EReal) ≤ v z := by
  intro z hz
  by_cases hψz : ψ.function z < u z
  · let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    have hbT : Q.bottom < T := hz.2.trans hzT
    obtain ⟨hU, hUbdd, hvU, w, hw, hwEq, hboundary⟩ :=
      penalty_noncontact_comparison_data hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ
        k u G hu T hbT (hc T hbT) v hv hψv
    have hzU : z ∈ spaceTimeCylinder Q.domain.carrier Q.bottom T ∩
        {y | ψ.function y < u y} := ⟨⟨hz.1, hz.2, hzT⟩, hψz⟩
    have horder := Internal.stoppedOpenSetComparison hn p hp ν Λ ν₁ A _ hU hUbdd T v w
      hvU hw hboundary z hzU hzT
    simpa only [hwEq hzU] using horder
  · exact (EReal.coe_le_coe_iff.mpr (le_of_not_gt hψz)).trans (hψv z hz).2

/-- Each penalty ray lies below the lower semicontinuous reduction of its obstacle. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyBelowBalayage {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (hu : HasPenaltyRay p A Q ψ k u G) (hc : ∀ T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T u) : ∀ z : continuation Q.domain Q.bottom, (u z.val : EReal) ≤ balayage p A Q.domain Q.bottom ψ z := by
  have hΩ := isOpen_continuation Q.domain Q.bottom
  have huContinuous : ContinuousOn u (continuation Q.domain Q.bottom) := by
    intro y hy
    let T := y.2 + 1
    have hyT : y.2 < T := lt_add_one _
    let S := spaceTimeCylinder Q.domain.carrier Q.bottom T
    have hyS : y ∈ S := ⟨hy.1, hy.2, hyT⟩
    have hS : IsOpen S := Q.domain.isOpen.prod isOpen_Ioo
    have huS : ContinuousOn u S :=
      (hc T (hy.2.trans hyT)).1.mono (Set.prod_mono subset_closure Ioo_subset_Icc_self)
    exact ((huS y hyS).continuousAt (hS.mem_nhds hyS)).continuousWithinAt
  have hle : ∀ y : continuation Q.domain Q.bottom,
      (u y.val : EReal) ≤ Coefficient.pointwiseReduction p A Q.domain Q.bottom ψ y := by
    intro y
    refine le_iInf fun v => ?_
    exact penaltyNoncontactComparison hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ
      k u G hu hc v.val ⟨hΩ, v.property.1⟩ v.property.2 y.val y.property
  intro z
  exact (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope _ hΩ _).2.2
    (fun y => (u y : EReal))
    (continuous_coe_real_ereal.comp_continuousOn huContinuous).lowerSemicontinuousOn
    (fun y hy => hle ⟨y, hy⟩) z.val z.property

open Regularity.LocalEnergy.Degenerate (measureToPointCylinder)
open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCube measureToPointCenteredFactor measureToPointCenteredFactor_bounds)

private theorem penalty_centered_cylinder_eq {n : ℕ} (p : Exponent) (z : Space n × ℝ)
    {r : ℝ} (hr : 0 < r) :
    measureToPointCylinder z.1 z.2 r p = Metric.ball z.1 r ×ˢ Metric.ball z.2 (r ^ p.val) := by
  ext y
  simp only [measureToPointCylinder, measureToPointBackwardCube, mem_prod, mem_ofPred_eq,
    Metric.mem_ball, Real.dist_eq, dist_pi_lt_iff hr, mem_Ioo, Real.rpow_eq_pow, abs_lt]
  constructor <;> rintro ⟨hs, hl, hu⟩ <;> exact ⟨hs, by linarith, by linarith⟩

/-- A fixed cutoff mass bound makes the low set small on an interior cylinder
on which the obstacle exceeds the tested level by a fixed amount. -/
private theorem penalty_small_low_set {n : ℕ} {Q S : Set (Space n × ℝ)}
    (hS : IsOpen S) (hSQ : S ⊆ Q) {z₀ : Space n × ℝ} (hz₀ : z₀ ∈ S)
    (hSfin : volume S ≠ ⊤)
    {ψ : Space n × ℝ → ℝ} {M d β C : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hψ : ∀ z ∈ S, M + d ≤ ψ z) :
    ∃ N : PositiveIndex, ∀ (u : Space n × ℝ → ℝ),
      Integrable (penaltySource N ψ u) (volume.restrict Q) →
      (∫ z in Q, penaltySource N ψ u z) ≤ C →
      volume {y | y ∈ S ∧ u y ≤ M} ≤ ENNReal.ofReal β * volume S := by
  let m := (ENNReal.ofReal β * volume S).toReal
  have hSpos : 0 < volume S := hS.measure_pos volume ⟨z₀, hz₀⟩
  have hm : 0 < m := ENNReal.toReal_pos
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hβ).ne' hSpos.ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (d * m))
  let N := k + 1
  have hN : 0 < N := Nat.succ_pos k
  have hlarge : C < ((N : ℝ) * d) * m := by
    have hk' : C / (d * m) < (N : ℝ) := hk.trans_le (by exact_mod_cast Nat.le_succ k)
    calc
      C < (N : ℝ) * (d * m) := (div_lt_iff₀ (mul_pos hd hm)).mp hk'
      _ = ((N : ℝ) * d) * m := (mul_assoc ..).symm
  refine ⟨⟨N, hN⟩, fun u hf hmass => ?_⟩
  let f := penaltySource ⟨N, hN⟩ ψ u
  let E := {y | y ∈ S ∧ u y ≤ M}
  have hEf : E ⊆ {y | (N : ℝ) * d ≤ f y} := by
    intro y hy
    have hy' : d ≤ ψ y - u y := by linarith only [hψ y hy.1, hy.2]
    exact mul_le_mul_of_nonneg_left (hy'.trans (le_max_left _ _)) (Nat.cast_nonneg N)
  have hf0 : ∀ y, 0 ≤ f y := fun _ => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict S)
    (ae_of_all _ hf0) (hf.mono_measure (Measure.restrict_mono_set _ hSQ)) ((N : ℝ) * d)
  have hmark' : ((N : ℝ) * d) * (volume E).toReal ≤ ∫ y in S, f y := by
    rw [measureReal_def, Measure.restrict_apply' hS.measurableSet] at hmark
    change ((N : ℝ) * d) * _ ≤ _ at hmark
    apply le_trans _ hmark
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg N) hd.le)
    exact ENNReal.toReal_mono (ne_of_lt ((measure_mono inter_subset_right).trans_lt hSfin.lt_top))
      (measure_mono fun y hy => ⟨hEf hy, hy.1⟩)
  have hInt : (∫ y in S, f y) ≤ ∫ y in Q, f y :=
    integral_mono_measure (Measure.restrict_mono_set _ hSQ) (ae_of_all _ hf0) hf
  by_contra! hbad
  have hbad' : m < (volume E).toReal := (ENNReal.toReal_lt_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)
    (ne_of_lt ((measure_mono (show E ⊆ S from fun _ hy => hy.1)).trans_lt hSfin.lt_top))).mpr hbad
  have hpos : 0 < (N : ℝ) * d := mul_pos (Nat.cast_pos.mpr hN) hd
  exact (not_lt_of_ge ((hmark'.trans hInt).trans hmass))
    (hlarge.trans (mul_lt_mul_of_pos_left hbad' hpos))

/-- The uniform reaction mass controls the first low set in the structural
lower iteration at any interior point. -/
private theorem penalty_pointwise_contact {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    {Q : Set (Space n × ℝ)} (hQ : IsOpen Q) (hQfin : volume Q ≠ ⊤)
    {ψ : Space n × ℝ → ℝ} (hψ : Continuous ψ)
    {u : PositiveIndex → Space n × ℝ → ℝ} {G : PositiveIndex → Space n × ℝ → HilbertVec n}
    (hw : ∀ N, _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (u N) (G N) (penaltySource N ψ (u N)))
    (hu : ∀ N, ContinuousOn (u N) Q)
    (hu0 : ∀ N, ∀ z ∈ Q, 0 ≤ u N z)
    (C : ℝ) (hmass : ∀ N, (∫ y in Q, penaltySource N ψ (u N) y) ≤ C)
    (h : ℝ) (hh : 0 < h) (z : Space n × ℝ) (hz : z ∈ Q) :
    ∃ N : PositiveIndex, ψ z < u N z + h := by
  by_cases hsmall : ψ z ≤ h / 2
  · exact ⟨⟨1, Nat.one_pos⟩, by linarith only [hsmall, hh, hu0 ⟨1, Nat.one_pos⟩ z hz]⟩
  let M := ψ z - h / 4
  let d := h / 8
  let θ := (ψ z - h / 2) / M
  have hM : 0 < M := by dsimp [M]; linarith only [not_le.mp hsmall, hh]
  have hd : 0 < d := div_pos hh (by norm_num)
  have hθ : 0 < θ := div_pos (sub_pos.mpr (not_le.mp hsmall)) hM
  have hθ1 : θ < 1 := (div_lt_one hM).mpr (by dsimp [M]; linarith only [hh])
  obtain ⟨β, hβ, _, hlevel⟩ :=
    Harnack.exists_centered_lower_iteration n hn p hA.ν_pos hA.Λ_pos θ M hθ hθ1 hM
  have hzU : z ∈ Q ∩ ψ ⁻¹' Ioi (M + d) :=
    ⟨hz, by change M + d < ψ z; dsimp [M, d]; linarith only [hh]⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp
    (hQ.inter (isOpen_Ioi.preimage hψ)) z hzU
  let r := min (ρ / 2) 1
  have hr : 0 < r := lt_min (div_pos hρ (by norm_num)) zero_lt_one
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith only [hρ])
  have hrp : r ^ p.val ≤ r := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hr (min_le_right _ _) p.one_lt.le :
        r ^ p.val ≤ r ^ (1 : ℝ))
  let S := measureToPointCylinder z.1 z.2 r p
  have hSball : S = Metric.ball z.1 r ×ˢ Metric.ball z.2 (r ^ p.val) :=
    penalty_centered_cylinder_eq p z hr
  have hS : IsOpen S := hSball ▸ Metric.isOpen_ball.prod Metric.isOpen_ball
  have hzS : z ∈ S := by
    rw [hSball]
    exact ⟨Metric.mem_ball_self hr, Metric.mem_ball_self (Real.rpow_pos_of_pos hr _)⟩
  have hScl : closure S ⊆ Q ∩ ψ ⁻¹' Ioi (M + d) := by
    apply (closure_minimal (t := Metric.closedBall z r) ?_ Metric.isClosed_closedBall).trans
    · exact (Metric.closedBall_subset_ball hrρ).trans hρU
    · rw [hSball]
      intro y hy
      exact Metric.mem_closedBall.mpr (by
        rw [Prod.dist_eq]
        exact max_le (Metric.mem_ball.mp hy.1).le ((Metric.mem_ball.mp hy.2).le.trans hrp))
  have hSQ : S ⊆ Q := subset_closure.trans (hScl.trans inter_subset_left)
  have hSfin : volume S ≠ ⊤ := ne_of_lt ((measure_mono hSQ).trans_lt hQfin.lt_top)
  obtain ⟨N, hNsmall⟩ := penalty_small_low_set hS hSQ hzS hSfin hd hβ
    (fun y hy => (hScl (subset_closure hy)).2.le)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQfin
  have hf := ((hw N).1.source_memLp.mono_exponent (show (1 : ℝ≥0∞) ≤ ⊤ from le_top))
  have hbad := hNsmall (u N) (memLp_one_iff_integrable.mp hf) (hmass N)
  have hsuper := penalty_weak_supersolution p A (hw N)
  have hfloor : ∀ᵐ y ∂volume.restrict S, (0 : ℝ) ≤ u N y :=
    (ae_restrict_mem hS.measurableSet).mono fun y hy => hu0 N y (hSQ hy)
  have hlow := hlevel A Q hQ z.1 z.2 r 0 hr (hScl.trans inter_subset_left) (u N) (G N)
    hsuper hfloor (by simpa only [zero_add] using hbad)
  let r' := measureToPointCenteredFactor p * r
  let S' := measureToPointCylinder z.1 z.2 r' p
  have hr' : 0 < r' := mul_pos (measureToPointCenteredFactor_bounds p).1 hr
  have hS'ball : S' = Metric.ball z.1 r' ×ˢ Metric.ball z.2 (r' ^ p.val) :=
    penalty_centered_cylinder_eq p z hr'
  have hS' : IsOpen S' := hS'ball ▸ Metric.isOpen_ball.prod Metric.isOpen_ball
  have hzS' : z ∈ S' := by
    rw [hS'ball]
    exact ⟨Metric.mem_ball_self hr', Metric.mem_ball_self (Real.rpow_pos_of_pos hr' _)⟩
  have hfactor : measureToPointCenteredFactor p ≤ 1 :=
    (measureToPointCenteredFactor_bounds p).2.le.trans (by norm_num)
  have hr'r : r' ≤ r := mul_le_of_le_one_left hr.le hfactor
  have hS'Q : S' ⊆ Q := by
    rw [hS'ball]
    exact (Set.prod_mono (Metric.ball_subset_ball hr'r)
      (Metric.ball_subset_ball (Real.rpow_le_rpow hr'.le hr'r p.pos.le))).trans (hSball ▸ hSQ)
  have heq : EqOn (fun y => max (θ * M) (u N y)) (u N) S' :=
    Measure.eqOn_open_of_ae_eq
      (hlow.mono fun _ hy => max_eq_right (by simpa only [zero_add] using hy))
      hS' (ContinuousOn.sup continuousOn_const ((hu N).mono hS'Q)) ((hu N).mono hS'Q)
  have hzlow := (le_max_left (θ * M) (u N z)).trans (heq hzS').le
  rw [show θ * M = ψ z - h / 2 from div_mul_cancel₀ _ hM.ne'] at hzlow
  exact ⟨N, by linarith only [hzlow, hh]⟩

/-- Closed slab representatives agree on their overlaps and give a single continuous ray. -/
private theorem penalty_continuous_ray_local {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G) :
    ∃ v, HasPenaltyRay p A Q ψ k v G ∧
      (∀ T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T v) ∧
      ContinuousOn v (continuation Q.domain Q.bottom) ∧
      ∀ z ∈ continuation Q.domain Q.bottom, v z ∈ Icc 0 a := by
  let D := Q.domain
  let b := Q.bottom
  let S (T : ℝ) := spaceTimeCylinder D.carrier b T
  let B (T : ℝ) := closure D.carrier ×ˢ Icc b T
  have hS (T : ℝ) : IsOpen (S T) := D.isOpen.prod isOpen_Ioo
  have hSB (T : ℝ) : S T ⊆ B T := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hclosure {T : ℝ} (hT : b < T) : closure (S T) = B T := by
    change closure (D.carrier ×ˢ Ioo b T) = B T
    rw [closure_prod_eq, closure_Ioo hT.ne]
  choose w hw hclosed hbound _ using fun T hT =>
    penaltyClosedHorizonContinuity hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k u G hu T hT
  have hagree {T V : ℝ} (hT : b < T) (hV : b < V) (hTV : T ≤ V) :
      EqOn (w T hT) (w V hV) (B T) := by
    have hsub : B T ⊆ B V := Set.prod_mono Subset.rfl (Icc_subset_Icc_right hTV)
    have h₁ : ContinuousOn (w T hT) (B T) := (hclosed T hT).1
    have h₂ : ContinuousOn (w V hV) (B T) := (hclosed V hV).1.mono hsub
    have hae : w T hT =ᵐ[volume.restrict (S T)] w V hV := by
      filter_upwards [hw T hT, ae_mono (Measure.restrict_mono_set _ (penalty_slab_subset_local D hTV))
        (hw V hV)] with z hz hz'
      exact hz.trans hz'.symm
    exact (Measure.eqOn_open_of_ae_eq hae (hS T) (h₁.mono (hSB T)) (h₂.mono (hSB T))).of_subset_closure
      h₁ h₂ (hSB T) (hclosure hT).symm.subset
  let top (z : Space n × ℝ) := max b z.2 + 1
  have htop (z : Space n × ℝ) : b < top z :=
    (le_max_left _ _).trans_lt (lt_add_one _)
  let v (z : Space n × ℝ) := w (top z) (htop z) z
  have hv (T : ℝ) (hT : b < T) : EqOn v (w T hT) (B T) := by
    intro z hz
    have hz' : z ∈ B (top z) :=
      ⟨hz.1, hz.2.1, (le_max_right b z.2).trans (lt_add_one _).le⟩
    rcases le_total (top z) T with h | h
    · exact hagree (htop z) hT h hz'
    · exact (hagree hT (htop z) h hz).symm
  have hc (T : ℝ) (hT : b < T) : HasClosedZeroValues D b T v := by
    obtain ⟨hcont, hbase, hside⟩ := hclosed T hT
    exact ⟨hcont.congr (hv T hT), fun x hx => (hv T hT ⟨hx, le_rfl, hT.le⟩).trans (hbase x hx),
      fun x hx t ht => (hv T hT ⟨frontier_subset_closure hx, ht⟩).trans (hside x hx t ht)⟩
  refine ⟨v, ?_, hc, ?_, ?_⟩
  · intro T hT
    have heq : u =ᵐ[volume.restrict (S T)] v := by
      filter_upwards [ae_restrict_mem (hS T).measurableSet, hw T hT] with z hz hwu
      exact hwu.symm.trans (hv T hT (hSB T hz)).symm
    exact penalty_slab_congr_local (ν := ν) (Λ := Λ) (hu T hT) heq .rfl
      (heq.mono fun z hz => by rw [penaltySource, penaltySource, hz])
  · intro z hz
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    have hzS : z ∈ S T := ⟨hz.1, hz.2, hzT⟩
    have hvS := (hc T (hz.2.trans hzT)).1.mono (hSB T)
    exact ((hvS z hzS).continuousAt ((hS T).mem_nhds hzS)).continuousWithinAt
  · intro z hz
    have hzB : z ∈ B (top z) := ⟨subset_closure hz.1, hz.2.le,
      (le_max_right b z.2).trans (lt_add_one _).le⟩
    exact hbound (top z) (htop z) z hzB

/-- Choose a bounded continuous penalty representative with zero closed-slab data. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_continuous_ray
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G) :
    ∃ v, HasPenaltyRay p A Q ψ k v G ∧
      (∀ T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T v) ∧
      ContinuousOn v (continuation Q.domain Q.bottom) ∧
      ∀ z ∈ continuation Q.domain Q.bottom, v z ∈ Icc 0 a :=
  penalty_continuous_ray_local hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k u G hu

/-- A uniform reaction mass bound and the lower iteration give a single shifted
penalty that dominates the obstacle on the entire ray. -/
private theorem penalty_shift_majorizes {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 < a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n)
    (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k))
    (hc : ∀ k, ContinuousOn (u k) (continuation Q.domain Q.bottom))
    (hb : ∀ k z, z ∈ continuation Q.domain Q.bottom → u k z ∈ Icc 0 a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k, ∀ z ∈ continuation Q.domain Q.bottom, ψ.function z ≤ u k z + ε := by
  classical
  let Ω := continuation Q.domain Q.bottom
  let S := cylinder Q
  have hS : IsOpen S := isOpen_cylinder Q
  have hSΩ : S ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hSfin : volume S ≠ ⊤ :=
    ((measure_mono (show S ⊆ closure Q.domain.carrier ×ˢ Icc Q.bottom Q.top from
        Set.prod_mono subset_closure Ioo_subset_Icc_self)).trans_lt
      (Q.domain.isBounded.isCompact_closure.prod isCompact_Icc).measure_lt_top).ne
  obtain ⟨η, hη, hηc, hηQ, hη01, hηone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff ψ.compactSupport.isCompact hS hψQ
  obtain ⟨V, hVo, hψV, hV⟩ := mem_nhdsSet_iff_exists.mp hηone
  have hψη : tsupport ψ.function ⊆ interior {z | η z = 1} :=
    hψV.trans (interior_maximal hV hVo)
  obtain ⟨C, hC⟩ := penaltyUniformMassEnergy hn p hp ν Λ ν₁ A Q a ha η hη hηc hηQ hη01
  have hmass (k : PositiveIndex) : (∫ z in S, penaltySource k ψ.function (u k) z) ≤ C := by
    obtain ⟨hint, hmass, _⟩ := hC ψ hψ hψa hψη k (u k) (G k) (hu k)
    exact (integral_mono_measure (Measure.restrict_mono_set _ hSΩ)
      (ae_of_all _ fun z => mul_nonneg (Nat.cast_nonneg k.val) (le_max_right (ψ.function z - u k z) 0))
      hint).trans hmass
  have hcont (k : PositiveIndex) : ContinuousOn (u k) S := (hc k).mono hSΩ
  have hnonneg (k : PositiveIndex) (z : Space n × ℝ) (hz : z ∈ S) : 0 ≤ u k z :=
    (hb k z (hSΩ hz)).1
  let U (k : PositiveIndex) := S ∩ (fun z => u k z + ε - ψ.function z) ⁻¹' Ioi 0
  have hU (k : PositiveIndex) : IsOpen (U k) :=
    (((hcont k).add continuousOn_const).sub hψ.continuousOn).isOpen_inter_preimage hS isOpen_Ioi
  have hcover : tsupport ψ.function ⊆ ⋃ k, U k := by
    intro z hz
    obtain ⟨k, hk⟩ := penalty_pointwise_contact hn p (ν := ν) (Λ := Λ) A
      hS hSfin hψ (fun j => (hu j Q.top Q.bottom_lt_top).1) hcont hnonneg C hmass ε hε z (hψQ hz)
    exact mem_iUnion.mpr ⟨k, hψQ hz, sub_pos.mpr hk⟩
  obtain ⟨F, hF⟩ := ψ.compactSupport.elim_finite_subcover U hU hcover
  let k : PositiveIndex := ⟨F.sup Subtype.val + 1, Nat.succ_pos _⟩
  refine ⟨k, fun z hz => ?_⟩
  by_cases hzK : z ∈ tsupport ψ.function
  · obtain ⟨j, hjF, hzj⟩ := mem_iUnion₂.mp (hF hzK)
    have hjk : j ≤ k := (Finset.le_sup (f := Subtype.val) hjF).trans (Nat.le_succ _)
    have hmono := penalty_order_on_slab_local hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ
      u G hu Q.bottom_lt_top hcont hnonneg z (hψQ hzK)
    exact (sub_pos.mp hzj.2).le.trans (add_le_add_left (hmono hjk) ε)
  · rw [image_eq_zero_of_notMem_tsupport hzK]
    exact add_nonneg (hb k z hz).1 hε.le

/-- The balayage lies between an actual continuous penalty and its arbitrarily small shift. -/
private theorem penalty_balayage_sandwich {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 < a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) :
    ∀ ε : ℝ, 0 < ε → ∃ w : Space n × ℝ → ℝ,
      ContinuousOn w (continuation Q.domain Q.bottom) ∧
      ∀ z : continuation Q.domain Q.bottom, (w z.val : EReal) ≤
        balayage p A Q.domain Q.bottom ψ z ∧
        balayage p A Q.domain Q.bottom ψ z ≤ ((w z.val + ε : ℝ) : EReal) := by
  classical
  have hray (k : PositiveIndex) := penaltyContinuation hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ k
  choose v G hv _ _ _ _ _ using hray
  choose u hu hclosed hc hb using fun k =>
    penalty_continuous_ray_local hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ k (v k) (G k) (hv k)
  intro ε hε
  obtain ⟨k, hmajor⟩ := penalty_shift_majorizes hn p hp ν Λ ν₁ A Q a ha
    ψ hψ hψa hψQ u G hu hc hb ε hε
  let Ω := continuation Q.domain Q.bottom
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  have hsuper := penalty_ray_superparabolic_local hn p hp ν Λ ν₁ A Q a ψ k (u k) (G k) (hu k) (hc k) (hb k)
  have hshift := ((Internal.constantShift p A Ω hΩ (u k) (fun z => (u k z : EReal)) ε).2.2.2.1).mp hsuper
  let W : Coefficient.Internal.pointwiseMajorants p A Ω ψ.function :=
    ⟨fun z => ((u k z + ε : ℝ) : EReal), by simpa only [EReal.coe_add] using hshift.2,
      fun z hz => ⟨by rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.mpr (add_nonneg (hb k z hz).1 hε.le),
        EReal.coe_le_coe_iff.mpr (hmajor z hz)⟩⟩
  refine ⟨u k, hc k, fun z => ⟨penaltyBelowBalayage hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ
    k (u k) (G k) (hu k) (hclosed k) z, ?_⟩⟩
  have hminor := (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω hΩ
    (Coefficient.Internal.pointwiseReduction p A Ω ψ.function)).2.1 z.val z.property
  exact hminor.trans (iInf_le
    (fun v : Coefficient.Internal.pointwiseMajorants p A Ω ψ.function => v.val z.val) W)

/-- The continuous obstacle potential agrees with the literal ray balayage. -/
theorem _root_.PParabolic.Coefficient.Internal.continuousObstacleInterior {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) : ∃ v : Space n × ℝ → ℝ, IsObstaclePotential p A Q ψ v ∧ ContinuousOn v (continuation Q.domain Q.bottom) := by
  classical
  let Ω := continuation Q.domain Q.bottom
  let R (z : Ω) := balayage p A Q.domain Q.bottom ψ z
  let v (z : Space n × ℝ) := if hz : z ∈ Ω then (R ⟨z, hz⟩).toReal else 0
  have happrox := penalty_balayage_sandwich hn p hp ν Λ ν₁ A Q (a + 1)
    (by linarith only [ha]) ψ hψ (fun z => (hψa z).trans (le_add_of_nonneg_right zero_le_one)) hψQ
  obtain ⟨w, _, hw⟩ := happrox 1 zero_lt_one
  have hvalue : IsObstaclePotential p A Q ψ v := by
    intro z
    have hz := hw z
    change ((if hy : z.val ∈ Ω then (R ⟨z.val, hy⟩).toReal else 0 : ℝ) : EReal) = R z
    rw [dif_pos z.property]
    exact EReal.coe_toReal (ne_of_lt (hz.2.trans_lt (EReal.coe_lt_top _)))
      (ne_of_gt ((EReal.bot_lt_coe _).trans_le hz.1))
  refine ⟨v, hvalue, ?_⟩
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  have hε₃ : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨u, huc, hu⟩ := happrox (ε / 3) hε₃
  have hbound (y : Space n × ℝ) (hy : y ∈ Ω) :
      u y ≤ v y ∧ v y ≤ u y + ε / 3 := by
    have he := hu ⟨y, hy⟩
    rw [← hvalue ⟨y, hy⟩] at he
    exact ⟨EReal.coe_le_coe_iff.mp he.1, EReal.coe_le_coe_iff.mp he.2⟩
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousOn_iff.mp huc z hz (ε / 3) hε₃
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  have huv := abs_lt.mp (by simpa only [Real.dist_eq] using hδu y hy hdist :
    |u y - u z| < ε / 3)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [huv.1, (hbound y hy).1, (hbound z hz).2, hε],
    by linarith only [huv.2, (hbound y hy).2, (hbound z hz).1, hε]⟩

end Continuation

end

end PParabolic.Coefficient.Internal
