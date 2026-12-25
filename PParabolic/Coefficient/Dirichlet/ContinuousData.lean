/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Coefficient.Equation.Levels
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.SmoothExtension
public import PParabolic.Regularity.Coefficient.Propagation.FinitePropagation
public import PParabolic.Regularity.Continuity.ParabolicSobolevAllDimensions
public import PParabolic.Coefficient.Equation.Evolution
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.DualTestIntegrability
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphDualDensity
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.OriginalLiftWeak
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore
public import PParabolic.Coefficient.Resolutivity.Compactness
public import PParabolic.Coefficient.Equation.SourceRestriction
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GeneratorIdentity
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceGradientLp
public import PParabolic.FunctionSpaces.ParabolicSobolev.FluxDual
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.BoundaryMeasurable
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffEnergy
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffProfile
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyAction
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeightedEntropyTimeChainUnconditional
public import PParabolic.Equation.Weak.Testing.TestDerivatives
public import PParabolic.Coefficient.Regularity.InteriorModulus
public import PParabolic.Coefficient.Comparison.FittedCover
import all PParabolic.Regularity.Coefficient.Harnack.Plateau
import all PParabolic.Regularity.Coefficient.Harnack.Tests
import all PParabolic.Regularity.Coefficient.Propagation.ZeroBottomEnergy
import all PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Regularity.Continuity.LogarithmicClock
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup


/-! Initial estimates and smooth boundary data for the coefficient comparison
argument in A.2. -/


@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (spatialMeasure W10pFunction quantitativePhysicalBall)

/-- The small-seed form of DiB I.4.1, used in A.2 and B.2. -/
theorem tendsto_zero_of_small_power_recurrence (K B α : ℝ)
    (hK : 0 < K) (hB : 1 < B) (hα : 0 < α) :
    ∃ δ > 0, ∀ Y : ℕ → ℝ, (∀ i, 0 ≤ Y i) → Y 0 ≤ δ →
      (∀ i : ℕ, Y (i + 1) ≤ K * B ^ i * (Y i) ^ (1 + α)) →
      Tendsto Y atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    Propagation.exists_small_clock (γ := 1 + α) hK hB hα
  refine ⟨δ, hδ, fun Y hY hY₀ hstep => ?_⟩
  let Z : ℕ → ℝ := fun i => Y i / δ
  have hZ (i : ℕ) : 0 ≤ Z i := div_nonneg (hY i) hδ.le
  have hZ₀ : Z 0 ≤ 1 := (div_le_one hδ).2 hY₀
  have hscale (i : ℕ) : δ * Z i = Y i := by
    dsimp [Z]
    rw [mul_div_cancel₀ _ hδ.ne']
  have hnorm (i : ℕ) :
      Z (i + 1) ≤ (K * δ ^ α) * B ^ i * (Z i) ^ (1 + α) := by
    have hpow : δ ^ (1 + α) = δ * δ ^ α := by
      rw [Real.rpow_add hδ, Real.rpow_one]
    change (Y (i + 1) / δ) ≤ (K * δ ^ α) * B ^ i * (Z i) ^ (1 + α)
    apply (div_le_iff₀ hδ).mpr
    calc
      _ ≤ K * B ^ i * (Y i) ^ (1 + α) := hstep i
      _ = _ := by
        rw [← hscale i, Real.mul_rpow hδ.le (hZ i), hpow]
        ring
  have hzlim := Propagation.tendsto_zero_of_power_recurrence hB
    (by linarith only [hα] : 1 < 1 + α) Z hZ hZ₀ (hsmall δ hδ.le le_rfl) hnorm
  simpa only [hscale, mul_zero] using hzlim.const_mul δ

/-- Ambient smooth functions approximate continuous data uniformly on the compact parabolic boundary
of a fitted union of boxes. -/
theorem exists_smooth_compatible_boundary_approximation {n : ℕ}
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (g : C((parabolicBoundary F.base b c), ℝ)) :
    ∃ G : ℕ → (Space n × ℝ → ℝ), (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧
      Tendsto (fun j => ⨆ z : (parabolicBoundary F.base b c), |G j z - g z|)
        atTop (𝓝 0) := by
  classical
  let K := parabolicBoundary F.base b c
  have hclosure : IsCompact (closure F.base) := by
    unfold FittedBoxes.base
    rw [closure_iUnion_of_finite]
    exact isCompact_iUnion fun i =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)
  have hK : IsCompact K := by
    refine (hclosure.prod (isCompact_Icc (a := b) (b := c))).of_isClosed_subset
      ((isClosed_closure.prod isClosed_singleton).union
        (isClosed_frontier.prod isClosed_Icc)) ?_
    exact union_subset
      (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hbc.le⟩))
      (prod_mono frontier_subset_closure subset_rfl)
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have happrox (j : ℕ) :=
    FunctionSpaces.Internal.exists_smooth_uniform_approximation_on_compact_set K hK g (ε j) (hε j)
  choose G hG herror using happrox
  refine ⟨G, hG, ?_⟩
  by_cases hne : Nonempty K
  · let := hne
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto ε atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun j => ?_) (fun j => ciSup_le fun z => (herror j z).le)
    have hbounded : BddAbove (range fun z : K => |G j z - g z|) :=
      ⟨ε j, by rintro _ ⟨z, rfl⟩; exact (herror j z).le⟩
    exact (abs_nonneg _).trans (le_ciSup hbounded (Classical.choice hne))
  · let : IsEmpty K := not_nonempty_iff.mp hne
    simpa only [Real.iSup_of_isEmpty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- Positive moments of a zero extension can be computed on the smaller set. -/
private theorem lintegral_indicator_enorm_rpow {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) {S T : Set X} (hS : MeasurableSet S)
    (hST : S ⊆ T) (f : X → E) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x in T, ‖S.indicator f x‖ₑ ^ r ∂μ) = ∫⁻ x in S, ‖f x‖ₑ ^ r ∂μ := by
  have heq : (fun x => ‖S.indicator f x‖ₑ ^ r) =
      S.indicator (fun x => ‖f x‖ₑ ^ r) := by
    funext x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, enorm_zero, ENNReal.zero_rpow_of_pos hr]
  rw [heq, lintegral_indicator hS, Measure.restrict_restrict_of_subset hST]

/-- Hölder interpolation between the `p` moment and the parabolic moment
in dimension `n`. -/
private theorem interpolate_parabolic_moments {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : AEStronglyMeasurable w μ)
    (p N d : ℝ) (hp : 0 < p) (hN : 0 < N) (hNd : N < d)
    {C P : ℝ} (hC : 0 < C) (hP : 0 < P) (S E : ℝ≥0∞)
    (hHigh : (∫⁻ z, ‖w z‖ₑ ^ (p * (N + 2) / N) ∂μ) ≤ ENNReal.ofReal C * S ^ (p / N) * E)
    (hLow : (∫⁻ z, ‖w z‖ₑ ^ p ∂μ) ≤ ENNReal.ofReal P * E) :
    (∫⁻ z, ‖w z‖ₑ ^ (p * (1 + 2 / d)) ∂μ) ≤
      ENNReal.ofReal (C ^ (N / d) * P ^ (1 - N / d)) * S ^ (p / d) * E := by
  have hd : 0 < d := hN.trans hNd
  let a := N / d
  let q := p * (N + 2) / N
  have ha : 0 < a := div_pos hN hd
  have hb : 0 < 1 - a := sub_pos.mpr ((div_lt_one hd).2 hNd)
  have hq : 0 < q := by dsimp [q]; positivity
  have hab : a⁻¹.HolderConjugate (1 - a)⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ ha).2 (by linarith only [hb]), by simp⟩
  have hexp : q * a + p * (1 - a) = p * (1 + 2 / d) := by
    dsimp [q, a]
    field_simp [hN.ne', hd.ne']
    ring
  have hSexp : p / N * a = p / d := by
    dsimp [a]
    field_simp [hN.ne', hd.ne']
  calc
    _ = ∫⁻ z, ‖w z‖ₑ ^ (q * a) * ‖w z‖ₑ ^ (p * (1 - a)) ∂μ := by
      simp only [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hq.le ha.le)
        (mul_nonneg hp.le hb.le), hexp]
    _ ≤ (∫⁻ z, ‖w z‖ₑ ^ q ∂μ) ^ a * (∫⁻ z, ‖w z‖ₑ ^ p ∂μ) ^ (1 - a) := by
      simpa only [Pi.mul_apply, one_div, inv_inv, ← ENNReal.rpow_mul, mul_assoc,
        mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne', mul_one] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hab (hw.enorm.pow_const (q * a))
          (hw.enorm.pow_const (p * (1 - a)))
    _ ≤ (ENNReal.ofReal C * S ^ (p / N) * E) ^ a *
        (ENNReal.ofReal P * E) ^ (1 - a) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hHigh ha.le) (ENNReal.rpow_le_rpow hLow hb.le)
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC.le _),
        ← ENNReal.ofReal_rpow_of_pos hC, ← ENNReal.ofReal_rpow_of_pos hP]
      simp only [ENNReal.mul_rpow_of_nonneg _ _ ha.le,
        ENNReal.mul_rpow_of_nonneg _ _ hb.le, ← ENNReal.rpow_mul, hSexp]
      calc
        _ = (ENNReal.ofReal C ^ a * ENNReal.ofReal P ^ (1 - a)) *
            S ^ (p / d) * (E ^ a * E ^ (1 - a)) := by ac_rfl
        _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le, show a + (1 - a) = 1 by ring, ENNReal.rpow_one]

/-- For dimension at least one and an auxiliary exponent greater than both the dimension and the
equation exponent, combine spatial Sobolev and time Hölder estimates for the initial-boundary
iteration on a ball. -/
theorem initial_parabolic_sobolev {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (d : ℝ)
    (hd : max (n : ℝ) p.val < d) (x₀ : Space n) (R₀ : ℝ) (hR : 0 < R₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ b c : ℝ, b < c →
      let D := {x : Space n | spatialLength (x - x₀) < R₀}
      let μt := volume.restrict (Ioo b c)
      let μ := volume.restrict (spaceTimeCylinder D b c)
      ∀ (w : (Space n × ℝ → ℝ)) (J : (Space n × ℝ → HilbertVec n)),
        AEStronglyMeasurable w μ → MemLp J p.q μ →
        (∀ᵐ t ∂μt, ∃ v : W10pFunction D p.q,
          (fun x => w (x,t)) =ᵐ[spatialMeasure D] v.toFun ∧
          (fun x => J (x,t)) =ᵐ[spatialMeasure D] (fun x => HilbertVec.ofVec (v.grad x))) →
        squareSliceSup D b c w 1 1 ≠ ⊤ →
        (∫⁻ z, ‖w z‖ₑ ^ (p.val * (1 + 2 / d)) ∂μ) ≤
          ENNReal.ofReal K * (squareSliceSup D b c w 1 1) ^ (p.val / d) *
            gradientPower (spaceTimeCylinder D b c) p J := by
  let D := quantitativePhysicalBall x₀ R₀
  let Q : Set (Space n) := {x | ∀ i, |x i - x₀ i| < R₀}
  have hD : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R₀
  have hDb := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ R₀
  have hDQ : D ⊆ Q := by
    intro x hx i
    have hball := FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball x₀ R₀ hx
    rw [Metric.mem_ball, dist_eq_norm] at hball
    exact (norm_le_pi_norm (x - x₀) i).trans_lt hball
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨C, hC, hSob⟩ :=
    Regularity.Internal.Resolutivity.Regularity.exists_dr2_parabolic_sobolev n hn p
  obtain ⟨P, hP, hPoincare⟩ :=
    W10pFunction.Internal.exists_zeroTrace_poincare_constant hD hDb p
  refine ⟨C ^ ((n : ℝ) / d) * ((P + 1) ^ p.val) ^ (1 - (n : ℝ) / d),
    by positivity, ?_⟩
  intro b c hbc
  dsimp only
  intro w J hw hJ hslices hS
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo b c)
  let U := spaceTimeCylinder D b c
  let V := spaceTimeCylinder Q b c
  let μ := (volume : Measure (Space n × ℝ)).restrict U
  let μQ := (volume : Measure (Space n × ℝ)).restrict V
  have hμ : μ = μx.prod μt := by
    change volume.restrict (D ×ˢ Ioo b c) = (volume.restrict D).prod μt
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hμQ : μQ = (spatialMeasure Q).prod μt := by
    change volume.restrict (Q ×ˢ Ioo b c) = (volume.restrict Q).prod μt
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hU : MeasurableSet U := hD.measurableSet.prod measurableSet_Ioo
  have hUV : U ⊆ V := prod_mono hDQ subset_rfl
  have hrestrict : μQ.restrict U = μ := Measure.restrict_restrict_of_subset hUV
  let wQ := U.indicator w
  let JQ := U.indicator J
  have hwQ : AEStronglyMeasurable wQ μQ :=
    (aestronglyMeasurable_indicator_iff hU).mpr (by rwa [hrestrict])
  have hJQ : MemLp JQ p.q μQ :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (by rwa [hrestrict])
  have htime : ∀ᵐ t ∂μt, t ∈ Ioo b c := ae_restrict_mem measurableSet_Ioo
  have hwsect (t : ℝ) (ht : t ∈ Ioo b c) :
      (fun x => wQ (x,t)) = D.indicator (fun x => w (x,t)) := by
    funext x
    by_cases hx : x ∈ D
    · simp only [wQ, indicator_of_mem hx, indicator_of_mem (show (x,t) ∈ U from ⟨hx, ht⟩)]
    · simp only [wQ, indicator_of_notMem hx, indicator_of_notMem (show (x,t) ∉ U from fun h => hx h.1)]
  have hQsq : essSup (fun t => ∫⁻ x, ‖wQ (x,t)‖ₑ ^ (2 : ℝ) ∂spatialMeasure Q) μt =
      squareSliceSup D b c w 1 1 := by
    unfold squareSliceSup
    apply essSup_congr_ae
    filter_upwards [htime] with t ht
    simp only [congrFun (hwsect t ht), spatialMeasure]
    rw [lintegral_indicator_enorm_rpow volume hD.measurableSet hDQ _ (by norm_num : (0 : ℝ) < 2)]
    apply lintegral_congr
    intro x
    rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [Real.norm_eq_abs]
  have hwQprod : AEStronglyMeasurable wQ ((spatialMeasure Q).prod μt) := hμQ ▸ hwQ
  have hJQprod : MemLp JQ p.q ((spatialMeasure Q).prod μt) := hμQ ▸ hJQ
  have hSQ : essSup (fun t => ∫⁻ x, ‖wQ (x,t)‖ₑ ^ (2 : ℝ) ∂spatialMeasure Q) μt ≠ ⊤ :=
    hQsq ▸ hS
  have hQslices : ∀ᵐ t ∂μt, ∃ v : W10pFunction Q p.q,
      (fun x => wQ (x,t)) =ᵐ[spatialMeasure Q] v.toFun ∧
      (fun x => JQ (x,t)) =ᵐ[spatialMeasure Q] (fun x => HilbertVec.ofVec (v.grad x)) ∧
      MemLp (fun x => wQ (x,t)) 2 (spatialMeasure Q) := by
    filter_upwards [hslices, htime, hwQprod.prodMk_right,
      ENNReal.ae_le_essSup (μ := μt) (fun t =>
        ∫⁻ x, ‖wQ (x,t)‖ₑ ^ (2 : ℝ) ∂spatialMeasure Q)] with t hslice ht hmeas hbound
    obtain ⟨v, hv, hgrad⟩ := hslice
    let vQ := FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hD) hDQ v
    refine ⟨vQ, ?_, ?_, (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_⟩
    · rw [hwsect t ht]
      exact ((ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp hv).filter_mono
        (ae_mono Measure.restrict_le_self)
    · refine Eventually.filter_mono (ae_mono Measure.restrict_le_self) ?_
      filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp hgrad]
        with x hx
      by_cases hxD : x ∈ D
      · simpa only [JQ, indicator_of_mem (show (x,t) ∈ U from ⟨hxD, ht⟩),
          vQ, FunctionSpaces.DirichletSpace.zeroExtensionWitness, indicator_of_mem hxD] using hx
      · simp only [JQ, indicator_of_notMem (show (x,t) ∉ U from fun h => hxD h.1),
          vQ, FunctionSpaces.DirichletSpace.zeroExtensionWitness, indicator_of_notMem hxD]
        exact (map_zero (HilbertVec.ofVecL n)).symm
    · apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmeas).mpr
      simpa only [ENNReal.toReal_ofNat] using hbound.trans_lt hSQ.lt_top
  have hHigh := hSob x₀ R₀ hR b c hbc wQ JQ hwQprod hJQprod hQslices hSQ
  change (∫⁻ z, ‖wQ z‖ₑ ^ (p.val * (↑n + 2) / ↑n) ∂((spatialMeasure Q).prod μt)) ≤
    ENNReal.ofReal C *
      (essSup (fun t => ∫⁻ x, ‖wQ (x,t)‖ₑ ^ (2 : ℝ) ∂spatialMeasure Q) μt) ^
      (p.val / ↑n) * (∫⁻ z, ‖JQ z‖ₑ ^ p.val ∂((spatialMeasure Q).prod μt)) at hHigh
  rw [← hμQ, hQsq] at hHigh
  change (∫⁻ z in V, ‖U.indicator w z‖ₑ ^ (p.val * (↑n + 2) / ↑n)) ≤
    ENNReal.ofReal C * squareSliceSup D b c w 1 1 ^ (p.val / ↑n) *
      (∫⁻ z in V, ‖U.indicator J z‖ₑ ^ p.val) at hHigh
  rw [lintegral_indicator_enorm_rpow volume hU hUV w (div_pos (mul_pos p.pos (by positivity)) hnR),
    lintegral_indicator_enorm_rpow volume hU hUV J p.pos] at hHigh
  have hJprod : MemLp J p.q (μx.prod μt) := hμ ▸ hJ
  have hwprod : AEStronglyMeasurable w (μx.prod μt) := hμ ▸ hw
  have hPpos : 0 < P + 1 := by linarith only [hP]
  have hPtime : ∀ᵐ t ∂μt,
      (∫⁻ x, ‖w (x,t)‖ₑ ^ p.val ∂μx) ≤ ENNReal.ofReal ((P + 1) ^ p.val) *
        (∫⁻ x, ‖J (x,t)‖ₑ ^ p.val ∂μx) := by
    filter_upwards [hslices] with t hslice
    obtain ⟨v, hv, hgrad⟩ := hslice
    change (fun x => w (x,t)) =ᵐ[μx] v.toFun at hv
    change (fun x => J (x,t)) =ᵐ[μx] (fun x => HilbertVec.ofVec (v.grad x)) at hgrad
    have hvMem : MemLp (fun x => w (x,t)) p.q μx := (memLp_congr_ae hv).mpr v.memLp
    have hgMem : MemLp (fun x => HilbertVec.ofVec (v.grad x)) p.q μx :=
      (HilbertVec.ofVecL n).lipschitz.comp_memLp (map_zero _) (MemLp.of_eval v.gradMemLp)
    have hJMem : MemLp (fun x => J (x,t)) p.q μx := (memLp_congr_ae hgrad).mpr hgMem
    have hPnorm := hPoincare v
    change (eLpNorm v.toFun p.q μx).toReal ≤
      P * (eLpNorm (fun x => HilbertVec.ofVec (v.grad x)) p.q μx).toReal at hPnorm
    rw [← eLpNorm_congr_ae hv, ← eLpNorm_congr_ae hgrad] at hPnorm
    have hNorm : eLpNorm (fun x => w (x,t)) p.q μx ≤
        ENNReal.ofReal (P + 1) * eLpNorm (fun x => J (x,t)) p.q μx := by
      have hh := ENNReal.ofReal_le_ofReal (hPnorm.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ENNReal.toReal_nonneg))
      rw [ENNReal.ofReal_toReal hvMem.eLpNorm_lt_top.ne,
        ENNReal.ofReal_mul hPpos.le, ENNReal.ofReal_toReal hJMem.eLpNorm_lt_top.ne] at hh
      exact hh
    have hh := ENNReal.rpow_le_rpow hNorm p.pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.ofReal_rpow_of_pos hPpos] at hh
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero ENNReal.ofReal_ne_top hvMem.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero ENNReal.ofReal_ne_top hJMem.aestronglyMeasurable,
      p.q_toReal, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel p.pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hh
    exact hh
  have hLow : (∫⁻ z, ‖w z‖ₑ ^ p.val ∂μ) ≤
      ENNReal.ofReal ((P + 1) ^ p.val) * (∫⁻ z, ‖J z‖ₑ ^ p.val ∂μ) := by
    rw [hμ, lintegral_prod_symm _ (hwprod.enorm.pow_const _),
      lintegral_prod_symm _ (hJprod.aestronglyMeasurable.enorm.pow_const _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae hPtime
  exact interpolate_parabolic_moments hw p.val (n : ℝ) d p.pos hnR
    ((le_max_left _ _).trans_lt hd) hC (Real.rpow_pos_of_pos hPpos _)
    (squareSliceSup D b c w 1 1) (gradientPower U p J) hHigh hLow

open FunctionSpaces (ValueLp spatialMeasure smoothSpatialGradient)
open FunctionSpaces.Evolution (Time HPath ClosedTime timeMeasure)
open FunctionSpaces.Internal (basisVec sourceMixedInclusion sourceMixedAdjoint)
open Equation.LocalEnergy.Weak (cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak (memLp_timeMeasure_iff ae_timeMeasure_iff)
open Existence.Internal.Resolutivity.Dirichlet (orderedLift_hpath_and_timeDerivative)
open PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet
  (integrable_dual_profile_test original_lift_graph_weak_time_derivative
    source_graph_dual_ae_of_generator_tests)
open scoped InnerProductSpace ContDiff

set_option maxHeartbeats 700000 in
/-- Realize a space-time flux as a dual functional on the mixed tests. -/
private theorem exists_mixed_flux_dual {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (Jraw : Space n × Time b c → HilbertVec n)
    (hFjoint : MemLp Jraw p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b c)) :
    ∃ d : Time b c → StrongDual ℝ (MixedGraph p hD),
      MemLp d p.dual.q (timeMeasure b c) ∧
      ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
        d t w = -(∫ x, inner ℝ (Jraw (x,t)) (w.val.fst.val.snd x) ∂spatialMeasure D) := by
  let μ := timeMeasure b c
  let μx := spatialMeasure D
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let J := hFjoint.toLp Jraw
  let hsliceData :=
    FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp (D := D) hDb b c (E := HilbertVec n) p.dual
  let toSlices := Classical.choose hsliceData
  have hSlices := (Classical.choose_spec hsliceData).1
  let H : Time b c → Lp (HilbertVec n) p.dual.q μx := toSlices J
  have hH : MemLp H p.dual.q μ := Lp.memLp (toSlices J)
  obtain ⟨d,hd,hda⟩ :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.exists_source_graph_flux_dual p hD H hH
  have hJraw : ∀ᵐ t ∂μ, ∀ᵐ x ∂μx, J (x,t) = Jraw (x,t) :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hFjoint.coeFn_toLp
  refine ⟨d, hd, ?_⟩
  filter_upwards [hSlices J, hJraw] with t ht htJ w
  rw [hda]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [ht,htJ] with x hx hxJ
  exact congrArg (fun Jx : HilbertVec n => inner ℝ Jx (w.val.fst.val.snd x)) (hx.trans hxJ)

open Equation.LocalEnergy.Weak (HasEnergyOn testSpatialGradient
  smoothSpatialGradient_slice_eq_testSpatialGradient)
open FunctionSpaces.Evolution (initialTime)
open Existence.Internal.Resolutivity.Dirichlet
  (HasDD2GraphDerivative dd2_graphDerivative_sub source_orderedLift_positivePart_graph_export)

set_option maxHeartbeats 500000 in
/-- Identify the mixed derivative of a homogeneous solution with its negative flux. -/
private theorem structural_solution_mixed_balance {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) u G)
    (hG : MemLp G p.q (cylinderMeasure D b c))
    (P : HPath D b c) (E : Time b c → StrongDual ℝ (MixedGraph p hD))
    (he : MemLp E p.dual.q (timeMeasure b c))
    (hd : HasDD2GraphDerivative p hD P E)
    (hP : ∀ᵐ t ∂timeMeasure b c, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] P.interior t) :
    ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
      Integrable (fun x => inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x))
        (spatialMeasure D) ∧
      E t w = -(∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x)
        ∂spatialMeasure D) := by
  let μ := timeMeasure b c
  let μx := spatialMeasure D
  let J : Space n × ℝ → HilbertVec n := fun z => A z (G z)
  have hJ : MemLp J p.dual.q (cylinderMeasure D b c) :=
    Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsec : ∀ᵐ t ∂μ, MemLp (fun x => J (x,t.val)) p.dual.q μx :=
    ae_timeMeasure_iff.mpr (Analysis.Internal.ae_memLp_sections p.dual hJ)
  let Jt : Space n × Time b c → HilbertVec n := fun z => J (z.1,z.2.val)
  have hJt : MemLp Jt p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b c) :=
    Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hJ
  obtain ⟨q, hq, hqval⟩ := exists_mixed_flux_dual p hD hDb Jt hJt
  have heq : E =ᵐ[μ] q := by
    apply source_graph_dual_ae_of_generator_tests hn p hD E q
      (he.integrable p.dual.q_one_lt.le) (hq.integrable p.dual.q_one_lt.le)
    intro ψ hψ hcψ hsψ _ θ hθ hcθ hsθ
    let ψgraph := Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ
    let v : MixedGraph p hD := ⟨WithLp.toLp 1 ψgraph.val, ψgraph.property⟩
    change (∫ t, θ t.val * E t v ∂μ) = ∫ t, θ t.val * q t v ∂μ
    have hψ₂ : MemLp ψ 2 μx := (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
    have hv : (sourceMixedInclusion p hD v : Space n → ℝ) =ᵐ[μx] ψ := hψ₂.coeFn_toLp
    have hgrad : (v.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[μx] smoothSpatialGradient ψ :=
      (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).coeFn_toLp
    let m (t : Time b c) : ℝ := ∫ x, u (x,t.val) * ψ x ∂μx
    let f (t : Time b c) : ℝ := ∫ x, inner ℝ (J (x,t.val)) (smoothSpatialGradient ψ x) ∂μx
    have hinner : ∀ᵐ t ∂μ, inner ℝ (P.interior t) (sourceMixedInclusion p hD v) = m t := by
      filter_upwards [hP] with t ht
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, hv] with x hx hψx
      change ((sourceMixedInclusion p hD v) x) * P.interior t x = _
      rw [← hx, hψx, mul_comm]
    have hleft : (∫ t, inner ℝ (P.interior t) (sourceMixedInclusion p hD v) *
        deriv θ t.val ∂μ) = ∫ t, m t * deriv θ t.val ∂μ :=
      integral_congr_ae (hinner.mono fun t ht => congrArg (· * deriv θ t.val) ht)
    have hright : (∫ t, θ t.val * q t v ∂μ) = -(∫ t, f t * θ t.val ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hqval] with t ht
      rw [ht]
      have h := integral_congr_ae (hgrad.mono fun x hx =>
        congrArg (inner ℝ (J (x,t.val))) hx)
      change θ t.val * -(∫ x, inner ℝ (J (x,t.val)) (v.val.fst.val.snd x) ∂μx) = _
      rw [h]
      change θ t.val * -(f t) = -(f t * θ t.val)
      ring
    have hweak := hd.test v θ hθ hcθ hsθ
    rw [hleft] at hweak
    have htensor := hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ θ hθ hcθ hsθ
    have htest : (∫ t, m t * deriv θ t.val ∂μ) = ∫ t, f t * θ t.val ∂μ := by
      simpa only [m, f, J, μ, μx, Pi.zero_apply, zero_mul, integral_zero, zero_sub, neg_mul,
        integral_neg, neg_neg] using htensor
    calc
      _ = ∫ t, E t v * θ t.val ∂μ :=
        integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
      _ = -(∫ t, m t * deriv θ t.val ∂μ) := neg_eq_iff_eq_neg.mp hweak.symm
      _ = -(∫ t, f t * θ t.val ∂μ) := congrArg Neg.neg htest
      _ = _ := hright.symm
  filter_upwards [heq, hqval, hsec] with t ht htv htJ w
  refine ⟨Analysis.Internal.integrable_dual_inner p htJ (Lp.memLp w.val.fst.val.snd), ?_⟩
  exact (congrArg (fun e : StrongDual ℝ (MixedGraph p hD) => e w) ht).trans (htv w)

/-- Raw energy of a globally smooth lift on the bounded closed slab. -/
private theorem smooth_dirichlet_lift_energy {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDc : IsCompact (closure D)) {b c : ℝ}
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    HasEnergyOn p D b c g (testSpatialGradient g) := by
  have hK : IsCompact (closure D ×ˢ Icc b c) := hDc.prod isCompact_Icc
  have hsub : spaceTimeCylinder D b c ⊆ closure D ×ˢ Icc b c :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hμ : cylinderMeasure D b c =
      (volume : Measure (Space n × ℝ)).restrict (spaceTimeCylinder D b c) :=
    Measure.prod_restrict D (Ioo b c)
  have hm (f : Space n × ℝ → ℝ) (hf : Continuous f) :
      MemLp f p.q (volume.restrict (spaceTimeCylinder D b c)) := by
    let : IsFiniteMeasure (volume.restrict (spaceTimeCylinder D b c)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
    obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
    apply MemLp.of_bound hf.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    exact hC ⟨z, hsub hz, rfl⟩
  have hg' := Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
    (hg.of_le (by norm_num))
  have hmG : MemLp (testSpatialGradient g) p.q (volume.restrict (spaceTimeCylinder D b c)) := by
    have h₀ := hm (fun z => ‖testSpatialGradient g z‖) hg'.norm
    exact (memLp_norm_iff hg'.aestronglyMeasurable).mp h₀
  refine ⟨hμ.symm ▸ hm g hg.continuous, hμ.symm ▸ hmG, ?_⟩
  filter_upwards with t
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => g (x,t)) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have h := FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth (D := D) hc
  have hgrad : (fun x i => fderiv ℝ (fun y : Space n => g (y,t)) x (basisVec i)) =
      (fun x i => testSpatialGradient g (x,t) i) := by
    funext x i
    exact congrArg (fun v : HilbertVec n => v i)
      (smoothSpatialGradient_slice_eq_testSpatialGradient (hg.differentiable (by simp)) x t)
  exact hgrad ▸ h

set_option maxHeartbeats 450000 in
/-- Addition of mixed derivatives on the same closed pivot slab. -/
private theorem mixed_graph_derivative_add {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    (U V : HPath D b c) (d e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hd : MemLp d p.dual.q (timeMeasure b c))
    (he : MemLp e p.dual.q (timeMeasure b c))
    (hU : HasDD2GraphDerivative p hD U d)
    (hV : HasDD2GraphDerivative p hD V e) :
    HasDD2GraphDerivative p hD (U + V) (d + e) := by
  constructor
  intro v θ hθ hcθ hsθ
  let μ := timeMeasure b c
  let vH : ValueLp D := sourceMixedInclusion p hD v
  let f (W : HPath D b c) (t : Time b c) : ℝ := inner ℝ (W.interior t) vH * deriv θ t.val
  let g (a : Time b c → StrongDual ℝ (MixedGraph p hD)) (t : Time b c) : ℝ := a t v * θ t.val
  have hθmem : MemLp (fun t : Time b c => θ t.val) ∞ μ := memLp_timeMeasure_iff.mpr
    ((hθ.continuous.memLp_of_hasCompactSupport hcθ).restrict _)
  have hdθmem : MemLp (fun t : Time b c => deriv θ t.val) ∞ μ := memLp_timeMeasure_iff.mpr
    (((hθ.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hcθ.deriv).restrict _)
  have hg (a : Time b c → StrongDual ℝ (MixedGraph p hD)) (ha : MemLp a p.dual.q μ) :
      Integrable (g a) μ :=
    integrable_dual_profile_test μ p.dual.q p.dual.q_one_lt.le a ha v _ hθmem
  have hf (W : HPath D b c) : Integrable (f W) μ := by
    let j : ValueLp D →L[ℝ] ℝ := (innerSL ℝ) vH
    have hj : MemLp (fun t : Time b c => j (W.interior t)) 1 μ :=
      j.comp_memLp' (W.memLp_interior 1)
    apply ((hj.integrable le_rfl).mul_of_top_right hdθmem).congr
    filter_upwards with t
    change deriv θ t.val * inner ℝ vH (W.interior t) = inner ℝ (W.interior t) vH * deriv θ t.val
    rw [real_inner_comm, mul_comm]
  have h₁ : ∫ t, f U t ∂μ = -(∫ t, g d t ∂μ) := hU.test v θ hθ hcθ hsθ
  have h₂ : ∫ t, f V t ∂μ = -(∫ t, g e t ∂μ) := hV.test v θ hθ hcθ hsθ
  have hl : (∫ t, f (U + V) t ∂μ) = ∫ t, f U t + f V t ∂μ :=
    integral_congr_ae (Eventually.of_forall fun t => by
      change inner ℝ (U.interior t + V.interior t) vH * deriv θ t.val = _
      simp only [f, inner_add_left, add_mul])
  have hr : (∫ t, g (d + e) t ∂μ) = ∫ t, g d t + g e t ∂μ :=
    integral_congr_ae (Eventually.of_forall fun t => by
      change (d t + e t) v * θ t.val = _
      simp only [g, add_apply, add_mul])
  change (∫ t, f (U + V) t ∂μ) = -(∫ t, g (d + e) t ∂μ)
  rw [hl, hr, integral_add (hf U) (hf V), integral_add (hg d hd) (hg e he), h₁, h₂]
  exact (neg_add _ _).symm

set_option maxHeartbeats 350000 in
/-- Add the actual smooth lift derivative to the correction derivative. -/
private theorem smooth_dirichlet_derivative_add {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (F : Existence.Replacement.SmoothLifting D b c)
    (W : CorrectionSlab p hD b c) (L Ld : HPath D b c)
    (hL : ∀ t : ClosedTime b c, (L t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => F.toFun (x,t.val))
    (hLd : ∀ t : ClosedTime b c, (Ld t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      (fderiv ℝ F.toFun (x,t.val)) ((0 : Space n),(1 : ℝ))) :
    let E := W.derivative + (fun t : Time b c => sourceMixedAdjoint p hD (Ld.interior t))
    MemLp E p.dual.q (timeMeasure b c) ∧ HasDD2GraphDerivative p hD (W.path + L) E := by
  let l := fun t : Time b c => sourceMixedAdjoint p hD (Ld.interior t)
  have hl : MemLp l p.dual.q (timeMeasure b c) :=
    (sourceMixedAdjoint p hD).comp_memLp' (Ld.memLp_interior p.dual.q)
  have hLder : HasDD2GraphDerivative p hD L l := by
    constructor
    intro v θ hθ hcθ hsθ
    have h := original_lift_graph_weak_time_derivative p hD hDb F L Ld hL hLd v θ hθ hcθ hsθ
    exact neg_eq_iff_eq_neg.mp h.symm
  have he : MemLp (W.derivative + l) p.dual.q (timeMeasure b c) :=
    (Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_add_integrable
      (timeMeasure b c) p.dual.q p.dual.q_one_lt.le W.derivative l W.derivative_memLp hl).1
  have hadd := mixed_graph_derivative_add (b := b) (c := c) p hD W.path L W.derivative l
    W.derivative_memLp hl W.derivative_eq hLder
  change MemLp (W.derivative + l) p.dual.q (timeMeasure b c) ∧
    HasDD2GraphDerivative p hD (W.path + L) (W.derivative + l)
  exact ⟨he, hadd⟩

set_option maxHeartbeats 800000 in
/-- Comparison from the initial and lateral order of two smooth lifts. -/
private theorem smooth_dirichlet_ae_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDc : IsCompact (closure D)) {b c : ℝ} (hbc : b < c)
    (g₁ g₂ : Space n × ℝ → ℝ) (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁)
    (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) (W₁ W₂ : CorrectionSlab p hD b c)
    (hb₁ : W₁.path (initialTime hbc) = 0) (hb₂ : W₂.path (initialTime hbc) = 0)
    (hw₁ : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g₁ + W₁.value) (testSpatialGradient g₁ + W₁.gradient))
    (hw₂ : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g₂ + W₂.value) (testSpatialGradient g₂ + W₂.gradient))
    (hbd : ∀ z ∈ parabolicBoundary D b c, g₁ z ≤ g₂ z) :
    (g₁ + W₁.value) ≤ᵐ[volume.restrict (spaceTimeCylinder D b c)] (g₂ + W₂.value) := by
  have hDb : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
  let μ := timeMeasure b c
  let lift (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
      Existence.Replacement.SmoothLifting D b c :=
    ⟨g, univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩
  have hdata (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (W : CorrectionSlab p hD b c)
      (hw : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
        (g + W.value) (testSpatialGradient g + W.gradient)) :
      ∃ (L : HPath D b c) (E : Time b c → StrongDual ℝ (MixedGraph p hD)),
        (∀ t : ClosedTime b c, (L t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => g (x,t.val)) ∧
        MemLp E p.dual.q μ ∧ HasDD2GraphDerivative p hD (W.path + L) E ∧
        ∀ᵐ t ∂μ, ∀ ψ : MixedGraph p hD,
          Integrable (fun x => inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
            (ψ.val.fst.val.snd x)) (spatialMeasure D) ∧ E t ψ =
          -(∫ x in D, inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
            (ψ.val.fst.val.snd x)) := by
    let F : Existence.Replacement.SmoothLifting D b c := lift g hg
    let hpaths := orderedLift_hpath_and_timeDerivative hD hDb F
    let L := Classical.choose hpaths
    let Ld := Classical.choose (Classical.choose_spec hpaths)
    have hL := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hpaths))).1
    have hLd := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hpaths))).2.1
    obtain ⟨he, hder⟩ := smooth_dirichlet_derivative_add p hD hDb F W L Ld hL hLd
    let E := W.derivative + (fun t : Time b c => sourceMixedAdjoint p hD (Ld.interior t))
    have hval : ∀ᵐ t ∂μ, (fun x => (g + W.value) (x,t.val)) =ᵐ[spatialMeasure D]
        (W.path + L).interior t := by
      filter_upwards [W.value_eq] with t ht
      change _ =ᵐ[spatialMeasure D] (W.path.interior t + L.interior t : ValueLp D)
      filter_upwards [ht, hL (Time.toClosed t), Lp.coeFn_add (W.path.interior t) (L.interior t)]
        with x hx hl ha
      change g (x,t.val) + W.value (x,t.val) = _
      rw [ha, Pi.add_apply, ← hx, show L.interior t x = g (x,t.val) from hl, add_comm]
    have henergy := HasEnergyOn.Internal.add_raw hD hDb (smooth_dirichlet_lift_energy p hD hDc g hg) W.energy
    exact ⟨L, E, hL, he, hder, structural_solution_mixed_balance hn p (ν := ν) (Λ := Λ)
      A hD hDb _ _ hw henergy.gradient_memLp (W.path + L) E he hder hval⟩
  obtain ⟨L₁, E₁, hL₁, he₁, hd₁, hf₁⟩ := hdata g₁ hg₁ W₁ hw₁
  obtain ⟨L₂, E₂, hL₂, he₂, hd₂, hf₂⟩ := hdata g₂ hg₂ W₂ hw₂
  let d : HPath D b c := (W₁.path + L₁) - (W₂.path + L₂)
  let e := E₁ - E₂
  let L : HPath D b c := L₁ - L₂
  let F := lift (g₁ - g₂) (hg₁.sub hg₂)
  have hL : ∀ t : ClosedTime b c, (L t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => F.toFun (x,t.val) := by
    intro t
    filter_upwards [Lp.coeFn_sub (L₁ t) (L₂ t), hL₁ t, hL₂ t] with x hsub hx hy
    change (L₁ t - L₂ t) x = _
    rw [hsub, Pi.sub_apply, hx, hy]
    rfl
  have hlat : ∀ t : ClosedTime b c, ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0 :=
    fun t x hx => sub_nonpos.mpr (hbd (x,t.val) (Or.inr ⟨hx,t.property⟩))
  obtain ⟨s, _, hs, _, hsp, _, _, _⟩ :=
    source_orderedLift_positivePart_graph_export hn hD hDb hbc p F
      (W₁.profile - W₂.profile) (W₁.profile_memLp.sub W₂.profile_memLp) hlat L hL
  have hspos : ∀ᵐ t ∂μ,
      (sourceMixedInclusion p hD (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => positivePart (d.interior t x) := by
    filter_upwards [W₁.profile_eq, W₂.profile_eq] with t hx hy
    have heq : sourceMixedInclusion p hD ((W₁.profile - W₂.profile) t) + L.interior t =
        d.interior t := by
      change sourceMixedInclusion p hD (W₁.profile t - W₂.profile t) +
        (L₁.interior t - L₂.interior t) =
        W₁.path.interior t + L₁.interior t - (W₂.path.interior t + L₂.interior t)
      rw [map_sub, hx, hy]
      abel
    change ((s t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [hsp t, heq]
    exact Lp.coeFn_posPart _
  have hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hbc) x ≤ 0 := by
    have hinit := hL (initialTime hbc)
    have hd0 : d (initialTime hbc) = L (initialTime hbc) := by
      change W₁.path (initialTime hbc) + L₁ (initialTime hbc) -
          (W₂.path (initialTime hbc) + L₂ (initialTime hbc)) = _
      rw [hb₁, hb₂, zero_add, zero_add]
      rfl
    rw [hd0]
    filter_upwards [hinit, ae_restrict_mem hD.measurableSet] with x hx hxD
    rw [hx]
    exact sub_nonpos.mpr (hbd (x,b) (Or.inl ⟨subset_closure hxD, rfl⟩))
  have hvals : ∀ᵐ t ∂μ, (fun x => (g₁ + W₁.value) (x,t.val) - (g₂ + W₂.value) (x,t.val))
      =ᵐ[spatialMeasure D] (d.interior t : Space n → ℝ) := by
    filter_upwards [W₁.value_eq, W₂.value_eq] with t ht₁ ht₂
    change _ =ᵐ[spatialMeasure D]
      ((W₁.path.interior t + L₁.interior t - (W₂.path.interior t + L₂.interior t) : ValueLp D) : Space n → ℝ)
    filter_upwards [ht₁, ht₂, hL₁ (Time.toClosed t), hL₂ (Time.toClosed t),
      Lp.coeFn_add (W₁.path.interior t) (L₁.interior t),
      Lp.coeFn_add (W₂.path.interior t) (L₂.interior t),
      Lp.coeFn_sub (W₁.path.interior t + L₁.interior t) (W₂.path.interior t + L₂.interior t)]
      with x hx hy hl₁ hl₂ hs₁ hs₂ hsub
    simp only [hsub, Pi.sub_apply, hs₁, hs₂, Pi.add_apply]
    rw [hx, hy, show L₁.interior t x = g₁ (x,t.val) from hl₁, show L₂.interior t x = g₂ (x,t.val) from hl₂]
    ring
  have henergy₁ := HasEnergyOn.Internal.add_raw hD hDb (smooth_dirichlet_lift_energy p hD hDc g₁ hg₁) W₁.energy
  have henergy₂ := HasEnergyOn.Internal.add_raw hD hDb (smooth_dirichlet_lift_energy p hD hDc g₂ hg₂) W₂.energy
  have hd := dd2_graphDerivative_sub p hD _ _ E₁ E₂ he₁ he₂ hd₁ hd₂
  refine (mixed_weak_cylinder_order hn p ν Λ A D hD hDb b c hbc 0 le_rfl 0
    (MemLp.zero) _ _ _ _ henergy₁ henergy₂ d e (he₁.sub he₂) hd s hs hspos hini hvals ?_).1
  intro _ ψ _ _ _
  apply integral_nonpos_of_ae
  filter_upwards [hf₁, hf₂] with t ht₁ ht₂
  simp only [e, Pi.sub_apply, sub_apply, (ht₁ (ψ t)).2, (ht₂ (ψ t)).2, Pi.zero_apply, zero_add, zero_mul, add_zero]
  let J₁ := fun x => A (x,t.val) ((testSpatialGradient g₁ + W₁.gradient) (x,t.val))
  let J₂ := fun x => A (x,t.val) ((testSpatialGradient g₂ + W₂.gradient) (x,t.val))
  let V := fun x => (ψ t).val.fst.val.snd x
  have hsplit : (∫ x in D, inner ℝ (J₁ x - J₂ x) (V x)) =
      (∫ x in D, inner ℝ (J₁ x) (V x)) - (∫ x in D, inner ℝ (J₂ x) (V x)) := by
    simp_rw [inner_sub_left]
    exact integral_sub (ht₁ (ψ t)).1 (ht₂ (ψ t)).1
  change (-(∫ x in D, inner ℝ (J₁ x) (V x)) - -(∫ x in D, inner ℝ (J₂ x) (V x))) +
    (∫ x in D, inner ℝ (J₁ x - J₂ x) (V x)) ≤ 0
  rw [hsplit, neg_sub_neg]
  linarith only []

/-- The constant comparison lifts have no zero-trace correction. -/
private noncomputable def constantLiftCorrection {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) : CorrectionSlab p hD b c where
  value := 0
  gradient := 0
  path := 0
  profile := 0
  derivative := 0
  profile_memLp := MemLp.zero
  derivative_memLp := MemLp.zero
  energy := Equation.Internal.Comparison.constant_energy p hDb b c 0
  derivative_eq := by
    constructor
    intro v φ _ _ _
    simp [HPath.interior]
  profile_eq := Eventually.of_forall fun _ => map_zero (sourceMixedInclusion p hD)
  value_eq := Eventually.of_forall fun _ => (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).symm
  gradient_eq := Eventually.of_forall fun _ =>
    (Lp.coeFn_zero (HilbertVec n) p.q (spatialMeasure D)).symm

private theorem constant_lift_weak_solution {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (k : ℝ) :
    PParabolic.Coefficient.IsWeakSolutionWith p A U (fun _ => k)
      (testSpatialGradient (fun _ => k)) := by
  have hzero : PParabolic.Coefficient.IsWeakSolutionWith p A U 0 0 := by
    apply (isWeakSolutionWith_iff_raw (ν := ν) (Λ := Λ) hU).mpr
    refine ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩, MemLp.zero, ?_⟩
    · intro E _ hE a t _ _
      exact Equation.Internal.Comparison.constant_energy p
        (hE.isBounded.subset subset_closure) a t 0
    · intro φ
      have hflux := ae_flux_zero p (ν := ν) (Λ := Λ) A
      have hzeroIntegrand : Coefficient.weakIntegrand A 0 0 φ =ᵐ[volume.restrict U] 0 := by
        filter_upwards [ae_mono (Measure.restrict_le_self (s := U)) hflux] with z hz
        simp [Coefficient.weakIntegrand, hz]
      change (∫ z in U, Coefficient.weakIntegrand A 0 0 φ z) = ∫ z in U, 0 * φ.val z
      simp only [integral_congr_ae hzeroIntegrand, Pi.zero_apply, integral_zero, zero_mul]
  have hgrad : testSpatialGradient (fun _ : Space n × ℝ => k) = 0 := by
    funext z
    ext i
    simp [testSpatialGradient]
  rw [hgrad]
  simpa only [Pi.zero_apply, zero_add] using hzero.add_const k

/-- The smooth-data evolution is bounded by the extrema of its parabolic boundary datum. -/
theorem exists_bounded_smooth_data_weak_dirichlet {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (hD : IsOpen F.base)
    (g : (Space n × ℝ → ℝ)) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ W : CorrectionSlab p hD b c, W.path (initialTime hbc) = 0 ∧
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder F.base b c)
        (g + W.value) (testSpatialGradient g + W.gradient) ∧
      ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder F.base b c)),
        (⨅ y : (parabolicBoundary F.base b c), g y) ≤ (g + W.value) z ∧
        (g + W.value) z ≤ (⨆ y : (parabolicBoundary F.base b c), g y) := by
  have hDc : IsCompact (closure F.base) := by
    rw [FittedBoxes.base, closure_iUnion_of_finite]
    exact isCompact_iUnion fun i =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)
  have hDb : Bornology.IsBounded F.base := hDc.isBounded.subset subset_closure
  obtain ⟨W, hbot, _, hsol⟩ :=
    exists_smooth_data_weak_evolution hn p ν Λ A F.base hD hDb b c hbc g hg
  refine ⟨W, hbot, hsol, ?_⟩
  let B := parabolicBoundary F.base b c
  have hB : IsCompact B :=
    (hDc.prod isCompact_singleton).union
      ((hDc.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc)
  have hlo : BddBelow (range fun y : B => g y) := by
    rw [← image_eq_range]
    exact hB.bddBelow_image hg.continuous.continuousOn
  have hhi : BddAbove (range fun y : B => g y) := by
    rw [← image_eq_range]
    exact hB.bddAbove_image hg.continuous.continuousOn
  let W₀ := constantLiftCorrection p hD hDb b c
  have hbot₀ : W₀.path (initialTime hbc) = 0 := rfl
  have hsol₀ (k : ℝ) :
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder F.base b c)
        ((fun _ => k) + W₀.value) (testSpatialGradient (fun _ => k) + W₀.gradient) := by
    change PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder F.base b c)
      ((fun _ => k) + 0) (testSpatialGradient (fun _ => k) + 0)
    simpa only [add_zero] using
      constant_lift_weak_solution p ν Λ A (U := spaceTimeCylinder F.base b c)
        (hD.prod isOpen_Ioo) k
  have hbelow := smooth_dirichlet_ae_order hn p ν Λ A hD hDc hbc
    (fun _ => ⨅ y : B, g y) g contDiff_const hg W₀ W hbot₀ hbot (hsol₀ _) hsol
    (fun z hz => ciInf_le hlo ⟨z, hz⟩)
  have habove := smooth_dirichlet_ae_order hn p ν Λ A hD hDc hbc
    g (fun _ => ⨆ y : B, g y) hg contDiff_const W W₀ hbot hbot₀ hsol (hsol₀ _)
    (fun z hz => le_ciSup hhi ⟨z, hz⟩)
  have hvalue₀ : W₀.value = 0 := rfl
  simpa only [hvalue₀, add_zero] using hbelow.and habove

/-- The factor-one contraction of the smooth Dirichlet approximants in A.2. -/
theorem smooth_dirichlet_uniform_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (F : FittedBoxes n)
    (b c : ℝ) (hbc : b < c) (hD : IsOpen F.base)
    (h₁ h₂ g₁ g₂ : Space n × ℝ → ℝ)
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    (W₁ W₂ : CorrectionSlab p hD b c)
    (hb₁ : W₁.path (initialTime hbc) = 0) (hb₂ : W₂.path (initialTime hbc) = 0)
    (hw₁ : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder F.base b c)
      (g₁ + W₁.value) (testSpatialGradient g₁ + W₁.gradient))
    (hw₂ : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder F.base b c)
      (g₂ + W₂.value) (testSpatialGradient g₂ + W₂.gradient))
    (hh₁ : ContinuousOn h₁ (closure (spaceTimeCylinder F.base b c)))
    (hh₂ : ContinuousOn h₂ (closure (spaceTimeCylinder F.base b c)))
    (ha₁ : h₁ =ᵐ[volume.restrict (spaceTimeCylinder F.base b c)] g₁ + W₁.value)
    (ha₂ : h₂ =ᵐ[volume.restrict (spaceTimeCylinder F.base b c)] g₂ + W₂.value) :
    ∀ z ∈ closure (spaceTimeCylinder F.base b c),
      |h₁ z - h₂ z| ≤ uniformError (parabolicBoundary F.base b c) g₁ g₂ := by
  let U := spaceTimeCylinder F.base b c
  let B := parabolicBoundary F.base b c
  let δ := uniformError B g₁ g₂
  have hDc : IsCompact (closure F.base) := by
    unfold FittedBoxes.base
    rw [closure_iUnion_of_finite]
    exact isCompact_iUnion fun i =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)
  have hB : IsCompact B := by
    refine (hDc.prod (isCompact_Icc (a := b) (b := c))).of_isClosed_subset
      ((isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)) ?_
    exact union_subset
      (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hbc.le⟩))
      (prod_mono frontier_subset_closure subset_rfl)
  have hbounded : BddAbove (range fun z : B => |g₁ z - g₂ z|) := by
    obtain ⟨C, hC⟩ := hB.bddAbove_image (hg₁.continuous.sub hg₂.continuous).abs.continuousOn
    exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC ⟨z, z.property, rfl⟩⟩
  have hBδ (z) (hz : z ∈ B) : |g₁ z - g₂ z| ≤ δ := le_ciSup hbounded ⟨z,hz⟩
  have hshift (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (W : CorrectionSlab p hD b c)
      (hw : PParabolic.Coefficient.IsWeakSolutionWith p A U
        (g + W.value) (testSpatialGradient g + W.gradient)) :
      PParabolic.Coefficient.IsWeakSolutionWith p A U
        ((fun z => g z + δ) + W.value) (testSpatialGradient (fun z => g z + δ) + W.gradient) := by
    have hG : testSpatialGradient (fun z => g z + δ) = testSpatialGradient g := by
      funext z
      simp only [testSpatialGradient, fderiv_add_const]
    rw [hG, show ((fun z => g z + δ) + W.value) = fun z => (g + W.value) z + δ by
      funext z
      change g z + δ + W.value z = g z + W.value z + δ
      ring]
    exact hw.add_const δ
  have h₁₂ := smooth_dirichlet_ae_order hn p ν Λ A hD hDc hbc g₁ (fun z => g₂ z + δ)
    hg₁ (hg₂.add contDiff_const) W₁ W₂ hb₁ hb₂ hw₁ (hshift g₂ hg₂ W₂ hw₂)
    (fun z hz => by linarith only [(abs_le.mp (hBδ z hz)).2])
  have h₂₁ := smooth_dirichlet_ae_order hn p ν Λ A hD hDc hbc g₂ (fun z => g₁ z + δ)
    hg₂ (hg₁.add contDiff_const) W₂ W₁ hb₂ hb₁ hw₂ (hshift g₁ hg₁ W₁ hw₁)
    (fun z hz => by linarith only [(abs_le.mp (hBδ z hz)).1])
  have hδ : ∀ᵐ z ∂volume.restrict U, |h₁ z - h₂ z| ≤ δ := by
    filter_upwards [h₁₂, h₂₁, ha₁, ha₂] with z h12 h21 h1 h2
    change g₁ z + W₁.value z ≤ g₂ z + δ + W₂.value z at h12
    change g₂ z + W₂.value z ≤ g₁ z + δ + W₁.value z at h21
    change h₁ z = g₁ z + W₁.value z at h1
    change h₂ z = g₂ z + W₂.value z at h2
    exact abs_le.mpr ⟨by linarith only [h21,h1,h2], by linarith only [h12,h1,h2]⟩
  have hcont := (hh₁.sub hh₂).abs
  have hmax := continuous_max.comp_continuousOn (hcont.prodMk (continuousOn_const (c := δ)))
  have heq : (fun z => max |h₁ z - h₂ z| δ) =ᵐ[volume.restrict U] fun _ => δ :=
    hδ.mono fun _ hz => max_eq_right hz
  have hinner : ∀ z ∈ U, |h₁ z - h₂ z| ≤ δ := fun z hz =>
    max_eq_right_iff.mp (Measure.eqOn_open_of_ae_eq heq (hD.prod isOpen_Ioo)
      (hmax.mono subset_closure) continuousOn_const hz)
  exact fun z hz => le_on_closure hinner hcont continuousOn_const hz

end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (spatialMeasure smoothSpatialGradient)
open FunctionSpaces.Evolution (Time timeMeasure)
open FunctionSpaces.Internal (basisVec sourceMixedInclusion)
open Equation.LocalEnergy.Weak (testSpatialGradient smoothSpatialGradient_slice_eq_testSpatialGradient)
open Dirichlet.Internal.Resolutivity.Dirichlet
  (boundary_zeroExtension_measurable source_cutoff_global_profile_original cutoff_profile_local_energy)

/-- The signed extension's raw gradient is available from the mixed slab before deriving its
weak differential inequality. -/
private theorem correction_slab_lateral_truncation_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g+W.value) (testSpatialGradient g+W.gradient))
    {N Q : Set (Space n × ℝ)} (hN : IsOpen N) (hQ : IsOpen Q)
    (hQc : IsCompact (closure Q)) (hQN : closure Q ⊆ N)
    (hQt : Q ⊆ univ ×ˢ Ioo b c)
    (k : ℝ) (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b c → g z ≤ k) :
    let u := g+W.value
    let G := testSpatialGradient g+W.gradient
    let v := fun z : Space n × ℝ => D.indicator (fun x => max (u (x,z.2)-k) 0) z.1
    let H := fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (k < u (x,z.2)) (Classical.propDecidable _) (G (x,z.2)) 0) z.1
    PParabolic.Coefficient.WeakData p A Q v H 0 := by
  let u := g+W.value
  let G := testSpatialGradient g+W.gradient
  let F : Existence.Replacement.SmoothLifting D b c :=
    ⟨g, univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩
  have huv : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      u (x,t.val) = (W.profile t).val.snd x + F.toFun (x,t.val) := by
    filter_upwards [W.profile_eq, W.value_eq] with t ht ht'
    filter_upwards [ht'] with x hx
    have hprofile : (W.profile t).val.snd = W.path.interior t := ht
    change g (x,t.val) + W.value (x,t.val) = (W.profile t).val.snd x + g (x,t.val)
    rw [hprofile, hx, add_comm]
  have hug : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, ∀ i : Fin n,
      G (x,t.val) i = (W.profile t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (basisVec i) := by
    filter_upwards [W.gradient_eq] with t ht
    filter_upwards [ht] with x hx i
    have he := congrArg (fun J : HilbertVec n => J i)
      (smoothSpatialGradient_slice_eq_testSpatialGradient (hg.differentiable (by simp)) x t.val)
    change fderiv ℝ (fun y => g (y,t.val)) x (basisVec i) = testSpatialGradient g (x,t.val) i at he
    change (testSpatialGradient g (x,t.val) + W.gradient (x,t.val)) i = _
    rw [PiLp.add_apply, hx, ← he]
    exact add_comm _ _
  obtain ⟨χ,hχ,hχc,hχN,_,hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hQc hN hQN
  have hχnear : ∀ z ∈ Q, χ =ᶠ[𝓝 z] (fun _ => 1) := by
    intro z hz
    exact (eventually_nhdsSet_iff_forall.mp hχone) z (subset_closure hz)
  obtain ⟨hv,hH⟩ := boundary_zeroExtension_measurable hD u G
    hu.1.localBochnerSobolev.1 hu.1.coherent.1 k Q hQ hQt
  obtain ⟨Z,hZ,hZv,hZg⟩ := source_cutoff_global_profile_original hn hD hDb hbc p F
    W.profile W.profile_memLp W.path W.profile_eq u G huv hug N hN k horder χ hχ hχc hχN
  have hEnergy := (cutoff_profile_local_energy p u G k Q hQt χ hχnear Z hZ hZv hZg hv hH).1
  exact PParabolic.Coefficient.WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hQ hEnergy MemLp.zero


end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Evolution (Time HPath timeMeasure)
open FunctionSpaces.Internal (basisVec sourceMixedInclusion sourceMixedAdjoint)
open Equation.Internal.Reception.TimeTranslation (shiftTime unshiftTime map_shiftTime continuous_shiftTime)
open Dirichlet.Internal.Resolutivity.Dirichlet (source_weighted_entropy_time_chain entropySlope)

set_option maxHeartbeats 1800000 in
/-- The weighted entropy time identity for the actual derivative of a correction slab. -/
private theorem correction_slab_lateral_entropy_time {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hT : 0 < T)
    (F : Existence.Replacement.SmoothLifting D b (b+T))
    (W : CorrectionSlab p hD b (b+T))
    {N : Set (Space n × ℝ)} (hN : IsOpen N)
    (k : ℝ) (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b (b+T) → F.toFun z ≤ k)
    (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    (htφ : tsupport φ ⊆ univ ×ˢ Ioo b (b+T)) (hφpos : ∀ z, 0 ≤ φ z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F₀ : Existence.Replacement.SmoothLifting D b (b+T),
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc b (b+T) →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∃ Ld : HPath D b (b+T),
        (∀ t : FunctionSpaces.Evolution.ClosedTime b (b+T),
          (Ld t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
            (fderiv ℝ F₀.toFun (x,t.val)) ((0 : Space n),(1 : ℝ))) ∧
        ∃ w : Time b (b+T) → MixedGraph p hD, MemLp w p.q (timeMeasure b (b+T)) ∧
          (∀ᵐ t ∂timeMeasure b (b+T), ((w t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
            fun x => φ (x,t.val) * entropySlope ε ((W.profile t).val.snd x + F.toFun (x,t.val)-k)) ∧
          (∀ᵐ t ∂timeMeasure b (b+T), ∀ i : Fin n,
            (fun x => (w t).val.fst.val.snd x i) =ᵐ[spatialMeasure D] fun x =>
              φ (x,t.val) * (deriv (entropySlope ε) ((W.profile t).val.snd x + F.toFun (x,t.val)-k) *
                (if k < (W.profile t).val.snd x + F.toFun (x,t.val) then
                  (W.profile t).val.fst.val.snd x i +
                    fderiv ℝ (fun y => F.toFun (y,t.val)) x (basisVec i) else 0)) +
              entropySlope ε ((W.profile t).val.snd x + F.toFun (x,t.val)-k) *
                fderiv ℝ (fun y => φ (y,t.val)) x (basisVec i)) ∧
          (∫ t, (W.derivative t + sourceMixedAdjoint p hD (Ld.interior t)) (w t)
              ∂timeMeasure b (b+T)) =
            -(∫ t, (∫ x in D,
              (∫ r in (0 : ℝ)..((W.profile t).val.snd x + F.toFun (x,t.val)-k), entropySlope ε r) *
                fderiv ℝ φ (x,t.val) ((0 : Space n),(1 : ℝ))) ∂timeMeasure b (b+T)) := by
  let d₀ := fun t : Time 0 T => W.derivative (shiftTime b t)
  have hd₀ : MemLp d₀ p.dual.q (timeMeasure 0 T) := by
    apply MemLp.comp_of_map _ (continuous_shiftTime (H := T) b).measurable.aemeasurable
    rw [map_shiftTime]
    exact W.derivative_memLp
  have hd (t : Time b (b+T)) : d₀ (unshiftTime b t) = W.derivative t := by
    apply congrArg W.derivative
    apply Subtype.ext
    change b + (t.val-b) = t.val
    ring
  have hweak (v : MixedGraph p hD) (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
      (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo b (b+T)) :
      (∫ t, d₀ (unshiftTime b t) v * η t.val ∂timeMeasure b (b+T)) =
        -(∫ t, inner ℝ (sourceMixedInclusion p hD (W.profile t))
          (sourceMixedInclusion p hD v) * deriv η t.val ∂timeMeasure b (b+T)) := by
    calc
      _ = ∫ t : Time b (b+T), W.derivative t v * η t.val ∂timeMeasure b (b+T) :=
        integral_congr_ae (Eventually.of_forall fun t =>
          congrArg (fun d : StrongDual ℝ (MixedGraph p hD) => d v * η t.val) (hd t))
      _ = -(∫ t, inner ℝ (W.path.interior t) (sourceMixedInclusion p hD v) *
          deriv η t.val ∂timeMeasure b (b+T)) :=
        by linarith only [W.derivative_eq.test v η hη hcη hsη]
      _ = _ := congrArg Neg.neg (integral_congr_ae (W.profile_eq.mono fun t ht =>
        congrArg (fun v₀ : FunctionSpaces.ValueLp D =>
          inner ℝ v₀ (sourceMixedInclusion p hD v) * deriv η t.val) ht.symm))
  let H := source_weighted_entropy_time_chain hn hD hDb hT p F W.profile W.profile_memLp
    W.path W.profile_eq d₀ hd₀ hweak N hN k horder φ hφ hcφ hsφ htφ hφpos
  let F₀ := H.choose
  let hF₀ := H.choose_spec
  let Ld := hF₀.2.2.choose_spec.choose
  let hLd := hF₀.2.2.choose_spec.choose_spec
  let he := hLd.2.2.2.2 ε hε
  let w := he.choose
  let hw := he.choose_spec
  refine ⟨F₀, hF₀.2.1, Ld, hLd.2.1, w, hw.1, hw.2.1, hw.2.2.1, ?_⟩
  let hchain := hw.2.2.2.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans hchain
  exact congrArg (fun d : StrongDual ℝ (MixedGraph p hD) =>
    (d + sourceMixedAdjoint p hD (Ld.interior t)) (w t)) (hd t).symm


end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak.Renormalized (memLp_testSpatialGradient_C1)
open Dirichlet.Internal.Resolutivity.Dirichlet (entropySlope entropy_action_integral_tendsto)

/-- Pass the renormalized sign to the weak inequality of the true zero extension. -/
private theorem weak_subsolution_of_lateral_entropy_inequalities {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    {Q : Set (Space n × ℝ)} (hQt : Q ⊆ univ ×ˢ Ioo b c)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (k : ℝ)
    (hu : Integrable (fun z => u z - k) (volume.restrict (spaceTimeCylinder D b c)))
    (hG : MemLp G p.q (volume.restrict (spaceTimeCylinder D b c)))
    (hentropy : ∀ (φ : Analysis.smoothTestSubmodule Q), (∀ z, 0 ≤ φ.val z) →
      ∀ ε > 0, (∫ z in spaceTimeCylinder D b c,
        -(∫ r in (0 : ℝ)..(u z-k), entropySlope ε r) * testTimeDerivative φ.val z +
          entropySlope ε (u z-k) * inner ℝ (A z (G z)) (testSpatialGradient φ.val z)) ≤ 0) :
    let v := fun z : Space n × ℝ => D.indicator (fun x => max (u (x,z.2)-k) 0) z.1
    let H := fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (k < u (x,z.2)) (Classical.propDecidable _) (G (x,z.2)) 0) z.1
    PParabolic.Coefficient.WeakData p A Q v H 0 →
      PParabolic.Coefficient.IsWeakSubsolutionWith p A Q v H := by
  classical
  intro v H hData
  refine ⟨hData, ?_⟩
  intro φ hφ
  let E := spaceTimeCylinder D b c
  let μ := volume.restrict E
  let d := testTimeDerivative φ.val
  let F := fun z => inner ℝ (A z (G z)) (testSpatialGradient φ.val z)
  have hc : cylinderMeasure D b c = μ := Measure.prod_restrict _ _
  have hGc : MemLp G p.q (cylinderMeasure D b c) := hc.symm ▸ hG
  have hFlux : MemLp (fun z => A z (G z)) p.dual.q μ := hc ▸
    Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hGc
  have hφG : MemLp (testSpatialGradient φ.val) p.q μ := by
    have hh := memLp_testSpatialGradient_C1 (φ.property.1.of_le (by norm_num)) φ.property.2.1 p.q volume
    exact hh.mono_measure Measure.restrict_le_self
  have hF : Integrable F μ := Analysis.Internal.integrable_dual_inner p hFlux hφG
  have hd : Continuous d := (φ.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport d := φ.property.2.1.fderiv_apply ℝ (0,1)
  obtain ⟨C,hC⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hdc.norm
  have hlim := entropy_action_integral_tendsto μ (fun z => u z-k) F d hu hF
    hd.aestronglyMeasurable C (fun z => hC (mem_range_self z))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hineq : (∫ z in E, -max (u z-k) 0 * d z + (if 0 < u z-k then F z else 0)) ≤ 0 :=
    le_of_tendsto hlim (hpos.mono fun ε hε => hentropy φ hφ ε hε)
  let f := fun z : Space n × ℝ => -max (u z-k) 0 * d z + (if 0 < u z-k then F z else 0)
  have hZeroField : ∀ᵐ z ∂volume, A z 0 = 0 := ae_flux_zero (p := p) (ν := ν) (Λ := Λ) (A := A)
  have heq : PParabolic.Coefficient.weakIntegrand A v H φ.val =ᵐ[volume.restrict Q]
      E.indicator f := by
    filter_upwards [hZeroField.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hData.isOpen.measurableSet] with z hAz hz
    by_cases hzD : z.1 ∈ D
    · have hzE : z ∈ E := ⟨hzD, (hQt hz).2⟩
      change -(D.indicator (fun x => max (u (x,z.2)-k) 0) z.1) * d z +
        inner ℝ (A z (D.indicator (fun x => if k < u (x,z.2) then G (x,z.2) else 0) z.1))
          (testSpatialGradient φ.val z) = E.indicator f z
      rw [indicator_of_mem hzE, indicator_of_mem hzD, indicator_of_mem hzD]
      by_cases hk : k < u z <;> simp [f, F, sub_pos, hk, hAz]
    · have hzE : z ∉ E := fun h => hzD h.1
      change -(D.indicator (fun x => max (u (x,z.2)-k) 0) z.1) * d z +
        inner ℝ (A z (D.indicator (fun x => if k < u (x,z.2) then G (x,z.2) else 0) z.1))
          (testSpatialGradient φ.val z) = E.indicator f z
      simp only [indicator_of_notMem hzE, indicator_of_notMem hzD, hAz, neg_zero, zero_mul,
        inner_zero_left, add_zero]
  have hsupport : Function.support f ⊆ Q := by
    intro z hz
    by_contra hn
    have hcφ : z ∉ tsupport φ.val := fun hm => hn (φ.property.2.2 hm)
    have hdiff := fderiv_of_notMem_tsupport ℝ hcφ
    have hdz : d z = 0 := by simp [d, testTimeDerivative, hdiff]
    have hφGz : testSpatialGradient φ.val z = 0 := by
      ext i
      simp [testSpatialGradient, hdiff]
    apply hz
    simp [f, F, hdz, hφGz]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  have hEm : MeasurableSet E := hD.measurableSet.prod measurableSet_Ioo
  rw [integral_congr_ae heq, integral_indicator hEm, Measure.restrict_restrict hEm]
  calc
    (∫ z in E ∩ Q, f z) = ∫ z in E, f z := by
      exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hEm inter_subset_left
        (fun z hz => by
          by_contra hne
          exact hz.2 ⟨hz.1, hsupport hne⟩)).symm
    _ ≤ 0 := hineq


end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Evolution (Time HPath ClosedTime timeMeasure)
open FunctionSpaces.Internal (basisVec sourceMixedInclusion sourceMixedAdjoint)
open Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative
  smoothSpatialGradient_slice_eq_testSpatialGradient)
open Dirichlet.Internal.Resolutivity.Dirichlet (entropySlope)

private theorem entropy_slope_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ entropySlope ε s :=
  le_min (div_nonneg (le_max_right _ _) hε.le) zero_le_one

private theorem entropy_slope_le_one (ε s : ℝ) : entropySlope ε s ≤ 1 := min_le_right _ _

private theorem entropy_slope_monotone {ε : ℝ} (hε : 0 < ε) : Monotone (entropySlope ε) :=
  fun _ _ hab => min_le_min_right _ (div_le_div_of_nonneg_right (max_le_max hab le_rfl) hε.le)

private theorem entropy_slope_continuous (ε : ℝ) : Continuous (entropySlope ε) :=
  ((continuous_id.max continuous_const).div_const ε).min continuous_const

private theorem entropy_primitive_continuous (ε : ℝ) :
    Continuous fun s : ℝ => ∫ r in (0 : ℝ)..s, entropySlope ε r :=
  intervalIntegral.continuous_primitive
    (fun _ _ => (entropy_slope_continuous ε).intervalIntegrable _ _) 0

private theorem entropy_primitive_abs_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ‖∫ r in (0 : ℝ)..s, entropySlope ε r‖ ≤ ‖s‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1)
    (f := entropySlope ε) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (entropy_slope_nonneg hε x)]
      exact entropy_slope_le_one ε x
  simpa [Real.norm_eq_abs] using h

/-- The lift-derivative pairing only sees the normalized lift on the test support. -/
private theorem lift_adjoint_swap {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {b c : ℝ} (g F₀ φ : Space n × ℝ → ℝ) (k : ℝ)
    (hF₀ : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc b c → F₀ =ᶠ[𝓝 z] fun y => g y - k)
    (L₀ Lg : HPath D b c)
    (h₀ : ∀ t : ClosedTime b c, (L₀ t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      (fderiv ℝ F₀ (x,t.val)) ((0 : Space n),(1 : ℝ)))
    (hg : ∀ t : ClosedTime b c, (Lg t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      (fderiv ℝ g (x,t.val)) ((0 : Space n),(1 : ℝ)))
    (t : Time b c) (w : MixedGraph p hD) (Ψ : Space n → ℝ)
    (hw : ((w.val.snd : Space n → ℝ)) =ᵐ[spatialMeasure D] fun x => φ (x,t.val) * Ψ x) :
    sourceMixedAdjoint p hD (L₀.interior t) w = sourceMixedAdjoint p hD (Lg.interior t) w := by
  change inner ℝ (L₀.interior t) (sourceMixedInclusion p hD w) =
    inner ℝ (Lg.interior t) (sourceMixedInclusion p hD w)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₀ (FunctionSpaces.Evolution.Time.toClosed t),
    hg (FunctionSpaces.Evolution.Time.toClosed t), hw,
    ae_restrict_mem hD.measurableSet] with x hx₀ hxg hxw hxD
  change ((sourceMixedInclusion p hD w : Space n → ℝ) x) * L₀.interior t x =
    ((sourceMixedInclusion p hD w : Space n → ℝ) x) * Lg.interior t x
  change (w.val.snd : Space n → ℝ) x * L₀.interior t x = (w.val.snd : Space n → ℝ) x * Lg.interior t x
  rw [hxw]
  by_cases hφ : φ (x,t.val) = 0
  · simp [hφ]
  · have hz : (x,t.val) ∈ tsupport φ := subset_tsupport _ hφ
    have hzc : (x,t.val) ∈ closure D ×ˢ Icc b c :=
      ⟨subset_closure hxD, Ioo_subset_Icc_self t.property⟩
    have hd : fderiv ℝ F₀ (x,t.val) = fderiv ℝ g (x,t.val) := by
      rw [(hF₀ _ hz hzc).fderiv_eq, fderiv_sub_const]
    change _ * L₀ (FunctionSpaces.Evolution.Time.toClosed t) x =
      _ * Lg (FunctionSpaces.Evolution.Time.toClosed t) x
    rw [hx₀, hxg]
    change _ * (fderiv ℝ F₀ (x,t.val)) ((0 : Space n),(1 : ℝ)) =
      _ * (fderiv ℝ g (x,t.val)) ((0 : Space n),(1 : ℝ))
    rw [hd]

/-- Pointwise coercive sign of the differentiated entropy term. -/
private theorem entropy_gradient_inner_ge {n : ℕ} (J Gz gφ gw : HilbertVec n)
    (φv d Ψ : ℝ) (k u : ℝ) (hφv : 0 ≤ φv) (hd : 0 ≤ d)
    (hcoer : 0 ≤ inner ℝ J Gz)
    (hgw : ∀ i : Fin n, gw i = φv * (d * (if k < u then Gz i else 0)) + Ψ * gφ i) :
    Ψ * inner ℝ J gφ ≤ inner ℝ J gw := by
  have hvec : gw = (φv * d) • (if k < u then Gz else 0) + Ψ • gφ := by
    ext i
    rw [hgw i]
    by_cases hk : k < u <;> simp [hk, mul_assoc]
  rw [hvec, inner_add_right, inner_smul_right, inner_smul_right]
  have : 0 ≤ (φv * d) * inner ℝ J (if k < u then Gz else 0) := by
    apply mul_nonneg (mul_nonneg hφv hd)
    by_cases hk : k < u <;> simp [hk, hcoer]
  linarith

set_option maxHeartbeats 1000000 in
private theorem dual_pairing_integrable' {ι V : Type*} [MeasurableSpace ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : Exponent) {μ : Measure ι} {a : ι → V} {d : ι → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ) :
    Integrable (fun x => d x (a x)) μ := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let L : StrongDual ℝ V →L[ℝ] V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ : V →L[ℝ] StrongDual ℝ V →L[ℝ] ℝ).flip
  exact memLp_one_iff_integrable.mp (L.memLp_of_bilin 1 hd ha)

private theorem iterated_integral_eq_cylinder {n : ℕ} (B : Set (Space n)) (b T : ℝ)
    (f : Space n × ℝ → ℝ) (hf : Integrable f (cylinderMeasure B b T)) :
    (∫ t, ∫ x, f (x,t.val) ∂spatialMeasure B ∂timeMeasure b T) =
      ∫ y, f y ∂cylinderMeasure B b T := by
  have hm : MemLp f 1 (cylinderMeasure B b T) := memLp_one_iff_integrable.mpr hf
  have hf' : Integrable (fun y : Space n × Time b T => f (y.1,y.2.val))
      (FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    memLp_one_iff_integrable.mp (Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hm)
  have hprod := integral_prod_symm (fun y : Space n × Time b T => f (y.1,y.2.val)) hf'
  exact hprod.symm.trans (Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure B b T f)

private theorem cylinder_sections {n : ℕ} (B : Set (Space n)) (b T : ℝ)
    (f : Space n × ℝ → ℝ) (hf : Integrable f (cylinderMeasure B b T)) :
    (∀ᵐ t ∂timeMeasure b T, Integrable (fun x => f (x,t.val)) (spatialMeasure B)) ∧
      Integrable (fun t : Time b T => ∫ x, f (x,t.val) ∂spatialMeasure B) (timeMeasure b T) := by
  have hm : MemLp f 1 (cylinderMeasure B b T) := memLp_one_iff_integrable.mpr hf
  have hf' : Integrable (fun y : Space n × Time b T => f (y.1,y.2.val))
      (FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    memLp_one_iff_integrable.mp (Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hm)
  exact ⟨hf'.prod_left_ae, hf'.integral_prod_right⟩

private theorem cylinder_ae_sections {n : ℕ} (B : Set (Space n)) (b T : ℝ)
    {P : Space n × ℝ → Prop} (h : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure B, P (x,t.val) := by
  have hc : ∀ᵐ z ∂cylinderMeasure B b T, P z := by
    rw [show cylinderMeasure B b T = volume.restrict (B ×ˢ Ioo b T) from Measure.prod_restrict _ _]
    exact ae_restrict_of_ae h
  have hs := Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hc
  exact Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hs

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Evolution (Time HPath ClosedTime timeMeasure)
open FunctionSpaces.Internal (basisVec sourceMixedInclusion sourceMixedAdjoint)
open Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative
  smoothSpatialGradient_slice_eq_testSpatialGradient)
open Dirichlet.Internal.Resolutivity.Dirichlet (entropySlope)

set_option maxHeartbeats 1600000 in
/-- Renormalized sign of the positive truncation across the lateral boundary. -/
private theorem lateral_entropy_sign {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hT : 0 < T)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b (b+T))
    (Lg : HPath D b (b+T))
    (hLg : ∀ t : ClosedTime b (b+T), (Lg t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      (fderiv ℝ g (x,t.val)) ((0 : Space n),(1 : ℝ)))
    (hbal : ∀ᵐ t ∂timeMeasure b (b+T), ∀ ψ : MixedGraph p hD,
      Integrable (fun x => inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
        (ψ.val.fst.val.snd x)) (spatialMeasure D) ∧
      (W.derivative t + sourceMixedAdjoint p hD (Lg.interior t)) ψ =
        -(∫ x in D, inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
          (ψ.val.fst.val.snd x)))
    (k : ℝ)
    (hum : Integrable (fun z => (g + W.value) z - k)
      (volume.restrict (spaceTimeCylinder D b (b+T))))
    (hGm : MemLp (testSpatialGradient g + W.gradient) p.q
      (volume.restrict (spaceTimeCylinder D b (b+T))))
    {N Q : Set (Space n × ℝ)} (hN : IsOpen N) (hQN : Q ⊆ N) (hQt : Q ⊆ univ ×ˢ Ioo b (b+T))
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b (b+T) → g z ≤ k) :
    ∀ (φ : Analysis.smoothTestSubmodule Q), (∀ z, 0 ≤ φ.val z) →
      ∀ ε > 0, (∫ z in spaceTimeCylinder D b (b+T),
        -(∫ r in (0 : ℝ)..((g + W.value) z-k), entropySlope ε r) * testTimeDerivative φ.val z +
          entropySlope ε ((g + W.value) z-k) *
            inner ℝ (A z ((testSpatialGradient g + W.gradient) z))
              (testSpatialGradient φ.val z)) ≤ 0 := by
  intro φ hφ ε hε
  let u := g + W.value
  let G := testSpatialGradient g + W.gradient
  let E := spaceTimeCylinder D b (b+T)
  let μ := timeMeasure b (b+T)
  let μx := spatialMeasure D
  let Ψ := entropySlope ε
  let Ψt := fun s : ℝ => ∫ r in (0 : ℝ)..s, entropySlope ε r
  let dφ := testTimeDerivative φ.val
  let gφ := testSpatialGradient φ.val
  let a := fun z => Ψt (u z - k) * dφ z
  let bf := fun z => Ψ (u z - k) * inner ℝ (A z (G z)) (gφ z)
  let F : Existence.Replacement.SmoothLifting D b (b+T) :=
    ⟨g, univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ.val := φ.property.1
  obtain ⟨F₀, hF₀, Ld, hLd, w, hwm, hwv, hwg, hchain⟩ :=
    correction_slab_lateral_entropy_time hn p hD hDb hT F W hN k horder φ.val hφs
      φ.property.2.1 (φ.property.2.2.trans hQN) (φ.property.2.2.trans hQt) hφ ε hε
  have hc : cylinderMeasure D b (b+T) = volume.restrict E := Measure.prod_restrict _ _
  have hd : Continuous dφ :=
    (φ.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport dφ := φ.property.2.1.fderiv_apply ℝ (0,1)
  obtain ⟨C,hC⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hdc.norm
  have ha : Integrable a (volume.restrict E) := by
    refine (hum.norm.mul_const C).mono' (((entropy_primitive_continuous ε).comp_aestronglyMeasurable
      hum.aestronglyMeasurable).mul hd.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    change ‖Ψt (u z - k) * dφ z‖ ≤ ‖u z - k‖ * C
    rw [norm_mul]
    exact mul_le_mul (entropy_primitive_abs_le hε _) (hC (mem_range_self z)) (norm_nonneg _)
      (norm_nonneg _)
  have hFlux : MemLp (fun z => A z (G z)) p.dual.q (volume.restrict E) := by
    have h := Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A
      (show MemLp G p.q (cylinderMeasure D b (b+T)) by rw [hc]; exact hGm)
    rw [hc] at h
    exact h
  have hφG : MemLp gφ p.q (volume.restrict E) := by
    have hh := Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
      (φ.property.1.of_le (by norm_num)) φ.property.2.1 p.q volume
    exact hh.mono_measure Measure.restrict_le_self
  have hFi : Integrable (fun z => inner ℝ (A z (G z)) (gφ z)) (volume.restrict E) :=
    Analysis.Internal.integrable_dual_inner p hFlux hφG
  have hb : Integrable bf (volume.restrict E) := by
    refine hFi.norm.mono' (((entropy_slope_continuous ε).comp_aestronglyMeasurable
      hum.aestronglyMeasurable).mul hFi.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    change ‖Ψ (u z - k) * inner ℝ (A z (G z)) (gφ z)‖ ≤ ‖inner ℝ (A z (G z)) (gφ z)‖
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (entropy_slope_nonneg hε _)]
    exact entropy_slope_le_one ε _
  have hac : Integrable a (cylinderMeasure D b (b+T)) := by rw [hc]; exact ha
  have hbc : Integrable bf (cylinderMeasure D b (b+T)) := by rw [hc]; exact hb
  obtain ⟨-, -⟩ := cylinder_sections D b (b+T) a hac
  obtain ⟨hbsec, hbi⟩ := cylinder_sections D b (b+T) bf hbc
  have huv : ∀ᵐ t ∂μ, ∀ᵐ x ∂μx,
      (W.profile t).val.snd x + F.toFun (x,t.val) = u (x,t.val) := by
    filter_upwards [W.profile_eq, W.value_eq] with t ht ht'
    filter_upwards [ht'] with x hx
    have hprofile : (W.profile t).val.snd = W.path.interior t := ht
    change _ = g (x,t.val) + W.value (x,t.val)
    rw [hprofile, hx, add_comm]
  have hug : ∀ᵐ t ∂μ, ∀ᵐ x ∂μx, ∀ i : Fin n,
      (W.profile t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (basisVec i) = G (x,t.val) i := by
    filter_upwards [W.gradient_eq] with t ht
    filter_upwards [ht] with x hx i
    have he := congrArg (fun J : HilbertVec n => J i)
      (smoothSpatialGradient_slice_eq_testSpatialGradient (hg.differentiable (by simp)) x t.val)
    change fderiv ℝ (fun y => g (y,t.val)) x (basisVec i) = testSpatialGradient g (x,t.val) i at he
    change _ = (testSpatialGradient g (x,t.val) + W.gradient (x,t.val)) i
    rw [PiLp.add_apply, hx, ← he]
    exact add_comm _ _
  have hcoer := cylinder_ae_sections D b (b+T)
    (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hνpos : 0 < ν := IsPStructure.ν_pos (p := p) (Λ := Λ) (𝒜 := A)
  have hstep : ∀ᵐ t ∂μ, (W.derivative t + sourceMixedAdjoint p hD (Ld.interior t)) (w t) ≤
      -(∫ x, bf (x,t.val) ∂μx) := by
    filter_upwards [hbal, huv, hug, hcoer, hwv, hwg, hbsec] with t hbt hut hgt hct hvt hgwt hbst
    have hswap := lift_adjoint_swap p hD g F₀.toFun φ.val k hF₀ Ld Lg hLd hLg t (w t)
      (fun x => entropySlope ε ((W.profile t).val.snd x + F.toFun (x,t.val)-k)) hvt
    have hE : (W.derivative t + sourceMixedAdjoint p hD (Ld.interior t)) (w t) =
        (W.derivative t + sourceMixedAdjoint p hD (Lg.interior t)) (w t) := by
      simp only [add_apply, hswap]
    rw [hE, (hbt (w t)).2]
    apply neg_le_neg
    apply integral_mono_ae hbst (hbt (w t)).1
    have hgw' := ae_all_iff.mpr hgwt
    filter_upwards [hut, hgt, hct, hgw'] with x hux hgx hcx hwx
    have hdiff : Differentiable ℝ φ.val := hφs.differentiable (by simp)
    apply entropy_gradient_inner_ge _ (G (x,t.val)) (gφ (x,t.val)) _ (φ.val (x,t.val))
      (deriv Ψ (u (x,t.val) - k)) (Ψ (u (x,t.val) - k)) k (u (x,t.val)) (hφ _)
      (entropy_slope_monotone hε).deriv_nonneg
    · exact (mul_nonneg hνpos.le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hcx _)
    · intro i
      have hgi := congrArg (fun J : HilbertVec n => J i)
        (smoothSpatialGradient_slice_eq_testSpatialGradient hdiff x t.val)
      change fderiv ℝ (fun y => φ.val (y,t.val)) x (basisVec i) = gφ (x,t.val) i at hgi
      rw [hwx i, hux, hgx i, hgi]
  have hEint : Integrable
      (fun t => (W.derivative t + sourceMixedAdjoint p hD (Ld.interior t)) (w t)) μ := by
    have hl : MemLp (fun t => sourceMixedAdjoint p hD (Ld.interior t)) p.dual.q μ :=
      (sourceMixedAdjoint p hD).comp_memLp' (Ld.memLp_interior p.dual.q)
    have he := (Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_add_integrable
      μ p.dual.q p.dual.q_one_lt.le W.derivative _ W.derivative_memLp hl).1
    exact dual_pairing_integrable' p hwm he
  have hbi' : Integrable (fun t => -(∫ x, bf (x,t.val) ∂μx)) μ := hbi.neg
  have hmono := integral_mono_ae hEint hbi' hstep
  rw [hchain, integral_neg] at hmono
  have hA : (∫ t, (∫ x in D,
      (∫ r in (0 : ℝ)..((W.profile t).val.snd x + F.toFun (x,t.val)-k), entropySlope ε r) *
        fderiv ℝ φ.val (x,t.val) ((0 : Space n),(1 : ℝ))) ∂μ) =
      ∫ t, ∫ x, a (x,t.val) ∂μx ∂μ := by
    apply integral_congr_ae
    filter_upwards [huv] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    change _ = Ψt (u (x,t.val) - k) * dφ (x,t.val)
    rw [← hx]
    rfl
  rw [hA] at hmono
  have h1 := iterated_integral_eq_cylinder D b (b+T) a hac
  have h2 := iterated_integral_eq_cylinder D b (b+T) bf hbc
  rw [hc] at h1 h2
  have hgoal : (∫ z in E, (-(Ψt (u z - k)) * dφ z + bf z)) =
      -(∫ z in E, a z) + ∫ z in E, bf z := by
    rw [← integral_neg, ← integral_add (f := fun z => -a z) (g := bf) ha.neg hb]
    apply integral_congr_ae
    filter_upwards with z
    simp only [a, neg_mul]
  change (∫ z in E, (-(Ψt (u z - k)) * dφ z + bf z)) ≤ 0
  rw [hgoal]
  change -(∫ t, ∫ x, a (x,t.val) ∂μx ∂μ) ≤ -(∫ t, ∫ x, bf (x,t.val) ∂μx ∂μ) at hmono
  linarith


end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Evolution (Time HPath ClosedTime timeMeasure)
open FunctionSpaces.Internal (basisVec sourceMixedInclusion sourceMixedAdjoint)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative)
open Existence.Internal.Resolutivity.Dirichlet (orderedLift_hpath_and_timeDerivative)

set_option maxHeartbeats 600000 in
/-- The mixed balance of a slab solution with the derivative of its actual smooth lift. -/
private theorem lateral_lift_balance {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) :
    ∃ Lg : HPath D b c,
      (∀ t : ClosedTime b c, (Lg t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
        (fderiv ℝ g (x,t.val)) ((0 : Space n),(1 : ℝ))) ∧
      (∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
        Integrable (fun x => inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
          (ψ.val.fst.val.snd x)) (spatialMeasure D) ∧
        (W.derivative t + sourceMixedAdjoint p hD (Lg.interior t)) ψ =
          -(∫ x in D, inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
            (ψ.val.fst.val.snd x))) ∧
      HasEnergyOn p D b c (g + W.value) (testSpatialGradient g + W.gradient) := by
  have hDc : IsCompact (closure D) := hDb.isCompact_closure
  let F : Existence.Replacement.SmoothLifting D b c :=
    ⟨g, univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩
  let hpaths := orderedLift_hpath_and_timeDerivative hD hDb F
  let L := Classical.choose hpaths
  let Ld := Classical.choose (Classical.choose_spec hpaths)
  have hL := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hpaths))).1
  have hLd := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hpaths))).2.1
  obtain ⟨he, hder⟩ := smooth_dirichlet_derivative_add p hD hDb F W L Ld hL hLd
  have hval : ∀ᵐ t ∂timeMeasure b c, (fun x => (g + W.value) (x,t.val)) =ᵐ[spatialMeasure D]
      (W.path + L).interior t := by
    filter_upwards [W.value_eq] with t ht
    change _ =ᵐ[spatialMeasure D] (W.path.interior t + L.interior t : FunctionSpaces.ValueLp D)
    filter_upwards [ht, hL (Time.toClosed t), Lp.coeFn_add (W.path.interior t) (L.interior t)]
      with x hx hl ha
    change g (x,t.val) + W.value (x,t.val) = _
    rw [ha, Pi.add_apply, ← hx, show L.interior t x = g (x,t.val) from hl, add_comm]
  have henergy := HasEnergyOn.Internal.add_raw hD hDb (smooth_dirichlet_lift_energy p hD hDc g hg)
    W.energy
  exact ⟨Ld, hLd, structural_solution_mixed_balance hn p (ν := ν) (Λ := Λ)
    A hD hDb _ _ hu henergy.gradient_memLp (W.path + L) _ he hder hval, henergy⟩

set_option maxHeartbeats 800000 in
/-- The positive truncation above a lateral level is a weak subsolution across the lateral
boundary near that level. -/
private theorem lateral_positive_subsolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    {N Q : Set (Space n × ℝ)} (hN : IsOpen N) (hQ : IsOpen Q)
    (hQc : IsCompact (closure Q)) (hQN : closure Q ⊆ N)
    (hQt : Q ⊆ univ ×ˢ Ioo b c)
    (k : ℝ) (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b c → g z ≤ k) :
    let u := g + W.value
    let G := testSpatialGradient g + W.gradient
    let v := fun z : Space n × ℝ => D.indicator (fun x => max (u (x,z.2)-k) 0) z.1
    let H := fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (k < u (x,z.2)) (Classical.propDecidable _) (G (x,z.2)) 0) z.1
    PParabolic.Coefficient.IsWeakSubsolutionWith p A Q v H := by
  intro u G v H
  have hData := correction_slab_lateral_truncation_energy hn p (ν := ν) (Λ := Λ) A hD hDb hbc g hg W hu hN hQ hQc
    hQN hQt k horder
  obtain ⟨T, hT, rfl⟩ : ∃ T, 0 < T ∧ c = b + T := ⟨c - b, sub_pos.mpr hbc, by ring⟩
  obtain ⟨Lg, hLg, hbal, henergy⟩ := lateral_lift_balance hn p (ν := ν) (Λ := Λ) A hD hDb g hg W hu
  have hc : cylinderMeasure D b (b+T) = volume.restrict (spaceTimeCylinder D b (b+T)) :=
    Measure.prod_restrict _ _
  have hfin : IsFiniteMeasure (volume.restrict (spaceTimeCylinder D b (b+T))) :=
    isFiniteMeasure_restrict.mpr ((hDb.prod (Metric.isBounded_Ioo b (b+T))).measure_lt_top.ne)
  have huM : MemLp u p.q (volume.restrict (spaceTimeCylinder D b (b+T))) := by
    rw [← hc]; exact henergy.value_memLp
  have hGM : MemLp G p.q (volume.restrict (spaceTimeCylinder D b (b+T))) := by
    rw [← hc]; exact henergy.gradient_memLp
  have hum : Integrable (fun z => u z - k) (volume.restrict (spaceTimeCylinder D b (b+T))) :=
    (huM.integrable p.q_one_lt.le).sub (integrable_const k)
  exact weak_subsolution_of_lateral_entropy_inequalities p (ν := ν) (Λ := Λ) A hD hQt u G k hum hGM
    (lateral_entropy_sign hn p (ν := ν) (Λ := Λ) A hD hDb hT g hg W Lg hLg hbal k hum hGM hN
      (subset_closure.trans hQN) hQt horder) hData

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Evolution (Time HPath ClosedTime timeMeasure)
open FunctionSpaces.Internal (basisVec sourceMixedInclusion sourceMixedAdjoint)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative)

set_option maxHeartbeats 600000 in
/-- The negated correction slab. -/
private noncomputable def correctionSlabNeg {n : ℕ} {p : Exponent} {D : Set (Space n)} {hD : IsOpen D}
    {b c : ℝ} (W : CorrectionSlab p hD b c) : CorrectionSlab p hD b c where
  value := -W.value
  gradient := -W.gradient
  path := -W.path
  profile := -W.profile
  derivative := -W.derivative
  profile_memLp := W.profile_memLp.neg
  derivative_memLp := W.derivative_memLp.neg
  energy := HasEnergyOn.Internal.neg_value_gradient (h := W.energy)
  derivative_eq := by
    constructor
    intro v θ hθ hcθ hsθ
    have h := W.derivative_eq.test v θ hθ hcθ hsθ
    have h₁ : (∫ t, inner ℝ ((-W.path).interior t) (sourceMixedInclusion p hD v) * deriv θ t.val
        ∂timeMeasure b c) =
        -(∫ t, inner ℝ (W.path.interior t) (sourceMixedInclusion p hD v) * deriv θ t.val
          ∂timeMeasure b c) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with t
      change inner ℝ (-(W.path.interior t)) (sourceMixedInclusion p hD v) * deriv θ t.val = _
      rw [inner_neg_left, neg_mul]
    have h₂ : (∫ t, (-W.derivative) t v * θ t.val ∂timeMeasure b c) =
        -(∫ t, W.derivative t v * θ t.val ∂timeMeasure b c) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with t
      change (-(W.derivative t)) v * θ t.val = _
      rw [neg_apply, neg_mul]
    rw [h₁, h₂, h]
  profile_eq := by
    filter_upwards [W.profile_eq] with t ht
    change sourceMixedInclusion p hD (-(W.profile t)) = -(W.path.interior t)
    rw [map_neg, ht]
  value_eq := by
    filter_upwards [W.value_eq] with t ht
    change _ =ᵐ[spatialMeasure D] ((-(W.path.interior t) : FunctionSpaces.ValueLp D) : Space n → ℝ)
    filter_upwards [ht, Lp.coeFn_neg (W.path.interior t)] with x hx hn
    rw [hn]
    change -W.value (x,t.val) = -((W.path.interior t : Space n → ℝ) x)
    rw [hx]
  gradient_eq := by
    filter_upwards [W.gradient_eq] with t ht
    change _ =ᵐ[spatialMeasure D]
      ((-((W.profile t).val.fst.val.snd) : Lp (HilbertVec n) p.q (spatialMeasure D)) :
        Space n → HilbertVec n)
    filter_upwards [ht, Lp.coeFn_neg ((W.profile t).val.fst.val.snd)] with x hx hn
    rw [hn]
    change -W.gradient (x,t.val) = -(((W.profile t).val.fst.val.snd : Space n → HilbertVec n) x)
    rw [hx]

set_option maxHeartbeats 800000 in
/-- The positive truncation below a lateral level, obtained from the negated solution. -/
private theorem lateral_negative_subsolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    {N Q : Set (Space n × ℝ)} (hN : IsOpen N) (hQ : IsOpen Q)
    (hQc : IsCompact (closure Q)) (hQN : closure Q ⊆ N)
    (hQt : Q ⊆ univ ×ˢ Ioo b c)
    (k : ℝ) (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b c → k ≤ g z) :
    let u := g + W.value
    let G := testSpatialGradient g + W.gradient
    let v := fun z : Space n × ℝ => D.indicator (fun x => max (k - u (x,z.2)) 0) z.1
    let H := fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (u (x,z.2) < k) (Classical.propDecidable _) (-G (x,z.2)) 0) z.1
    PParabolic.Coefficient.IsWeakSubsolutionWith p A Q v H := by
  intro u G v H
  have hgrad : testSpatialGradient (-g) = -testSpatialGradient g := by
    funext z
    ext i
    simp [testSpatialGradient, fderiv_neg]
  have hu' : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      ((-g) + (correctionSlabNeg W).value)
      (testSpatialGradient (-g) + (correctionSlabNeg W).gradient) := by
    have h := hu.neg (ν := ν) (Λ := Λ)
    rw [neg_zero, neg_add, neg_add, ← hgrad] at h
    exact h
  have h := lateral_positive_subsolution hn p (ν := ν) (Λ := Λ) A hD hDb hbc (-g) hg.neg
    (correctionSlabNeg W) hu' hN hQ hQc hQN hQt (-k)
    (fun z hz hzD hzt => neg_le_neg (horder z hz hzD hzt))
  have hv : v = fun z : Space n × ℝ => D.indicator
      (fun x => max (((-g) + (correctionSlabNeg W).value) (x,z.2) - -k) 0) z.1 := by
    funext z
    apply congrArg (fun f : Space n → ℝ => D.indicator f z.1)
    funext x
    change max (k - (g (x,z.2) + W.value (x,z.2))) 0 = max (-g (x,z.2) + -W.value (x,z.2) - -k) 0
    congr 1
    ring
  have hH : H = fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (-k < ((-g) + (correctionSlabNeg W).value) (x,z.2))
        (Classical.propDecidable _)
        ((testSpatialGradient (-g) + (correctionSlabNeg W).gradient) (x,z.2)) 0) z.1 := by
    funext z
    apply congrArg (fun f : Space n → HilbertVec n => D.indicator f z.1)
    funext x
    have hc : (u (x,z.2) < k) ↔ (-k < ((-g) + (correctionSlabNeg W).value) (x,z.2)) := by
      change g (x,z.2) + W.value (x,z.2) < k ↔ -k < -g (x,z.2) + -W.value (x,z.2)
      constructor <;> intro h <;> linarith
    have hG : -G (x,z.2) = (testSpatialGradient (-g) + (correctionSlabNeg W).gradient) (x,z.2) := by
      rw [hgrad]
      change -(testSpatialGradient g (x,z.2) + W.gradient (x,z.2)) =
        -testSpatialGradient g (x,z.2) + -W.gradient (x,z.2)
      rw [neg_add]
    simp only [hc, hG]
  rw [hv, hH]
  exact h


end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (testSpatialGradient)

private theorem exists_lateral_collar {n : ℕ} {b c : ℝ} {N : Set (Space n × ℝ)} (hN : IsOpen N)
    {ζ : Space n × ℝ} (hζ : ζ ∈ N) (hNt : N ⊆ univ ×ˢ Ioo b c) :
    ∃ Q : Set (Space n × ℝ), ζ ∈ Q ∧ IsOpen Q ∧ IsCompact (closure Q) ∧ closure Q ⊆ N ∧
      Q ⊆ univ ×ˢ Ioo b c := by
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.mp hN ζ hζ
  have hcl : closure (Metric.ball ζ (r/2)) ⊆ N :=
    (Metric.closure_ball_subset_closedBall).trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hrN)
  exact ⟨Metric.ball ζ (r/2), Metric.mem_ball_self (by linarith), Metric.isOpen_ball,
    (isCompact_closedBall ζ (r/2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall, hcl, subset_closure.trans (hcl.trans hNt)⟩

/-- Signed weak zero extensions at every lateral point and every positive level gap. -/
private theorem lateral_signed_collars {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) :
    (∀ ζ ∈ frontier D ×ˢ Ioo b c, ∀ δ > 0,
      ∃ V : Set (Space n × ℝ), ζ ∈ V ∧ V ⊆ univ ×ˢ Ioo b c ∧
        ∃ G : Space n × ℝ → HilbertVec n,
          PParabolic.Coefficient.IsWeakSubsolutionWith p A V
            ((Prod.fst ⁻¹' D).indicator (fun z => max ((g + W.value) z-(g ζ+δ)) 0)) G) ∧
    (∀ ζ ∈ frontier D ×ˢ Ioo b c, ∀ δ > 0,
      ∃ V : Set (Space n × ℝ), ζ ∈ V ∧ V ⊆ univ ×ˢ Ioo b c ∧
        ∃ G : Space n × ℝ → HilbertVec n,
          PParabolic.Coefficient.IsWeakSubsolutionWith p A V
            ((Prod.fst ⁻¹' D).indicator (fun z => max (g ζ-δ-(g + W.value) z) 0)) G) := by
  have hNt : IsOpen (univ ×ˢ Ioo b c : Set (Space n × ℝ)) := isOpen_univ.prod isOpen_Ioo
  constructor
  · intro ζ hζ δ hδ
    let N := {z : Space n × ℝ | g z < g ζ + δ} ∩ univ ×ˢ Ioo b c
    have hN : IsOpen N := (isOpen_lt hg.continuous continuous_const).inter hNt
    have hζN : ζ ∈ N := ⟨by change g ζ < g ζ + δ; linarith, mem_univ _, hζ.2⟩
    obtain ⟨Q, hζQ, hQ, hQc, hQN, hQt⟩ := exists_lateral_collar hN hζN inter_subset_right
    exact ⟨Q, hζQ, hQt, _, lateral_positive_subsolution hn p (ν := ν) (Λ := Λ) A hD hDb hbc g hg
      W hu hN hQ hQc hQN hQt (g ζ + δ) (fun z hz _ _ => hz.1.le)⟩
  · intro ζ hζ δ hδ
    let N := {z : Space n × ℝ | g ζ - δ < g z} ∩ univ ×ˢ Ioo b c
    have hN : IsOpen N := (isOpen_lt continuous_const hg.continuous).inter hNt
    have hζN : ζ ∈ N := ⟨by change g ζ - δ < g ζ; linarith, mem_univ _, hζ.2⟩
    obtain ⟨Q, hζQ, hQ, hQc, hQN, hQt⟩ := exists_lateral_collar hN hζN inter_subset_right
    exact ⟨Q, hζQ, hQt, _, lateral_negative_subsolution hn p (ν := ν) (Λ := Λ) A hD hDb hbc g hg
      W hu hN hQ hQc hQN hQt (g ζ - δ) (fun z hz _ _ => hz.1.le)⟩

end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open Continuity (cube IsClockSupersolutionWith exists_isClockSupersolutionWith_logarithmic)
open Continuity.Internal
open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineTime scaledGradient)
open Equation.Internal.LocalEnergy.Scaling (scaledValue)
open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCylinder measureToPointBackwardNestedCylinder
    measureToPointBackwardLowSet measureToPointBackwardRadius measureToPointBackwardLevel)
open Regularity.Internal.Resolutivity.Regularity (dr86Cube_eq_ball logarithmic_clock)

open PParabolic.Coefficient.Harnack (exists_backward_lower_iteration_on_backward)

private def LateralDonor {n : ℕ} (β S : ℝ) (u : Space n × ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 S),
    β * (volume (Metric.ball (0 : Space n) 4)).toReal ≤
      (volume {x | x ∈ Metric.ball (0 : Space n) 4 ∧ 1/2 < u (x,t)}).toReal

/-- For nonnegative structural weak supersolutions on the buffered radius-sixteen cylinder, a
persistent superlevel fraction at height one half on the radius-four ball gives an
almost-everywhere positive lower bound on the radius-two ball over a terminal open interval. -/
private def HasLateralReceiver (n : ℕ) (p : Exponent) (ν Λ β : ℝ) : Prop :=
  ∃ S a η : ℝ, a ∈ Ioo 0 S ∧ η ∈ Ioo 0 1 ∧
    ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      closure (Metric.ball (0 : Space n) 16) ×ˢ Icc 0 S ⊆ U →
      PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S), 0 ≤ u z) →
      LateralDonor β S u →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 2) a S), η ≤ u z

private theorem degenerate_lateral_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ β : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) : HasLateralReceiver n p ν Λ β := by
  obtain ⟨m, _, receive⟩ := Harnack.exists_forward_strict_band_receiver n hn p hp hν hΛ β hβ hβ1
  obtain ⟨k, S, hkEq, _, hk, hS, hreceive⟩ :=
    receive m le_rfl (1/2) (by norm_num)
  have hk₁ : k ≤ 1/2 := by
    rw [hkEq]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨S, 3*S/4, k/2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  intro U A _ u G hroom hu hnon hfrac
  exact hreceive U A u G ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hroom) hu hnon hfrac

/-- The logarithmic singular receiver with a persistent exterior lower bound. -/
private theorem singular_lateral_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) {ν Λ γ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) : HasLateralReceiver n p ν Λ γ := by
  let δ : ℝ := 1/2
  have hδ : 0 < δ := by norm_num [δ]
  have hn₁ : 1 ≤ n := by omega
  have hpq : 0 < 2-p.val := sub_pos.mpr hp
  obtain ⟨dmax, hdmax, hforward⟩ := wiener_exists_forward_lower_of_average_trace n hn p hν hΛ
  obtain ⟨β,hβ,_,hreceive⟩ := wiener_exists_log_window_receiver n hn p (mul_pos hδ hν) (mul_pos hδ hΛ)
  let D (r : ℝ) := cube (n := n) r 0
  have hball {r : ℝ} (hr : 0 < r) : D r = Metric.ball (0 : Space n) r := dr86Cube_eq_ball hn₁ hr _
  have hVol (r : ℝ) (hr : 0 < r) : 0 < volume.real (D r) := by
    rw [measureReal_def, hball hr]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' Metric.isBounded_ball.measure_lt_top.ne
  have hVfin (r : ℝ) (hr : 0 < r) : volume (D r) ≠ ⊤ := by
    rw [hball hr]
    exact Metric.isBounded_ball.measure_lt_top.ne
  let γ' := γ * volume.real (D 4) / volume.real (D 8)
  have hγ' : 0 < γ' := div_pos (mul_pos hγ (hVol 4 (by norm_num))) (hVol 8 (by norm_num))
  have hγ'₁ : γ' ≤ 1 := (div_le_one (hVol 8 (by norm_num))).mpr
    ((mul_le_of_le_one_left (hVol 4 (by norm_num)).le (hγ₁.trans (by norm_num))).trans
      (measureReal_mono (fun x hx i => (hx i).trans_le (by norm_num : (4:ℝ) ≤ 8))
        (hVfin 8 (by norm_num))))
  obtain ⟨C,hC,hBand⟩ :=
    wiener_exists_log_window_low_set n hn p hp (mul_pos hδ hν) (mul_pos hδ hΛ) γ' hγ' hγ'₁
  let q := (p.val-1)/p.val
  have hq : 0 < q := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hlimit : Tendsto (fun j : ℕ => (j:ℝ)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ j : ℕ in atTop, (j:ℝ)^(-q) < β * volume.real (D 8)/(2*C) :=
    hlimit.eventually (gt_mem_nhds (div_pos (mul_pos hβ (hVol 8 (by norm_num))) (by positivity)))
  obtain ⟨J, hJpos, hJ⟩ := ((eventually_ge_atTop (1:ℕ)).and hbound).exists
  have hJ' : C*2*(J:ℝ)^(-q) ≤ β * volume.real (D 8) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hJ
    linarith only [hh]
  let ell : ℝ := 1/2
  have hell : 0 < ell := by norm_num [ell]
  have hell₁ : ell < 1 := by norm_num [ell]
  let σ := ell / (2:ℝ)^(J+1)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ < 1 := (div_le_self hell.le (one_le_pow₀ (by norm_num))).trans_lt hell₁
  let d := min dmax (δ/(2*((4:ℝ)^p.val * σ^(2-p.val))))
  have hd : 0 < d := lt_min hdmax (by positivity)
  have hd' : d ≤ dmax := min_le_left _ _
  have hsmall : (4:ℝ)^p.val*d*σ^(2-p.val) < δ := by
    let B := (4:ℝ)^p.val*σ^(2-p.val)
    have hB : 0 < B := by dsimp [B]; positivity
    have hb : d ≤ δ/(2*B) := min_le_right _ _
    have hb' : d*(2*B) ≤ δ := (le_div_iff₀ (by positivity)).mp hb
    change (4:ℝ)^p.val*d*σ^(2-p.val) < δ
    have heq : (4:ℝ)^p.val*d*σ^(2-p.val) = d*B := by dsimp [B]; ring
    rw [heq]
    linarith only [hb', hδ]
  let τ₀ := Real.log (δ / ((4:ℝ)^p.val*d*σ^(2-p.val)))
  have hτ₀ : 0 < τ₀ := Real.log_pos ((one_lt_div (by positivity)).mpr hsmall)
  let k₀ := ell * Real.exp (τ₀/(2-p.val))
  let H := k₀^(2-p.val)
  have hk₀ : 0 < k₀ := mul_pos hell (Real.exp_pos _)
  have hH : 0 < H := Real.rpow_pos_of_pos hk₀ _
  let k := k₀/(2:ℝ)^J
  have hk : 0 < k := by dsimp [k]; positivity
  have hkH : k^(2-p.val) ≤ H := Real.rpow_le_rpow hk.le
    (div_le_self hk₀.le (one_le_pow₀ (by norm_num))) hpq.le
  let ε := Real.exp (-τ₀-2*H)
  let η := (1/2:ℝ)*σ*Real.exp (-2*H/(2-p.val))
  have hε : ε ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hη : η ∈ Ioo 0 1 := by
    refine ⟨by dsimp [η]; positivity, ?_⟩
    have hexp : Real.exp (-2*H/(2-p.val)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hpq.le)
    exact (mul_le_of_le_one_right (by positivity) hexp).trans_lt (by linarith)
  refine ⟨δ, (1-ε)*δ, η, ⟨mul_pos (sub_pos.mpr hε.2) hδ, ?_⟩, hη, ?_⟩
  · have := mul_pos hε.1 hδ
    linarith only [this]
  intro U A hA u G huRoom hu hnon hdonorReal
  let : IsPStructure p ν Λ A := hA
  have hroom : closure (D 16) ×ˢ Icc 0 δ ⊆ U := by
    rw [hball (by norm_num : (0:ℝ) < 16)]
    exact huRoom
  have hnon : ∀ᵐ z ∂volume.restrict (D 16 ×ˢ Ioo 0 δ), 0 ≤ u z := by
    rw [hball (by norm_num : (0:ℝ) < 16)]
    exact hnon
  have hsubD {r : ℝ} (hr : r ≤ 16) : D r ⊆ D 16 :=
    fun x hx i => (hx i).trans_le hr
  have hdonor : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      ENNReal.ofReal γ * volume (D 4) ≤ volume {x ∈ D 4 | ell < u (x,t)} := by
    filter_upwards [hdonorReal] with t ht
    have hfin : volume {x ∈ D 4 | ell < u (x,t)} ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ hx => hx.1) (hVfin 4 (by norm_num))
    rw [← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_toReal (hVfin 4 (by norm_num)), ← ENNReal.ofReal_mul hγ.le]
    apply ENNReal.ofReal_le_ofReal
    rwa [hball (by norm_num : (0:ℝ) < 4)]
  have hOpenRoom : D 16 ×ˢ Ioo 0 δ ⊆ U := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hroom
  obtain ⟨B,_,_,hB,hwC,hwnon,_,_⟩ := exists_isClockSupersolutionWith_logarithmic (ν := ν) (Λ := Λ)
    hn₁ A hp 1 1 δ one_pos one_pos hδ 0 0 hu (by
      rw [mul_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one, zero_add]
      exact hOpenRoom)
  let V := D 16 ×ˢ Ioi (0 : ℝ)
  let w (z : Space n × ℝ) := Real.exp (z.2/(2-p.val))*u (z.1,δ*(1-Real.exp (-z.2)))
  let Gw (z : Space n × ℝ) := Real.exp (z.2/(2-p.val)) • G (z.1,δ*(1-Real.exp (-z.2)))
  let Bδ : StructureOperator n := fun z ξ => δ • B z ξ
  let : IsPStructure p (δ*ν) (δ*Λ) Bδ := hB
  have hw₀ : ∀ᵐ z ∂volume.restrict V, 0 ≤ w z := by
    simpa only [Real.one_rpow, mul_one, one_mul, inv_one, zero_add, one_smul] using
      hwnon (by simpa only [Real.one_rpow, mul_one, zero_add] using hnon)
  have hwC' : IsClockSupersolutionWith p Bδ V w Gw (2-p.val)⁻¹ := by
    simpa only [Real.one_rpow, mul_one, one_mul, inv_one, zero_add, one_smul] using hwC
  have hw := hwC'.to_isWeakSupersolutionWith (ν := δ*ν) (Λ := δ*Λ) (inv_nonneg.mpr hpq.le) hw₀
  have hsub : spaceTimeCylinder (D 16) τ₀ (τ₀+2*H) ⊆ V :=
    Set.prod_mono Subset.rfl (fun _ hz => hτ₀.trans hz.1)
  have hw₀' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 16) τ₀ (τ₀+2*H)), 0 ≤ w z :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hw₀
  have hDensity := wiener_logarithmic_donor_density hn₁ p hp u (S := 2*H) hδ hell
    (le_refl ell) hγ hτ₀ hdonor
  have hball16 := hball (r := 16) (by norm_num)
  have hball8 := hball (r := 8) (by norm_num)
  have hDensity' : ∀ᵐ t ∂volume.restrict (Ioo τ₀ (τ₀+2*H)),
      γ' * (volume (Metric.ball (0 : Space n) 8)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : Space n) 8 ∧ k₀ < w (x,t)}).toReal := by
    rw [← hball8]
    exact hDensity
  have hLow₀ := hBand J hJpos k₀ τ₀ (2*H) hk₀ le_rfl V Bδ w Gw
    (by simpa only [hball16] using hsub) hw
    (by simpa only [hball16] using hw₀') hDensity'
  have hLow : volume.real {z ∈ D 8 ×ˢ Ioo (τ₀+H) (τ₀+H+H) | w z < k} ≤
      β * H * volume.real (D 8) := by
    have hdbl : (2*H)/2 = H := by ring
    have hsum : τ₀+2*H = τ₀+H+H := by ring
    have he : {z ∈ D 8 ×ˢ Ioo (τ₀+H) (τ₀+H+H) | w z < k} =
        (spaceTimeCylinder (Metric.ball (0 : Space n) 8) (τ₀+(2*H)/2) (τ₀+2*H)) ∩
          {z | w z < k} := by
      rw [hdbl, hsum, spaceTimeCylinder, ← hball8]
      rfl
    rw [he, measureReal_def]
    have hf := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLow₀
    rw [ENNReal.toReal_ofReal (by positivity)] at hf
    apply hf.trans
    have hg := mul_le_mul_of_nonneg_right hJ' hH.le
    calc
      _ = C*2*(J:ℝ)^(-q)*H := by dsimp [q]; ring
      _ ≤ β * volume.real (D 8) * H := hg
      _ = _ := by ring
  obtain ⟨a,b,ha,hab,hb,hfloor⟩ :=
    hreceive Bδ w Gw hw hw₀ (τ₀+H) H k (by positivity) hk hkH hLow
  have hroom4 : closure (D 4) ×ˢ Icc 0 (0+δ) ⊆ U := by
    rw [zero_add]
    exact (Set.prod_mono (closure_mono (hsubD (by norm_num : (4:ℝ) ≤ 16))) Subset.rfl).trans hroom
  obtain ⟨τ,hτ,ht,hphy,_,htrace'⟩ := wiener_exists_log_segment_physical_slice hn₁ hu 0
    (r := 1) (M := 1) hδ one_pos one_pos (hτ₀.trans_le (le_add_of_nonneg_right hH.le) |>.trans_le ha)
    hab (by simpa only [mul_one] using hroom4)
    (by simpa only [inv_one, one_mul, one_smul, zero_add] using hfloor)
  have hτrange : τ₀ + H ≤ τ ∧ τ ≤ τ₀+2*H := ⟨ha.trans hτ.1.le, by linarith [hb,hτ.2]⟩
  let t := δ*(1-Real.exp (-τ))
  let M₀ := σ*Real.exp (-(τ-τ₀)/(2-p.val))
  have hM₀ : 0 < M₀ := mul_pos hσ (Real.exp_pos _)
  have h₀ : M₀ = Real.exp (-τ/(2-p.val))*k/2 := by
    dsimp only [M₀, σ, k, k₀]
    rw [show -(τ-τ₀)/(2-p.val) = -τ/(2-p.val)+τ₀/(2-p.val) by ring, Real.exp_add, pow_succ]
    ring
  have hclock := logarithmic_clock (M := 1) (ρ := 1) (s := 0)
    p.one_lt hp hδ hell hσ hd one_pos one_pos hsmall hτrange
  dsimp only at hclock
  rcases hclock with ⟨_,_,_,_,hwindow,hheight,_,_,hend⟩
  have hwin : t ≤ (1-ε)*δ := by
    simpa only [Real.one_rpow, mul_one, zero_add, τ₀, H, k₀, ε, t] using hwindow
  have hheight' : η ≤ M₀/2 := by simpa only [Real.one_rpow, mul_one, zero_add, τ₀, H, k₀, η, M₀] using hheight
  let T := M₀^(2-p.val)*(4:ℝ)^p.val
  have hend' : t+T*d = δ := by
    rw [show T*d = d*M₀^(2-p.val)*(4:ℝ)^p.val from
      mul_comm _ _ |>.trans (mul_assoc _ _ _).symm]
    simpa only [Real.one_rpow, mul_one, zero_add, t, M₀, τ₀] using hend
  have ht' : t ∈ Ioo 0 δ := by simpa only [zero_add, t] using ht
  have hfloor' : ∀ᵐ x ∂volume.restrict (D 4), M₀ ≤ u (x,t) := by
    rw [h₀, mul_div_assoc]
    simpa only [mul_one, one_mul, zero_add, t] using hphy
  have htrace'' : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (D 4))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, mul_one, t] using htrace'
  rw [← hball (by norm_num : (0:ℝ) < 2)]
  exact wiener_forward_from_selected_slice ht'.1.le hM₀ hwin hheight' hend'
    (by simpa only [zero_add] using hroom4) hnon hfloor' htrace''
    (hforward A U u G 0 t 4 M₀ d (by norm_num) hM₀ hd hd') hu


/-- Use the fixed quadratic clock to shrink the low set and then apply the backward receiver. -/
private theorem quadratic_lateral_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val = 2) {ν Λ γ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) : HasLateralReceiver n p ν Λ γ := by
  let D (r : ℝ) := Metric.ball (0 : Space n) r
  have hVol (r : ℝ) (hr : 0 < r) : 0 < (volume (D r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' Metric.isBounded_ball.measure_lt_top.ne
  have hVfin (r : ℝ) : volume (D r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let γ' := γ * (volume (D 4)).toReal / (volume (D 8)).toReal
  have hγ' : 0 < γ' := div_pos (mul_pos hγ (hVol 4 (by norm_num))) (hVol 8 (by norm_num))
  have hγ'₁ : γ' ≤ 1 := (div_le_one (hVol 8 (by norm_num))).mpr
    ((mul_le_of_le_one_left ENNReal.toReal_nonneg hγ₁).trans
      (ENNReal.toReal_mono (hVfin 8) (measure_mono (Metric.ball_subset_ball (by norm_num)))))
  obtain ⟨C,hC,hLow⟩ :=
    PParabolic.Coefficient.Internal.exists_quadratic_window_low_set n hn p hp hν hΛ γ' hγ' hγ'₁
  obtain ⟨β,hβ,_,hFloor⟩ := exists_backward_lower_iteration_on_backward n hn p hν hΛ
    (1/2) 1 (by norm_num) (by norm_num) one_pos
  let q := (p.val-1)/p.val
  have hq : 0 < q := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hlimit : Tendsto (fun j : ℕ => (j:ℝ)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ j : ℕ in atTop, (j:ℝ)^(-q) < β * (volume (D 8)).toReal/(2*C) :=
    hlimit.eventually (gt_mem_nhds (div_pos (mul_pos hβ (hVol 8 (by norm_num))) (by positivity)))
  obtain ⟨J,hJ,hsmall⟩ := ((eventually_ge_atTop (1:ℕ)).and hbound).exists
  have hsmall' : C*128*(J:ℝ)^(-q) ≤ β * ((volume (D 8)).toReal * 64) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hsmall
    linarith only [hh]
  let k := (1/2:ℝ)/(2:ℝ)^J
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : k ≤ 1/2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨128, 92, k/2, by norm_num, ⟨by linarith, by linarith⟩, ?_⟩
  intro U A _ u G hroom hu hnon hfrac
  have hden : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 128),
      γ' * (volume (D 8)).toReal ≤
        (volume {x | x ∈ D 8 ∧ (1/2:ℝ) < u (x,t)}).toReal := by
    filter_upwards [hfrac] with t ht
    have hset : {x | x ∈ D 4 ∧ (1/2:ℝ) < u (x,t)} ⊆ {x | x ∈ D 8 ∧ (1/2:ℝ) < u (x,t)} :=
      fun x hx => ⟨Metric.ball_subset_ball (by norm_num) hx.1, hx.2⟩
    rw [show γ' * (volume (D 8)).toReal = γ * (volume (D 4)).toReal from
      div_mul_cancel₀ _ (hVol 8 (by norm_num)).ne']
    exact ht.trans (ENNReal.toReal_mono
      (measure_ne_top_of_subset (fun _ hx => hx.1) (hVfin 8)) (measure_mono hset))
  have hW : spaceTimeCylinder (D 16) 0 128 ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hroom
  have hBad := hLow J hJ (1/2) 0 128 (by norm_num) (by norm_num [hp])
    U A u G (by simpa only [zero_add] using hW) hu
    (by simpa only [zero_add] using hnon) (by simpa only [zero_add] using hden)
  have hBad128 : volume (spaceTimeCylinder (D 8) 64 128 ∩ {z | u z < k}) ≤
      ENNReal.ofReal (C * 128 * (J:ℝ)^(-q)) := by
    simpa only [D,k,q,zero_add,show (128:ℝ)/2 = 64 by norm_num] using hBad
  have hV64 : volume (spaceTimeCylinder (D 8) 64 128) =
      ENNReal.ofReal ((volume (D 8)).toReal * 64) := by
    rw [spaceTimeCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      show (128:ℝ)-64 = 64 by norm_num,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hVfin 8)]
  have hBad' : volume (spaceTimeCylinder (D 8) 64 128 ∩ {z | u z < k}) ≤
      ENNReal.ofReal β * volume (spaceTimeCylinder (D 8) 64 128) := by
    rw [hV64, ← ENNReal.ofReal_mul hβ.le]
    exact hBad128.trans (ENNReal.ofReal_le_ofReal hsmall')
  obtain ⟨B,hB,hvWeak⟩ :=
    PParabolic.Coefficient.Internal.quadratic_affine_supersolution hp (ν := ν) (Λ := Λ) hu hk one_pos
  let : IsPStructure p ν Λ B := by simpa only [one_mul] using hB
  let v (z : Space n × ℝ) := k⁻¹ * u z
  let vG (z : Space n × ℝ) := k⁻¹ • G z
  have hid : affineSpaceTime (0 : Space n) 0 1 1 = id := by
    funext z
    change (0 + (1:ℝ) • z.1, 0 + 1*z.2) = z
    simp
  have hvWeak' : PParabolic.Coefficient.IsWeakSupersolutionWith p B U v vG := by
    change PParabolic.Coefficient.IsWeakSupersolutionWith p B
      (affineSpaceTime (0 : Space n) 0 1 1 ⁻¹' U)
      (fun z => k⁻¹ * u (affineSpaceTime 0 0 1 1 z))
      (fun z => ((1:ℝ)/k) • G (affineSpaceTime 0 0 1 1 z)) at hvWeak
    simpa only [hid, preimage_id, id_eq, one_div, v, vG] using hvWeak
  have hball {r : ℝ} (hr : 0 < r) : cube (n := n) r 0 = D r :=
    dr86Cube_eq_ball (by omega : 1 ≤ n) hr _
  have hQ : measureToPointBackwardCylinder (0 : Space n) 128 8 p =
      spaceTimeCylinder (D 8) 64 128 := by
    change cube (n := n) 8 0 ×ˢ Ioo (128-(8:ℝ)^p.val) 128 = _
    rw [hball (by norm_num : (0:ℝ) < 8), hp, Real.rpow_two]
    norm_num [spaceTimeCylinder]
  have hN : measureToPointBackwardNestedCylinder (0 : Space n) 128 8 p 0 =
      spaceTimeCylinder (D 8) 64 128 := by
    rw [← hQ]
    norm_num [measureToPointBackwardNestedCylinder,measureToPointBackwardRadius,
      measureToPointBackwardCylinder]
  have hcl : closure (measureToPointBackwardCylinder (0 : Space n) 128 8 p) ⊆ U := by
    rw [hQ,spaceTimeCylinder,closure_prod_eq,closure_Ioo (by norm_num : (64:ℝ) ≠ 128)]
    exact (Set.prod_mono (closure_mono (Metric.ball_subset_ball (by norm_num)))
      (Icc_subset_Icc_left (by norm_num))).trans hroom
  have hvnon : ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder (0 : Space n) 128 8 p),
      0 ≤ v z := by
    rw [hQ]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Metric.ball_subset_ball (by norm_num))
        (Ioo_subset_Ioo_left (by norm_num))) hnon] with z hz
    exact mul_nonneg (inv_nonneg.mpr hk.le) hz
  have hvbad : measureToPointBackwardLowSet (0 : Space n) 128 8 p v 0 1 (1/2) 0 =
      spaceTimeCylinder (D 8) 64 128 ∩ {z | u z < k} := by
    have hlevel : measureToPointBackwardLevel 0 1 (1/2) 0 = 1 := by
      norm_num [measureToPointBackwardLevel]
    ext z
    simp only [measureToPointBackwardLowSet,hN,hlevel,mem_ofPred_eq,mem_inter_iff,v]
    rw [← div_eq_inv_mul, div_lt_iff₀ hk, one_mul]
  have hres := hFloor B U hu.1.isOpen 0 128 8 0 (by norm_num) hcl v vG hvWeak' hvnon
    (by rw [hN,hvbad]; exact hBad')
  have hresSub : spaceTimeCylinder (D 2) 92 128 ⊆
      measureToPointBackwardCylinder (0 : Space n) 128 (3*8/4) p := by
    change D 2 ×ˢ Ioo 92 128 ⊆ cube (n := n) (3*8/4) 0 ×ˢ Ioo (128-(3*8/4:ℝ)^p.val) 128
    rw [hball (by norm_num : (0:ℝ) < 3*8/4), hp, Real.rpow_two,
      show (128:ℝ)-(3*8/4)^2 = 92 by norm_num]
    exact Set.prod_mono (Metric.ball_subset_ball (by norm_num)) Subset.rfl
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hresSub hres] with z hz
  change 0 + 1/2*1 ≤ k⁻¹ * u z at hz
  rw [← div_eq_inv_mul, le_div_iff₀ hk] at hz
  linarith
open FunctionSpaces (quantitativePhysicalBall)
open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineSpaceTimeHomeomorph)
open Regularity.Internal.LocalEnergy.Weak (affineSpace_volume_image)

/-- Apply the fitted subunion theorem to the full family, including the empty family. -/
private theorem fitted_exterior_density {n : ℕ} (F : FittedBoxes n) :
    HasExteriorDensity F.base := by
  classical
  by_cases hempty : IsEmpty (Fin F.count)
  · let := hempty
    have hbase : F.base = ∅ := by simp [FittedBoxes.base]
    rw [hbase]
    exact ⟨1, 1, one_pos, one_pos, by simp⟩
  · have : Nonempty (Fin F.count) := not_isEmpty_iff.mp hempty
    have hI : (Finset.univ : Finset (Fin F.count)).Nonempty := Finset.univ_nonempty
    have hcover := (exists_fitted_boxes_with_density (n := n) ∅ ∅ isCompact_empty
      isOpen_empty Subset.rfl).2 F Finset.univ hI
    simpa [FittedBoxes.base] using hcover.1

/-- Turn arbitrarily small a.e. collar errors into boundary attainment. -/
private theorem tendsto_lateral_of_ae_collars {n : ℕ} {U : Set (Space n × ℝ)}
    (hU : IsOpen U) {w v : Space n × ℝ → ℝ}
    (hv : ContinuousOn v U) (hvw : v =ᵐ[volume.restrict U] w)
    (ζ : Space n × ℝ) (datum : ℝ)
    (hcollar : ∀ ε > 0, ∃ V : Set (Space n × ℝ), IsOpen V ∧ ζ ∈ V ∧
      ∀ᵐ z ∂volume.restrict (V ∩ U), |w z - datum| ≤ ε) :
    Tendsto v (𝓝[U] ζ) (𝓝 datum) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV, hζ, hbound⟩ := hcollar (ε/2) (by positivity)
  have heq : v =ᵐ[volume.restrict (V ∩ U)] w :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hvw
  have hp := Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.2.1
    (V ∩ U) w v (datum-ε/2) (datum+ε/2) (hV.inter hU)
    (hv.mono inter_subset_right) heq (hbound.mono fun z hz => by
      obtain ⟨hl, hr⟩ := abs_le.mp hz
      exact ⟨by linarith, by linarith⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hζ), self_mem_nhdsWithin] with z hz hzU
  obtain ⟨hl, hr⟩ := hp z ⟨hz, hzU⟩
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem affine_space_image_ball {n : ℕ} (x : Space n) {r : ℝ}
    (hr : 0 < r) (R : ℝ) :
    affineSpace x r '' Metric.ball (0 : Space n) R = Metric.ball x (r*R) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : affineSpace x r z - x = r • z := by simp [affineSpace]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left hz hr
  · intro hy
    refine ⟨r⁻¹ • (y-x), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      rw [inv_mul_lt_iff₀ hr]
      simpa only [Metric.mem_ball, dist_eq_norm, mul_comm] using hy
    · simp [affineSpace, smul_smul, hr.ne', add_sub_cancel]

private theorem affine_space_image_physical_ball {n : ℕ} (x : Space n) {r : ℝ}
    (hr : 0 < r) :
    affineSpace x r '' quantitativePhysicalBall (0 : Space n) 1 =
      quantitativePhysicalBall x r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change spatialLength (z - 0) < 1 at hz
    rw [sub_zero] at hz
    change spatialLength (affineSpace x r z - x) < r
    rw [show affineSpace x r z - x = r • z by simp [affineSpace],
      Analysis.spatialLength_smul, abs_of_pos hr]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hz hr
  · intro hy
    refine ⟨r⁻¹ • (y-x), ?_, by simp [affineSpace, smul_smul, hr.ne', add_sub_cancel]⟩
    change spatialLength (r⁻¹ • (y-x) - 0) < 1
    rw [sub_zero, Analysis.spatialLength_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr,
      mul_one]
    exact hy

/-- Uniform exterior density on physical balls gives a uniform exterior fraction on metric balls
centered at frontier points, for all radii below a common positive cutoff. -/
private theorem metric_ball_exterior_fraction {n : ℕ} {D : Set (Space n)}
    (hden : HasExteriorDensity D) :
    ∃ β R : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < R ∧
      ∀ x ∈ frontier D, ∀ r ∈ Ioo (0 : ℝ) R,
        β * (volume (Metric.ball x r)).toReal ≤ (volume (Metric.ball x r \ D)).toReal := by
  obtain ⟨α, R, hα, hR, hden⟩ := hden
  let B := quantitativePhysicalBall (0 : Space n) 1
  let C := Metric.ball (0 : Space n) 1
  have hBf : volume B ≠ ⊤ :=
    (FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _).measure_lt_top.ne
  have hCf : volume C ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hBpos : 0 < (volume B).toReal := by
    have hmem : (0 : Space n) ∈ B := by simp [B, quantitativePhysicalBall, Analysis.spatialLength_eq_norm]
    have hBopen : IsOpen B := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
    exact ENNReal.toReal_pos (hBopen.measure_pos volume ⟨0, hmem⟩).ne' hBf
  have hCpos : 0 < (volume C).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' hCf
  let β := min 1 (α * (volume B).toReal / (volume C).toReal)
  refine ⟨β, R, lt_min one_pos (div_pos (mul_pos hα hBpos) hCpos),
    min_le_left _ _, hR, ?_⟩
  intro x hx r hr
  have hb : (volume (quantitativePhysicalBall x r)).toReal = r^n * (volume B).toReal := by
    rw [← affine_space_image_physical_ball x hr.1, affineSpace_volume_image x r hr.1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.1.le _)]
  have hc : (volume (Metric.ball x r)).toReal = r^n * (volume C).toReal := by
    have heq : affineSpace x r '' C = Metric.ball x r := by
      simpa [C] using affine_space_image_ball x hr.1 1
    rw [← heq, affineSpace_volume_image x r hr.1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.1.le _)]
  have hf : volume (Metric.ball x r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hfd : volume (Metric.ball x r \ D) ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono sdiff_subset)
  have hsub : quantitativePhysicalBall x r \ D ⊆ Metric.ball x r \ D :=
    sdiff_subset_sdiff_left (FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball _ _)
  have hmass := (hden x hx r hr).trans (measure_mono hsub)
  have ht := ENNReal.toReal_mono hfd hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le] at ht
  change α * (volume (quantitativePhysicalBall x r)).toReal ≤ _ at ht
  rw [hb] at ht
  rw [hc]
  calc
    β * (r^n * (volume C).toReal) = r^n * (β * (volume C).toReal) := by ring
    _ ≤ r^n * (α * (volume B).toReal) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hCpos).mp (min_le_right _ _)) (pow_nonneg hr.1.le _)
    _ = α * (r^n * (volume B).toReal) := by ring
    _ ≤ _ := ht


open Equation.Internal.LocalEnergy.Scaling (scaledValue)
open Equation.LocalEnergy.Scaling (scaledGradient)

private theorem affine_preimage_collar {n : ℕ} (x : Space n) (s : ℝ)
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (R l e : ℝ) :
    affineSpaceTime x s r τ ⁻¹'
        (spaceTimeCylinder (Metric.ball x (r*R)) (s+τ*l) (s+τ*e)) =
      spaceTimeCylinder (Metric.ball (0 : Space n) R) l e := by
  ext ⟨y,t⟩
  change affineSpace x r y ∈ Metric.ball x (r*R) ∧ s+τ*t ∈ Ioo (s+τ*l) (s+τ*e) ↔
    y ∈ Metric.ball 0 R ∧ t ∈ Ioo l e
  have heq : affineSpace x r y - x = r • y := by simp [affineSpace]
  simp only [Metric.mem_ball, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_lt_mul_iff_right₀ hr, sub_zero, mem_Ioo, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hτ]

private def ExteriorFractionAt {n : ℕ} (D : Set (Space n)) (x : Space n) (β R : ℝ) : Prop :=
  ∀ r ∈ Ioo 0 R, β * (volume (Metric.ball x r)).toReal ≤
    (volume (Metric.ball x r \ D)).toReal

private def LateralReceivers (p : Exponent) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ {ν Λ β : ℝ}, 0 < ν → 0 < Λ → 0 < β → β ≤ 1 →
    HasLateralReceiver n p ν Λ β

/-- Normalize the complemented truncation and use the persistent exterior fraction. -/
private theorem lateral_exterior_step {n : ℕ} (p : Exponent) {ν Λ β R₀ S a η : ℝ}
    (hreceive : ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      closure (Metric.ball (0 : Space n) 16) ×ˢ Icc 0 S ⊆ U →
      PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S), 0 ≤ u z) →
      LateralDonor β S u →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 2) a S), η ≤ u z)
    {D : Set (Space n)} {x : Space n} (hden : ExteriorFractionAt D x β R₀)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : PParabolic.Coefficient.IsWeakSubsolutionWith p A U w G)
    (hzero : ∀ z ∈ U, z.1 ∉ D → w z = 0)
    (s r μ : ℝ) (hr : 0 < r) (hr₀ : 4*r < R₀) (hμ : 0 < μ)
    : let τ := μ^(2-p.val)*r^p.val
    let Q := spaceTimeCylinder (Metric.ball x (16*r)) s (s+τ*S)
    (closure (Metric.ball x (16*r)) ×ˢ Icc s (s+τ*S) ⊆ U) →
    (∀ᵐ z ∂volume.restrict Q, w z ≤ μ) →
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball x (2*r)) (s+τ*a) (s+τ*S)),
      w z ≤ (1-η)*μ := by
  intro τ Q hQU hupper
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hμ _) (Real.rpow_pos_of_pos hr _)
  let z₀ : Space n × ℝ := (x,s)
  let Φ := affineSpaceTime x s r τ
  let A' := rescaledOperator p A z₀ r μ hr hμ
  let U' := Φ ⁻¹' U
  let v := scaledValue x s r τ μ (fun z => μ-w z)
  let G' := scaledGradient x s r τ μ (-G)
  let Q' := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
  let T := spaceTimeCylinder (Metric.ball x (2*r)) (s+τ*a) (s+τ*S)
  let T' := spaceTimeCylinder (Metric.ball (0 : Space n) 2) a S
  have hpreQ : Φ ⁻¹' Q = Q' := by
    simpa [Φ, Q, Q', mul_comm r 16] using affine_preimage_collar x s hr hτ 16 0 S
  have hpreT : Φ ⁻¹' T = T' := by
    simpa [Φ, T, T', mul_comm r 2] using affine_preimage_collar x s hr hτ 2 a S
  have hv : ∀ z, v z = μ⁻¹*(μ-w (Φ z)) := fun _ => rfl
  have hnon : ∀ᵐ z ∂volume.restrict Q', 0 ≤ v z := by
    have hf := (ae_affine_preimage_iff z₀ hr hτ Q (fun z => w z ≤ μ)).2 hupper
    change ∀ᵐ z ∂volume.restrict (Φ ⁻¹' Q), w (Φ z) ≤ μ at hf
    rw [hpreQ] at hf
    exact hf.mono fun z hz => by rw [hv]; exact mul_nonneg (inv_nonneg.mpr hμ.le) (sub_nonneg.mpr hz)
  let : IsPStructure p ν Λ A' := isPStructure_rescaledOperator p ν Λ A z₀ r μ hr hμ
  have hweak : PParabolic.Coefficient.IsWeakSupersolutionWith p A' U' v G' := by
    have hsource : ∀ (hτ' : 0 < τ),
        positiveAffineSource z₀ r μ τ (- (0 : Space n × ℝ → ℝ)) hr hμ hτ' = 0 := by
      intro hτ'
      funext y
      simp only [positiveAffineSource_eq_affineSource, affineSource, Pi.zero_apply,
        neg_zero, mul_zero]
    have hcomp := hw.const_sub (ν := ν) (Λ := Λ) μ
    have h := (isWeakSupersolutionWith_rescaled_iff (ν := ν) (Λ := Λ) z₀ hr hμ).2 hcomp
    change PParabolic.Coefficient.IsWeakSupersolutionWith p A' U' v G'
      (positiveAffineSource z₀ r μ τ (- (0 : Space n × ℝ → ℝ)) hr hμ _) at h
    rw [hsource] at h
    exact h
  let B := Metric.ball (0 : Space n) 4
  let E := B \ (affineSpace x r ⁻¹' D)
  have hBimg : affineSpace x r '' B = Metric.ball x (4*r) := by
    simpa [B, mul_comm r 4] using affine_space_image_ball x hr 4
  have hEimg : affineSpace x r '' E = Metric.ball x (4*r) \ D := by
    rw [← hBimg]
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha.1, rfl⟩, ha.2⟩
    · rintro ⟨⟨a, ha, rfl⟩, hd⟩
      exact ⟨a, ⟨ha, hd⟩, rfl⟩
  have hmass := hden (4*r) ⟨by positivity, hr₀⟩
  rw [← hEimg, ← hBimg, affineSpace_volume_image x r hr, affineSpace_volume_image x r hr,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at hmass
  have hdensity : β*(volume B).toReal ≤ (volume E).toReal := by
    rw [mul_left_comm] at hmass
    exact (mul_le_mul_iff_right₀ (pow_pos hr n)).mp hmass
  have hfrac : ∀ᵐ t ∂volume.restrict (Ioo 0 S), β*(volume B).toReal ≤
      (volume {y | y ∈ B ∧ 1/2 < v (y,t)}).toReal := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo 0 S))] with t ht
    have hsub : E ⊆ {y | y ∈ B ∧ 1/2 < v (y,t)} := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      have hyQ' : (y,t) ∈ Q' := ⟨Metric.ball_subset_ball (by norm_num) hy.1, ht⟩
      have hyQ : Φ (y,t) ∈ Q := by rwa [← hpreQ] at hyQ'
      rw [hv, hzero _ (hQU ⟨subset_closure hyQ.1, Ioo_subset_Icc_self hyQ.2⟩) hy.2, sub_zero, inv_mul_cancel₀ hμ.ne']
      norm_num
    have hBsub : {y | y ∈ B ∧ 1/2 < v (y,t)} ⊆ B := fun _ hz => hz.1
    exact hdensity.trans (ENNReal.toReal_mono
      ((Metric.isBounded_ball (x := (0 : Space n)) (r := 4)).subset
        hBsub).measure_lt_top.ne (measure_mono hsub))
  have hroom' : closure (Metric.ball (0 : Space n) 16) ×ˢ Icc 0 S ⊆ U' := by
    intro z hz
    apply hQU
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (affineSpace x r) := by
        change Continuous (fun y : Space n => x + r • y)
        fun_prop
      have himg : affineSpace x r '' Metric.ball (0 : Space n) 16 = Metric.ball x (16*r) := by
        simpa [mul_comm] using affine_space_image_ball x hr 16
      rw [← himg]
      exact image_closure_subset_closure_image hcont ⟨z.1, hz.1, rfl⟩
    · change s ≤ s+τ*z.2 ∧ s+τ*z.2 ≤ s+τ*S
      exact ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hz.2.1),
        add_le_add_right (mul_le_mul_of_nonneg_left hz.2.2 hτ.le) s⟩
  have hfloor := hreceive U' A' v G' hroom' hweak hnon hfrac
  apply (ae_affine_preimage_iff z₀ hr hτ T (fun z => w z ≤ (1-η)*μ)).1
  change ∀ᵐ z ∂volume.restrict (Φ ⁻¹' T), w (Φ z) ≤ (1-η)*μ
  rw [hpreT]
  filter_upwards [hfloor] with z hz
  rw [hv, le_inv_mul_iff₀ hμ] at hz
  linarith only [hz]


/-- Iterate open collars, keeping the lateral time inside each terminal receiving interval. -/
private theorem exterior_vanishing_of_two_le {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hReceivers : LateralReceivers p) {ν Λ β R₀ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hR₀ : 0 < R₀)
    {D : Set (Space n)} (ζ : Space n × ℝ) (hden : ExteriorFractionAt D ζ.1 β R₀)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : PParabolic.Coefficient.IsWeakSubsolutionWith p A U w G)
    (hzero : ∀ z ∈ U, z.1 ∉ D → w z = 0) (hζ : ζ ∈ U)
    (M : ℝ) (hM : 0 < M) (hupper : ∀ᵐ z ∂volume.restrict U, w z ≤ M) :
    ∀ ε > 0, ∃ V : Set (Space n × ℝ), IsOpen V ∧ ζ ∈ V ∧ V ⊆ U ∧
      ∀ᵐ z ∂volume.restrict V, w z ≤ ε := by
  obtain ⟨S, a, η, ha, hη, hreceive⟩ := hReceivers n hn hν hΛ hβ hβ₁
  have hS : 0 < S := ha.1.trans ha.2
  let θ := 1-η
  have hθ : 0 < θ := sub_pos.mpr hη.2
  have hθ₁ : θ < 1 := sub_lt_self _ hη.1
  have hstep {V : Set (Space n × ℝ)} (hV : IsOpen V) (hζV : ζ ∈ V) (hVU : V ⊆ U)
      {μ : ℝ} (hμ : 0 < μ) (hb : ∀ᵐ z ∂volume.restrict V, w z ≤ μ) :
      ∃ V' : Set (Space n × ℝ), IsOpen V' ∧ ζ ∈ V' ∧ V' ⊆ U ∧
        ∀ᵐ z ∂volume.restrict V', w z ≤ θ*μ := by
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV ζ hζV
    let C := μ^(2-p.val)*S
    have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hμ _) hS
    let rmax := (δ/C)^(p.val⁻¹)
    have hmax : 0 < rmax := Real.rpow_pos_of_pos (div_pos hδ hC) _
    have hmaxp : rmax^p.val = δ/C := by
      dsimp [rmax]
      rw [← Real.rpow_mul (div_pos hδ hC).le, inv_mul_cancel₀ p.pos.ne', Real.rpow_one]
    let r := min (min (δ/16) (R₀/4)) rmax / 2
    have hr : 0 < r := div_pos (lt_min (lt_min (by positivity) (by positivity)) hmax) (by norm_num)
    have hrsmall : r < min (δ/16) (R₀/4) := by
      have hh := min_le_left (min (δ/16) (R₀/4)) rmax
      dsimp [r] at hr ⊢
      linarith
    have hrmax : r < rmax := by
      have hh := min_le_right (min (δ/16) (R₀/4)) rmax
      dsimp [r] at hr ⊢
      linarith
    have hrspace : 16*r < δ := by linarith [hrsmall.trans_le (min_le_left (δ/16) (R₀/4))]
    have hrden : 4*r < R₀ := by linarith [hrsmall.trans_le (min_le_right (δ/16) (R₀/4))]
    let τ := μ^(2-p.val)*r^p.val
    have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hμ _) (Real.rpow_pos_of_pos hr _)
    have hτS : τ*S < δ := by
      have hh := Real.rpow_lt_rpow hr.le hrmax p.pos
      rw [hmaxp, lt_div_iff₀ hC] at hh
      calc
        τ*S = r^p.val*C := by dsimp [τ,C]; ring
        _ < δ := hh
    let s := ζ.2 - τ*((a+S)/2)
    let K := closure (Metric.ball ζ.1 (16*r)) ×ˢ Icc s (s+τ*S)
    have hmid : a < (a+S)/2 ∧ (a+S)/2 < S := by constructor <;> linarith [ha.2]
    have hsleft : ζ.2-δ < s := by
      have := mul_lt_mul_of_pos_left hmid.2 hτ
      dsimp [s]
      linarith
    have hsright : s+τ*S < ζ.2+δ := by
      have := mul_pos (lt_trans ha.1 hmid.1) hτ
      dsimp [s]
      linarith
    have hKV : K ⊆ V := by
      rintro z ⟨hz,ht⟩
      apply hδV
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
      exact ⟨(Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)).trans_lt hrspace,
        by constructor <;> linarith [ht.1, ht.2]⟩
    have hQV : spaceTimeCylinder (Metric.ball ζ.1 (16*r)) s (s+τ*S) ⊆ V :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hKV
    let V' := spaceTimeCylinder (Metric.ball ζ.1 (2*r)) (s+τ*a) (s+τ*S)
    have hV'V : V' ⊆ V := by
      apply Subset.trans _ hQV
      exact Set.prod_mono (Metric.ball_subset_ball (by linarith))
        (Ioo_subset_Ioo_left (le_add_of_nonneg_right (mul_nonneg hτ.le ha.1.le)))
    refine ⟨V', Metric.isOpen_ball.prod isOpen_Ioo, ⟨Metric.mem_ball_self (by positivity), ?_⟩,
      hV'V.trans hVU, lateral_exterior_step p hreceive hden A hw hzero s r μ hr hrden hμ
        (hKV.trans hVU) (ae_restrict_of_ae_restrict_of_subset hQV hb)⟩
    change s+τ*a < ζ.2 ∧ ζ.2 < s+τ*S
    have hleft := mul_lt_mul_of_pos_left hmid.1 hτ
    have hright := mul_lt_mul_of_pos_left hmid.2 hτ
    dsimp [s]
    constructor <;> linarith
  have hstage (j : ℕ) :
      ∃ V : Set (Space n × ℝ), IsOpen V ∧ ζ ∈ V ∧ V ⊆ U ∧
        ∀ᵐ z ∂volume.restrict V, w z ≤ θ^j*M := by
    induction j with
    | zero =>
        exact ⟨U, hw.1.isOpen, hζ, Subset.rfl, by simpa only [pow_zero, one_mul] using hupper⟩
    | succ j ih =>
        obtain ⟨V, hV, hζV, hVU, hb⟩ := ih
        simpa only [pow_succ, mul_assoc, mul_left_comm] using
          hstep hV hζV hVU (mul_pos (pow_pos hθ j) hM) hb
  intro ε hε
  have hlim : Tendsto (fun j : ℕ => θ^j*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁).mul_const M
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨V, hV, hζV, hVU, hb⟩ := hstage j
  exact ⟨V, hV, hζV, hVU, hb.mono fun _ hz => hz.trans hj.le⟩

/-- The extra spatial coordinate is passive in the subsolution inequality. -/
private theorem interval_lift_subsolution {p : Exponent} {ν Λ : ℝ} {A : StructureOperator 1}
    [IsPStructure p ν Λ A] {U : Set (Space 1 × ℝ)} {u : Space 1 × ℝ → ℝ}
    {G : Space 1 × ℝ → HilbertVec 1}
    (hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A U u G) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p (Internal.intervalLiftOperator p A)
      (Internal.intervalLiftDomain U) (u ∘ Internal.intervalProjection) (Internal.intervalLiftGradient G) := by
  let := Internal.intervalLiftOperator_structure p ν Λ A
  have hU := hu.1.isOpen
  have hdata : WeakData p (Internal.intervalLiftOperator p A) (Internal.intervalLiftDomain U)
      (u ∘ Internal.intervalProjection) (Internal.intervalLiftGradient G) 0 :=
    WeakData.of_rawEnergy (ν := min ν 1 / (2:ℝ)^p.val) (Λ := Λ+1)
      (Internal.isOpen_intervalLiftDomain hU) (Internal.intervalLift_energy hU hu.1.rawEnergy) MemLp.zero
  refine ⟨hdata, ?_⟩
  intro φ hφ
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  let e := Internal.intervalCoordinateEquiv
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let ρ : Measure (Space 1 × ℝ) := volume.restrict U
  have he : MeasurePreserving e (volume.restrict (Internal.intervalLiftDomain U)) (μ.prod ρ) :=
    Internal.intervalCoordinates_restrict hU
  let F (q : ℝ × (Space 1 × ℝ)) :=
    PParabolic.Coefficient.weakIntegrand A u G (φ.val ∘ Internal.intervalSection q.1) q.2
  have hi := he.symm.integrable_comp_of_integrable (hdata.integrableTests φ)
  have heq : PParabolic.Coefficient.weakIntegrand (Internal.intervalLiftOperator p A)
      (u ∘ Internal.intervalProjection) (Internal.intervalLiftGradient G) φ.val ∘ e.symm = F := by
    funext q
    exact Internal.intervalLiftIntegrand_section φ.property.1 q.1 q.2
  rw [heq] at hi
  rw [← he.symm.integral_comp e.symm.measurableEmbedding, ← Function.comp_def, heq,
    integral_prod F hi]
  apply integral_nonpos_of_ae
  filter_upwards with s
  let ψ : Analysis.smoothTestSubmodule U :=
    ⟨φ.val ∘ Internal.intervalSection s, Internal.intervalSection_test φ s⟩
  simpa only [F, Pi.zero_apply, zero_mul, integral_zero] using
    hu.2 ψ (fun z => hφ (Internal.intervalSection s z))

private theorem interval_spatial_ball {x : Space 1} {r : ℝ} (hr : 0 < r) :
    Metric.ball (Internal.intervalSpatialSection 0 x) r =
      Internal.intervalSpatialCoordinates ⁻¹' (Metric.ball (0 : ℝ) r ×ˢ Metric.ball x r) := by
  ext y
  rw [mem_preimage, mem_prod, Metric.mem_ball, Metric.mem_ball, Metric.mem_ball,
    dist_pi_lt_iff hr, dist_pi_lt_iff hr]
  constructor
  · intro h
    exact ⟨h 1, fun i => by fin_cases i; exact h 0⟩
  · rintro ⟨h₁,h₀⟩ i
    fin_cases i
    · exact h₀ 0
    · exact h₁

private theorem interval_spatial_volume {E : Set (ℝ × Space 1)} (hE : MeasurableSet E) :
    volume (Internal.intervalSpatialCoordinates ⁻¹' E) = ((volume : Measure ℝ).prod volume) E := by
  have he := Internal.intervalSpatialCoordinates_measurePreserving
  rw [← he.map_eq, Measure.map_apply he.measurable hE]

/-- Every coordinate ball factors into the physical interval and the added interval. -/
private theorem interval_spatial_exterior_fraction {D : Set (Space 1)} (hD : IsOpen D)
    {x : Space 1} {β R : ℝ} (hden : ExteriorFractionAt D x β R) :
    ExteriorFractionAt ((Prod.snd ∘ Internal.intervalSpatialCoordinates) ⁻¹' D)
      (Internal.intervalSpatialSection 0 x) β R := by
  intro r hr
  let B := Metric.ball (0 : ℝ) r
  let E := Metric.ball x r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  have he : (B ×ˢ E) \ (Prod.snd ⁻¹' D) = B ×ˢ (E \ D) := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.1, hz.1.2, hz.2⟩
    · exact fun hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
  have hpre : Internal.intervalSpatialCoordinates ⁻¹' (B ×ˢ E) \
      (Prod.snd ∘ Internal.intervalSpatialCoordinates) ⁻¹' D =
        Internal.intervalSpatialCoordinates ⁻¹' (B ×ˢ (E \ D)) := by
    rw [← he]
    rfl
  rw [interval_spatial_ball hr.1, hpre,
    interval_spatial_volume (hB.prod hE), interval_spatial_volume (hB.prod (hE.diff hD.measurableSet)),
    Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hden r hr) ENNReal.toReal_nonneg

private theorem interval_coordinate_ball {ζ : Space 1 × ℝ} {r : ℝ} (hr : 0 < r) :
    Metric.ball (Internal.intervalSection 0 ζ) r =
      Internal.intervalCoordinateEquiv ⁻¹' (Metric.ball (0 : ℝ) r ×ˢ Metric.ball ζ r) := by
  ext z
  have hs : z.1 ∈ Metric.ball (Internal.intervalSpatialSection 0 ζ.1) r ↔
      z.1 ∈ Internal.intervalSpatialCoordinates ⁻¹' (Metric.ball (0 : ℝ) r ×ˢ Metric.ball ζ.1 r) := by
    rw [interval_spatial_ball hr]
  change dist z (Internal.intervalSection 0 ζ) < r ↔
    (Internal.intervalCoordinates z).1 ∈ Metric.ball (0 : ℝ) r ∧
      (Internal.intervalProjection z) ∈ Metric.ball ζ r
  rw [Prod.dist_eq, max_lt_iff]
  change (z.1 ∈ Metric.ball (Internal.intervalSpatialSection 0 ζ.1) r ∧ dist z.2 ζ.2 < r) ↔ _
  rw [hs]
  change (((Internal.intervalCoordinates z).1 ∈ Metric.ball (0 : ℝ) r ∧
      (Internal.intervalProjection z).1 ∈ Metric.ball ζ.1 r) ∧ dist z.2 ζ.2 < r) ↔ _
  have hproj : Internal.intervalProjection z ∈ Metric.ball ζ r ↔
      (Internal.intervalProjection z).1 ∈ Metric.ball ζ.1 r ∧ dist z.2 ζ.2 < r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    rfl
  rw [hproj]
  exact and_assoc

/-- A bound on a lifted open collar descends by Fubini to a physical open collar. -/
private theorem interval_collar_bound {U : Set (Space 1 × ℝ)} {V : Set (Space 2 × ℝ)}
    {ζ : Space 1 × ℝ} (hV : IsOpen V) (hζ : Internal.intervalSection 0 ζ ∈ V)
    (hVU : V ⊆ Internal.intervalLiftDomain U) {w : Space 1 × ℝ → ℝ} {ε : ℝ}
    (hb : ∀ᵐ z ∂volume.restrict V, w (Internal.intervalProjection z) ≤ ε) :
    ∃ V' : Set (Space 1 × ℝ), IsOpen V' ∧ ζ ∈ V' ∧ V' ⊆ U ∧
      ∀ᵐ z ∂volume.restrict V', w z ≤ ε := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV (Internal.intervalSection 0 ζ) hζ
  let V' := Metric.ball ζ r
  have hsub : V' ⊆ U := by
    intro z hz
    have hz' : Internal.intervalSection 0 z ∈ Metric.ball (Internal.intervalSection 0 ζ) r := by
      rw [interval_coordinate_ball hr]
      change 0 ∈ Metric.ball (0 : ℝ) r ∧
        Internal.intervalProjection (Internal.intervalSection 0 z) ∈ V'
      exact ⟨Metric.mem_ball_self hr, (Internal.intervalProjection_section 0 z).symm ▸ hz⟩
    have h := (hVU (hrV hz')).2
    exact (Internal.intervalProjection_section 0 z) ▸ h
  refine ⟨V', Metric.isOpen_ball, Metric.mem_ball_self hr, hsub, ?_⟩
  let μ : Measure ℝ := volume.restrict (Metric.ball 0 r)
  let ρ : Measure (Space 1 × ℝ) := volume.restrict V'
  let e := Internal.intervalCoordinateEquiv
  have he : MeasurePreserving e (volume.restrict (Metric.ball (Internal.intervalSection 0 ζ) r))
      (μ.prod ρ) := by
    rw [interval_coordinate_ball hr, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Internal.intervalCoordinates_measurePreserving.restrict_preimage
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  have hball := ae_restrict_of_ae_restrict_of_subset hrV hb
  have hprod : ∀ᵐ q ∂μ.prod ρ, w q.2 ≤ ε := by
    filter_upwards [he.symm.quasiMeasurePreserving.ae hball] with q hq
    change w (Internal.intervalProjection (Internal.intervalSection q.1 q.2)) ≤ ε at hq
    rwa [Internal.intervalProjection_section] at hq
  have hμ : NeZero μ := ⟨by
    simp only [μ, Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume 0 hr).ne'⟩
  exact (Measure.ae_ae_of_ae_prod hprod).exists.choose_spec

private theorem exterior_vanishing {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (hReceivers : LateralReceivers p) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    {D : Set (Space n)} (hD : IsOpen D) (hden : HasExteriorDensity D)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : PParabolic.Coefficient.IsWeakSubsolutionWith p A U w G)
    (hzero : ∀ z ∈ U, z.1 ∉ D → w z = 0)
    (ζ : Space n × ℝ) (hζ : ζ ∈ U) (hx : ζ.1 ∈ frontier D)
    (M : ℝ) (hM : 0 < M) (hupper : ∀ᵐ z ∂volume.restrict U, w z ≤ M) :
    ∀ ε > 0, ∃ V : Set (Space n × ℝ), IsOpen V ∧ ζ ∈ V ∧ V ⊆ U ∧
      ∀ᵐ z ∂volume.restrict V, w z ≤ ε := by
  obtain ⟨β,R,hβ,hβ₁,hR,hfraction⟩ := metric_ball_exterior_fraction hden
  by_cases hn₂ : 2 ≤ n
  · exact exterior_vanishing_of_two_le hn₂ p hReceivers hν hΛ hβ hβ₁ hR ζ
      (hfraction ζ.1 hx) A hw hzero hζ M hM hupper
  have hn₁ : n = 1 := by omega
  subst n
  let B := Internal.intervalLiftOperator p A
  let : IsPStructure p (min ν 1 / (2:ℝ)^p.val) (Λ+1) B :=
    Internal.intervalLiftOperator_structure p ν Λ A
  have hν' : 0 < min ν 1 / (2:ℝ)^p.val := div_pos (lt_min hν one_pos) (by positivity)
  have hΛ' : 0 < Λ+1 := add_pos hΛ one_pos
  have hz : ∀ z ∈ Internal.intervalLiftDomain U,
      z.1 ∉ (Prod.snd ∘ Internal.intervalSpatialCoordinates) ⁻¹' D → (w ∘ Internal.intervalProjection) z = 0 := by
    intro z hz hzD
    exact hzero _ hz.2 hzD
  have hζ' := Internal.intervalSection_mem_liftDomain (s := 0) (by norm_num) hζ
  intro ε hε
  obtain ⟨V, hV, hζV, hVU, hb⟩ :=
    exterior_vanishing_of_two_le (n := 2) le_rfl p hReceivers hν' hΛ' hβ hβ₁ hR
      (Internal.intervalSection 0 ζ) (interval_spatial_exterior_fraction hD (hfraction ζ.1 hx)) B
      (interval_lift_subsolution (ν := ν) (Λ := Λ) hw) hz hζ' M hM
      (Internal.ae_intervalLift hw.1.isOpen hupper) ε hε
  exact interval_collar_bound hV hζV hVU hb

open Equation.LocalEnergy.Weak (testSpatialGradient)

/-- Use a fixed level for each sign, then promote the collar bounds to the continuous representative. -/
private theorem lateral_of_signed_extensions {n : ℕ} (hn : 1 ≤ n)
    (p : Exponent) (hReceivers : LateralReceivers p) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hden : HasExteriorDensity D) {b c : ℝ}
    (u g v : Space n × ℝ → ℝ)
    (hv : ContinuousOn v (spaceTimeCylinder D b c))
    (hvu : v =ᵐ[volume.restrict (spaceTimeCylinder D b c)] u)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), |u z| ≤ M)
    (hToUpper : ∀ ζ ∈ frontier D ×ˢ Ioo b c, ∀ δ > 0,
      ∃ V : Set (Space n × ℝ), ζ ∈ V ∧ V ⊆ univ ×ˢ Ioo b c ∧
        ∃ G : Space n × ℝ → HilbertVec n,
          PParabolic.Coefficient.IsWeakSubsolutionWith p A V
            ((Prod.fst ⁻¹' D).indicator (fun z => max (u z-(g ζ+δ)) 0)) G)
    (hToLower : ∀ ζ ∈ frontier D ×ˢ Ioo b c, ∀ δ > 0,
      ∃ V : Set (Space n × ℝ), ζ ∈ V ∧ V ⊆ univ ×ˢ Ioo b c ∧
        ∃ G : Space n × ℝ → HilbertVec n,
          PParabolic.Coefficient.IsWeakSubsolutionWith p A V
            ((Prod.fst ⁻¹' D).indicator (fun z => max (g ζ-δ-u z) 0)) G) :
    ∀ ζ ∈ frontier D ×ˢ Ioo b c,
      Tendsto v (𝓝[spaceTimeCylinder D b c] ζ) (𝓝 (g ζ)) := by
  classical
  intro ζ hζ
  let C := spaceTimeCylinder D b c
  apply tendsto_lateral_of_ae_collars (hD.prod isOpen_Ioo) hv hvu
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨V₁, hζ₁, hV₁t, G₁, h₁⟩ := hToUpper ζ hζ δ hδ
  obtain ⟨V₂, hζ₂, hV₂t, G₂, h₂⟩ := hToLower ζ hζ δ hδ
  let w₁ := (Prod.fst ⁻¹' D).indicator (fun z => max (u z-(g ζ+δ)) 0)
  let w₂ := (Prod.fst ⁻¹' D).indicator (fun z => max (g ζ-δ-u z) 0)
  let B := max M 0 + |g ζ| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound (V : Set (Space n × ℝ)) (hVt : V ⊆ univ ×ˢ Ioo b c) :
      ∀ᵐ z ∂volume.restrict V, w₁ z ≤ B ∧ w₂ z ≤ B := by
    have hh := (ae_restrict_iff' (hD.prod isOpen_Ioo).measurableSet).1 hM
    have htime : ∀ᵐ y ∂volume.restrict V, y ∈ univ ×ˢ Ioo b c :=
      ae_restrict_of_ae_restrict_of_subset hVt
        (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo))
    filter_upwards [hh.filter_mono (ae_mono Measure.restrict_le_self), htime] with z hz ht
    by_cases hzD : z.1 ∈ D
    · have hbnd := hz ⟨hzD, ht.2⟩
      obtain ⟨hl, hr⟩ := abs_le.mp hbnd
      have hM₀ := le_max_left M 0
      have hg₁ := le_abs_self (g ζ)
      have hg₂ := neg_abs_le (g ζ)
      rw [show w₁ z = max (u z-(g ζ+δ)) 0 by exact indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hzD) _,
        show w₂ z = max (g ζ-δ-u z) 0 by exact indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hzD) _]
      dsimp [B]
      exact ⟨max_le (by linarith) hB.le, max_le (by linarith) hB.le⟩
    · simp only [w₁, w₂, indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D from hzD), hB.le, and_self]
  obtain ⟨T₁, hT₁, hζT₁, _hT₁V₁, ht₁⟩ :=
    exterior_vanishing hn p hReceivers hν hΛ hD hden A h₁
      (fun z _ hz => indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D from hz) _) ζ hζ₁ hζ.1 B hB ((hbound V₁ hV₁t).mono fun _ hz => hz.1) δ hδ
  obtain ⟨T₂, hT₂, hζT₂, _hT₂V₂, ht₂⟩ :=
    exterior_vanishing hn p hReceivers hν hΛ hD hden A h₂
      (fun z _ hz => indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D from hz) _) ζ hζ₂ hζ.1 B hB ((hbound V₂ hV₂t).mono fun _ hz => hz.2) δ hδ
  let T := T₁ ∩ T₂
  refine ⟨T, hT₁.inter hT₂, ⟨hζT₁, hζT₂⟩, ?_⟩
  have hTC₁ : T ∩ C ⊆ T₁ := fun _ hz => hz.1.1
  have hTC₂ : T ∩ C ⊆ T₂ := fun _ hz => hz.1.2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hTC₁ ht₁,
    ae_restrict_of_ae_restrict_of_subset hTC₂ ht₂,
    ae_restrict_mem ((hT₁.inter hT₂).inter (hD.prod isOpen_Ioo)).measurableSet] with z h1 h2 hz
  have h1' : u z-(g ζ+δ) ≤ δ := (le_max_left _ _).trans (by simpa only [w₁, indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hz.2.1)] using h1)
  have h2' : g ζ-δ-u z ≤ δ := (le_max_left _ _).trans (by simpa only [w₂, indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hz.2.1)] using h2)
  dsimp [δ] at h1' h2'
  exact abs_le.mpr ⟨by linarith, by linarith⟩


private theorem lateral_of_exterior_density {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (hReceivers : LateralReceivers p) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c) (hden : HasExteriorDensity D)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) (M : ℝ)
    (hM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), |(g + W.value) z| ≤ M) :
    ∃ u : Space n × ℝ → ℝ, u =ᵐ[volume.restrict (spaceTimeCylinder D b c)] g + W.value ∧
      ContinuousOn u (spaceTimeCylinder D b c) ∧
      ∀ ζ ∈ frontier D ×ˢ Ioo b c, Tendsto u (𝓝[spaceTimeCylinder D b c] ζ) (𝓝 (g ζ)) := by
  let hA : IsPStructure p ν Λ A := inferInstance
  obtain ⟨_, _, _, _, _, hmod⟩ := bounded_homogeneous_interior_modulus hn p ν Λ hA.ν_pos hA.Λ_pos
    D b c hD hbc ∅ isCompact_empty (empty_subset _) M
  obtain ⟨v, hvc, hvae, _⟩ := hmod A (g + W.value) ⟨_, hu⟩ hM
  obtain ⟨hUpper, hLower⟩ := lateral_signed_collars hn p (ν := ν) (Λ := Λ) A hD hDb hbc g hg W hu
  exact ⟨v, hvae, hvc, lateral_of_signed_extensions hn p hReceivers hA.ν_pos hA.Λ_pos
    A hD hden (g + W.value) g v hvc hvae M hM hUpper hLower⟩

/-- Homogeneous lateral attainment in the singular range under exterior density. -/
theorem homogeneous_density_lateral_below_two {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (hp : p.val < 2)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ)
    (hbc : b < c) (hden : HasExteriorDensity D) (g : (Space n × ℝ → ℝ))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    (M : ℝ) (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M)) :
    ∃ u : (Space n × ℝ → ℝ), u =ᵐ[volume.restrict (spaceTimeCylinder D b c)] g + W.value ∧
      ContinuousOn u (spaceTimeCylinder D b c) ∧
      ∀ ζ ∈ frontier D ×ˢ Ioo b c, Tendsto u (𝓝[(spaceTimeCylinder D b c)] ζ) (𝓝 (g ζ)) := by
  exact lateral_of_exterior_density hn p (fun n hn₂ => singular_lateral_receiver n hn₂ p hp)
    ν Λ A D hD hDb b c hbc hden g hg W hu M hM

/-- Lateral attainment on a fitted base in the singular range. -/
theorem fitted_lateral_below_two {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (hp : p.val < 2)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ)
    (hbc : b < c) (F : FittedBoxes n) (hfit : D = F.base) (g : (Space n × ℝ → ℝ))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    (M : ℝ) (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M)) :
    ∃ u : (Space n × ℝ → ℝ), u =ᵐ[volume.restrict (spaceTimeCylinder D b c)] g + W.value ∧
      ContinuousOn u (spaceTimeCylinder D b c) ∧
      ∀ ζ ∈ frontier D ×ˢ Ioo b c, Tendsto u (𝓝[(spaceTimeCylinder D b c)] ζ) (𝓝 (g ζ)) := by
  exact homogeneous_density_lateral_below_two hn p ν Λ A hp D hD hDb b c hbc
    (hfit.symm ▸ fitted_exterior_density F) g hg W hu M hM

/-- Lateral attainment on a fitted base for the structural quadratic equation. -/
theorem fitted_lateral_at_two {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (hp : p.val = 2)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ)
    (hbc : b < c) (F : FittedBoxes n) (hfit : D = F.base) (g : (Space n × ℝ → ℝ))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    (M : ℝ) (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M)) :
    ∃ u : (Space n × ℝ → ℝ), u =ᵐ[volume.restrict (spaceTimeCylinder D b c)] g + W.value ∧
      ContinuousOn u (spaceTimeCylinder D b c) ∧
      ∀ ζ ∈ frontier D ×ˢ Ioo b c, Tendsto u (𝓝[(spaceTimeCylinder D b c)] ζ) (𝓝 (g ζ)) := by
  exact lateral_of_exterior_density hn p (fun n hn₂ => quadratic_lateral_receiver n hn₂ p hp)
    ν Λ A D hD hDb b c hbc (hfit.symm ▸ fitted_exterior_density F) g hg W hu M hM

/-- Lateral attainment on a fitted base in the degenerate range. -/
theorem fitted_lateral_above_two {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (hp : 2 < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ)
    (hbc : b < c) (F : FittedBoxes n) (hfit : D = F.base) (g : (Space n × ℝ → ℝ))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    (M : ℝ) (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M)) :
    ∃ u : (Space n × ℝ → ℝ), u =ᵐ[volume.restrict (spaceTimeCylinder D b c)] g + W.value ∧
      ContinuousOn u (spaceTimeCylinder D b c) ∧
      ∀ ζ ∈ frontier D ×ˢ Ioo b c, Tendsto u (𝓝[(spaceTimeCylinder D b c)] ζ) (𝓝 (g ζ)) := by
  exact lateral_of_exterior_density hn p (fun n hn₂ => degenerate_lateral_receiver n hn₂ p hp)
    ν Λ A D hD hDb b c hbc (hfit.symm ▸ fitted_exterior_density F) g hg W hu M hM

/-- Lateral attainment on a fitted base for every exponent. -/
theorem fitted_lateral_all_ranges {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ)
    (hbc : b < c) (F : FittedBoxes n) (hfit : D = F.base) (g : (Space n × ℝ → ℝ))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    (M : ℝ) (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M)) :
    ∃ u : (Space n × ℝ → ℝ), u =ᵐ[volume.restrict (spaceTimeCylinder D b c)] g + W.value ∧
      ContinuousOn u (spaceTimeCylinder D b c) ∧
      ∀ ζ ∈ frontier D ×ˢ Ioo b c, Tendsto u (𝓝[(spaceTimeCylinder D b c)] ζ) (𝓝 (g ζ)) := by
  rcases lt_trichotomy p.val 2 with hp | hp | hp
  · exact fitted_lateral_below_two hn p ν Λ A hp D hD hDb b c hbc F hfit g hg W hu M hM
  · exact fitted_lateral_at_two hn p ν Λ A hp D hD hDb b c hbc F hfit g hg W hu M hM
  · exact fitted_lateral_above_two hn p ν Λ A hp D hD hDb b c hbc F hfit g hg W hu M hM



/-- The original terminal slice is covered by the interior and lateral limits
on the longer cylinder. -/
theorem terminal_continuous_restriction {n : ℕ} (D : Set (Space n)) (hD : IsOpen D)
    (b c c' : ℝ) (hbc : b < c) (hcc' : c < c')
    (u g : (Space n × ℝ → ℝ)) (hg : Continuous g)
    (hu : ContinuousOn u (spaceTimeCylinder D b c'))
    (hlat : ∀ ζ ∈ frontier D ×ˢ Ioo b c',
      Tendsto u (𝓝[spaceTimeCylinder D b c'] ζ) (𝓝 (g ζ))) :
    ∃ v : (Space n × ℝ → ℝ), EqOn v u (spaceTimeCylinder D b c) ∧
      EqOn v g (frontier D ×ˢ {c}) ∧
      ContinuousOn v ((spaceTimeCylinder D b c) ∪ (closure D ×ˢ {c})) := by
  classical
  let U := spaceTimeCylinder D b c'
  let F : Set (Space n × ℝ) := frontier D ×ˢ {c}
  let S := (spaceTimeCylinder D b c) ∪ (closure D ×ˢ {c})
  let v := U.piecewise u g
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hFu : Disjoint F U := by
    refine disjoint_left.2 fun z hz hu' => ?_
    have hf : z.1 ∈ closure D \ D := by
      simpa only [frontier, hD.interior_eq] using hz.1
    exact hf.2 hu'.1
  have hvu : EqOn v u U := fun z hz => piecewise_eq_of_mem U u g hz
  have hvg : EqOn v g F := fun z hz =>
    piecewise_eq_of_notMem U u g (fun h => (disjoint_left.1 hFu) hz h)
  have hc : c ∈ Ioo b c' := ⟨hbc, hcc'⟩
  have hsub : spaceTimeCylinder D b c ⊆ U :=
    prod_mono_right (Ioo_subset_Ioo_right hcc'.le)
  have hS : S ⊆ U ∪ F := by
    rintro z (hz | hz)
    · exact Or.inl (hsub hz)
    have ht : z.2 = c := hz.2
    by_cases hx : z.1 ∈ D
    · exact Or.inl ⟨hx, ht.symm ▸ hc⟩
    · exact Or.inr ⟨by simpa only [frontier, hD.interior_eq] using
        (show z.1 ∈ closure D \ D from ⟨hz.1, hx⟩), hz.2⟩
  refine ⟨v, hvu.mono hsub, hvg, ?_⟩
  apply ContinuousOn.mono _ hS
  rintro z (hz | hz)
  · exact ((hu z hz).continuousAt (hU.mem_nhds hz)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, hvu⟩) |>.continuousWithinAt
  · have hlim := hlat z ⟨hz.1, (show z.2 = c from hz.2).symm ▸ hc⟩
    rw [ContinuousWithinAt, hvg hz, nhdsWithin_union, tendsto_sup]
    exact ⟨hlim.congr' (eventually_nhdsWithin_of_forall (fun x hx => (hvu hx).symm)),
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall (fun x hx => (hvg hx).symm))⟩

open scoped NNReal ContDiff InnerProductSpace
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak.Renormalized
  (averagedValue nonlinearGradient memLp_testSpatialGradient_C1)
open Harnack (ae_flux_bounds)
open PParabolic.Coefficient.Harnack (renormalized_sub_le_source_of_average_nonneg)

/-- The bounded quadratic test from Harnack.Tests, whose argument applies
in every dimension. -/
private theorem bounded_quadratic_test {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c d e : ℝ} (had : a ≤ d) (hde : d < e) (hec : e < c)
    {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) w H)
    (hE : HasEnergyOn p D a c w H) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ w z ∧ w z ≤ M)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D d e) (hφ0 : ∀ z, 0 ≤ φ z) :
    -(∫ z, (w z)^2/2 * testTimeDerivative φ z ∂cylinderMeasure D d e) +
      (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z)
        ∂cylinderMeasure D d e) ≤ 0 := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨M+1, M+2, by positivity, by linarith⟩
  let N := fun r : ℝ => r * χ r
  have hN : ContDiff ℝ ∞ N := contDiff_id.mul χ.contDiff
  have hcN : HasCompactSupport N := χ.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := hN.continuous.norm.bddAbove_range_of_hasCompactSupport hcN.norm
  obtain ⟨L, hL⟩ := (hN.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport hcN.deriv.norm
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let N' := fun r => B⁻¹ * N r
  have hN' : ContDiff ℝ 1 N' := contDiff_const.mul (hN.of_le (by simp))
  have hN'd (r : ℝ) : HasDerivAt N' (B⁻¹ * deriv N r) r :=
    ((hN.differentiable (by simp) r).hasDerivAt).const_mul _
  have hN0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ N' r :=
    mul_nonneg (inv_nonneg.mpr hB.le) (mul_nonneg hr χ.nonneg)
  have hNB (r : ℝ) : |N' r| ≤ 1 := by
    change |B⁻¹*N r| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le), ← div_eq_inv_mul]
    exact (div_le_one hB).mpr ((hC (mem_range_self r)).trans (le_max_right _ _))
  have hNL (r : ℝ) : |deriv N' r| ≤ B⁻¹*L := by
    rw [(hN'd r).deriv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le)]
    exact mul_le_mul_of_nonneg_left (hL (mem_range_self r)) (inv_nonneg.mpr hB.le)
  let J := fun r : ℝ => ∫ x in (0:ℝ)..r, N' x
  have hJd (r : ℝ) : HasDerivAt J (N' r) r :=
    intervalIntegral.integral_hasDerivAt_right (hN'.continuous.intervalIntegrable 0 r)
      hN'.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hN'.continuous.continuousAt
  have hJ : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hJd r).differentiableAt, by
      rw [show deriv J = N' from funext fun r => (hJd r).deriv]
      exact hN'.continuous⟩
  have hN'eq (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ M) :
      N' r = B⁻¹*r ∧ deriv N' r = B⁻¹ := by
    have hr : r ∈ Metric.ball (0 : ℝ) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr₀]
      exact hr₁.trans_lt (lt_add_one _)
    have hχ := χ.eventuallyEq_one_of_mem_ball hr
    have he : N' =ᶠ[𝓝 r] fun x => B⁻¹ * x :=
      hχ.mono fun x hx => by dsimp only [N', N]; rw [hx, Pi.one_apply, mul_one]
    exact ⟨he.eq_of_nhds, ((hasDerivAt_id r).const_mul B⁻¹ |>.congr_of_eventuallyEq he).deriv.trans (mul_one _)⟩
  have hJeq (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ M) : J r = B⁻¹ * (r^2/2) := by
    have h (x : ℝ) (hx : x ∈ uIcc 0 r) :
        HasDerivAt (fun y : ℝ => B⁻¹ * (y^2/2)) (N' x) x := by
      rw [uIcc_of_le hr₀] at hx
      rw [(hN'eq x hx.1 (hx.2.trans hr₁)).1]
      have h := (((hasDerivAt_id x).pow 2).div_const 2).const_mul B⁻¹
      have he : B⁻¹ * ((2:ℕ) * id x ^ (2-1:ℕ) * 1 / 2) = B⁻¹ * x := by
        norm_num [id]
      rw [he] at h
      exact h
    dsimp only [J]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hN'.continuous.intervalIntegrable 0 r)]
    ring
  have hA (h : ℝ) (hh : 0 < h) (heh : e ≤ c-h) :
      ∀ᵐ z ∂cylinderMeasure D d e, 0 ≤ N' (averagedValue h a c w z) :=
    (Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hw hh had
      (by linarith)).mono fun z hz => hN0 _ hz.1
  have h := renormalized_sub_le_source_of_average_nonneg (ν := ν) (Λ := Λ) ho hb
    had hde hec hu hE hφ hcφ hsφ hφ0 hN' hJ hJd hA hNB hNL
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h
  have hsub : cylinderMeasure D d e ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo had hec.le) le_rfl)
  have hJ' : (fun z => J (w z) * testTimeDerivative φ z) =ᵐ[cylinderMeasure D d e]
      fun z => B⁻¹ * ((w z)^2/2 * testTimeDerivative φ z) := by
    filter_upwards [ae_mono hsub hw] with z hz
    rw [hJeq _ hz.1 hz.2, mul_assoc]
  have hF' : (fun z => inner ℝ (A z (H z)) (nonlinearGradient φ N' w H z))
      =ᵐ[cylinderMeasure D d e] fun z => B⁻¹ *
        inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) := by
    filter_upwards [ae_mono hsub hw] with z hz
    simp only [nonlinearGradient, (hN'eq _ hz.1 hz.2).1, (hN'eq _ hz.1 hz.2).2,
      inner_add_right, real_inner_smul_right]
    ring
  rw [integral_congr_ae hJ', integral_congr_ae hF', integral_const_mul, integral_const_mul,
    ← mul_neg, ← mul_add] at h
  exact nonpos_of_mul_nonpos_right h (inv_pos.mpr hB)

/-- The resulting cutoff estimate for bounded subsolutions on interior cylinders. -/
private theorem exists_dirichlet_cutoff_energy_constant (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ},
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (U : Set (Space n × ℝ)) (D : Set (Space n)) (a b s t : ℝ)
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsOpen D → Bornology.IsBounded D → a ≤ s → s < t → t < b →
      closure D ×ˢ Icc a b ⊆ U → PParabolic.Coefficient.IsWeakSubsolutionWith p A U u G →
      ∀ (M : ℝ), 0 ≤ M → (∀ᵐ z ∂cylinderMeasure D a b, 0 ≤ u z ∧ u z ≤ M) →
      ∀ (ξ : Space n × ℝ → ℝ), ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ spaceTimeCylinder D s t → (∀ z, 0 ≤ ξ z ∧ ξ z ≤ 1) →
      let μ := cylinderMeasure D s t
      let E := fun z => ξ z^p.val * ‖G z‖^p.val
      let T := fun z => (u z)^2/2 * |testTimeDerivative (fun y => ξ y^p.val) z|
      let X := fun z => |u z|^p.val * ‖testSpatialGradient ξ z‖^p.val
      Integrable E μ ∧ Integrable T μ ∧ Integrable X μ ∧
        (ν/2)*(∫ z, E z ∂μ) ≤ (∫ z, T z ∂μ) + C*(∫ z, X z ∂μ) := by
  obtain ⟨C,hC,hYoung⟩ := Propagation.exists_structural_cutoff_young_constant p hν hΛ
  refine ⟨C,hC,?_⟩
  intro n A _ U D a b s t u G hD hb has hst htb hQ hu M hM huM ξ hξ hcξ hsξ hξ01 μ E T X
  let φ := fun z => ξ z^p.val
  have hφ : ContDiff ℝ 1 φ := hξ.rpow_const_of_le (by simpa using p.one_lt.le)
  have hcφ : HasCompactSupport φ := hcξ.rpow_const p.pos.ne'
  have hsφ : tsupport φ ⊆ spaceTimeCylinder D s t := by
    apply (closure_minimal (s := Function.support φ) (t := tsupport ξ) _
      (isClosed_tsupport ξ)).trans hsξ
    intro z hz
    apply subset_tsupport
    exact fun h => hz (by simp only [φ,h,Real.zero_rpow p.pos.ne'])
  have hφ0 (z : Space n × ℝ) : 0 ≤ φ z := Real.rpow_nonneg (hξ01 z).1 _
  have hEc := hu.1.rawEnergy.2.2 D hD hb.isCompact_closure a b (has.trans_lt (hst.trans htb)) hQ
  have hsign := bounded_quadratic_test (ν := ν) (Λ := Λ) hD hb has hst htb
    (hu.restrict (hD.prod isOpen_Ioo) ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ))
    hEc hM huM hφ hcφ hsφ hφ0
  have hE := HasEnergyOn.Internal.restrict hEc subset_rfl (Ioo_subset_Ioo has htb.le)
  have hsub : μ ≤ cylinderMeasure D a b :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htb.le) le_rfl)
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo s t))))
  have huB : MemLp u ⊤ μ := by
    refine memLp_top_of_bound hE.value_memLp.aestronglyMeasurable M ?_
    filter_upwards [ae_mono hsub huM] with z hz
    simpa only [Real.norm_of_nonneg hz.1] using hz.2
  have hφB := (hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp φ ⊤ μ)
  have hG := Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hGp : Integrable (fun z => ‖G z‖^p.val) μ := by
    simpa only [p.q_toReal] using hE.gradient_memLp.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hEi : Integrable E μ := by
    exact (hGp.mul_of_top_left hφB).congr (Eventually.of_forall fun z => mul_comm _ _)
  have hDφ := (memLp_testSpatialGradient_C1 hφ hcφ p.q volume).mono_measure hμ
  have hDξ := (memLp_testSpatialGradient_C1 hξ hcξ p.q volume).mono_measure hμ
  have hXi : Integrable X μ := by
    have hi : Integrable (fun z => ‖u z • testSpatialGradient ξ z‖^p.val) μ := by
      have hd : MemLp (fun z => u z • testSpatialGradient ξ z) p.q μ :=
        MemLp.smul (p := ⊤) (q := p.q) (r := p.q) huB hDξ
      simpa only [p.q_toReal] using hd.integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    simpa only [X, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using hi
  have htφ : MemLp (testTimeDerivative φ) 1 μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  have htφi : Integrable (testTimeDerivative φ) μ := memLp_one_iff_integrable.mp htφ
  have hu2 : MemLp (fun z => (u z)^2/2) ⊤ μ := by
    have h := (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) huB huB).const_mul (1/2 : ℝ)
    exact h.ae_eq (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
  have hTi : Integrable T μ := by
    apply (htφi.norm.mul_of_top_left hu2).congr
    exact Eventually.of_forall fun z => by
      change ‖testTimeDerivative φ z‖ * (u z ^ 2 / 2) = T z
      simp only [T, Real.norm_eq_abs, φ, mul_comm]
  have htime : (∫ z, (u z)^2/2 * testTimeDerivative φ z ∂μ) ≤ ∫ z, T z ∂μ := by
    have hi : Integrable (fun z => (u z)^2/2 * testTimeDerivative φ z) μ :=
      (htφi.mul_of_top_left hu2).congr (Eventually.of_forall fun z => mul_comm _ _)
    apply integral_mono_ae hi hTi
    exact Eventually.of_forall fun z =>
      mul_le_mul_of_nonneg_left (le_abs_self (testTimeDerivative φ z))
        (div_nonneg (sq_nonneg (u z)) (by norm_num))
  have hFi : Integrable
      (fun z => inner ℝ (A z (G z)) (φ z • G z + u z • testSpatialGradient φ z)) μ :=
    Analysis.Internal.integrable_dual_inner p hG
      ((MemLp.smul (p := ⊤) (q := p.q) (r := p.q) hφB hE.gradient_memLp).add
        (MemLp.smul (p := ⊤) (q := p.q) (r := p.q) huB hDφ))
  have hlower : ∀ᵐ z ∂μ, (ν/2)*E z - C*X z ≤
      inner ℝ (A z (G z)) (φ z • G z + u z • testSpatialGradient φ z) := by
    filter_upwards [ae_flux_bounds p (ν := ν) (Λ := Λ) A hμ,
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hzg
    have hd := (hξ.differentiable (by simp) z).hasFDerivAt.rpow_const (p := p.val) (Or.inr p.one_lt.le)
    have hgrad : testSpatialGradient φ z = (p.val*ξ z^(p.val-1)) • testSpatialGradient ξ z := by
      apply PiLp.ext
      intro i
      simp only [testSpatialGradient, hd.fderiv, smul_apply, smul_eq_mul,
        HilbertVec.ofVec, PiLp.toLp_apply, PiLp.smul_apply, φ]
    have hp₁ := mul_le_mul_of_nonneg_left (hz (G z) 0).1 (hφ0 z)
    have hp₂ := hYoung (A z (G z)) (G z) (testSpatialGradient ξ z) (u z) (ξ z)
      (hξ01 z).1 (hzg (G z))
    have hp₃ := (neg_abs_le ((p.val * ξ z^(p.val-1) * u z) *
      inner ℝ (A z (G z)) (testSpatialGradient ξ z))).trans' (neg_le_neg hp₂)
    rw [hgrad, inner_add_right, smul_smul, real_inner_smul_right, real_inner_smul_right]
    dsimp only [E, X, φ] at *
    linarith only [hp₁, hp₃]
  have hflux := integral_mono_ae ((hEi.const_mul (ν/2)).sub (hXi.const_mul C)) hFi hlower
  change (∫ z, (ν/2)*E z - C*X z ∂μ) ≤ _ at hflux
  rw [integral_sub (hEi.const_mul (ν/2)) (hXi.const_mul C), integral_const_mul, integral_const_mul] at hflux
  exact ⟨hEi,hTi,hXi,by linarith only [hflux,htime,hsign]⟩


private theorem exists_local_gradient_power_bound {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (M : ℝ) (x : U) :
    ∃ V : Set (Space n × ℝ), IsOpen V ∧ x.val ∈ V ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ (u : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
        PParabolic.Coefficient.IsWeakSolutionWith p A U u J →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) → gradientPower V p J ≤ B := by
  obtain ⟨D,a,b,hD,hDb,hab,hQ,hx⟩ :=
    Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU x
  let s := (a + x.val.2) / 2
  let t := (x.val.2 + b) / 2
  have has : a ≤ s := by dsimp [s]; linarith [hx.2.1]
  have hst : s < t := by dsimp [s,t]; linarith
  have htb : t < b := by dsimp [t]; linarith [hx.2.2]
  let Q := spaceTimeCylinder D s t
  have hQo : IsOpen Q := hD.prod isOpen_Ioo
  have hxQ : x.val ∈ Q := ⟨hx.1, by dsimp [s,t]; constructor <;> linarith [hx.2.1, hx.2.2]⟩
  obtain ⟨ξ, hξ, hcξ, hsξ, hξ01, hxξ⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff (isCompact_singleton (x := x.val)) hQo
      (singleton_subset_iff.mpr hxQ)
  let V := interior {z | ξ z = 1} ∩ Q
  have hxV : x.val ∈ V := ⟨mem_interior_iff_mem_nhds.mpr
    (by
      change ∀ᶠ z in 𝓝 x.val, ξ z = 1
      simpa only [nhdsSet_singleton] using hxξ), hxQ⟩
  have hν : 0 < ν := IsPStructure.ν_pos (p := p) (Λ := Λ) (𝒜 := A)
  have hΛ : 0 < Λ := IsPStructure.Λ_pos (p := p) (ν := ν) (𝒜 := A)
  obtain ⟨C,hC,hE⟩ := exists_dirichlet_cutoff_energy_constant p hν hΛ
  let μ := cylinderMeasure D s t
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hDb.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo s t))))
  let H := max M 0
  let φ := fun z => ξ z ^ p.val
  let T := fun z => |testTimeDerivative φ z|
  let X := fun z => ‖testSpatialGradient ξ z‖ ^ p.val
  let B := ((2 * H)^2/2 * (∫ z, T z ∂μ) +
    C * ((2 * H)^p.val * (∫ z, X z ∂μ))) / (ν / 2)
  refine ⟨V, isOpen_interior.inter hQo, hxV, ENNReal.ofReal B, ENNReal.ofReal_ne_top, ?_⟩
  intro u J hu huM
  let w := fun z => u z + H
  have hw : PParabolic.Coefficient.IsWeakSubsolutionWith p A U w J :=
    (hu.add_const H).to_super_and_sub.2
  have hμU : cylinderMeasure D a b ≤ volume.restrict U := by
    rw [show cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b)
      from Measure.prod_restrict _ _]
    exact Measure.restrict_mono ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ) le_rfl
  have hwM : ∀ᵐ z ∂cylinderMeasure D a b, 0 ≤ w z ∧ w z ≤ 2 * H := by
    filter_upwards [ae_mono hμU huM] with z hz
    obtain ⟨hl,hr⟩ := abs_le.mp (hz.trans (le_max_left M 0))
    dsimp [w]
    constructor <;> linarith
  have hξ₁ : ContDiff ℝ 1 ξ := hξ.of_le (by simp)
  have hξb (z : Space n × ℝ) : 0 ≤ ξ z ∧ ξ z ≤ 1 := hξ01 z
  obtain ⟨hGi,hTi,hXi,hest⟩ := hE A U D a b s t w J hD
    (hDb.isBounded.subset subset_closure) has hst htb hQ hw (2*H) (by dsimp [H]; positivity)
      hwM ξ hξ₁ hcξ hsξ hξb
  have hφ : ContDiff ℝ 1 φ := hξ₁.rpow_const_of_le (by simpa using p.one_lt.le)
  have hcφ : HasCompactSupport φ := hcξ.rpow_const p.pos.ne'
  have hT : Integrable T μ :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (μ := μ) (hcφ.fderiv_apply ℝ (0,1))).abs
  have hX : Integrable X μ := by
    have := (memLp_testSpatialGradient_C1 hξ₁ hcξ p.q μ).integrable_norm_rpow
      p.q_ne_zero ENNReal.ofReal_ne_top
    simpa only [p.q_toReal] using this
  have hμa : μ ≤ cylinderMeasure D a b :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htb.le) le_rfl)
  have hwM' : ∀ᵐ z ∂μ, 0 ≤ w z ∧ w z ≤ 2 * H := ae_mono hμa hwM
  have hTle := integral_mono_ae hTi (hT.const_mul ((2*H)^2/2)) (μ := μ)
    (hwM'.mono fun z hz =>
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz.1 hz.2 2) (by norm_num)) (abs_nonneg _))
  have hXle := integral_mono_ae hXi (hX.const_mul ((2*H)^p.val)) (μ := μ)
    (hwM'.mono fun z hz => by
      change |w z| ^ p.val * X z ≤ (2 * H) ^ p.val * X z
      rw [abs_of_nonneg hz.1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hz.1 hz.2 p.pos.le)
        (Real.rpow_nonneg (norm_nonneg _) _))
  rw [integral_const_mul] at hTle hXle
  have hestB : (∫ z, φ z * ‖J z‖ ^ p.val ∂μ) ≤ B := by
    apply (le_div_iff₀ (half_pos hν)).mpr
    rw [mul_comm]
    exact hest.trans (add_le_add hTle (mul_le_mul_of_nonneg_left hXle hC))
  have hμQ : μ = volume.restrict Q := Measure.prod_restrict _ _
  unfold gradientPower
  calc
    (∫⁻ z in V, ‖J z‖ₑ ^ p.val) =
        ∫⁻ z in V, ENNReal.ofReal (φ z * ‖J z‖ ^ p.val) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (isOpen_interior.inter hQo).measurableSet]
        with z hz
      have hξz : ξ z = 1 := interior_subset (s := {z | ξ z = 1}) hz.1
      rw [show φ z = 1 by simp [φ, hξz], one_mul, ← ENNReal.ofReal_rpow_of_nonneg
        (norm_nonneg _) p.pos.le, ofReal_norm]
    _ ≤ ∫⁻ z, ENNReal.ofReal (φ z * ‖J z‖ ^ p.val) ∂μ :=
      lintegral_mono' (hμQ ▸ Measure.restrict_mono inter_subset_right le_rfl) le_rfl
    _ ≤ ENNReal.ofReal B := by
      rw [← ofReal_integral_eq_lintegral_ofReal hGi]
      · exact ENNReal.ofReal_le_ofReal hestB
      · exact Eventually.of_forall fun z => mul_nonneg (Real.rpow_nonneg (hξ01 z).1 _) (by positivity)

/-- Uniform local gradient energy for the bounded homogeneous approximants. -/
theorem homogeneous_dirichlet_local_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : ℕ → (Space n × ℝ → ℝ))
    (J : ℕ → (Space n × ℝ → HilbertVec n))
    (hs : ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p A U (u j) (J j))
    (M : ℝ) (hM : ∀ j, (∀ᵐ z ∂(volume.restrict U), |(u j) z| ≤ M)) :
    ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U → ∃ E : ℝ, ∀ j,
      MemLp (J j) p.q (volume.restrict K) ∧ (eLpNorm (J j) p.q (volume.restrict K)).toReal ≤ E := by
  classical
  have _ := hn
  intro K hK hKU
  choose V hVo hVx B hB hbound using
    fun x : K => exists_local_gradient_power_bound p (ν := ν) (Λ := Λ) A hU M ⟨x, hKU x.2⟩
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover V hVo (fun x hx =>
    mem_iUnion_of_mem (⟨x,hx⟩ : K) (hVx ⟨x,hx⟩))
  let C := ∑ x ∈ I, B x
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun x _ => hB x
  refine ⟨(C ^ (1 / p.val)).toReal, fun j => ⟨?_, ?_⟩⟩
  · exact ((hs j).1.rawEnergy.memLp_compact hU hK hKU).2
  have hpower : gradientPower K p (J j) ≤ C := by
    unfold gradientPower
    have hcover : K ⊆ ⋃ x : I, V x := by
      intro z hz
      obtain ⟨x, hx⟩ := mem_iUnion.mp (hI hz)
      obtain ⟨hxI, hzV⟩ := mem_iUnion.mp hx
      exact mem_iUnion_of_mem (⟨x,hxI⟩ : I) hzV
    calc
      _ ≤ ∫⁻ z in ⋃ x : I, V x, ‖J j z‖ₑ ^ p.val :=
        lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl
      _ ≤ ∑' x : I, ∫⁻ z in V x, ‖J j z‖ₑ ^ p.val :=
        lintegral_iUnion_le _ _
      _ ≤ C := by
        rw [tsum_fintype]
        change (∑ x : I, gradientPower (V x) p (J j)) ≤ ∑ x ∈ I, B x
        rw [← Finset.sum_coe_sort I B]
        exact Finset.sum_le_sum fun x _ => hbound x (u j) (J j) (hs j) (hM j)
  have hm := ((hs j).1.rawEnergy.memLp_compact hU hK hKU).2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero ENNReal.ofReal_ne_top hm.aestronglyMeasurable, p.q_toReal]
  have hq : 0 ≤ 1 / p.val := div_nonneg zero_le_one p.pos.le
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hq hC)
    (ENNReal.rpow_le_rpow hpower hq)

open Equation.Internal.LocalEnergy.Weak (tsupport_testSpatialGradient_subset)
open Equation.Internal.LocalEnergy.Weak.Renormalized
  (testTimeDerivative_eq_zero_of_notMem_tsupport)
open FunctionSpaces.SobolevTruncation (levelGradient)
open FunctionSpaces.Evolution (Time HPath timeMeasure ClosedTime initialTime)

private theorem cutoff_test_integral_eq {n : ℕ} {D E : Set (Space n × ℝ)}
    (hD : MeasurableSet D) (hE : MeasurableSet E)
    {f f' : Space n × ℝ → ℝ} (heq : EqOn f' f (D ∩ E))
    (hf : ∀ z ∈ D \ E, f z = 0) (hf' : ∀ z ∈ E \ D, f' z = 0) :
    (∫ z in E, f' z) = ∫ z in D, f z := by
  have hleft : (∫ z in E, f' z) = ∫ z in D ∩ E, f' z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE inter_subset_right
      (fun z hz => hf' z ⟨hz.1, fun h => hz.2 ⟨h,hz.1⟩⟩)
  have hright : (∫ z in D, f z) = ∫ z in D ∩ E, f z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD inter_subset_left
      (fun z hz => hf z ⟨hz.1, fun h => hz.2 ⟨hz.1,h⟩⟩)
  exact hleft.trans ((setIntegral_congr_fun (hD.inter hE) heq).trans hright.symm)

/-- The quadratic test for the zero-extended truncation, localized to the
support of the test in space and time. -/
private theorem initial_quadratic_test {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c τ : ℝ} (hbτ : b < τ) (hτc : τ ≤ c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), |(g + W.value) z| ≤ M)
    (k : ℝ) {B : Set (Space n)} (hB : IsOpen B)
    (horder : ∀ z ∈ spaceTimeCylinder B b τ, z.1 ∈ frontier D → g z ≤ k)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder B b τ) (hφ0 : ∀ z, 0 ≤ φ z) :
    let w := fun z => positivePart ((g + W.value) z - k)
    let H := levelGradient k (g + W.value) (testSpatialGradient g + W.gradient);
    -(∫ z in spaceTimeCylinder D b τ, (w z)^2/2 * testTimeDerivative φ z) +
      (∫ z in spaceTimeCylinder D b τ, inner ℝ (A z (H z))
        (φ z • H z + w z • testSpatialGradient φ z)) ≤ 0 := by
  classical
  intro w H
  let T := Prod.snd '' tsupport φ ∪ {(b+τ)/2}
  have hTc : IsCompact T := (hcφ.isCompact.image continuous_snd).union isCompact_singleton
  have hTn : T.Nonempty := ⟨_, Or.inr rfl⟩
  have hT : T ⊆ Ioo b τ := by
    rintro r (⟨z,hz,rfl⟩ | hr)
    · exact (hsφ hz).2
    · have he : r = (b+τ)/2 := hr
      rw [he]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨l, hl⟩ := hTc.exists_isLeast hTn
  obtain ⟨r, hr⟩ := hTc.exists_isGreatest hTn
  have hlr := hl.2 hr.1
  let a := (b+l)/2
  let d := (a+l)/2
  let f := (r+τ)/2
  let e := (r+f)/2
  have hbl := (hT hl.1).1
  have hrτ := (hT hr.1).2
  have hba : b < a := by dsimp [a]; linarith
  have had : a < d := by dsimp [d,a]; linarith
  have hde : d < e := by dsimp [d,e,a,f]; linarith
  have hef : e < f := by dsimp [e,f]; linarith
  have hfτ : f < τ := by dsimp [f]; linarith
  let a₀ := (b+a)/2
  let f₀ := (f+τ)/2
  have ha₀ : a₀ < a := by dsimp [a₀]; linarith
  have hf₀ : f < f₀ := by dsimp [f₀]; linarith
  have hba₀ : b < a₀ := by dsimp [a₀]; linarith
  have hf₀τ : f₀ < τ := by dsimp [f₀]; linarith
  let S := Prod.fst '' tsupport φ
  have hS : S ⊆ B := by rintro x ⟨z,hz,rfl⟩; exact (hsφ hz).1
  obtain ⟨K,hK,hSK,hKB⟩ := exists_compact_between (hcφ.isCompact.image continuous_fst) hB hS
  obtain ⟨L,hL,hKL,hLB⟩ := exists_compact_between hK hB hKB
  let P := interior K
  let Q := spaceTimeCylinder (interior L) a₀ f₀
  have hQc : IsCompact (closure Q) := by
    apply (hL.prod (isCompact_Icc (a := a₀) (b := f₀))).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hL.isClosed.prod isClosed_Icc)
    exact Set.prod_mono interior_subset Ioo_subset_Icc_self
  have hQsub : closure Q ⊆ spaceTimeCylinder B b τ := by
    apply (closure_minimal _ (hL.isClosed.prod (isClosed_Icc (a := a₀) (b := f₀)))).trans
    · exact Set.prod_mono hLB (fun x hx => ⟨hba₀.trans_le hx.1, hx.2.trans_lt hf₀τ⟩)
    · exact Set.prod_mono interior_subset Ioo_subset_Icc_self
  have hQt : Q ⊆ univ ×ˢ Ioo b c :=
    (subset_closure.trans hQsub).trans (Set.prod_mono (subset_univ _) (Ioo_subset_Ioo_right hτc))
  let v : Space n × ℝ → ℝ := fun z => D.indicator (fun x => w (x,z.2)) z.1
  let J : Space n × ℝ → HilbertVec n := fun z => D.indicator (fun x => H (x,z.2)) z.1
  have hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A Q v J :=
    lateral_positive_subsolution hn p (ν := ν) (Λ := Λ) A hD hDb (hbτ.trans_le hτc)
      g hg W hu (hB.prod isOpen_Ioo) (isOpen_interior.prod isOpen_Ioo) hQc hQsub hQt k
      (fun z hz hx _ => horder z hz hx)
  have hcyl : closure P ×ˢ Icc a f ⊆ Q :=
    Set.prod_mono ((closure_minimal interior_subset hK.isClosed).trans hKL)
      (fun u hu => ⟨ha₀.trans_le hu.1, hu.2.trans_lt hf₀⟩)
  have habuf : a < f := had.trans (hde.trans hef)
  have hvE := hv.1.rawEnergy.2.2 P isOpen_interior
    (hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed))
    a f habuf hcyl
  have hCsub : spaceTimeCylinder P a f ⊆ Q :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hcyl
  have hφsub : tsupport φ ⊆ spaceTimeCylinder P d e := by
    intro z hz
    have hzT : z.2 ∈ T := Or.inl ⟨z,hz,rfl⟩
    refine ⟨hSK ⟨z,hz,rfl⟩, ?_, ?_⟩
    · have := hl.2 hzT
      dsimp [d,a]
      linarith
    · have := hr.2 hzT
      dsimp [e,f]
      linarith
  have hvM : ∀ᵐ z ∂cylinderMeasure P a f, 0 ≤ v z ∧ v z ≤ max (M - k) 0 := by
    rw [show cylinderMeasure P a f = volume.restrict (spaceTimeCylinder P a f)
      from Measure.prod_restrict _ _]
    have hMeas := (hD.prod isOpen_Ioo).measurableSet (s := spaceTimeCylinder D b c)
    have hMa := (ae_restrict_iff' hMeas).mp hM
    filter_upwards [ae_restrict_of_ae hMa,
      ae_restrict_mem (μ := volume) (show IsOpen (spaceTimeCylinder P a f) from isOpen_interior.prod isOpen_Ioo).measurableSet]
      with z hzm hz
    by_cases hzD : z.1 ∈ D
    · rw [show v z = w z from indicator_of_mem hzD _]
      exact ⟨le_max_right _ _, max_le_max (sub_le_sub_right
        ((le_abs_self _).trans (hzm ⟨hzD, hba.trans hz.2.1, hz.2.2.trans (hfτ.trans_le hτc)⟩)) _) le_rfl⟩
    · rw [show v z = 0 from indicator_of_notMem hzD _]
      exact ⟨le_rfl, le_max_right _ _⟩
  have htest := bounded_quadratic_test (ν := ν) (Λ := Λ) isOpen_interior
    (hK.isBounded.subset interior_subset) had.le hde hef
    (hv.restrict (isOpen_interior.prod isOpen_Ioo) hCsub) hvE (le_max_right (M-k) 0) hvM
    hφ hcφ hφsub hφ0
  rw [show cylinderMeasure P d e = volume.restrict (spaceTimeCylinder P d e)
    from Measure.prod_restrict _ _] at htest
  let E := spaceTimeCylinder P d e
  let C := spaceTimeCylinder D b τ
  have hCo : IsOpen C := hD.prod isOpen_Ioo
  have hEo : IsOpen E := isOpen_interior.prod isOpen_Ioo
  have htime : ∀ z ∈ E, z.2 ∈ Ioo b τ :=
    fun z hz => ⟨(hba.trans had).trans hz.2.1, hz.2.2.trans (hef.trans hfτ)⟩
  have hvJ (z : Space n × ℝ) (hz : z.1 ∈ D) : v z = w z ∧ J z = H z :=
    ⟨indicator_of_mem hz _, indicator_of_mem hz _⟩
  have hvJ₀ (z : Space n × ℝ) (hz : z.1 ∉ D) : v z = 0 ∧ J z = 0 :=
    ⟨indicator_of_notMem hz _, indicator_of_notMem hz _⟩
  have hzero (z : Space n × ℝ) (hz : z ∉ E) :
      φ z = 0 ∧ testTimeDerivative φ z = 0 ∧ testSpatialGradient φ z = 0 := by
    have hs : z ∉ tsupport φ := fun h => hz (hφsub h)
    exact ⟨image_eq_zero_of_notMem_tsupport hs, testTimeDerivative_eq_zero_of_notMem_tsupport hs,
      image_eq_zero_of_notMem_tsupport fun h => hs (tsupport_testSpatialGradient_subset φ h)⟩
  have h1 := cutoff_test_integral_eq hCo.measurableSet hEo.measurableSet
    (f := fun z => (w z)^2/2 * testTimeDerivative φ z)
    (f' := fun z => (v z)^2/2 * testTimeDerivative φ z)
    (fun z hz => by simp only [(hvJ z hz.1.1).1])
    (fun z hz => by simp only [(hzero z hz.2).2.1, mul_zero])
    (fun z hz => by simp [(hvJ₀ z (fun hd => hz.2 ⟨hd, htime z hz.1⟩)).1])
  have h2 := cutoff_test_integral_eq hCo.measurableSet hEo.measurableSet
    (f := fun z => inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z))
    (f' := fun z => inner ℝ (A z (J z)) (φ z • J z + v z • testSpatialGradient φ z))
    (fun z hz => by obtain ⟨hvz,hJz⟩ := hvJ z hz.1.1; try dsimp only; rw [hvz,hJz])
    (fun z hz => by obtain ⟨h1,_,h2⟩ := hzero z hz.2; simp [h1,h2])
    (fun z hz => by obtain ⟨h1,h2⟩ := hvJ₀ z (fun hd => hz.2 ⟨hd, htime z hz.1⟩); simp [h1,h2])
  rw [h1,h2] at htest
  exact htest

open Equation.Internal.LocalEnergy.Weak.Trace (productTest tsupport_productTest
  hasCompactSupport_productTest)
open FunctionSpaces (smoothSpatialGradient spatialMeasure)
open FunctionSpaces.Internal.LocalEnergy.Spatial
open PParabolic.Coefficient.Harnack (exists_energy_endpoints_of_distribution exists_bounded_weighted_energy_absorption)
open PParabolic.Coefficient.Propagation (essSup_add_lintegral_le_of_good_bottom)

/-- Apply the scalar distributional energy comparison to a spatial weight. -/
private theorem initial_weighted_endpoints {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hDb : Bornology.IsBounded D) {b τ : ℝ} (hbτ : b < τ)
    {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hw : MemLp w p.q (cylinderMeasure D b τ))
    (hw₂ : MemLp w 2 (cylinderMeasure D b τ))
    (hH : MemLp H p.q (cylinderMeasure D b τ))
    {q : Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (htest : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo b τ →
      (∀ r, 0 ≤ θ r) →
      let φ := productTest q θ;
      -(∫ z, (w z)^2/2 * testTimeDerivative φ z ∂cylinderMeasure D b τ) +
        (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z)
          ∂cylinderMeasure D b τ) ≤ 0) :
    ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo b τ), t ∈ good) ∧
      ∀ s t, s ∈ good → t ∈ good → b < s → s < t → t < τ →
      MemLp (fun x => w (x,s)) 2 (volume.restrict D) ∧
      MemLp (fun x => w (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (1/2 : ℝ) * q x * (w (x,t))^2) +
        (∫ z, inner ℝ (A z (H z)) (q z.1 • H z + w z • smoothSpatialGradient q z.1)
          ∂cylinderMeasure D s t) ≤
      ∫ x in D, (1/2 : ℝ) * q x * (w (x,s))^2 := by
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo b τ)
  let μ := cylinderMeasure D b τ
  let E := fun z : Space n × ℝ => (1/2 : ℝ) * q z.1 * (w z)^2
  let F := fun z : Space n × ℝ =>
    inner ℝ (A z (H z)) (q z.1 • H z + w z • smoothSpatialGradient q z.1)
  let E₁ := fun t => ∫ x, E (x,t) ∂μx
  let F₁ := fun t => ∫ x, F (x,t) ∂μx
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ μx).comp_fst μt
  have hEi : Integrable E μ := by
    have hs : Integrable (fun z => w z * w z) μ := hw₂.integrable_mul hw₂
    exact ((hs.mul_of_top_left hqtop).const_mul (1/2)).congr
      (Eventually.of_forall fun z => by simp only [E, Pi.mul_apply]; ring)
  have hdqtop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ μx).comp_fst μt
  have hFi : Integrable F μ := Analysis.Internal.integrable_dual_inner p
    (Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hH)
    ((hqtop.smul hH).add (MemLp.smul (p := p.q) (q := ⊤) (r := p.q) hw hdqtop))
  have hweak {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo b τ) (hθ0 : ∀ r, 0 ≤ θ r) :
      (∫ r in Ioo b τ, F₁ r * θ r) ≤ ∫ r in Ioo b τ, E₁ r * deriv θ r := by
    let φ := productTest q θ;
    have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
    have hφ : ContDiff ℝ 1 φ := (hq.comp contDiff_fst).mul (hθ₁.comp contDiff_snd)
    have hsign := htest hθ hcθ hsθ hθ0
    change -(∫ z, (w z)^2/2 * testTimeDerivative φ z ∂μ) +
      (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) ∂μ) ≤ 0 at hsign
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
    have hTeq : (fun z => (w z)^2/2 * testTimeDerivative φ z) = fun z => E z * deriv θ z.2 := by
      funext z
      rw [htd]
      dsimp only [E]
      ring
    have hFeq : (fun z => inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z)) =
        fun z => F z * θ z.2 := by
      funext z
      rw [hsd]
      have heq : φ z • H z + w z • (θ z.2 • smoothSpatialGradient q z.1) =
          θ z.2 • (q z.1 • H z + w z • smoothSpatialGradient q z.1) := by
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
    change -(∫ z, E z * deriv θ z.2 ∂μx.prod μt) +
      (∫ z, F z * θ z.2 ∂μx.prod μt) ≤ 0 at hsign
    rw [integral_prod_symm _ hdθi, integral_prod_symm _ hθi] at hsign
    simp_rw [integral_mul_const] at hsign
    exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg, add_comm] using hsign)
  obtain ⟨good, hgood, hbound⟩ := exists_energy_endpoints_of_distribution hbτ
    hEi.integral_prod_right hFi.integral_prod_right hweak
  refine ⟨{t | t ∈ good ∧ MemLp (fun x => w (x,t)) 2 μx}, ?_, ?_⟩
  · let two : Exponent := ⟨2, by norm_num⟩
    have htwo : two.q = 2 := by norm_num [two, Exponent.q]
    have hsub : MemLp w two.q (μx.prod μt) := by
      rw [htwo]
      exact hw₂
    simpa only [mem_ofPred_eq, htwo] using hgood.and (Analysis.Internal.ae_memLp_sections two hsub)
  · intro s t hs ht hbs hst htτ
    refine ⟨hs.2, ht.2, ?_⟩
    have hsub : cylinderMeasure D s t ≤ μ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo hbs.le htτ.le) le_rfl)
    change E₁ t + (∫ z, F z ∂μx.prod (volume.restrict (Ioo s t))) ≤ E₁ s
    rw [integral_prod_symm _ (hFi.mono_measure hsub)]
    exact hbound s t hs.1 ht.1 hbs hst htτ

open Equation.LocalEnergy.Weak (initialTraceFilter)
open Equation.Internal.LocalEnergy.Weak
  (ae_timeMeasure_iff initialTraceFilter_le_ae initialTraceFilter_le_nhdsWithin)
open Existence.Internal.Resolutivity.Dirichlet (orderedLift_hpath_and_timeDerivative)
open FunctionSpaces.Internal.LocalEnergy (weightedEnergy continuous_weightedEnergy
  integrable_weighted_square)

private theorem weighted_slice_moment_eq_real {n : ℕ} (p : Exponent) {D : Set (Space n)}
    {η : Space n → ℝ} (hη : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {w : Space n × ℝ → ℝ} {t : ℝ} (hw : MemLp (fun x => w (x,t)) 2 (volume.restrict D)) :
    Propagation.weightedSliceMoment p D η w t =
      ENNReal.ofReal (∫ x in D, η x ^ p.val * (w (x,t))^2) := by
  let q := fun x => η x ^ p.val
  have hq : Measurable q := (hη.rpow_const (by intro; exact Or.inr p.pos.le)).measurable
  have hq0 (x : Space n) : 0 ≤ q x := Real.rpow_nonneg (hη01 x).1 _
  have hq1 (x : Space n) : q x ≤ 1 := Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le
  have hi : Integrable (fun x => q x * (w (x,t))^2) (volume.restrict D) := by
    apply (integrable_weighted_square q hq hq0 hq1 (hw.toLp _)).congr
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx]
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (hq0 x) (sq_nonneg _))]
  apply lintegral_congr
  intro x
  have hsquare : ‖w (x,t)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((w (x,t))^2) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [hsquare, ENNReal.ofReal_mul (hq0 x), Real.enorm_eq_ofReal (hη01 x).1,
    ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 p.pos.le, mul_comm]

/-- The weighted truncation has zero essential right trace at the bottom. -/
private theorem initial_weighted_trace {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c τ : ℝ} (hbτ : b < τ) (hτc : τ ≤ c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c) (hbot : W.path (initialTime (hbτ.trans_le hτc)) = 0)
    (k : ℝ) {η : Space n → ℝ} (hη : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (horder : ∀ x ∈ D, η x ≠ 0 → g (x,b) ≤ k) :
    Tendsto (Propagation.weightedSliceMoment p D η
      (fun z => positivePart ((g + W.value) z - k))) (initialTraceFilter b τ) (𝓝 0) := by
  let q := fun x => η x ^ p.val
  have hq : Measurable q := (hη.rpow_const (by intro; exact Or.inr p.pos.le)).measurable
  have hq0 (x : Space n) : 0 ≤ q x := Real.rpow_nonneg (hη01 x).1 _
  have hq1 (x : Space n) : q x ≤ 1 := Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le
  let F : Existence.Replacement.SmoothLifting D b c :=
    ⟨g, univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩
  obtain ⟨L, _, _, hL, -⟩ := orderedLift_hpath_and_timeDerivative hD hDb F
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let K : FunctionSpaces.ValueLp D := Lp.const 2 (spatialMeasure D) k
  let P (t : ClosedTime b c) := Lp.posPart ((W.path + L) t - K)
  have hP : Continuous P := Lp.continuous_posPart.comp ((W.path + L).continuous.sub continuous_const)
  have hPc (t : ClosedTime b c) : P t =ᵐ[spatialMeasure D] fun x =>
      positivePart (W.path t x + g (x,t.val) - k) := by
    have ha := Lp.coeFn_add (W.path t) (L t)
    have hs := Lp.coeFn_sub ((W.path + L) t) K
    have hk : K =ᵐ[spatialMeasure D] fun _ => k := Lp.coeFn_const _ _ _
    filter_upwards [Lp.coeFn_posPart ((W.path + L) t - K), ha, hs, hk, hL t] with x hx ha hs hk hl
    have hAdd : (W.path + L) t x = W.path t x + L t x := ha
    have hSub : (((W.path + L) t - K : FunctionSpaces.ValueLp D) : Space n → ℝ) x =
        (W.path + L) t x - K x := hs
    change P t x = _
    rw [hx, hSub, hAdd, hk, show L t x = g (x,t.val) from hl]
  let b₀ := initialTime (hbτ.trans_le hτc)
  have hb₀ : weightedEnergy q (P b₀) = 0 := by
    unfold weightedEnergy
    apply mul_eq_zero_of_right
    apply integral_eq_zero_of_ae
    filter_upwards [hPc b₀, ae_restrict_mem (μ := volume) hD.measurableSet,
      (Lp.coeFn_zero (E := ℝ) (μ := spatialMeasure D) (p := 2))] with x hx hxd hz
    have hW : W.path b₀ x = 0 := by rw [show W.path b₀ = 0 from hbot]; exact hz
    by_cases hηx : η x = 0
    · simp [q,hηx,Real.zero_rpow p.pos.ne']
    · rw [hx, hW, zero_add, show b₀.val = b from rfl, show positivePart (g (x,b)-k) = 0 from
          max_eq_right (sub_nonpos.mpr (horder x hxd hηx))]
      simp
  let clipped (t : ℝ) : ClosedTime b c :=
    ⟨max b (min c t), le_max_left _ _,
      max_le (hbτ.trans_le hτc).le (min_le_left _ _)⟩
  have hclipped : Continuous clipped := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hclipped0 : clipped b = b₀ := Subtype.ext (by
    change max b (min c b) = b
    rw [min_eq_right (hbτ.trans_le hτc).le, max_self])
  let m₀ := fun t => ENNReal.ofReal (2 * weightedEnergy q (P (clipped t)))
  have hm₀ : Continuous m₀ := ENNReal.continuous_ofReal.comp
    (continuous_const.mul ((continuous_weightedEnergy q hq hq0 hq1).comp (hP.comp hclipped)))
  have hlim : Tendsto m₀ (initialTraceFilter b τ) (𝓝 0) := by
    have h := (hm₀.tendsto b).mono_left
      ((initialTraceFilter_le_nhdsWithin b τ).trans nhdsWithin_le_nhds)
    simpa only [m₀, hclipped0, hb₀, mul_zero, ENNReal.ofReal_zero] using h
  let w := fun z : Space n × ℝ => positivePart ((g + W.value) z - k)
  have hS : ∀ᵐ t : Time b c ∂timeMeasure b c,
      P (clipped t.val) =ᵐ[spatialMeasure D] fun x => w (x,t.val) := by
    filter_upwards [W.value_eq] with t ht
    have hclip : clipped t.val = (Time.toClosed t) := Subtype.ext (by
      change max b (min c t.val) = t.val
      rw [min_eq_right t.property.2.le, max_eq_right t.property.1.le])
    rw [hclip]
    filter_upwards [hPc (Time.toClosed t), ht] with x hp hx
    change _ = positivePart (g (x,t.val) + W.value (x,t.val) - k)
    rw [hp, show W.path (Time.toClosed t) x = W.value (x,t.val) from hx.symm, add_comm]
    rfl
  have hS' : ∀ᵐ t ∂volume.restrict (Ioo b c),
      P (clipped t) =ᵐ[spatialMeasure D] fun x => w (x,t) := ae_timeMeasure_iff.mp hS
  have ha := (ae_restrict_iff' measurableSet_Ioo).mp hS'
  have hevent : ∀ᶠ t in initialTraceFilter b τ, P (clipped t) =ᵐ[spatialMeasure D] fun x => w (x,t) := by
    filter_upwards [(initialTraceFilter_le_ae b τ) ha,
      (initialTraceFilter_le_nhdsWithin b τ) self_mem_nhdsWithin] with t ht hbt
    exact ht ⟨hbt.1,hbt.2.trans_le hτc⟩
  refine hlim.congr' ?_
  filter_upwards [hevent] with t ht
  have hw : MemLp (fun x => w (x,t)) 2 (spatialMeasure D) := (Lp.memLp (P (clipped t))).ae_eq ht
  rw [weighted_slice_moment_eq_real p hη hη01 hw]
  unfold m₀ weightedEnergy
  congr 1
  rw [← mul_assoc, show (2 : ℝ) * (1/2) = 1 by norm_num, one_mul]
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx]

open Propagation (weightedSliceMoment weightedGradientMoment cutoffError)
open FunctionSpaces.Internal.SobolevTruncation (memLp_levelGradient)
open Equation.LocalEnergy.Weak (smoothSpatialGradient_slice_eq_testSpatialGradient)

private theorem exists_initial_weighted_estimate (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (_hn : 1 ≤ n) (A : StructureOperator n)
      [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) (_hDb : Bornology.IsBounded D)
      {b c τ : ℝ} (hbτ : b < τ) (hτc : τ ≤ c)
      (g : Space n × ℝ → ℝ) (_hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (W : CorrectionSlab p hD b c) (_hbot : W.path (initialTime (hbτ.trans_le hτc)) = 0)
      (_hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
        (g + W.value) (testSpatialGradient g + W.gradient))
      (M : ℝ) (_hM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), |(g + W.value) z| ≤ M)
      (k : ℝ) {B : Set (Space n)} (_hB : IsOpen B)
      (_hord : ∀ z ∈ spaceTimeCylinder B b τ, z.1 ∈ frontier D → g z ≤ k)
      {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (_hcη : HasCompactSupport η)
      (_hsη : tsupport η ⊆ B) (_hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
      (_hbottom : ∀ x ∈ D, η x ≠ 0 → g (x,b) ≤ k),
      let w := fun z => positivePart ((g + W.value) z - k)
      let H := levelGradient k (g + W.value) (testSpatialGradient g + W.gradient);
      squareSliceSup D b τ w (fun z => η z.1) p.val +
        weightedGradientMoment p D b τ η H ≤ ENNReal.ofReal (2*C) * cutoffError p D b τ ⟨η,hη⟩ w := by
  obtain ⟨C,hC,habs⟩ := exists_bounded_weighted_energy_absorption p hν hΛ
  refine ⟨C,hC,?_⟩
  intro n hn A _ D hD hDb b c τ hbτ hτc g hg W hbot hu M hM k B hB hord η hη hcη hsη hη01
    hbottom w H
  let μ := cylinderMeasure D b τ
  let μc := cylinderMeasure D b c
  have hμ : μ = volume.restrict (spaceTimeCylinder D b τ) := Measure.prod_restrict _ _
  have hμc : μc = volume.restrict (spaceTimeCylinder D b c) := Measure.prod_restrict _ _
  have hsub : μ ≤ μc :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hτc) le_rfl)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b τ)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo b τ))))
  obtain ⟨_,_,_,hE⟩ := lateral_lift_balance hn p (ν := ν) (Λ := Λ) A hD hDb g hg W hu
  have hU := hE.value_memLp.mono_measure hsub
  have hG := hE.gradient_memLp.mono_measure hsub
  have hwM : ∀ᵐ z ∂μ, ‖w z‖ ≤ max (M-k) 0 := by
    have huM : ∀ᵐ z ∂μc, |(g + W.value) z| ≤ M := hμc.symm ▸ hM
    filter_upwards [ae_mono hsub huM] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ w z from le_max_right _ _)]
    exact max_le_max (sub_le_sub_right ((le_abs_self _).trans hz) k) le_rfl
  have hwm : AEStronglyMeasurable w μ :=
    (((continuous_id.sub continuous_const).max continuous_const :
      Continuous (fun r : ℝ => max (r-k) 0)).comp_aestronglyMeasurable hU.aestronglyMeasurable)
  have hw : MemLp w p.q μ := MemLp.of_bound hwm _ hwM
  have hw₂ : MemLp w 2 μ := MemLp.of_bound hwm _ hwM
  have hH : MemLp H p.q μ := memLp_levelGradient hU.aestronglyMeasurable hG k
  let q := fun x => η x ^ p.val
  obtain ⟨hq,hcq,hqs,hdq⟩ := Propagation.cutoff_rpow p.one_lt.le hη hcη
  have htest {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo b τ) (hθ0 : ∀ r, 0 ≤ θ r) :
      let φ := productTest q θ;
      -(∫ z, (w z)^2/2 * testTimeDerivative φ z ∂μ) +
        (∫ z, inner ℝ (A z (H z)) (φ z • H z + w z • testSpatialGradient φ z) ∂μ) ≤ 0 := by
    let φ := productTest q θ
    have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
    have hφ : ContDiff ℝ 1 φ := (hq.comp contDiff_fst).mul (hθ₁.comp contDiff_snd)
    rw [hμ]
    exact initial_quadratic_test hn p (ν := ν) (Λ := Λ) A hD hDb hbτ hτc g hg W hu M hM k hB
      hord hφ (hasCompactSupport_productTest hcq hcθ)
      (tsupport_productTest.trans (Set.prod_mono (hqs.trans hsη) hsθ))
      (fun z => mul_nonneg (Real.rpow_nonneg (hη01 z.1).1 _) (hθ0 z.2))
  obtain ⟨good,hgood,hgoodE⟩ :=
    initial_weighted_endpoints p (ν := ν) (Λ := Λ) A hDb hbτ hw hw₂ hH hq hcq htest
  let m := weightedSliceMoment p D η w
  have htrace : Tendsto m (initialTraceFilter b τ) (𝓝 0) :=
    initial_weighted_trace p hD hDb hbτ hτc g hg W hbot k hη.continuous hη01 hbottom
  let G := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖H z‖ₑ ^ p.val
  let e := fun z : Space n × ℝ => ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val
  have hmain := essSup_add_lintegral_le_of_good_bottom D volume hbτ le_rfl
    (C := ENNReal.ofReal C) (g := G) (e := e) ENNReal.ofReal_ne_top hgood htrace (by
      intro s t hs ht hbs hst htτ
      obtain ⟨hs₂,ht₂,hest⟩ := hgoodE s t hs ht hbs hst htτ
      have hμst : cylinderMeasure D s t ≤ μ :=
        Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo hbs.le htτ.le) le_rfl)
      have hX (u : ℝ) :
          0 ≤ ∫ x in D, η x ^ p.val * (w (x,u))^2 :=
        integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hη01 x).1 _) (sq_nonneg _)
      change weightedSliceMoment p D η w t + weightedGradientMoment p D s t η H ≤
        ENNReal.ofReal C * (weightedSliceMoment p D η w s + cutoffError p D s t ⟨η,hη⟩ w)
      rw [weighted_slice_moment_eq_real p hη.continuous hη01 ht₂,
        weighted_slice_moment_eq_real p hη.continuous hη01 hs₂]
      apply habs A hη hcη hη01 (hw.mono_measure hμst) (hH.mono_measure hμst)
        _ _ (hX t) (hX s)
      simp_rw [← hdq]
      have hHalf (u : ℝ) : (∫ x in D, (1/2 : ℝ) * q x * (w (x,u))^2) =
          (∫ x in D, η x ^ p.val * (w (x,u))^2) / 2 := by
        simp_rw [mul_assoc, integral_const_mul]
        ring
      rw [hHalf, hHalf] at hest
      exact hest)
  have hMs : squareSliceSup D b τ w (fun z => η z.1) p.val =
      essSup m (volume.restrict (Ioo b τ)) := by
    unfold squareSliceSup
    refine congrArg (fun f : ℝ → ℝ≥0∞ => essSup f (volume.restrict (Ioo b τ))) ?_
    funext t
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (w (x,t)^2 * η x ^ p.val) = ‖w (x,t)‖ₑ ^ (2 : ℝ) * ‖η x‖ₑ ^ p.val
    have hsquare : ‖w (x,t)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((w (x,t))^2) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    have hpower : ‖η x‖ₑ ^ p.val = ENNReal.ofReal (η x ^ p.val) := by
      rw [Real.enorm_eq_ofReal (hη01 x).1, ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 p.pos.le]
    rw [hsquare, hpower, ← ENNReal.ofReal_mul (sq_nonneg (w (x,t)))]
  rw [hMs]
  change _ ≤ ENNReal.ofReal (2*C) * ∫⁻ z in spaceTimeCylinder D b τ, e z
  rw [two_mul, ENNReal.ofReal_add hC.le hC.le, add_mul]
  exact hmain

private theorem initial_cutoff_gradient_power {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {b τ : ℝ} {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hw : AEStronglyMeasurable w (volume.restrict (spaceTimeCylinder D b τ)))
    (hH : AEStronglyMeasurable H (volume.restrict (spaceTimeCylinder D b τ))) :
    gradientPower (spaceTimeCylinder D b τ) p (fun z =>
      η z.1 • H z + w z • testSpatialGradient (fun z : Space n × ℝ => η z.1) z) ≤
      (2 : ℝ≥0∞) ^ (p.val - 1) *
        (weightedGradientMoment p D b τ η H + cutoffError p D b τ ⟨η,hη⟩ w) := by
  let μ := volume.restrict (spaceTimeCylinder D b τ)
  let dη := smoothSpatialGradient η
  have hdη (z : Space n × ℝ) :
      testSpatialGradient (fun z : Space n × ℝ => η z.1) z = dη z.1 :=
    (smoothSpatialGradient_slice_eq_testSpatialGradient
      ((hη.comp contDiff_fst).differentiable (by simp)) z.1 z.2).symm
  let F := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖H z‖ₑ ^ p.val
  let E := fun z : Space n × ℝ => ‖w z‖ₑ ^ p.val * ‖dη z.1‖ₑ ^ p.val
  have hF : AEMeasurable F μ :=
    ((hη.continuous.comp continuous_fst).enorm.aemeasurable.pow_const _).mul
      (hH.enorm.pow_const _)
  have hE : AEMeasurable E μ :=
    (hw.enorm.pow_const _).mul
      (((continuous_spatialGradient (hη.of_le (by simp))).comp continuous_fst).enorm.aemeasurable.pow_const _)
  unfold gradientPower weightedGradientMoment cutoffError
  change _ ≤ (2 : ℝ≥0∞) ^ (p.val - 1) * ((∫⁻ z, F z ∂μ) + ∫⁻ z, E z ∂μ)
  have hadd := lintegral_add_left' hF E
  have hmul := lintegral_const_mul'' ((2 : ℝ≥0∞) ^ (p.val - 1)) (hF.add hE)
  change (∫⁻ z, (2 : ℝ≥0∞) ^ (p.val - 1) * (F z + E z) ∂μ) =
    (2 : ℝ≥0∞) ^ (p.val - 1) * (∫⁻ z, F z + E z ∂μ) at hmul
  rw [← hadd, ← hmul]
  apply lintegral_mono
  intro z
  change ‖η z.1 • H z + w z • testSpatialGradient (fun z : Space n × ℝ => η z.1) z‖ₑ ^ p.val ≤
    (2 : ℝ≥0∞) ^ (p.val - 1) * (F z + E z)
  rw [hdη]
  refine (ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le).trans ?_
  rw [enorm_smul, enorm_smul]
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ p.one_lt.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le]

private theorem initial_cutoff_error_bound {n : ℕ} (p : Exponent)
    {D B : Set (Space n)} {b τ : ℝ} (hD : IsOpen D)
    {u : Space n × ℝ → ℝ} {k M L : ℝ} (hM : k ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b τ), u z ≤ M)
    {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (hsη : tsupport η ⊆ B)
    (hdη : ∀ z, ‖testSpatialGradient (fun z : Space n × ℝ => η z.1) z‖ ≤ L) :
    cutoffError p D b τ ⟨η,hη⟩ (fun z => positivePart (u z-k)) ≤
      ENNReal.ofReal ((M-k)^p.val * L^p.val) *
        levelMeasure (spaceTimeCylinder (D ∩ B) b τ) u k := by
  classical
  let C := spaceTimeCylinder D b τ
  let S := (Prod.fst ⁻¹' B) ∩ {z | k < u z}
  let μ := volume.restrict C
  let E := ENNReal.ofReal ((M-k)^p.val * L^p.val)
  have hd (z : Space n × ℝ) :
      testSpatialGradient (fun z : Space n × ℝ => η z.1) z = smoothSpatialGradient η z.1 :=
    (smoothSpatialGradient_slice_eq_testSpatialGradient
      ((hη.comp contDiff_fst).differentiable (by simp)) z.1 z.2).symm
  have hμS : μ S = levelMeasure (spaceTimeCylinder (D ∩ B) b τ) u k := by
    change (volume.restrict C) S = _
    rw [Measure.restrict_apply' (show IsOpen C from hD.prod isOpen_Ioo).measurableSet]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨hx,hk⟩,hd,ht⟩
      exact ⟨⟨⟨hd,hx⟩,ht⟩,hk⟩
    · rintro ⟨⟨⟨hd,hx⟩,ht⟩,hk⟩
      exact ⟨⟨hx,hk⟩,hd,ht⟩
  have hpoint : ∀ᵐ z ∂μ, ‖positivePart (u z-k)‖ₑ ^ p.val *
      ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ≤ S.indicator (fun _ => E) z := by
    filter_upwards [hbound] with z hzu
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
      have hwp : positivePart (u z - k) ≤ M-k :=
        max_le (sub_le_sub_right hzu _) (sub_nonneg.mpr hM)
      have hdL := hdη z
      rw [hd] at hdL
      rw [Real.enorm_eq_ofReal (show 0 ≤ positivePart (u z-k) from le_max_right _ _)]
      refine mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hwp) p.pos.le)
        (ENNReal.rpow_le_rpow (show ‖smoothSpatialGradient η z.1‖ₑ ≤ ENNReal.ofReal L by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hdL) p.pos.le) |>.trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hM) p.pos.le,
        ENNReal.ofReal_rpow_of_nonneg hL p.pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hM) _)]
    · by_cases hk : k < u z
      · have hb : z.1 ∉ B := fun hb => hzS ⟨hb,hk⟩
        have hηz : smoothSpatialGradient η z.1 = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hb (hsη (Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset η h)))
        simp [hηz, ENNReal.zero_rpow_of_pos p.pos]
      · have hzero : positivePart (u z - k) = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hk))
        simp [hzero, ENNReal.zero_rpow_of_pos p.pos]
  unfold cutoffError
  exact (lintegral_mono_ae hpoint).trans ((lintegral_indicator_const_le S E).trans_eq
    (congrArg (E * ·) hμS))

/-- The initial truncation estimate with the localized product gradient and
the geometric error bound used in the level-set iteration. -/
theorem initial_level_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (g : (Space n × ℝ → ℝ)) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c) (hbot : W.path (initialTime hbc) = 0)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) (M : ℝ)
    (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M))
    (x₀ : Space n) (hx₀ : x₀ ∈ closure D) (R₀ k ε : ℝ) (hR : 0 < R₀) (hε : 0 < ε)
    (η : ℕ → Space n → ℝ)
    (hη : HasNestedCutoffs (fun i : ℕ => {x : Space n | spatialLength (x - x₀) < initialRadius R₀ i}) η)
    (L : ℝ) (hL : ∀ i z, ‖testSpatialGradient (fun z : Space n × ℝ => η i z.1) z‖ ≤ L * 2 ^ i) :
    ∃ K B₀ : ℝ, 0 < K ∧ 1 < B₀ ∧ ∀ τ : ℝ, b < τ → τ ≤ c → τ - b ≤ 1 →
      (∀ z ∈ parabolicBoundary D b τ, spatialLength (z.1 - x₀) < R₀ → g z ≤ k) → ∀ i : ℕ,
      squareSliceSup D b τ (fun z => positivePart ((g + W.value) z - initialLevel k ε i))
        (fun z : Space n × ℝ => η i z.1) p.val +
      gradientPower (spaceTimeCylinder D b τ) p (fun z =>
        η i z.1 • levelGradient (initialLevel k ε i) (g + W.value) (testSpatialGradient g + W.gradient) z +
        (fun z => positivePart ((g + W.value) z - initialLevel k ε i)) z •
          testSpatialGradient (fun z : Space n × ℝ => η i z.1) z) ≤
      ENNReal.ofReal (K * B₀ ^ i) * (fun i : ℕ =>
        levelMeasure (spaceTimeCylinder (D ∩ (fun i : ℕ => {x : Space n |
          spatialLength (x - x₀) < initialRadius R₀ i}) i) b τ) (g + W.value) (initialLevel k ε i)) i := by
  have _ := hx₀
  have hν : 0 < ν := IsPStructure.ν_pos (p := p) (Λ := Λ) (𝒜 := A)
  have hΛ : 0 < Λ := IsPStructure.Λ_pos (p := p) (ν := ν) (𝒜 := A)
  obtain ⟨C,hC,henergy⟩ := exists_initial_weighted_estimate p hν hΛ
  let L₀ := max 1 L
  let U₀ := max 1 (M-k)
  let B₀ := (2 : ℝ)^p.val
  let Q₀ := (2 : ℝ)^(p.val-1)
  have hL₀ : 0 < L₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hU₀ : 0 < U₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hQ₀ : 0 < Q₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hQ₁ : 1 ≤ Q₀ := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr p.one_lt.le)
  have hB₀ : 1 < B₀ := Real.one_lt_rpow (by norm_num) p.pos
  let K := Q₀ * (2*C+1) * U₀^p.val * L₀^p.val
  have hK : 0 < K := mul_pos
    (mul_pos (mul_pos hQ₀ (by linarith)) (Real.rpow_pos_of_pos hU₀ _))
    (Real.rpow_pos_of_pos hL₀ _)
  refine ⟨K,B₀,hK,hB₀,?_⟩
  intro τ hbτ hτc _ hord i
  let B := FunctionSpaces.quantitativePhysicalBall x₀ R₀
  let Bᵢ := FunctionSpaces.quantitativePhysicalBall x₀ (initialRadius R₀ i)
  let kᵢ := initialLevel k ε i
  let u := g + W.value
  let w := fun z => positivePart (u z-kᵢ)
  let H := levelGradient kᵢ u (testSpatialGradient g + W.gradient)
  let μ := volume.restrict (spaceTimeCylinder D b τ)
  obtain ⟨hηi,hηc,hηs,hηb,_⟩ := hη i
  have hηs' : tsupport (η i) ⊆ Bᵢ := hηs
  have hkᵢ : k ≤ kᵢ := by
    apply le_add_of_nonneg_right
    exact mul_nonneg hε.le (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
      (by rw [one_mul]; exact one_le_pow₀ (by norm_num))))
  have hRi : initialRadius R₀ i ≤ R₀ := by
    have hpow : (2 : ℝ) ≤ 2 ^ (i + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
    have hhalf := div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 2) hpow
    unfold initialRadius
    linarith
  have hBB : Bᵢ ⊆ B := fun x hx => (show spatialLength (x-x₀) < initialRadius R₀ i from hx).trans_le hRi
  have hlat : ∀ z ∈ spaceTimeCylinder B b τ, z.1 ∈ frontier D → g z ≤ kᵢ :=
    fun z hz hx => (hord z (Or.inr ⟨hx, Ioo_subset_Icc_self hz.2⟩) hz.1).trans hkᵢ
  have hb : ∀ x ∈ D, η i x ≠ 0 → g (x,b) ≤ kᵢ := fun x hx hs =>
    (hord (x,b) (Or.inl ⟨subset_closure hx,rfl⟩)
      (hBB (hηs' (subset_tsupport _ hs)))).trans hkᵢ
  have hweighted := henergy hn A hD hDb hbτ hτc g hg W hbot hu M hM kᵢ
    (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R₀)
    hlat hηi hηc (hηs'.trans hBB) hηb hb
  have hμsub : μ ≤ volume.restrict (spaceTimeCylinder D b c) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hτc)) le_rfl
  have hu₀ : AEStronglyMeasurable u μ := hu.1.rawEnergy.1.mono_measure hμsub
  have hG₀ : AEStronglyMeasurable (testSpatialGradient g + W.gradient) μ :=
    hu.1.rawEnergy.2.1.mono_measure hμsub
  have hw : AEStronglyMeasurable w μ :=
    (((continuous_id.sub continuous_const).max continuous_const :
      Continuous (fun r : ℝ => max (r-kᵢ) 0)).comp_aestronglyMeasurable hu₀)
  have hH : AEStronglyMeasurable H μ :=
    hG₀.indicator₀ (hu₀.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
  have hgrad := initial_cutoff_gradient_power p hηi hw hH
  let S := squareSliceSup D b τ w (fun z => η i z.1) p.val
  let P := weightedGradientMoment p D b τ (η i) H
  let E := cutoffError p D b τ ⟨η i,hηi⟩ w
  let Y := levelMeasure (spaceTimeCylinder (D ∩ Bᵢ) b τ) u kᵢ
  let J := fun z : Space n × ℝ => η i z.1 • H z +
    w z • testSpatialGradient (fun z : Space n × ℝ => η i z.1) z
  have hQ : (2 : ℝ≥0∞) ^ (p.val-1) = ENNReal.ofReal Q₀ := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr p.one_lt.le)]
    norm_num
  have hE : E ≤ ENNReal.ofReal (U₀^p.val * L₀^p.val * B₀^i) * Y := by
    have huM : ∀ᵐ z ∂μ, u z ≤ kᵢ + U₀ := by
      filter_upwards [ae_mono hμsub hM] with z hz
      have hh := (le_abs_self (u z)).trans hz
      have hMU : M-k ≤ U₀ := le_max_right _ _
      linarith
    have h := initial_cutoff_error_bound p hD
      (le_add_of_nonneg_right hU₀.le : kᵢ ≤ kᵢ+U₀)
      (show 0 ≤ L₀ * 2^i by positivity) huM hηi hηs'
      (fun z => (hL i z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hpw : ((2 : ℝ)^i)^p.val = B₀^i := by
      dsimp [B₀]
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have hcoef : ((kᵢ+U₀)-kᵢ)^p.val * (L₀*2^i)^p.val = U₀^p.val * L₀^p.val * B₀^i := by
      rw [add_sub_cancel_left, Real.mul_rpow hL₀.le (by positivity), hpw, mul_assoc]
    simpa only [hcoef] using h
  change S + gradientPower (spaceTimeCylinder D b τ) p J ≤ ENNReal.ofReal (K * B₀^i) * Y
  rw [hQ] at hgrad
  have hS : S ≤ ENNReal.ofReal Q₀ * S := by
    have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Q₀ := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hQ₁
    simpa only [one_mul] using mul_le_mul' h₁ (le_rfl : S ≤ S)
  calc
    _ ≤ ENNReal.ofReal Q₀ * S + ENNReal.ofReal Q₀ * (P + E) := add_le_add hS hgrad
    _ = ENNReal.ofReal Q₀ * ((S + P) + E) := by rw [← mul_add, add_assoc]
    _ ≤ ENNReal.ofReal Q₀ * (ENNReal.ofReal (2*C) * E + E) :=
      mul_le_mul' le_rfl (add_le_add hweighted (le_rfl : E ≤ E))
    _ = ENNReal.ofReal (Q₀ * (2*C+1)) * E := by
      have heq : ENNReal.ofReal (2*C) * E + E = ENNReal.ofReal (2*C+1) * E := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, add_mul, ENNReal.ofReal_one, one_mul]
      rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul hQ₀.le]
    _ ≤ ENNReal.ofReal (Q₀ * (2*C+1)) * (ENNReal.ofReal (U₀^p.val * L₀^p.val * B₀^i) * Y) :=
      mul_le_mul' le_rfl hE
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Q₀ * (2*C+1))]
      congr 2
      unfold K
      ring

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

open Wiener.SobolevFoundations (coherent_glue)

private theorem dirichlet_local_value_lp {n : ℕ} {U K : Set (Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (u : ℕ → Space n × ℝ → ℝ) (v : Space n × ℝ → ℝ) (M : ℝ)
    (hu : ∀ i, AEStronglyMeasurable (u i) (volume.restrict U))
    (hM : ∀ i, ∀ᵐ z ∂volume.restrict U, |u i z| ≤ M)
    (hv : ∀ᵐ z ∂volume.restrict U, Tendsto (fun i => u i z) atTop (𝓝 (v z)))
    (r : ℝ≥0∞) (hr : r ≠ 0) (hr' : r ≠ ∞) :
    MemLp v r (volume.restrict K) ∧ (∀ i, MemLp (u i) r (volume.restrict K)) ∧
      Tendsto (fun i => eLpNorm (u i - v) r (volume.restrict K)) atTop (𝓝 0) := by
  let μ := volume.restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hμ : μ ≤ volume.restrict U := Measure.restrict_mono hKU le_rfl
  have humeas (i : ℕ) := (hu i).mono_measure hμ
  have hlim := ae_mono hμ hv
  have hvmeas : AEStronglyMeasurable v μ := aestronglyMeasurable_of_tendsto_ae atTop humeas hlim
  have huM : ∀ᵐ z ∂μ, ∀ i, |u i z| ≤ M := ae_all_iff.mpr (fun i => ae_mono hμ (hM i))
  have hvM : ∀ᵐ z ∂μ, |v z| ≤ M := by
    filter_upwards [hlim, huM] with z hz hzb
    exact le_of_tendsto hz.abs (Eventually.of_forall hzb)
  have hc : MemLp (fun _ : Space n × ℝ => M) r μ := memLp_const M
  have hvLp : MemLp v r μ := hc.mono' hvmeas (hvM.mono fun z hz => by
    simpa only [Real.norm_eq_abs] using hz)
  refine ⟨hvLp, fun i => hc.mono' (humeas i) (huM.mono fun z hz => by
    simpa only [Real.norm_eq_abs] using hz i), ?_⟩
  apply FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    hr hr' humeas hvLp hc
  · intro j
    filter_upwards [huM] with z hz
    simpa only [Real.norm_eq_abs] using (hz j).trans (le_abs_self M)
  · exact hlim

private theorem dirichlet_tendstoInMeasure_mono {n : ℕ}
    {μ μ' : Measure (Space n × ℝ)} (hμ : μ ≤ μ')
    {J : ℕ → Space n × ℝ → HilbertVec n} {H : Space n × ℝ → HilbertVec n}
    (h : TendstoInMeasure μ' J atTop H) : TendstoInMeasure μ J atTop H :=
  fun ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) (fun _ => hμ _)

/-- The homogeneous equation survives a locally uniform limit with bounded local gradient energy. -/
theorem homogeneous_dirichlet_local_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : ℕ → (Space n × ℝ → ℝ)) (J : ℕ → (Space n × ℝ → HilbertVec n))
    (hs : ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p A U (u j) (J j))
    (M : ℝ) (hM : ∀ j, (∀ᵐ z ∂(volume.restrict U), |(u j) z| ≤ M))
    (v : (Space n × ℝ → ℝ)) (hlim : TendstoLocallyUniformlyOn u v atTop U)
    (hen : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U → ∃ E : ℝ, ∀ j,
      MemLp (J j) p.q (volume.restrict K) ∧ (eLpNorm (J j) p.q (volume.restrict K)).toReal ≤ E) :
    PParabolic.Coefficient.IsWeakSolution p A U v := by
  classical
  have hpt : ∀ᵐ z ∂volume.restrict U, Tendsto (fun i => u i z) atTop (𝓝 (v z)) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hlim.tendsto_at hz
  have humeas (j : ℕ) := (hs j).1.localBochnerSobolev.1
  have hvmeas := aestronglyMeasurable_of_tendsto_ae atTop humeas hpt
  have hfield (S : Set (Space n × ℝ)) : FieldsAgree S (shiftedField A 0) A := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s := S))
      (ae_flux_zero (p := p) (ν := ν) (Λ := Λ) (A := A))] with z hz ξ
    simp [shiftedField, hz]
  have hlocal (Q : Set (Space n × ℝ)) (hQ : IsOpen Q)
      (hQc : IsCompact (closure Q)) (hQU : closure Q ⊆ U) :
      ∃ H, PParabolic.Coefficient.IsWeakSolutionWith p A Q v H ∧
        ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Q →
          TendstoInMeasure (volume.restrict K) J atTop H := by
    have hsub : Q ⊆ U := subset_closure.trans hQU
    have hμ : volume.restrict Q ≤ volume.restrict (closure Q) :=
      Measure.restrict_mono subset_closure le_rfl
    have hp (r : ℝ≥0∞) (hr : r ≠ 0) (hr' : r ≠ ∞) :
        MemLp v r (volume.restrict Q) ∧ (∀ i, MemLp (u i) r (volume.restrict Q)) ∧
          Tendsto (fun i => eLpNorm (u i - v) r (volume.restrict Q)) atTop (𝓝 0) := by
      obtain ⟨hv, hu, ht⟩ :=
        dirichlet_local_value_lp hQc hQU u v M humeas hM hpt r hr hr'
      exact ⟨hv.mono_measure hμ, fun i => (hu i).mono_measure hμ,
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
          (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)⟩
    obtain ⟨E, hE⟩ := hen (closure Q) hQc hQU
    have hG (i : ℕ) : MemLp (J i) p.q (volume.restrict Q) ∧
        lpNorm (J i) p.q (volume.restrict Q) ≤ E := by
      have hm := ((hE i).1.mono_measure hμ)
      exact ⟨hm, (by
        rw [← toReal_eLpNorm]
        exact (ENNReal.toReal_mono (hE i).1.eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)).trans
          (hE i).2)⟩
    obtain ⟨H, hH, hc, _⟩ :=
      shifted_local_gradient_compactness hn p ν Λ A Q Q hQ hQ subset_rfl
        0 MemLp.zero 0 MemLp.zero u J v
        (fun i => ((hs i).restrict hQ hsub).1.rawEnergy)
        (hp p.q p.q_ne_zero (show p.q ≠ ∞ from ENNReal.ofReal_ne_top)) (hp 2 (by norm_num) (by simp)) E hG
        (fun D b c hD _ _ hfit => ⟨0, fun i _ =>
          ((hs i).restrict (hD.prod isOpen_Ioo) (subset_closure.trans (hfit.trans hsub))).congr_field
            (Filter.Eventually.mono (hfield _) fun _ hz ξ => (hz ξ).symm)⟩)
    exact ⟨H, hH.congr_field (hfield Q), hc⟩
  -- Limits in measure agree on the overlaps of a compact exhaustion.
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (j : ℕ) : Set (Space n × ℝ) := Subtype.val '' E j
  have hK (j : ℕ) : IsCompact (K j) := (E.isCompact j).image continuous_subtype_val
  have hKU (j : ℕ) : K j ⊆ U := by
    rintro z ⟨x, _, rfl⟩
    exact x.property
  have hcover : (⋃ j, K j) = U := by
    refine subset_antisymm (iUnion_subset hKU) ?_
    intro z hz
    obtain ⟨j, hj⟩ := E.exists_mem (⟨z, hz⟩ : U)
    exact mem_iUnion.mpr ⟨j, ⟨⟨z, hz⟩, hj, rfl⟩⟩
  have hcofinal (S : Set (Space n × ℝ)) (hS : IsCompact S) (hSU : S ⊆ U) :
      ∃ j, S ⊆ K j := by
    have hc : IsCompact (Subtype.val ⁻¹' S : Set U) :=
      (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by
        rwa [image_preimage_eq_of_subset (by simpa using hSU)])
    obtain ⟨j, hj⟩ := E.exists_superset_of_isCompact hc
    exact ⟨j, fun z hz => ⟨⟨z, hSU hz⟩, hj hz, rfl⟩⟩
  choose Q hQ hKQ hQcU hQc using
    fun j => exists_open_between_and_isCompact_closure (hK j) hU (hKU j)
  choose H hH hconv using fun j => hlocal (Q j) (hQ j) (hQc j) (hQcU j)
  obtain ⟨G, hGm, hG⟩ := coherent_glue volume K
    (fun j => (hK j).measurableSet)
    (fun j => H j)
    (fun j => (hH j).1.coherent.1.mono_measure (Measure.restrict_mono (hKQ j) le_rfl))
    (fun i j => tendstoInMeasure_ae_unique
      (dirichlet_tendstoInMeasure_mono (Measure.restrict_mono inter_subset_left le_rfl)
        (hconv i (K i) (hK i) (hKQ i)))
      (dirichlet_tendstoInMeasure_mono (Measure.restrict_mono inter_subset_right le_rfl)
        (hconv j (K j) (hK j) (hKQ j))))
  rw [hcover] at hGm
  have henergy : HasEnergyOnOpen p U v G := by
    refine ⟨hvmeas, hGm, ?_⟩
    intro D hD hDc b c hbc hfit
    obtain ⟨j, hj⟩ := hcofinal _ (hDc.prod isCompact_Icc) hfit
    have hE := (hH j).1.rawEnergy.2.2 D hD hDc b c hbc (hj.trans (hKQ j))
    apply HasEnergyOn.Internal.congr_ae hE EventuallyEq.rfl
    rw [show cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) from
      Measure.prod_restrict _ _]
    exact (hG j).symm.filter_mono (ae_mono (Measure.restrict_mono
      ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hj) le_rfl))
  refine ⟨G, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU henergy MemLp.zero, ?_⟩
  intro φ
  obtain ⟨j, hj⟩ := hcofinal _ φ.property.2.1 φ.property.2.2
  let ψ : Analysis.smoothTestSubmodule (Q j) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hj.trans (hKQ j)⟩
  have hzero (F : Space n × ℝ → HilbertVec n) (z : Space n × ℝ) (hz : z ∉ tsupport φ.val) :
      weakIntegrand A v F φ.val z = 0 := weakIntegrand_eq_zero_of_notMem_tsupport hz
  have heq : (∫ z in U, weakIntegrand A v G φ.val z) =
      ∫ z in Q j, weakIntegrand A v (H j) ψ.val z := by
    change (∫ z in U, weakIntegrand A v G φ.val z) =
      ∫ z in Q j, weakIntegrand A v (H j) φ.val z
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      hzero G z fun hzs => hz (φ.property.2.2 hzs)),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        hzero (H j) z fun hzs => hz (hKQ j (hj hzs))),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero G),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero (H j))]
    apply integral_congr_ae
    filter_upwards [(hG j).filter_mono (ae_mono (Measure.restrict_mono hj le_rfl))] with z hz
    simp only [weakIntegrand, hz]
  rw [heq, (hH j).2 ψ]
  simp

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open TopologicalSpace Function

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient
  smoothSpatialGradient_slice_eq_testSpatialGradient)
open FunctionSpaces (spatialMeasure W10pFunction quantitativePhysicalBall smoothSpatialGradient)
open FunctionSpaces.Evolution (initialTime)
open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffPair_mem_zeroTrace cutoffPair_value_ae cutoffPair_gradient_ae continuous_spatialGradient)
open FunctionSpaces.SobolevTruncation (levelGradient)
open Propagation (cutoffError)

private theorem dirichlet_cutoff_slices {n : ℕ} (p : Exponent)
    {B : Set (Space n)} (hB : IsOpen B) (b τ : ℝ)
    (v : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n)
    (q : Space n → ℝ) (hq : ContDiff ℝ 1 q) (hqc : HasCompactSupport q)
    (hqB : tsupport q ⊆ B)
    (henergy : ∀ (P : Set (Space n)) (a f : ℝ), IsOpen P → IsCompact (closure P) →
      b < a → a < f → f < τ → closure P ⊆ B → HasEnergyOn p P a f v H) :
    ∀ᵐ t ∂volume.restrict (Ioo b τ), ∃ Z : W10pFunction B p.q,
      (fun x => v (x,t) * q x) =ᵐ[spatialMeasure B] Z.toFun ∧
      (fun x => q x • H (x,t) + v (x,t) • smoothSpatialGradient q x) =ᵐ[spatialMeasure B]
        fun x => HilbertVec.ofVec (Z.grad x) := by
  obtain ⟨P, hP, hqP, hPB, hPc⟩ :=
    exists_open_between_and_isCompact_closure hqc.isCompact hB hqB
  have hsection (a f : ℝ) (hba : b < a) (haf : a < f) (hfτ : f < τ) :
      ∀ᵐ t ∂volume.restrict (Ioo a f), ∃ Z : W10pFunction B p.q,
        (fun x => v (x,t) * q x) =ᵐ[spatialMeasure B] Z.toFun ∧
        (fun x => q x • H (x,t) + v (x,t) • smoothSpatialGradient q x) =ᵐ[spatialMeasure B]
          fun x => HilbertVec.ofVec (Z.grad x) := by
    have hE := henergy P a f hP hPc hba haf hfτ hPB
    obtain ⟨prof, _, hprof⟩ := HasEnergyOn.Internal.exists_profile (h := hE)
      hP (hPc.isBounded.subset subset_closure)
    filter_upwards [hprof] with t ht
    obtain ⟨Z, hZ, hZG⟩ := cutoffPair_mem_zeroTrace (prof t) q hq hqc hqP
    have hV : (fun x => v (x,t) * q x) =ᵐ[spatialMeasure P] Z.toFun := by
      apply EventuallyEq.trans _ hZ
      filter_upwards [ht.1, cutoffPair_value_ae (prof t) q hq hqc] with x hx hx'
      rw [hx', hx, mul_comm]
    have hG : (fun x => q x • H (x,t) + v (x,t) • smoothSpatialGradient q x)
        =ᵐ[spatialMeasure P] fun x => HilbertVec.ofVec (Z.grad x) := by
      filter_upwards [ht.1, ht.2, cutoffPair_gradient_ae (prof t) q hq hqc, hZG]
        with x hv hg hgrad hw
      rw [← hv, ← hg, ← hgrad]
      exact hw
    let ZB := FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hP)
      (subset_closure.trans hPB) Z
    refine ⟨ZB, ?_, ?_⟩
    · have h := (ae_eq_restrict_iff_indicator_ae_eq hP.measurableSet).mp hV
      filter_upwards [h.filter_mono (ae_mono (Measure.restrict_le_self (s := B)))] with x hx
      change v (x,t) * q x = P.indicator Z.toFun x
      by_cases hxP : x ∈ P
      · simpa only [indicator_of_mem hxP] using hx
      · rw [indicator_of_notMem hxP, image_eq_zero_of_notMem_tsupport (fun h => hxP (hqP h)),
          mul_zero]
    · have h := (ae_eq_restrict_iff_indicator_ae_eq hP.measurableSet).mp hG
      filter_upwards [h.filter_mono (ae_mono (Measure.restrict_le_self (s := B)))] with x hx
      change q x • H (x,t) + v (x,t) • smoothSpatialGradient q x =
        HilbertVec.ofVec (fun i => P.indicator (fun y => Z.grad y i) x)
      by_cases hxP : x ∈ P
      · simpa only [indicator_of_mem hxP] using hx
      · have hxq : x ∉ tsupport q := fun hx => hxP (hqP hx)
        have hxd : smoothSpatialGradient q x = 0 := image_eq_zero_of_notMem_tsupport
          (fun hx => hxq (Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset q hx))
        simp [indicator_of_notMem hxP, image_eq_zero_of_notMem_tsupport hxq, hxd]
        exact HilbertVec.ofVec_zero.symm
  let I := {af : ℝ × ℝ // b < af.1 ∧ af.1 < af.2 ∧ af.2 < τ}
  let T (i : I) := Ioo i.val.1 i.val.2
  have hcover : (⋃ i, T i) = Ioo b τ := by
    refine subset_antisymm (iUnion_subset fun i => ?_) ?_
    · exact fun _ ht => ⟨i.property.1.trans ht.1, ht.2.trans i.property.2.2⟩
    · intro t ht
      obtain ⟨a, hba, hat⟩ := exists_between ht.1
      obtain ⟨f, htf, hfτ⟩ := exists_between ht.2
      exact mem_iUnion.mpr ⟨⟨(a,f), hba, hat.trans htf, hfτ⟩, hat, htf⟩
  obtain ⟨s, hs, hsu⟩ := isOpen_iUnion_countable T (fun _ => isOpen_Ioo)
  have := hs.to_subtype
  rw [← hcover, ← hsu, ← iUnion_subtype (· ∈ s) (fun i => T i.val)]
  exact (ae_restrict_iUnion_iff _ _).mpr fun i =>
    hsection i.val.val.1 i.val.val.2 i.val.property.1 i.val.property.2.1 i.val.property.2.2

private theorem dirichlet_cutoff_power_properties {n : ℕ} (p : Exponent)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, η x ∈ Icc (0 : ℝ) 1) :
    let a := sobolevCutoffPower p
    let q := fun x => η x ^ a
    1 ≤ a ∧ ContDiff ℝ 1 q ∧ HasCompactSupport q ∧ tsupport q ⊆ tsupport η ∧
      (∀ x, (q x) ^ (2 : ℕ) ≤ η x ^ p.val) ∧
      ∀ x, smoothSpatialGradient q x =
        (a * η x ^ (a - 1)) • smoothSpatialGradient η x := by
  dsimp only
  let a := sobolevCutoffPower p
  let q := fun x => η x ^ a
  change 1 ≤ a ∧ ContDiff ℝ 1 q ∧ HasCompactSupport q ∧ tsupport q ⊆ tsupport η ∧ _ ∧ _
  have ha : 1 ≤ a := by
    by_cases hp : p.val < 2
    · simp [a, sobolevCutoffPower, hp]
    · simp only [a, sobolevCutoffPower, if_neg hp]
      linarith only [le_of_not_gt hp]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hq : ContDiff ℝ 1 q := (hη.of_le (by simp) : ContDiff ℝ 1 η).rpow_const_of_le
    (by simpa using ha)
  have hqs : tsupport q ⊆ tsupport η := by
    apply closure_mono
    intro x hx
    by_contra h
    exact hx (by simp [q, notMem_support.mp h, Real.zero_rpow ha0.ne'])
  refine ⟨ha, hq, hηc.isCompact.of_isClosed_subset isClosed_closure hqs, hqs, ?_, ?_⟩
  · intro x
    change (η x ^ a)^ (2 : ℕ) ≤ _
    rw [← Real.rpow_mul_natCast (hηb x).1]
    apply Real.rpow_le_rpow_of_exponent_ge' (hηb x).1 (hηb x).2 p.pos.le
    by_cases hp : p.val < 2
    · simpa [a, sobolevCutoffPower, hp] using hp.le
    · simp only [a, sobolevCutoffPower, if_neg hp, Nat.cast_ofNat]
      linarith
  · intro x
    apply PiLp.ext
    intro i
    change fderiv ℝ q x (FunctionSpaces.Internal.basisVec i) =
      (a * η x ^ (a - 1)) * fderiv ℝ η x (FunctionSpaces.Internal.basisVec i)
    have hd := ((hη.differentiable (by simp)) x).hasFDerivAt.rpow_const (p := a) (Or.inr ha)
    rw [show fderiv ℝ q x = _ from hd.fderiv]
    rfl

private theorem dirichlet_lintegral_zero_extension {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {B D : Set X} (hB : MeasurableSet B) (hD : MeasurableSet D)
    (f : X → ℝ≥0∞) (hf : ∀ z, z ∉ B → f z = 0) :
    (∫⁻ z in B, D.indicator f z ∂μ) = ∫⁻ z in D, f z ∂μ := by
  rw [lintegral_indicator hD, Measure.restrict_restrict hD, inter_comm,
    ← Measure.restrict_restrict hB, ← lintegral_indicator hB]
  exact lintegral_congr (fun z => by by_cases hz : z ∈ B <;> simp [hz, hf z])

private theorem dirichlet_cutoff_power_gradient_bound {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {b τ : ℝ} (a : ℝ) (ha : 1 ≤ a)
    (η q : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηb : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hq : ∀ x, q x = η x ^ a)
    (hdq : ∀ x, smoothSpatialGradient q x = (a * η x ^ (a - 1)) • smoothSpatialGradient η x)
    (v : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n)
    (hv : AEStronglyMeasurable v (volume.restrict (spaceTimeCylinder D b τ)))
    (hH : AEStronglyMeasurable H (volume.restrict (spaceTimeCylinder D b τ))) :
    gradientPower (spaceTimeCylinder D b τ) p
        (fun z => q z.1 • H z + v z • smoothSpatialGradient q z.1) ≤
      (2 : ℝ≥0∞) ^ (p.val - 1) *
        (gradientPower (spaceTimeCylinder D b τ) p
          (fun z => η z.1 • H z + v z • smoothSpatialGradient η z.1) +
         ENNReal.ofReal ((a - 1) ^ p.val) * cutoffError p D b τ ⟨η,hη⟩ v) := by
  let μ := volume.restrict (spaceTimeCylinder D b τ)
  let J := fun z : Space n × ℝ => η z.1 • H z + v z • smoothSpatialGradient η z.1
  let F := fun z : Space n × ℝ => ‖J z‖ₑ ^ p.val
  let E := fun z : Space n × ℝ => ‖v z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val
  let c := ENNReal.ofReal ((a - 1) ^ p.val)
  let m := (2 : ℝ≥0∞) ^ (p.val - 1)
  have hc : 0 ≤ a - 1 := sub_nonneg.mpr ha
  have hd : Continuous (fun z : Space n × ℝ => smoothSpatialGradient η z.1) :=
    (continuous_spatialGradient (hη.of_le (by simp))).comp continuous_fst
  have hF : AEMeasurable F μ := ((((hη.continuous.comp continuous_fst).aestronglyMeasurable).smul hH).add
    (hv.smul hd.aestronglyMeasurable)).enorm.pow_const _
  have hE : AEMeasurable E μ := (hv.enorm.pow_const _).mul
    (hd.enorm.aemeasurable.pow_const _)
  have hmul : (∫⁻ z, m * (F z + c * E z) ∂μ) =
      m * (∫⁻ z, F z + c * E z ∂μ) :=
    lintegral_const_mul'' m (hF.add (hE.const_mul c))
  change _ ≤ m * ((∫⁻ z, F z ∂μ) + c * ∫⁻ z, E z ∂μ)
  rw [← lintegral_const_mul'' c hE, ← lintegral_add_left' hF, ← hmul]
  apply lintegral_mono
  intro z
  let s := η z.1 ^ (a - 1)
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg (hηb z.1).1 _, Real.rpow_le_one (hηb z.1).1 (hηb z.1).2 hc⟩
  have hsη : s * η z.1 = q z.1 := by
    calc
      _ = η z.1 ^ ((a - 1) + 1) := by
        rw [Real.rpow_add_of_nonneg (hηb z.1).1 hc zero_le_one, Real.rpow_one]
      _ = q z.1 := by rw [sub_add_cancel, hq]
  -- Factor the powered gradient through the unpowered product gradient.
  have hsplit : q z.1 • H z + v z • smoothSpatialGradient q z.1 =
      s • J z + s • ((a - 1) • (v z • smoothSpatialGradient η z.1)) := by
    simp only [J, smul_add, smul_smul, hsη, hdq]
    rw [add_assoc, ← add_smul]
    apply congrArg (fun r : ℝ => q z.1 • H z + r • smoothSpatialGradient η z.1)
    change v z * (a * s) = s * v z + s * ((a - 1) * v z)
    ring
  change ‖q z.1 • H z + v z • smoothSpatialGradient q z.1‖ₑ ^ p.val ≤ m * (F z + c * E z)
  rw [hsplit]
  refine (ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le).trans ?_
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ p.one_lt.le).trans ?_
  have hsm (X : HilbertVec n) : ‖s • X‖ₑ ≤ ‖X‖ₑ := by
    rw [enorm_smul, Real.enorm_eq_ofReal hs.1]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hs.2)
  apply mul_le_mul' le_rfl
  refine add_le_add (ENNReal.rpow_le_rpow (hsm _) p.pos.le) ?_
  refine (ENNReal.rpow_le_rpow (hsm _) p.pos.le).trans_eq ?_
  rw [enorm_smul, enorm_smul, Real.enorm_eq_ofReal hc,
    ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
    ENNReal.ofReal_rpow_of_nonneg hc p.pos.le]

/-- The powered spatial cutoff in the initial level iteration. -/
theorem initial_sobolev_cutoff_powers {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (g : (Space n × ℝ → ℝ)) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c) (hbot : W.path (initialTime hbc) = 0)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) (M : ℝ)
    (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M))
    (x₀ : Space n) (hx₀ : x₀ ∈ closure D) (R₀ k ε : ℝ) (hR : 0 < R₀) (hε : 0 < ε)
    (η : ℕ → Space n → ℝ)
    (hη : HasNestedCutoffs (fun i : ℕ => {x : Space n | spatialLength (x - x₀) < initialRadius R₀ i}) η)
    (L : ℝ) (hL : ∀ i z, ‖testSpatialGradient (fun z : Space n × ℝ => η i z.1) z‖ ≤ L * 2 ^ i)
    (d : ℝ) (hd : max (n : ℝ) p.val < d) (K B₀ : ℝ) (hK : 0 < K) (hB : 1 < B₀)
    (hB₂ : (2 : ℝ) ^ p.val ≤ B₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ τ : ℝ, b < τ → τ ≤ c → τ - b ≤ 1 →
      (∀ z ∈ parabolicBoundary D b τ, spatialLength (z.1 - x₀) < R₀ → g z ≤ k) → ∀ i : ℕ,
      squareSliceSup D b τ (fun z => positivePart ((g + W.value) z - initialLevel k ε i))
        (fun z : Space n × ℝ => η i z.1) p.val +
      gradientPower (spaceTimeCylinder D b τ) p (fun z =>
        η i z.1 • levelGradient (initialLevel k ε i) (g + W.value) (testSpatialGradient g + W.gradient) z +
        (fun z => positivePart ((g + W.value) z - initialLevel k ε i)) z •
          testSpatialGradient (fun z : Space n × ℝ => η i z.1) z) ≤
      ENNReal.ofReal (K * B₀ ^ i) * (fun i : ℕ =>
        levelMeasure (spaceTimeCylinder (D ∩ (fun i : ℕ =>
          {x : Space n | spatialLength (x - x₀) < initialRadius R₀ i}) i) b τ)
          (g + W.value) (initialLevel k ε i)) i →
      let w := fun z : Space n × ℝ =>
        (fun z => positivePart ((g + W.value) z - initialLevel k ε i)) z * η i z.1 ^ sobolevCutoffPower p;
      (∫⁻ z in spaceTimeCylinder D b τ, ENNReal.ofReal (w z ^ (p.val * (1 + 2 / d)))) ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (B₀ ^ i) * (fun i : ℕ =>
          levelMeasure (spaceTimeCylinder (D ∩ (fun i : ℕ =>
            {x : Space n | spatialLength (x - x₀) < initialRadius R₀ i}) i) b τ)
            (g + W.value) (initialLevel k ε i)) i) ^ (1 + p.val / d) := by
  classical
  have _ := hbot
  have _ := hx₀
  have _ := hB
  let B := quantitativePhysicalBall x₀ R₀
  have hBopen : IsOpen B := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ R₀
  obtain ⟨C, hC, hSob⟩ := initial_parabolic_sobolev hn p d hd x₀ R₀ hR
  let a := sobolevCutoffPower p
  let L₀ := max 1 L
  let U₀ := max 1 (M - k)
  let E₀ := U₀ ^ p.val * L₀ ^ p.val
  let G₀ := (2 : ℝ) ^ (p.val - 1) * (K + (a - 1) ^ p.val * E₀)
  have hL₀ : 0 < L₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hU₀ : 0 < U₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hE₀ : 0 < E₀ := by dsimp [E₀]; positivity
  have hG₀ : 0 < G₀ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (add_pos_of_pos_of_nonneg hK (mul_nonneg (Real.rpow_nonneg (by
      dsimp [a, sobolevCutoffPower]
      split <;> linarith) _) hE₀.le))
  have hdpos : 0 < d := p.pos.trans ((le_max_right _ _).trans_lt hd)
  have hpd : 0 ≤ p.val / d := div_nonneg p.pos.le hdpos.le
  refine ⟨C * K ^ (p.val / d) * G₀, by positivity, ?_⟩
  intro τ hbτ hτc _ hord i henergy
  let Bᵢ := quantitativePhysicalBall x₀ (initialRadius R₀ i)
  let kᵢ := initialLevel k ε i
  let u := g + W.value
  let v := fun z => positivePart (u z - kᵢ)
  let H := levelGradient kᵢ u (testSpatialGradient g + W.gradient)
  let Dτ := spaceTimeCylinder D b τ
  let Bτ := spaceTimeCylinder B b τ
  let μ := volume.restrict Dτ
  let Y := levelMeasure (spaceTimeCylinder (D ∩ Bᵢ) b τ) u kᵢ
  let X := ENNReal.ofReal (B₀ ^ i) * Y
  let q := fun x => η i x ^ a
  let w := fun z : Space n × ℝ => v z * q z.1
  let J := fun z : Space n × ℝ => q z.1 • H z + v z • smoothSpatialGradient q z.1
  let S := squareSliceSup D b τ v (fun z => η i z.1) p.val
  let T := fun z : Space n × ℝ => η i z.1 • H z + v z • smoothSpatialGradient (η i) z.1
  obtain ⟨hηi, hηc, hηs, hηb, _⟩ := hη i
  have hηss : tsupport (η i) ⊆ Bᵢ := hηs
  obtain ⟨ha, hq, hqc, hqs, hq2, hdq⟩ := dirichlet_cutoff_power_properties p (η i) hηi hηc hηb
  have hkᵢ : k ≤ kᵢ := by
    apply le_add_of_nonneg_right
    exact mul_nonneg hε.le (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
      (by rw [one_mul]; exact one_le_pow₀ (by norm_num))))
  have hRi : initialRadius R₀ i ≤ R₀ := by
    have hpow : (2 : ℝ) ≤ 2 ^ (i + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num)) 
    have hhalf := div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 2) hpow
    unfold initialRadius
    linarith
  have hBB : Bᵢ ⊆ B := fun x hx =>
    (show spatialLength (x-x₀) < initialRadius R₀ i from hx).trans_le hRi
  have hqB : tsupport q ⊆ B := hqs.trans (hηss.trans hBB)
  have hlat : ∀ z ∈ Bτ, z.1 ∈ frontier D → g z ≤ kᵢ :=
    fun z hz hx => (hord z (Or.inr ⟨hx, Ioo_subset_Icc_self hz.2⟩) hz.1).trans hkᵢ
  have hμsub : μ ≤ volume.restrict (spaceTimeCylinder D b c) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hτc)) le_rfl
  have hu₀ : AEStronglyMeasurable u μ := hu.1.rawEnergy.1.mono_measure hμsub
  have hG : AEStronglyMeasurable (testSpatialGradient g + W.gradient) μ :=
    hu.1.rawEnergy.2.1.mono_measure hμsub
  have hv : AEStronglyMeasurable v μ :=
    (((continuous_id.sub continuous_const).max continuous_const :
      Continuous (fun r : ℝ => max (r-kᵢ) 0)).comp_aestronglyMeasurable hu₀)
  have hH : AEStronglyMeasurable H μ :=
    hG.indicator₀ (hu₀.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
  have hDτ : MeasurableSet Dτ := (hD.prod isOpen_Ioo).measurableSet
  have hBτ : MeasurableSet Bτ := (hBopen.prod isOpen_Ioo).measurableSet
  have hX : X ≠ ⊤ := by
    have hYle : Y ≤ volume Dτ :=
      measure_mono (fun _ hz => ⟨hz.1.1.1, hz.1.2⟩)
    have hDt : volume Dτ < ⊤ := lt_of_le_of_lt (measure_mono
      (show Dτ ⊆ closure D ×ˢ Icc b τ from Set.prod_mono subset_closure Ioo_subset_Icc_self))
      ((hDb.isCompact_closure.prod isCompact_Icc).measure_lt_top)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hYle.trans_lt hDt).ne)
  have hηgrad (z : Space n × ℝ) :
      testSpatialGradient (fun z : Space n × ℝ => η i z.1) z = smoothSpatialGradient (η i) z.1 :=
    (smoothSpatialGradient_slice_eq_testSpatialGradient
      ((hηi.comp contDiff_fst).differentiable (by simp)) z.1 z.2).symm
  have hST : S + gradientPower Dτ p T ≤ ENNReal.ofReal K * X := by
    simp only [hηgrad] at henergy
    change S + gradientPower Dτ p T ≤ ENNReal.ofReal (K * B₀ ^ i) * Y at henergy
    rwa [ENNReal.ofReal_mul hK.le, mul_assoc] at henergy
  have hS : S ≤ ENNReal.ofReal K * X := (le_add_right le_rfl).trans hST
  have hT : gradientPower Dτ p T ≤ ENNReal.ofReal K * X := (le_add_left le_rfl).trans hST
  have hError : cutoffError p D b τ ⟨η i,hηi⟩ v ≤ ENNReal.ofReal E₀ * X := by
    have huM : ∀ᵐ z ∂μ, u z ≤ kᵢ + U₀ := by
      filter_upwards [ae_mono hμsub hM] with z hz
      have hh := (le_abs_self (u z)).trans hz
      have hMU : M-k ≤ U₀ := le_max_right _ _
      linarith
    have he := initial_cutoff_error_bound p hD
      (le_add_of_nonneg_right hU₀.le : kᵢ ≤ kᵢ+U₀)
      (show 0 ≤ L₀ * 2^i by positivity) huM hηi hηss
      (fun z => (hL i z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hpw : ((2 : ℝ) ^ i) ^ p.val = ((2 : ℝ) ^ p.val) ^ i := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have hcoef : ((kᵢ+U₀)-kᵢ)^p.val * (L₀*2^i)^p.val ≤ E₀ * B₀^i := by
      rw [add_sub_cancel_left, Real.mul_rpow hL₀.le (by positivity), hpw]
      change U₀ ^ p.val * (L₀ ^ p.val * (((2 : ℝ) ^ p.val) ^ i)) ≤
        (U₀ ^ p.val * L₀ ^ p.val) * B₀ ^ i
      rw [← mul_assoc]
      gcongr
    refine he.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl).trans_eq ?_)
    rw [ENNReal.ofReal_mul hE₀.le, mul_assoc]
  have hJ : gradientPower Dτ p J ≤ ENNReal.ofReal G₀ * X := by
    have hgrad := dirichlet_cutoff_power_gradient_bound p a ha (η i) q
      hηi hηb (fun _ => rfl) hdq v H hv hH
    refine hgrad.trans ((mul_le_mul' le_rfl (add_le_add hT (mul_le_mul' le_rfl hError))).trans_eq ?_)
    have ha' : 0 ≤ (a - 1) ^ p.val := Real.rpow_nonneg (sub_nonneg.mpr ha) _
    have htwo : 0 ≤ (2 : ℝ) ^ (p.val - 1) := by positivity
    change (2 : ℝ≥0∞) ^ (p.val - 1) *
        (ENNReal.ofReal K * X + ENNReal.ofReal ((a - 1) ^ p.val) * (ENNReal.ofReal E₀ * X)) =
      ENNReal.ofReal G₀ * X
    have htwo' : (2 : ℝ≥0∞) ^ (p.val - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p.val - 1)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (sub_nonneg.mpr p.one_lt.le)]
      norm_num
    rw [htwo', ← mul_assoc (ENNReal.ofReal ((a - 1) ^ p.val)) (ENNReal.ofReal E₀),
      ← ENNReal.ofReal_mul ha', ← add_mul, ← ENNReal.ofReal_add hK.le (mul_nonneg ha' hE₀.le),
      ← mul_assoc, ← ENNReal.ofReal_mul htwo]
  let I : Set (Space n × ℝ) := Prod.fst ⁻¹' D
  have hI : MeasurableSet I := measurable_fst hD.measurableSet
  let V := fun z : Space n × ℝ => I.indicator v z
  let H' := fun z : Space n × ℝ => I.indicator H z
  let wB := fun z : Space n × ℝ => V z * q z.1
  let JB := fun z : Space n × ℝ => q z.1 • H' z + V z • smoothSpatialGradient q z.1
  have hwB : wB = I.indicator w := by
    funext z
    by_cases hz : z ∈ I <;> simp [wB, V, w, hz]
  have hJB : JB = I.indicator J := by
    funext z
    by_cases hz : z ∈ I <;> simp [JB, H', V, J, hz]
  have hw0 (z : Space n × ℝ) (hz : z.1 ∉ B) : w z = 0 := by
    simp only [w, image_eq_zero_of_notMem_tsupport (fun h => hz (hqB h)), mul_zero]
  have hJ0 (z : Space n × ℝ) (hz : z.1 ∉ B) : J z = 0 := by
    have he : z.1 ∉ tsupport q := fun h => hz (hqB h)
    simp [J, image_eq_zero_of_notMem_tsupport he, image_eq_zero_of_notMem_tsupport
      (fun h => he (Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset q h))]
  have hmoment {E : Type} [NormedAddCommGroup E] (f : Space n × ℝ → E)
      (hf : ∀ z, z.1 ∉ B → f z = 0) {r : ℝ} (hr : 0 < r) :
      (∫⁻ z in Bτ, ‖I.indicator f z‖ₑ ^ r) = ∫⁻ z in Dτ, ‖f z‖ₑ ^ r := by
    let μt := (volume : Measure (Space n × ℝ)).restrict (Prod.snd ⁻¹' Ioo b τ)
    have htime (S : Set (Space n)) (hS : MeasurableSet S) :
        μt.restrict (Prod.fst ⁻¹' S) = volume.restrict (spaceTimeCylinder S b τ) := by
      rw [Measure.restrict_restrict (measurable_fst hS)]
      congr 1
    have he : (fun z => ‖I.indicator f z‖ₑ ^ r) = I.indicator (fun z => ‖f z‖ₑ ^ r) := by
      funext z
      by_cases hz : z ∈ I
      · simp only [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz, enorm_zero, ENNReal.zero_rpow_of_pos hr]
    rw [he, ← htime B hBopen.measurableSet, ← htime D hD.measurableSet]
    exact dirichlet_lintegral_zero_extension μt (measurable_fst hBopen.measurableSet) hI _
      (fun z hz => by simp [hf z hz, ENNReal.zero_rpow_of_pos hr])
  have hrestrict : (volume.restrict Bτ).restrict I ≤ μ := by
    rw [Measure.restrict_restrict hI]
    exact Measure.restrict_mono (show I ∩ Bτ ⊆ Dτ from fun _ hz => ⟨hz.1,hz.2.2⟩) le_rfl
  have hwmeas : AEStronglyMeasurable wB (volume.restrict Bτ) := by
    rw [hwB]
    exact (aestronglyMeasurable_indicator_iff hI).mpr
      ((hv.mul (hq.continuous.comp continuous_fst).aestronglyMeasurable).mono_measure hrestrict)
  have hJmeas : AEStronglyMeasurable JB (volume.restrict Bτ) := by
    rw [hJB]
    exact (aestronglyMeasurable_indicator_iff hI).mpr
      ((((hq.continuous.comp continuous_fst).aestronglyMeasurable.smul hH).add
        (hv.smul ((continuous_spatialGradient hq).comp continuous_fst).aestronglyMeasurable)).mono_measure hrestrict)
  have hJBeq : gradientPower Bτ p JB = gradientPower Dτ p J := by
    unfold gradientPower
    rw [hJB]
    exact hmoment J hJ0 p.pos
  have hJBmem : MemLp JB p.q (volume.restrict Bτ) := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero ENNReal.ofReal_ne_top hJmeas).mpr
    rw [p.q_toReal]
    exact ((hJBeq.le.trans hJ).trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX)))
  -- Extend through the lateral boundary on each time interval strictly inside the slab.
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo b τ), ∃ Z : W10pFunction B p.q,
      (fun x => wB (x,t)) =ᵐ[spatialMeasure B] Z.toFun ∧
      (fun x => JB (x,t)) =ᵐ[spatialMeasure B] fun x => HilbertVec.ofVec (Z.grad x) := by
    apply dirichlet_cutoff_slices p hBopen b τ V H' q hq hqc hqB
    intro P l r hP hPc hbl hlr hrτ hPB
    obtain ⟨O, hO, hPO, hOB, hOc⟩ := exists_open_between_and_isCompact_closure hPc hBopen hPB
    let l' := (b+l)/2
    let r' := (r+τ)/2
    have hbl' : b < l' := by dsimp [l']; linarith
    have hl'l : l' < l := by dsimp [l']; linarith
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr'τ : r' < τ := by dsimp [r']; linarith
    let Q := spaceTimeCylinder O l' r'
    have hQ : IsOpen Q := hO.prod isOpen_Ioo
    have hQcl : closure Q = closure O ×ˢ Icc l' r' := by
      rw [show Q = O ×ˢ Ioo l' r' from rfl, closure_prod_eq,
        closure_Ioo (hl'l.trans (hlr.trans hrr')).ne]
    have hQc : IsCompact (closure Q) := hQcl ▸ (hOc.prod isCompact_Icc)
    have hQN : closure Q ⊆ Bτ := by
      rw [hQcl]
      exact Set.prod_mono hOB (fun _ h => ⟨hbl'.trans_le h.1, h.2.trans_lt hr'τ⟩)
    have hQt : Q ⊆ univ ×ˢ Ioo b c :=
      subset_closure.trans (hQN.trans (Set.prod_mono (subset_univ B) (Ioo_subset_Ioo_right hτc)))
    have hdata : WeakData p A Q V H' 0 :=
      correction_slab_lateral_truncation_energy hn p (ν := ν) (Λ := Λ) A hD hDb hbc g hg W hu
        (hBopen.prod isOpen_Ioo) hQ hQc hQN hQt kᵢ (fun z hz hx _ => hlat z hz hx)
    exact hdata.rawEnergy.2.2 P hP hPc l r hlr
      (Set.prod_mono hPO (fun _ ht => ⟨hl'l.trans_le ht.1, ht.2.trans_lt hrr'⟩))
  have hSBeq : squareSliceSup B b τ wB 1 1 ≤ S := by
    unfold squareSliceSup
    refine essSup_mono_ae ?_ ⟨0, fun _ _ => zero_le⟩ ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    filter_upwards with t
    let F := fun x : Space n => ENNReal.ofReal (w (x,t)^2)
    have he : (fun x : Space n => ENNReal.ofReal (wB (x,t)^2 *
        (1 : Space n × ℝ → ℝ) (x,t) ^ (1 : ℝ))) = D.indicator F := by
      funext x
      by_cases hx : x ∈ D
      · simp [hwB, I, hx, F]
      · simp [hwB, I, hx]
    rw [he, dirichlet_lintegral_zero_extension volume hBopen.measurableSet hD.measurableSet F
      (fun x hx => by simp [F, hw0 (x,t) hx])]
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    change (v (x,t) * q x)^2 ≤ v (x,t)^2 * η i x ^ p.val
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hq2 x) (sq_nonneg _)
  have hSBfinite : squareSliceSup B b τ wB 1 1 ≠ ⊤ :=
    ((hSBeq.trans hS).trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX))).ne
  have hSobI := hSob b τ hbτ wB JB hwmeas hJBmem hslices hSBfinite
  let r := p.val * (1 + 2 / d)
  have hr : 0 < r := mul_pos p.pos (by positivity)
  have hwpos (z : Space n × ℝ) : 0 ≤ w z :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (hηb z.1).1 _)
  change (∫⁻ z in Dτ, ENNReal.ofReal (w z ^ r)) ≤
    ENNReal.ofReal (C * K ^ (p.val / d) * G₀) * X ^ (1 + p.val / d)
  calc
    _ = ∫⁻ z in Dτ, ‖w z‖ₑ ^ r := by
      apply lintegral_congr
      intro z
      rw [Real.enorm_eq_ofReal (hwpos z), ENNReal.ofReal_rpow_of_nonneg (hwpos z) hr.le]
    _ = ∫⁻ z in Bτ, ‖wB z‖ₑ ^ r := by rw [hwB]; exact (hmoment w hw0 hr).symm
    _ ≤ ENNReal.ofReal C * (squareSliceSup B b τ wB 1 1) ^ (p.val / d) *
        gradientPower Bτ p JB := hSobI
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal K * X) ^ (p.val / d) *
        (ENNReal.ofReal G₀ * X) :=
      mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hSBeq.trans hS) hpd))
        (hJBeq.le.trans hJ)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal K) X hpd, ENNReal.ofReal_rpow_of_nonneg hK.le hpd,
        ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hK.le _)),
        ENNReal.ofReal_mul hC.le, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hpd,
        ENNReal.rpow_one]
      ac_rfl

open Regularity.Internal.LocalEnergy.Degenerate (exists_positive_level_spatial_cutoff)

private theorem initial_radius_gap (R : ℝ) (i : ℕ) :
    initialRadius R i - initialRadius R (i + 1) = R / (4 * 2 ^ i) := by
  simp only [initialRadius, pow_succ]
  field_simp
  ring

private theorem exists_initial_nested_cutoffs {n : ℕ} (x₀ : Space n) {R : ℝ} (hR : 0 < R) :
    ∃ (η : ℕ → Space n → ℝ) (L : ℝ),
      HasNestedCutoffs (fun i => quantitativePhysicalBall x₀ (initialRadius R i)) η ∧
      ∀ i z, ‖testSpatialGradient (fun z : Space n × ℝ => η i z.1) z‖ ≤ L * 2 ^ i := by
  obtain ⟨C, _, hcutoff⟩ := exists_positive_level_spatial_cutoff n
  have hr (i : ℕ) : 0 < initialRadius R i := by unfold initialRadius; positivity
  have hlt (i : ℕ) : initialRadius R (i + 1) < initialRadius R i := by
    apply sub_pos.mp
    rw [initial_radius_gap]
    positivity
  choose η L hs hc _hLip hb h₁ hts hg using
    fun i : ℕ => hcutoff x₀ (initialRadius R (i + 1)) (initialRadius R i) (hr _) (hlt i)
  refine ⟨η, 4 * C / R, fun i => ⟨hs i, hc i, hts i, hb i, h₁ i⟩, ?_⟩
  intro i z
  have hgrad : testSpatialGradient (fun z : Space n × ℝ => η i z.1) z =
      FunctionSpaces.smoothSpatialGradient (η i) z.1 :=
    (smoothSpatialGradient_slice_eq_testSpatialGradient
      (((hs i).comp contDiff_fst).differentiable (by simp)) z.1 z.2).symm
  rw [hgrad]
  refine (hg i z.1).trans_eq ?_
  rw [initial_radius_gap]
  field_simp

private theorem initial_level_gap (k ε : ℝ) (i : ℕ) :
    initialLevel k ε (i + 1) - initialLevel k ε i = ε / (2 * 2 ^ i) := by
  simp only [initialLevel, pow_succ]
  field_simp
  ring

private theorem initial_next_level_measure {n : ℕ}
    (D B : Set (Space n)) (b τ : ℝ) (hD : IsOpen D)
    (u : Space n × ℝ → ℝ)
    (hu : AEMeasurable u (volume.restrict (spaceTimeCylinder D b τ)))
    (η : Space n → ℝ) (hη : Continuous η) (hη₁ : ∀ x ∈ B, η x = 1)
    (a q k ε : ℝ) (hq : 0 < q) (hε : 0 < ε) (i : ℕ) :
    levelMeasure (spaceTimeCylinder (D ∩ B) b τ) u (initialLevel k ε (i + 1)) ≤
      ENNReal.ofReal ((2 / ε) ^ q * ((2 : ℝ) ^ q) ^ i) *
        ∫⁻ z in spaceTimeCylinder D b τ,
          ENNReal.ofReal ((positivePart (u z - initialLevel k ε i) * η z.1 ^ a) ^ q) := by
  let Q := spaceTimeCylinder D b τ
  let μ : Measure (Space n × ℝ) := volume.restrict Q
  let S := (Prod.fst ⁻¹' B) ∩ {z | initialLevel k ε (i + 1) < u z}
  let δ : ℝ := ε / (2 * 2 ^ i)
  let f := fun z : Space n × ℝ =>
    ENNReal.ofReal ((positivePart (u z - initialLevel k ε i) * η z.1 ^ a) ^ q)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδq : 0 < δ ^ q := Real.rpow_pos_of_pos hδ q
  have hS : μ S = levelMeasure (spaceTimeCylinder (D ∩ B) b τ) u
      (initialLevel k ε (i + 1)) := by
    change (volume.restrict Q) S = _
    rw [Measure.restrict_apply' (show IsOpen Q from hD.prod isOpen_Ioo).measurableSet]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨hx, hk⟩, hd, ht⟩
      exact ⟨⟨⟨hd, hx⟩, ht⟩, hk⟩
    · rintro ⟨⟨⟨hd, hx⟩, ht⟩, hk⟩
      exact ⟨⟨hx, hk⟩, hd, ht⟩
  have hv : AEMeasurable (fun z => positivePart (u z - initialLevel k ε i)) μ :=
    (hu.sub_const _).max aemeasurable_const
  have hf : AEMeasurable f μ :=
    ((hv.mul ((hη.comp continuous_fst).measurable.aemeasurable.pow_const a)).pow_const q).ennreal_ofReal
  have hsubset : S ⊆ {z | ENNReal.ofReal (δ ^ q) ≤ f z} := by
    intro z hz
    have hzδ : δ ≤ u z - initialLevel k ε i := by
      dsimp only [δ]
      rw [← initial_level_gap k ε i]
      exact sub_le_sub_right hz.2.le _
    change ENNReal.ofReal (δ ^ q) ≤ f z
    dsimp only [f]
    rw [hη₁ z.1 hz.1, Real.one_rpow, mul_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hδ.le (hzδ.trans (le_max_left _ _)) hq.le)
  have hinv : (ENNReal.ofReal (δ ^ q))⁻¹ =
      ENNReal.ofReal ((2 / ε) ^ q * ((2 : ℝ) ^ q) ^ i) := by
    rw [← ENNReal.ofReal_inv_of_pos hδq, ← Real.inv_rpow hδ.le]
    have hδinv : δ⁻¹ = (2 / ε) * 2 ^ i := by
      dsimp [δ]
      field_simp
    rw [hδinv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ) q,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← hS]
  calc
    μ S ≤ μ {z | ENNReal.ofReal (δ ^ q) ≤ f z} := measure_mono hsubset
    _ ≤ (∫⁻ z, f z ∂μ) / ENNReal.ofReal (δ ^ q) :=
      meas_ge_le_lintegral_div hf (ENNReal.ofReal_pos.mpr hδq).ne' ENNReal.ofReal_ne_top
    _ = _ := by rw [div_eq_mul_inv, hinv, mul_comm]

/-- The superlevel measures near the initial boundary satisfy a uniform
power recurrence on the nested spatial balls. -/
theorem initial_level_recurrence {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (g : (Space n × ℝ → ℝ)) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c) (hbot : W.path (initialTime hbc) = 0)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) (M : ℝ)
    (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M))
    (x₀ : Space n) (hx₀ : x₀ ∈ closure D) (R₀ k ε : ℝ) (hR : 0 < R₀) (hε : 0 < ε)
    (d : ℝ) (hd : max (n : ℝ) p.val < d) :
    ∃ K B₁ : ℝ, 0 < K ∧ 1 < B₁ ∧ ∀ τ : ℝ, b < τ → τ ≤ c → τ - b ≤ 1 →
      (∀ z ∈ parabolicBoundary D b τ, spatialLength (z.1 - x₀) < R₀ → g z ≤ k) →
      let Y := (fun i : ℕ => levelMeasure (spaceTimeCylinder
        (D ∩ (fun i : ℕ => {x : Space n | spatialLength (x - x₀) < initialRadius R₀ i}) i) b τ)
        (g + W.value) (initialLevel k ε i));
      (∀ i : ℕ, Y (i + 1) ≤ ENNReal.ofReal (K * B₁ ^ i) * (Y i) ^ (1 + p.val / d)) ∧
        Y 0 ≤ volume {x : Space n | spatialLength (x - x₀) < R₀} * ENNReal.ofReal (τ - b) := by
  obtain ⟨η, L, hη, hL⟩ := exists_initial_nested_cutoffs x₀ hR
  obtain ⟨E, B, hE, hB, henergy⟩ :=
    initial_level_energy hn p ν Λ A D hD hDb b c hbc g hg W hbot hu M hM
      x₀ hx₀ R₀ k ε hR hε η hη L hL
  let B₀ := max ((2 : ℝ) ^ p.val) B
  have hB₀ : 1 < B₀ := hB.trans_le (le_max_right _ _)
  have hB₀pos : 0 < B₀ := zero_lt_one.trans hB₀
  obtain ⟨C, hC, hmoment⟩ :=
    initial_sobolev_cutoff_powers hn p ν Λ A D hD hDb b c hbc g hg W hbot hu M hM
      x₀ hx₀ R₀ k ε hR hε η hη L hL d hd E B₀ hE hB₀ (le_max_left _ _)
  let α := 1 + p.val / d
  let q := p.val * (1 + 2 / d)
  have hdpos : 0 < d := p.pos.trans ((le_max_right _ _).trans_lt hd)
  have hα : 0 < α := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg p.pos.le hdpos.le)
  have hq : 0 < q := mul_pos p.pos (by positivity)
  have hbase : 1 < (2 : ℝ) ^ q * B₀ ^ α :=
    one_lt_mul_of_lt_of_le (Real.one_lt_rpow (by norm_num) hq)
      (Real.one_le_rpow hB₀.le hα.le)
  refine ⟨(2 / ε) ^ q * C, (2 : ℝ) ^ q * B₀ ^ α, by positivity, hbase, ?_⟩
  intro τ hbτ hτc hclock hord
  let Bᵢ (i : ℕ) := quantitativePhysicalBall x₀ (initialRadius R₀ i)
  let u := g + W.value
  let Y (i : ℕ) := levelMeasure (spaceTimeCylinder (D ∩ Bᵢ i) b τ) u (initialLevel k ε i)
  change (∀ i : ℕ, Y (i + 1) ≤ _ * Y i ^ α) ∧ Y 0 ≤ _
  constructor
  · intro i
    have hscale : ENNReal.ofReal (E * B ^ i) ≤ ENNReal.ofReal (E * B₀ ^ i) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_lt_one.trans hB).le (le_max_right _ _) _) hE.le)
    have hI := hmoment τ hbτ hτc hclock hord i
      ((henergy τ hbτ hτc hclock hord i).trans (mul_le_mul' hscale (le_refl (Y i))))
    have huτ : AEMeasurable u (volume.restrict (spaceTimeCylinder D b τ)) :=
      (hu.1.rawEnergy.1.mono_measure
        (Measure.restrict_mono (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hτc)) le_rfl)).aemeasurable
    obtain ⟨hηi, _, _, _, hη₁⟩ := hη i
    refine (initial_next_level_measure D (Bᵢ (i + 1)) b τ hD u huτ (η i)
      hηi.continuous hη₁ (sobolevCutoffPower p) q k ε hq hε i).trans ?_
    refine (mul_le_mul' le_rfl hI).trans_eq ?_
    change ENNReal.ofReal ((2 / ε) ^ q * ((2 : ℝ) ^ q) ^ i) *
        (ENNReal.ofReal C * (ENNReal.ofReal (B₀ ^ i) * Y i) ^ α) =
      ENNReal.ofReal ((2 / ε) ^ q * C * ((2 : ℝ) ^ q * B₀ ^ α) ^ i) * Y i ^ α
    have hpow : (B₀ ^ i) ^ α = (B₀ ^ α) ^ i := by
      rw [← Real.rpow_natCast_mul hB₀pos.le, mul_comm (i : ℝ) α,
        Real.rpow_mul_natCast hB₀pos.le]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hB₀pos.le _) hα.le, hpow,
      mul_pow ((2 : ℝ) ^ q) (B₀ ^ α),
      ENNReal.ofReal_mul (show 0 ≤ (2 / ε) ^ q * C by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (2 / ε) ^ q by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (2 / ε) ^ q by positivity),
      ENNReal.ofReal_mul (show 0 ≤ ((2 : ℝ) ^ q) ^ i by positivity)]
    simp only [mul_assoc]
    rw [mul_left_comm (ENNReal.ofReal (((2 : ℝ) ^ q) ^ i)) (ENNReal.ofReal C)]
  · have hR₀ : initialRadius R₀ 0 = R₀ := by norm_num [initialRadius]
    calc
      Y 0 ≤ volume (spaceTimeCylinder (quantitativePhysicalBall x₀ R₀) b τ) :=
        measure_mono (fun _ hz => ⟨hR₀ ▸ hz.1.1.2, hz.1.2⟩)
      _ = volume (quantitativePhysicalBall x₀ R₀) * ENNReal.ofReal (τ - b) := by
        rw [spaceTimeCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]

open FunctionSpaces.Internal (isBounded_quantitativePhysicalBall
  isOpen_quantitativePhysicalBall quantitativePhysicalBall_subset_ball)

/-- An upper bound on the nearby bottom and lateral data controls the solution
on a smaller spatial ball for a sufficiently short initial strip. -/
private theorem initial_strip_upper {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c) (hbot : W.path (initialTime hbc) = 0)
    (hsol : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) (M : ℝ)
    (hM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), |(g + W.value) z| ≤ M)
    (x₀ : Space n) (hx₀ : x₀ ∈ closure D) {R k ε σ : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hσ : b < σ)
    (horder : ∀ z ∈ quantitativePhysicalBall x₀ R ×ˢ Icc b σ, g z ≤ k) :
    ∃ τ ∈ Ioc b c, ∀ᵐ z ∂volume.restrict
      (spaceTimeCylinder (D ∩ quantitativePhysicalBall x₀ (R / 2)) b τ),
      (g + W.value) z ≤ k + ε := by
  let d := max (n : ℝ) p.val + 1
  have hd : max (n : ℝ) p.val < d := lt_add_one _
  have hdpos : 0 < d := p.pos.trans ((le_max_right _ _).trans_lt hd)
  obtain ⟨K, B, hK, hB, hrec⟩ :=
    initial_level_recurrence hn p ν Λ A D hD hDb b c hbc g hg W hbot hsol M hM
      x₀ hx₀ R k ε hR hε d hd
  obtain ⟨δ, hδ, hfast⟩ :=
    tendsto_zero_of_small_power_recurrence K B (p.val / d) hK hB (div_pos p.pos hdpos)
  let V := volume (quantitativePhysicalBall x₀ R)
  have hV : V < ⊤ := (isBounded_quantitativePhysicalBall x₀ R).measure_lt_top
  let ρ := min 1 (min (σ - b) (min (c - b) (δ / (V.toReal + 1))))
  have hden : 0 < V.toReal + 1 := by positivity
  have hρ : 0 < ρ :=
    lt_min zero_lt_one (lt_min (sub_pos.mpr hσ)
      (lt_min (sub_pos.mpr hbc) (div_pos hδ hden)))
  let τ := b + ρ
  have hτb : b < τ := lt_add_of_pos_right b hρ
  have hτc : τ ≤ c := by
    have hc : ρ ≤ c - b :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [τ]
    linarith only [hc]
  have hτσ : τ ≤ σ := by
    have hs : ρ ≤ σ - b := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [τ]
    linarith only [hs]
  have hclock : τ - b ≤ 1 := by
    dsimp only [τ]
    rw [add_sub_cancel_left]
    exact min_le_left _ _
  have hseed : V.toReal * (τ - b) ≤ δ := by
    have hr : ρ ≤ δ / (V.toReal + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hden] at hr
    dsimp only [τ]
    rw [add_sub_cancel_left]
    calc
      V.toReal * ρ ≤ (V.toReal + 1) * ρ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ.le
      _ = ρ * (V.toReal + 1) := mul_comm _ _
      _ ≤ δ := hr
  have hord : ∀ z ∈ parabolicBoundary D b τ, spatialLength (z.1 - x₀) < R → g z ≤ k := by
    intro z hz hx
    apply horder z ⟨hx, ?_⟩
    rcases hz with hz | hz
    · have ht : z.2 = b := hz.2
      exact ⟨ht.ge, ht.le.trans hσ.le⟩
    · exact ⟨hz.2.1, hz.2.2.trans hτσ⟩
  let w := g + W.value
  let Y (i : ℕ) := levelMeasure (spaceTimeCylinder
    (D ∩ quantitativePhysicalBall x₀ (initialRadius R i)) b τ) w (initialLevel k ε i)
  have hYfin (i : ℕ) : Y i ≠ ⊤ := by
    have hfin : volume (spaceTimeCylinder D b τ) < ⊤ := by
      rw [spaceTimeCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_lt_top hDb.measure_lt_top ENNReal.ofReal_lt_top
    have hbound : Y i ≤ volume (spaceTimeCylinder D b τ) :=
      measure_mono (fun _ hz => ⟨hz.1.1.1, hz.1.2⟩)
    exact (hbound.trans_lt hfin).ne
  obtain ⟨hstep, hY₀⟩ := hrec τ hτb hτc hclock hord
  have hY₀' : (Y 0).toReal ≤ δ := calc
    _ ≤ (V * ENNReal.ofReal (τ - b)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hV.ne ENNReal.ofReal_ne_top) hY₀
    _ = V.toReal * (τ - b) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hτb.le)]
    _ ≤ δ := hseed
  have hlim : Tendsto (fun i => (Y i).toReal) atTop (𝓝 0) := by
    refine hfast _ (fun _ => ENNReal.toReal_nonneg) hY₀' (fun i => ?_)
    have hpow : 0 ≤ 1 + p.val / d := add_nonneg zero_le_one (div_nonneg p.pos.le hdpos.le)
    have hfin : ENNReal.ofReal (K * B ^ i) * (Y i) ^ (1 + p.val / d) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hpow (hYfin i))
    have h := ENNReal.toReal_mono hfin (hstep i)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (mul_nonneg hK.le (pow_nonneg (zero_lt_one.trans hB).le _)), ← ENNReal.toReal_rpow] at h
  let Q := spaceTimeCylinder (D ∩ quantitativePhysicalBall x₀ (R / 2)) b τ
  let S := Q ∩ {z | k + ε < w z}
  have hSY (i : ℕ) : volume S ≤ Y i := by
    apply measure_mono
    intro z hz
    refine ⟨⟨⟨hz.1.1.1, ?_⟩, hz.1.2⟩, ?_⟩
    · exact hz.1.1.2.trans_le (le_add_of_nonneg_right (by positivity : 0 ≤ R / 2 ^ (i + 1)))
    · have hlev : initialLevel k ε i ≤ k + ε :=
        add_le_add le_rfl (mul_le_of_le_one_right hε.le
          (sub_le_self 1 (div_nonneg zero_le_one (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i))))
      exact hlev.trans_lt hz.2
  have hzero : (volume S).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    exact ge_of_tendsto hlim (Eventually.of_forall fun i => ENNReal.toReal_mono (hYfin i) (hSY i))
  have hSfin : volume S ≠ ⊤ := ((hSY 0).trans_lt (lt_top_iff_ne_top.mpr (hYfin 0))).ne
  have hSzero : volume S = 0 := ((ENNReal.toReal_eq_zero_iff _).1 hzero).resolve_right hSfin
  have hQ : MeasurableSet Q :=
    ((hD.inter (isOpen_quantitativePhysicalBall x₀ (R / 2))).prod isOpen_Ioo).measurableSet
  refine ⟨τ, ⟨hτb, hτc⟩, ?_⟩
  rw [ae_iff, Measure.restrict_apply' hQ]
  simpa only [not_le, inter_comm] using hSzero

/-- The continuous representative attains the smooth bottom datum at every
point of the closed spatial base, including its frontier. -/
theorem initial_and_corner_attainment {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (g : (Space n × ℝ → ℝ)) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : CorrectionSlab p hD b c) (hbot : W.path (initialTime hbc) = 0)
    (hsol : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) (M : ℝ)
    (hM : (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), |(g + W.value) z| ≤ M))
    (u : (Space n × ℝ → ℝ)) (hu : ContinuousOn u (spaceTimeCylinder D b c))
    (hae : u =ᵐ[volume.restrict (spaceTimeCylinder D b c)] g + W.value) :
    ∀ x₀ ∈ closure D, Tendsto u (𝓝[(spaceTimeCylinder D b c)] (x₀,b)) (𝓝 (g (x₀,b))) := by
  let Wneg := correctionSlabNeg W
  have hwneg : -g + Wneg.value = -(g + W.value) := by
    change -g + -W.value = -(g + W.value)
    exact (neg_add _ _).symm
  have hGneg : testSpatialGradient (-g) + Wneg.gradient =
      -(testSpatialGradient g + W.gradient) := by
    have hgrad : testSpatialGradient (-g) = -testSpatialGradient g := by
      funext z
      ext i
      simp [testSpatialGradient, fderiv_neg]
    rw [hgrad, neg_add]
    rfl
  have hbotneg : Wneg.path (initialTime hbc) = 0 := by
    change -(W.path (initialTime hbc)) = 0
    rw [hbot, neg_zero]
  have hsolneg : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (-g + Wneg.value) (testSpatialGradient (-g) + Wneg.gradient) := by
    rw [hwneg, hGneg]
    simpa only [neg_zero] using hsol.neg (ν := ν) (Λ := Λ)
  have hMneg : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), |(-g + Wneg.value) z| ≤ M := by
    simpa only [hwneg, Pi.neg_apply, abs_neg] using hM
  intro x₀ hx₀
  apply tendsto_lateral_of_ae_collars (hD.prod isOpen_Ioo) hu hae (x₀,b) (g (x₀,b))
  intro ε hε
  obtain ⟨R, hR, hclose⟩ := Metric.continuousAt_iff.mp
    (hg.continuous.continuousAt (x := (x₀,b))) (ε / 2) (half_pos hε)
  let σ := b + R / 2
  have hσ : b < σ := lt_add_of_pos_right b (half_pos hR)
  have hnear (z : Space n × ℝ) (hz : z ∈ quantitativePhysicalBall x₀ R ×ˢ Icc b σ) :
      |g z - g (x₀,b)| < ε / 2 := by
    apply hclose
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨quantitativePhysicalBall_subset_ball x₀ R hz.1, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.2.1)]
    have ht := hz.2.2
    change z.2 ≤ b + R / 2 at ht
    linarith only [ht, hR]
  obtain ⟨τ₁, hτ₁, hupper⟩ :=
    initial_strip_upper hn p ν Λ A D hD hDb b c hbc g hg W hbot hsol M hM x₀ hx₀
      (k := g (x₀,b) + ε / 2) hR (half_pos hε) hσ
      (fun z hz => by linarith only [(abs_lt.mp (hnear z hz)).2])
  obtain ⟨τ₂, hτ₂, hlower⟩ :=
    initial_strip_upper hn p ν Λ A D hD hDb b c hbc (-g) hg.neg Wneg hbotneg hsolneg M hMneg x₀ hx₀
      (k := -g (x₀,b) + ε / 2) hR (half_pos hε) hσ
      (fun z hz => by
        change -g z ≤ _
        linarith only [(abs_lt.mp (hnear z hz)).1])
  let V := quantitativePhysicalBall x₀ (R / 2) ×ˢ Iio (min τ₁ τ₂)
  have hV : IsOpen V := (isOpen_quantitativePhysicalBall x₀ (R / 2)).prod isOpen_Iio
  have hxV : (x₀,b) ∈ V := by
    refine ⟨?_, lt_min hτ₁.1 hτ₂.1⟩
    change spatialLength (x₀ - x₀) < R / 2
    rw [sub_self, Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_zero, norm_zero]
    exact half_pos hR
  have hsub {τ : ℝ} (hτ : min τ₁ τ₂ ≤ τ) :
      V ∩ spaceTimeCylinder D b c ⊆
        spaceTimeCylinder (D ∩ quantitativePhysicalBall x₀ (R / 2)) b τ :=
    fun _ hz => ⟨⟨hz.2.1, hz.1.1⟩, hz.2.2.1, hz.1.2.trans_le hτ⟩
  refine ⟨V, hV, hxV, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub (min_le_left _ _)) hupper,
    ae_restrict_of_ae_restrict_of_subset (hsub (min_le_right _ _)) hlower] with z htop hlow
  rw [hwneg, Pi.neg_apply] at hlow
  exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [htop]⟩

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (testSpatialGradient)
open FunctionSpaces.Evolution (initialTime)

private theorem fitted_cylinder_closure {n : ℕ} (D : Set (Space n)) {b c : ℝ} (hbc : b < c) :
    closure (spaceTimeCylinder D b c) = closure D ×ˢ Icc b c := by
  rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hbc.ne]

/-- Paste the attained bottom and lateral traces to the representative on the
short cylinder with its terminal slice. -/
private theorem continuous_dirichlet_trace {n : ℕ} (D : Set (Space n)) (hD : IsOpen D)
    {b c c' : ℝ} (hbc : b < c) (hcc' : c < c')
    (u g : Space n × ℝ → ℝ) (hg : Continuous g)
    (hu : ContinuousOn u (spaceTimeCylinder D b c'))
    (hbottom : ∀ x ∈ closure D,
      Tendsto u (𝓝[spaceTimeCylinder D b c'] (x,b)) (𝓝 (g (x,b))))
    (hlateral : ∀ z ∈ frontier D ×ˢ Ioo b c',
      Tendsto u (𝓝[spaceTimeCylinder D b c'] z) (𝓝 (g z))) :
    ∃ w, EqOn w u (spaceTimeCylinder D b c) ∧ EqOn w g (parabolicBoundary D b c) ∧
      ContinuousOn w (closure (spaceTimeCylinder D b c)) := by
  classical
  let U := spaceTimeCylinder D b c
  let B := parabolicBoundary D b c
  let T := closure D ×ˢ ({c} : Set ℝ)
  let S := U ∪ T
  have hB : IsClosed B :=
    (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)
  have hT : IsClosed T := isClosed_closure.prod isClosed_singleton
  have hBU : Disjoint B U := by
    refine disjoint_left.2 fun z hz hzu => ?_
    rcases hz with hz | hz
    · exact hzu.2.1.ne (show z.2 = b from hz.2).symm
    · have hfront : z.1 ∈ closure D \ D := by
        simpa only [frontier, hD.interior_eq] using hz.1
      exact hfront.2 hzu.1
  have hBT : B ∩ T ⊆ frontier D ×ˢ ({c} : Set ℝ) := by
    rintro z ⟨hzB, hzT⟩
    rcases hzB with hzB | hzB
    · exact (hbc.ne ((show z.2 = b from hzB.2).symm.trans hzT.2)).elim
    · exact ⟨hzB.1, hzT.2⟩
  have hcover : closure U ⊆ S ∪ B := by
    rw [fitted_cylinder_closure D hbc]
    intro z hz
    by_cases hzb : z.2 = b
    · exact Or.inr (Or.inl ⟨hz.1, hzb⟩)
    by_cases hzc : z.2 = c
    · exact Or.inl (Or.inr ⟨hz.1, hzc⟩)
    by_cases hzD : z.1 ∈ D
    · exact Or.inl (Or.inl ⟨hzD, lt_of_le_of_ne hz.2.1 (fun h => hzb h.symm),
        lt_of_le_of_ne hz.2.2 hzc⟩)
    · exact Or.inr (Or.inr ⟨by simpa only [frontier, hD.interior_eq] using
        (show z.1 ∈ closure D \ D from ⟨hz.1, hzD⟩), hz.2⟩)
  obtain ⟨v, hvu, hvg, hv⟩ :=
    terminal_continuous_restriction D hD b c c' hbc hcc' u g hg hu hlateral
  let w := B.piecewise g v
  have hwg : EqOn w g B := fun z hz => piecewise_eq_of_mem B g v hz
  have hwv : EqOn w v S := by
    intro z hz
    by_cases hzB : z ∈ B
    · have hzT := hz.resolve_left (fun hzU => disjoint_left.mp hBU hzB hzU)
      exact (hwg hzB).trans (hvg (hBT ⟨hzB, hzT⟩)).symm
    · exact piecewise_eq_of_notMem B g v hzB
  have hwu : EqOn w u U := (hwv.mono subset_union_left).trans hvu
  refine ⟨w, hwu, hwg, ContinuousOn.mono ?_ hcover⟩
  intro z hz
  rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
  by_cases hzB : z ∈ B
  · have hlim : Tendsto u (𝓝[spaceTimeCylinder D b c'] z) (𝓝 (g z)) := by
      rcases hzB with hb | hl
      · have hb' : (z.1, b) = z := Prod.ext rfl (show z.2 = b from hb.2).symm
        exact hb' ▸ hbottom z.1 hb.1
      · rcases eq_or_lt_of_le hl.2.1 with htime | htime
        · have hb' : (z.1, b) = z := Prod.ext rfl htime
          exact hb' ▸ hbottom z.1 (frontier_subset_closure hl.1)
        · exact hlateral z ⟨hl.1, htime, hl.2.2.trans_lt hcc'⟩
    have hlimU : Tendsto w (𝓝[U] z) (𝓝 (w z)) := by
      rw [hwg hzB]
      exact (hlim.mono_left (nhdsWithin_mono _ (prod_mono_right
        (Ioo_subset_Ioo_right hcc'.le)))).congr'
          (eventually_nhdsWithin_of_forall (fun _ hx => (hwu hx).symm))
    refine ⟨?_, ?_⟩
    · rw [show S = U ∪ T from rfl, nhdsWithin_union, tendsto_sup]
      refine ⟨hlimU, ?_⟩
      by_cases hzT : z ∈ T
      · exact (((hv.congr hwv) z (Or.inr hzT)).mono subset_union_right).tendsto
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (hT.closure_eq.symm ▸ hzT)]
        exact tendsto_bot
    · exact (((hg.continuousOn : ContinuousOn g B).congr hwg) z hzB).tendsto
  · refine ⟨((hv.congr hwv) z (hz.resolve_right hzB)).tendsto, ?_⟩
    rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (hB.closure_eq.symm ▸ hzB)]
    exact tendsto_bot

/-- Solve past the requested terminal time and restrict the mixed energy path
to the original cylinder, retaining the zero incoming correction. -/
private theorem exists_closed_smooth_fitted_dirichlet {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (hD : IsOpen F.base) (hDb : Bornology.IsBounded F.base)
    (b c : ℝ) (hbc : b < c) (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ (W : CorrectionSlab p hD b c) (u : Space n × ℝ → ℝ),
      W.path (initialTime hbc) = 0 ∧
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder F.base b c)
        (g + W.value) (testSpatialGradient g + W.gradient) ∧
      u =ᵐ[volume.restrict (spaceTimeCylinder F.base b c)] g + W.value ∧
      ContinuousOn u (closure (spaceTimeCylinder F.base b c)) ∧
      EqOn u g (parabolicBoundary F.base b c) := by
  let c' := c + 1
  have hcc' : c < c' := lt_add_one c
  have hbc' := hbc.trans hcc'
  obtain ⟨W, hWb, hW, hbound⟩ :=
    exists_bounded_smooth_data_weak_dirichlet hn p ν Λ A F b c' hbc' hD g hg
  let M := max |⨅ z : (parabolicBoundary F.base b c'), g z|
    |⨆ z : (parabolicBoundary F.base b c'), g z|
  have hM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder F.base b c'), |(g + W.value) z| ≤ M := by
    filter_upwards [hbound] with z hz
    exact abs_le.mpr ⟨
      (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hz.1),
      hz.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  obtain ⟨u, huae, hu, hlat⟩ :=
    fitted_lateral_all_ranges hn p ν Λ A F.base hD hDb b c' hbc' F rfl g hg W hW M hM
  have hbottom := initial_and_corner_attainment hn p ν Λ A F.base hD hDb b c' hbc'
    g hg W hWb hW M hM u hu huae
  obtain ⟨v, hvu, hvg, hv⟩ :=
    continuous_dirichlet_trace F.base hD hbc hcc' u g hg.continuous hu hbottom hlat
  have hsub : spaceTimeCylinder F.base b c ⊆ spaceTimeCylinder F.base b c' :=
    prod_mono_right (Ioo_subset_Ioo_right hcc'.le)
  refine ⟨Internal.restrictCorrectionSlab le_rfl hcc'.le W, v, hWb,
    hW.restrict (hD.prod isOpen_Ioo) hsub, ?_, hv, hvg⟩
  filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet,
    ae_restrict_of_ae_restrict_of_subset hsub huae] with z hz heq
  exact (hvu hz).trans heq

private theorem dirichlet_solution_congr_value {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A U u G)
    (heq : u =ᵐ[volume.restrict U] v) :
    PParabolic.Coefficient.IsWeakSolutionWith p A U v G := by
  have hraw := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hu.1.rawEnergy heq
  have hpair (φ : Analysis.smoothTestSubmodule U) :
      weakIntegrand A u G φ =ᵐ[volume.restrict U] weakIntegrand A v G φ :=
    heq.mono fun z hz => by simp only [weakIntegrand, hz]
  refine ⟨⟨hu.1.isOpen, hraw.localBochnerSobolev, hraw.coherent,
    fun φ => (hu.1.integrableTests φ).congr (hpair φ), hu.1.source_memLp⟩, ?_⟩
  intro φ
  rw [← integral_congr_ae (hpair φ)]
  exact hu.2 φ

/-- Continuous parabolic boundary data give a homogeneous weak Dirichlet solution
continuous on the entire closed cylinder. -/
theorem exists_continuous_fitted_dirichlet {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (F : FittedBoxes n)
    (b c : ℝ) (hbc : b < c) (g : C((parabolicBoundary F.base b c), ℝ)) :
    ∃ u : (Space n × ℝ → ℝ), ContinuousOn u (closure (spaceTimeCylinder F.base b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c) u ∧
      ∀ z : (parabolicBoundary F.base b c), u z = g z := by
  classical
  let U := spaceTimeCylinder F.base b c
  let K := closure U
  let B := parabolicBoundary F.base b c
  have hD : IsOpen F.base := isOpen_iUnion fun i => Internal.isOpen_spatialBox (F.lo i) (F.hi i)
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hDc : IsCompact (closure F.base) := by
    rw [FittedBoxes.base, closure_iUnion_of_finite]
    exact isCompact_iUnion fun i =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)
  have hDb := hDc.isBounded.subset subset_closure
  have hK : IsCompact K := by
    rw [show K = closure (spaceTimeCylinder F.base b c) from rfl, fitted_cylinder_closure _ hbc]
    exact hDc.prod isCompact_Icc
  have hB : IsCompact B :=
    (hDc.prod isCompact_singleton).union
      ((hDc.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc)
  have hBK : B ⊆ K := by
    rw [show K = closure (spaceTimeCylinder F.base b c) from rfl, fitted_cylinder_closure _ hbc]
    exact union_subset
      (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hbc.le⟩))
      (prod_mono frontier_subset_closure subset_rfl)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  obtain ⟨G, hG, hGlim⟩ := exists_smooth_compatible_boundary_approximation F b c hbc g
  choose W v hb hw hae hv hvg using fun j =>
    exists_closed_smooth_fitted_dirichlet hn p ν Λ A F hD hDb b c hbc (G j) (hG j)
  let V (j : ℕ) : C(K, ℝ) := ⟨K.domRestrict (v j), continuousOn_iff_continuous_domRestrict.mp (hv j)⟩
  let E (j : ℕ) := ⨆ z : B, |G j z - g z|
  have hE (j : ℕ) (z : B) : |G j z - g z| ≤ E j := by
    have hc : Continuous (fun z : B => |G j z - g z|) :=
      (((hG j).continuous.comp continuous_subtype_val).sub g.continuous).abs
    exact le_ciSup (isCompact_range hc).bddAbove z
  have hCauchy : CauchySeq V := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hGlim.eventually (gt_mem_nhds (half_pos (half_pos hε))))
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    apply (ContinuousMap.dist_le (half_pos hε).le).mpr
    intro x
    have hx : x.val ∈ closure F.base ×ˢ Icc b c := fitted_cylinder_closure _ hbc ▸ x.property
    let : Nonempty B := ⟨⟨(x.val.1,b), Or.inl ⟨hx.1, rfl⟩⟩⟩
    rw [Real.dist_eq]
    change |v i x - v j x| ≤ ε / 2
    have hcmp := smooth_dirichlet_uniform_order hn p ν Λ A F b c hbc hD
      (v i) (v j) (G i) (G j) (hG i) (hG j) (W i) (W j) (hb i) (hb j) (hw i) (hw j)
      (hv i) (hv j) (hae i) (hae j) x x.property
    refine hcmp.trans (ciSup_le fun z : B => ?_)
    have htri : |G i z - G j z| ≤ E i + E j :=
      (abs_sub_le (G i z) (g z) (G j z)).trans
        (add_le_add (hE i z) (by simpa only [abs_sub_comm (g z)] using hE j z))
    have hiE : E i < ε / 2 / 2 := hN i hi
    have hjE : E j < ε / 2 / 2 := hN j hj
    exact htri.trans (by linarith only [hiE, hjE])
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  let u (z : Space n × ℝ) : ℝ := if hz : z ∈ K then L ⟨z, hz⟩ else 0
  have huK (z : K) : u z = L z := dif_pos z.property
  have hlim : TendstoUniformlyOn v u atTop K := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hL ε hε] with j hj z hz
    rw [huK ⟨z, hz⟩, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := V j) (g := L) ⟨z, hz⟩).trans_lt hj
  have hvs (j : ℕ) :
      PParabolic.Coefficient.IsWeakSolutionWith p A U (v j)
        (testSpatialGradient (G j) + (W j).gradient) :=
    dirichlet_solution_congr_value (hw j) (hae j).symm
  obtain ⟨M, hM⟩ := hL.isCompact_insert_range.bddAbove_image
    (f := fun f : C(K, ℝ) => ‖f‖) continuous_norm.continuousOn
  have hvM (j : ℕ) : ∀ᵐ z ∂volume.restrict U, |v j z| ≤ M := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact (ContinuousMap.norm_coe_le_norm (V j) ⟨z, subset_closure hz⟩).trans
      (hM ⟨V j, Or.inr ⟨j, rfl⟩, rfl⟩)
  have hen := homogeneous_dirichlet_local_energy hn p ν Λ A U hU v
    (fun j => testSpatialGradient (G j) + (W j).gradient) hvs M hvM
  refine ⟨u, hlim.continuousOn (Frequently.of_forall hv),
    homogeneous_dirichlet_local_limit hn p ν Λ A U hU v
      (fun j => testSpatialGradient (G j) + (W j).gradient) hvs M hvM u
      (hlim.mono subset_closure).tendstoLocallyUniformlyOn hen, ?_⟩
  intro z
  have hgz : Tendsto (fun j => G j z) atTop (𝓝 (g z)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hGlim.eventually (gt_mem_nhds hε)] with j hj
    exact ((Real.dist_eq _ _).le.trans (hE j z)).trans_lt hj
  apply tendsto_nhds_unique (hlim.tendsto_at (hBK z.property))
  exact hgz.congr' (Eventually.of_forall fun j => (hvg j z.property).symm)

end PParabolic.Coefficient.Internal
