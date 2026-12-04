/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Equation.Weak.Renormalized.StateBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.ReflectedPower
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Existence.Reaction.IntervalInvariance
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
import PParabolic.Equation.Weak.Testing.ScalarPrimitive
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.AveragedResidual.VectorResidual
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.Equation.Weak.Testing.Steklov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PParabolic.Regularity.Power.Young
import PParabolic.Regularity.Entropy.Calculus.ODE
import PParabolic.Regularity.Power.Integrability
import all PParabolic.Regularity.Degenerate.Cold.NegativeRegularization
import all PParabolic.Regularity.Degenerate.Cold.Negative.SliceRange
import PParabolic.Equation.Weak.ForcedEnergyEquation
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldPowerCutoff" => (fun (epsilon delta r : ℝ) => (max r 0+delta)^epsilon)
local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)
local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

private theorem cold_HC08_range_on_cylinder {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a b c d : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hED : closure E ⊆ D) (hac : a < c) (hdb : d < b)
    (hbound : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
      1 ≤ v z ∧ v z ≤ L) :
    ∃ L : ℝ, ∀ᵐ z ∂volume.restrict (E ×ˢ Ioo c d),
      1 ≤ v z ∧ v z ≤ L := by
  obtain ⟨L,hL⟩ := hbound
  have hsubset : E ×ˢ Ioo c d ⊆ D ×ˢ Ioo a b := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hED (subset_closure hx), ⟨lt_trans hac ht.1, lt_trans ht.2 hdb⟩⟩
  refine ⟨L, hL.filter_mono (ae_mono (Measure.restrict_mono hsubset le_rfl))⟩

private theorem cold_HC08_range_on_each_slice {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a b : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (hpath : coldLocalL2Path D a b v)
    {L : ℝ} (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
      1 ≤ v z ∧ v z ≤ L) :
    ∀ t ∈ Ico a b, ∀ᵐ x ∂volume.restrict E,
      1 ≤ v (x,t) ∧ v (x,t) ≤ L :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_l2_path_range_every_slice hE hEb hEc hED hpath hbound

private theorem cold_HC08_local_source_G_memLp {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a b c d : ℝ} {p : PParabolic.Exponent}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hEc : IsCompact (closure E))
    (hED : closure E ⊆ D) (hac : a < c) (hdb : d < b)
    (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo a b) v G) :
    MemLp G p.q (volume.restrict (E ×ˢ Ioo c d)) := by
  let K : Set (PParabolic.Space n × ℝ) := closure E ×ˢ Icc c d
  have hK : IsCompact K := hEc.prod isCompact_Icc
  have hKU : K ⊆ D ×ˢ Ioo a b := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hED hx, ⟨lt_of_lt_of_le hac ht.1, lt_of_le_of_lt ht.2 hdb⟩⟩
  have hQK : E ×ˢ Ioo c d ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
  exact ((hv.memLp_compact (hD.prod isOpen_Ioo) hK hKU).2).mono_measure
    (Measure.restrict_mono hQK le_rfl)

private theorem cold_HC08_cylinder_finite {n : ℕ} {E : Set (PParabolic.Space n)}
    {c d : ℝ} (hEb : Bornology.IsBounded E) :
    IsFiniteMeasure (volume.restrict (E ×ˢ Ioo c d)) := by
  apply isFiniteMeasure_restrict.mpr
  apply (hEb.prod (Metric.isBounded_Ioo c d)).measure_lt_top.ne

private theorem cold_HC08_spatial_finite {n : ℕ} {E : Set (PParabolic.Space n)}
    (hEb : Bornology.IsBounded E) :
    IsFiniteMeasure (volume.restrict E) :=
  isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne

private theorem cold_HC08_positive_clamped_rpow_continuous (alpha : ℝ) :
    Continuous (fun x : ℝ => (max x 1)^alpha) := by
  have hm : Continuous (fun x : ℝ => max x 1) := continuous_id.max continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  have hpos : max x 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  exact (Real.continuousAt_rpow (max x 1, alpha) (Or.inl hpos)).comp₂
    hm.continuousAt continuousAt_const

private theorem cold_HC08_shifted_positive_clamped_rpow_continuous
    (alpha delta : ℝ) (hdelta : 0 ≤ delta) :
    Continuous (fun x : ℝ => (max x 1 + delta)^alpha) := by
  have hm : Continuous (fun x : ℝ => max x 1) :=
    continuous_id.max continuous_const
  have hb : Continuous (fun x : ℝ => max x 1 + delta) :=
    hm.add continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  have hpos : max x 1 + delta ≠ 0 := by
    apply ne_of_gt
    have h1 : 1 ≤ max x 1 := le_max_right _ _
    linarith
  exact (Real.continuousAt_rpow (max x 1 + delta, alpha) (Or.inl hpos)).comp₂
    hb.continuousAt continuousAt_const

private theorem cold_HC08_coefficients_memLp
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) (epsilon delta : ℝ) (he0 : -1 < epsilon)
    (he1 : epsilon < 0) (hp : 2 < p.val) (hdelta : 0 < delta)
    (v phi : α → ℝ) (hv : AEStronglyMeasurable v μ)
    (hphi : AEStronglyMeasurable phi μ) :
    MemLp (fun z => epsilon*(max (v z) 1)^(epsilon-1)*
      (min (max (phi z) 0) 1)^p.val) ∞ μ ∧
    MemLp (fun z => epsilon*(max (v z) 1+delta)^(epsilon-1)*
      (min (max (phi z) 0) 1)^p.val) ∞ μ ∧
    MemLp (fun z => p.val*(max (v z) 1)^epsilon*
      (min (max (phi z) 0) 1)^(p.val-1)) ∞ μ ∧
    MemLp (fun z => p.val*(max (v z) 1+delta)^epsilon*
      (min (max (phi z) 0) 1)^(p.val-1)) ∞ μ := by
  let U : α → ℝ := fun z => max (v z) 1
  let W : α → ℝ := fun z => min (max (phi z) 0) 1
  have hWcont : Continuous (fun x : ℝ => min (max x 0) 1) :=
    (continuous_id.max continuous_const).min continuous_const
  have hUa : AEStronglyMeasurable (fun z => U z^(epsilon-1)) μ :=
    (cold_HC08_positive_clamped_rpow_continuous (epsilon-1)).comp_aestronglyMeasurable hv
  have hUd : AEStronglyMeasurable (fun z => (U z+delta)^(epsilon-1)) μ :=
    Continuous.comp_aestronglyMeasurable
      (cold_HC08_shifted_positive_clamped_rpow_continuous (epsilon-1) delta hdelta.le) hv
  have hUe : AEStronglyMeasurable (fun z => U z^epsilon) μ :=
    (cold_HC08_positive_clamped_rpow_continuous epsilon).comp_aestronglyMeasurable hv
  have hUde : AEStronglyMeasurable (fun z => (U z+delta)^epsilon) μ :=
    Continuous.comp_aestronglyMeasurable
      (cold_HC08_shifted_positive_clamped_rpow_continuous epsilon delta hdelta.le) hv
  have hWp : AEStronglyMeasurable (fun z => W z^p.val) μ := by
    exact ((hWcont.rpow_const (fun _ => Or.inr p.pos.le)).comp_aestronglyMeasurable hphi)
  have hWm : AEStronglyMeasurable (fun z => W z^(p.val-1)) μ := by
    have hpminus : 0 ≤ p.val-1 := by linarith
    exact ((hWcont.rpow_const (fun _ => Or.inr hpminus)).comp_aestronglyMeasurable hphi)
  have hA0sm : AEStronglyMeasurable
      (fun z => epsilon*U z^(epsilon-1)*W z^p.val) μ :=
    (aestronglyMeasurable_const.mul hUa).mul hWp
  have hAdsm : AEStronglyMeasurable
      (fun z => epsilon*(U z+delta)^(epsilon-1)*W z^p.val) μ :=
    (aestronglyMeasurable_const.mul hUd).mul hWp
  have hB0sm : AEStronglyMeasurable
      (fun z => p.val*U z^epsilon*W z^(p.val-1)) μ :=
    (aestronglyMeasurable_const.mul hUe).mul hWm
  have hBdsm : AEStronglyMeasurable
      (fun z => p.val*(U z+delta)^epsilon*W z^(p.val-1)) μ :=
    (aestronglyMeasurable_const.mul hUde).mul hWm
  have hUge (z : α) : 1 ≤ U z := by dsimp [U]; exact le_max_right _ _
  have hWrange (z : α) : 0 ≤ W z ∧ W z ≤ 1 := by
    dsimp [W]
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hneg1 : epsilon-1 ≤ 0 := by linarith
  have hnege : epsilon ≤ 0 := by linarith
  have hpminus : 0 ≤ p.val-1 := by linarith
  have hbA0 (z : α) : ‖epsilon*U z^(epsilon-1)*W z^p.val‖ ≤ |epsilon| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hUge z]) _),
      abs_of_nonneg (Real.rpow_nonneg (hWrange z).1 _)]
    have hu := Real.rpow_le_one_of_one_le_of_nonpos (hUge z) hneg1
    have hw := Real.rpow_le_one (hWrange z).1 (hWrange z).2 p.pos.le
    calc
      (|epsilon|) *U z^(epsilon-1)*W z^p.val ≤ (|epsilon|) * 1 * 1 := by
        gcongr
      _ = |epsilon| := by ring
  have hbAd (z : α) : ‖epsilon*(U z+delta)^(epsilon-1)*W z^p.val‖ ≤ |epsilon| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hUge z, hdelta]) _),
      abs_of_nonneg (Real.rpow_nonneg (hWrange z).1 _)]
    have hu : 1 ≤ U z+delta := by linarith [hUge z, hdelta]
    have huPow := Real.rpow_le_one_of_one_le_of_nonpos hu hneg1
    have hw := Real.rpow_le_one (hWrange z).1 (hWrange z).2 p.pos.le
    calc
      (|epsilon|) *(U z+delta)^(epsilon-1)*W z^p.val ≤ (|epsilon|) * 1 * 1 := by
        gcongr
      _ = |epsilon| := by ring
  have hbB0 (z : α) : ‖p.val*U z^epsilon*W z^(p.val-1)‖ ≤ p.val := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg
      (by linarith [hUge z]) _), abs_of_nonneg (Real.rpow_nonneg (hWrange z).1 _)]
    have hu := Real.rpow_le_one_of_one_le_of_nonpos (hUge z) hnege
    have hw := Real.rpow_le_one (hWrange z).1 (hWrange z).2 hpminus
    have hpabs : |p.val| = p.val := abs_of_pos p.pos
    rw [hpabs]
    calc
      p.val*U z^epsilon*W z^(p.val-1) ≤ p.val * 1 * 1 := by gcongr
      _ = p.val := by ring
  have hbBd (z : α) : ‖p.val*(U z+delta)^epsilon*W z^(p.val-1)‖ ≤ p.val := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg
      (by linarith [hUge z, hdelta]) _), abs_of_nonneg (Real.rpow_nonneg (hWrange z).1 _)]
    have hu : 1 ≤ U z+delta := by linarith [hUge z, hdelta]
    have huPow := Real.rpow_le_one_of_one_le_of_nonpos hu hnege
    have hw := Real.rpow_le_one (hWrange z).1 (hWrange z).2 hpminus
    have hpabs : |p.val| = p.val := abs_of_pos p.pos
    rw [hpabs]
    calc
      p.val*(U z+delta)^epsilon*W z^(p.val-1) ≤ p.val * 1 * 1 := by gcongr
      _ = p.val := by ring
  have hA0 : MemLp (fun z => epsilon*U z^(epsilon-1)*W z^p.val) ∞ μ :=
    memLp_top_of_bound hA0sm |epsilon| (ae_of_all _ hbA0)
  have hAd : MemLp (fun z => epsilon*(U z+delta)^(epsilon-1)*W z^p.val) ∞ μ :=
    memLp_top_of_bound hAdsm |epsilon| (ae_of_all _ hbAd)
  have hB0 : MemLp (fun z => p.val*U z^epsilon*W z^(p.val-1)) ∞ μ :=
    memLp_top_of_bound hB0sm p.val (ae_of_all _ hbB0)
  have hBd : MemLp (fun z => p.val*(U z+delta)^epsilon*W z^(p.val-1)) ∞ μ :=
    memLp_top_of_bound hBdsm p.val (ae_of_all _ hbBd)
  exact ⟨by simpa only [U,W] using hA0, by simpa only [U,W] using hAd,
    by simpa only [U,W] using hB0, by simpa only [U,W] using hBd⟩

private theorem cold_HC08_clamped_coefficient_bounds
    {α : Type*} (p : PParabolic.Exponent) (epsilon delta : ℝ) (he0 : -1 < epsilon)
    (he1 : epsilon < 0) (hp : 2 < p.val) (hdelta : 0 < delta)
    (v phi : α → ℝ) :
    ∀ z,
      |epsilon*(max (v z) 1)^(epsilon-1)*(min (max (phi z) 0) 1)^p.val| ≤ |epsilon| ∧
      |epsilon*(max (v z) 1+delta)^(epsilon-1)*(min (max (phi z) 0) 1)^p.val| ≤ |epsilon| ∧
      |p.val*(max (v z) 1)^epsilon*(min (max (phi z) 0) 1)^(p.val-1)| ≤ p.val ∧
      |p.val*(max (v z) 1+delta)^epsilon*(min (max (phi z) 0) 1)^(p.val-1)| ≤ p.val := by
  intro z
  let U := max (v z) 1
  let W := min (max (phi z) 0) 1
  have hU : 1 ≤ U := by dsimp [U]; exact le_max_right _ _
  have hW : 0 ≤ W ∧ W ≤ 1 := by
    dsimp [W]
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have heps1 : epsilon-1 ≤ 0 := by linarith
  have heps : epsilon ≤ 0 := by linarith
  have hpminus : 0 ≤ p.val-1 := by linarith
  have hUδ : 1 ≤ U+delta := by linarith
  have hU1 : 0 ≤ U^(epsilon-1) := Real.rpow_nonneg (by linarith) _
  have hUδ1 : 0 ≤ (U+delta)^(epsilon-1) := Real.rpow_nonneg (by linarith) _
  have hUe : 0 ≤ U^epsilon := Real.rpow_nonneg (by linarith) _
  have hUδe : 0 ≤ (U+delta)^epsilon := Real.rpow_nonneg (by linarith) _
  have hWp : 0 ≤ W^p.val := Real.rpow_nonneg hW.1 _
  have hWm : 0 ≤ W^(p.val-1) := Real.rpow_nonneg hW.1 _
  have hU1le := Real.rpow_le_one_of_one_le_of_nonpos hU heps1
  have hUδ1le := Real.rpow_le_one_of_one_le_of_nonpos hUδ heps1
  have hUele := Real.rpow_le_one_of_one_le_of_nonpos hU heps
  have hUδele := Real.rpow_le_one_of_one_le_of_nonpos hUδ heps
  have hWple := Real.rpow_le_one hW.1 hW.2 p.pos.le
  have hWmle := Real.rpow_le_one hW.1 hW.2 hpminus
  have h1 : |epsilon*U^(epsilon-1)*W^p.val| ≤ |epsilon| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hU1, abs_of_nonneg hWp]
    calc
      (|epsilon|) *U^(epsilon-1)*W^p.val ≤ (|epsilon|) *1*1 := by gcongr
      _ = |epsilon| := by ring
  have h2 : |epsilon*(U+delta)^(epsilon-1)*W^p.val| ≤ |epsilon| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hUδ1, abs_of_nonneg hWp]
    calc
      (|epsilon|) *(U+delta)^(epsilon-1)*W^p.val ≤ (|epsilon|) *1*1 := by gcongr
      _ = |epsilon| := by ring
  have h3 : |p.val*U^epsilon*W^(p.val-1)| ≤ p.val := by
    rw [abs_mul, abs_mul, abs_of_nonneg hUe, abs_of_nonneg hWm,
      abs_of_pos p.pos]
    calc
      p.val*U^epsilon*W^(p.val-1) ≤ p.val*1*1 := by gcongr
      _ = p.val := by ring
  have h4 : |p.val*(U+delta)^epsilon*W^(p.val-1)| ≤ p.val := by
    rw [abs_mul, abs_mul, abs_of_nonneg hUδe, abs_of_nonneg hWm,
      abs_of_pos p.pos]
    calc
      p.val*(U+delta)^epsilon*W^(p.val-1) ≤ p.val*1*1 := by gcongr
      _ = p.val := by ring
  exact ⟨by simpa only [U,W] using h1, by simpa only [U,W] using h2,
    by simpa only [U,W] using h3, by simpa only [U,W] using h4⟩

private theorem cold_HC08_clamp_power {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {a b : ℝ} {phi : PParabolic.Space n × ℝ → ℝ} {L : ℝ≥0}
    (hphi : LipschitzWith L phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1) :
    ∃ (q : PParabolic.Space n × ℝ → ℝ) (C : ℝ≥0), LipschitzWith C q ∧
      (∀ z, 0 ≤ q z ∧ q z ≤ 1) ∧
      ∀ x ∈ D, ∀ t ∈ Icc a b, q (x,t) = (phi (x,t))^p.val := by
  let zeta : PParabolic.Space n × ℝ → ℝ := fun z => min (max (phi z) 0) 1
  have hzeta : LipschitzWith L zeta := (hphi.max_const 0).min_const 1
  have hzeta01 (z : PParabolic.Space n × ℝ) : 0 ≤ zeta z ∧ zeta z ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  refine ⟨fun z => (zeta z)^p.val, Real.toNNReal p.val*L,
    PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_source_cutoff_power hzeta hzeta01 p.one_lt.le, ?_, ?_⟩
  · intro z
    exact ⟨Real.rpow_nonneg (hzeta01 z).1 _,
      Real.rpow_le_one (hzeta01 z).1 (hzeta01 z).2 p.pos.le⟩
  · intro x hx t ht
    dsimp only [zeta]
    obtain ⟨hlo,hhi⟩ := hphi01 (x,t) ⟨hx,ht⟩
    rw [max_eq_left hlo,min_eq_left hhi]

private theorem cold_HC08_strip_derivatives_eq_on_open {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b : ℝ} {q f : PParabolic.Space n × ℝ → ℝ} (hD : IsOpen D)
    (he : ∀ x ∈ D, ∀ t ∈ Icc a b, q (x,t) = f (x,t))
    (z : PParabolic.Space n × ℝ) (hzx : z.1 ∈ D) (hzt : z.2 ∈ Ioo a b) :
    q z = f z ∧ PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
  have hnear : q =ᶠ[𝓝 z] f := by
    filter_upwards [(hD.prod isOpen_Ioo).mem_nhds
      (show z ∈ D ×ˢ Ioo a b from ⟨hzx,hzt⟩)] with y hy
    exact he y.1 hy.1 y.2 ⟨hy.2.1.le,hy.2.2.le⟩
  refine ⟨he z.1 hzx z.2 ⟨hzt.1.le,hzt.2.le⟩, ?_, ?_⟩
  · apply PiLp.ext
    intro i
    change fderiv ℝ q z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [hnear.fderiv_eq]
  · exact congrArg (fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => A (0,1)) hnear.fderiv_eq

private theorem cold_HC08_primitive_scalar_limit (epsilon r : ℝ)
    (he0 : -1 < epsilon) (he1 : epsilon < 0) (hr : 0 < r) :
    Tendsto (fun delta => coldPowerPrimitive epsilon delta r)
      (𝓝[>] (0:ℝ)) (𝓝 (r^(1+epsilon)/(1+epsilon))) := by
  have hq : 0 < 1 + epsilon := by linarith
  have hδ : Tendsto (fun delta : ℝ => delta) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hplus : Tendsto (fun delta : ℝ => r+delta) (𝓝[>] (0:ℝ)) (𝓝 r) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδ
  have hfirst : Tendsto (fun delta : ℝ => (r+delta)^(1+epsilon))
      (𝓝[>] (0:ℝ)) (𝓝 (r^(1+epsilon))) :=
    (Real.continuousAt_rpow_const r (1+epsilon) (Or.inr hq.le)).tendsto.comp hplus
  have hsecond : Tendsto (fun delta : ℝ => delta^(1+epsilon))
      (𝓝[>] (0:ℝ)) (𝓝 (0^(1+epsilon))) :=
    (Real.continuousAt_rpow_const 0 (1+epsilon) (Or.inr hq.le)).tendsto.comp hδ
  have hnum := hfirst.sub hsecond
  have hquot : Tendsto (fun delta : ℝ =>
      ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon))
      (𝓝[>] (0:ℝ)) (𝓝 (r^(1+epsilon)/(1+epsilon))) := by
    have hh := hnum.div_const (1+epsilon)
    simpa only [Real.zero_rpow (ne_of_gt hq), sub_zero] using hh
  have heq : (fun delta => coldPowerPrimitive epsilon delta r) =ᶠ[𝓝[>] (0:ℝ)]
      (fun delta => ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon)) := by
    filter_upwards [self_mem_nhdsWithin] with delta hdelta
    have hprof := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_regularized_test_profile epsilon delta he0 he1 hdelta
    have hformula : coldPowerPrimitive epsilon delta r =
      ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon) :=
    hprof.2.2.2.2.2.2.2 r (le_of_lt hr)
    exact hformula
  exact Tendsto.congr' heq.symm hquot

private theorem cold_HC08_primitive_bound (epsilon L r delta : ℝ)
    (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hr : 1 ≤ r) (hrL : r ≤ L) :
    |coldPowerPrimitive epsilon delta r| ≤ (L+1)^(1+epsilon)/(1+epsilon) := by
  have hq : 0 < 1 + epsilon := by linarith
  have hbase : 0 ≤ delta := hdelta.le
  have hlebase : delta ≤ r+delta := by linarith
  have hbasepos : 0 ≤ r+delta := by linarith
  have htop : r+delta ≤ L+1 := by linarith
  have hpowlow : delta^(1+epsilon) ≤ (r+delta)^(1+epsilon) :=
    Real.rpow_le_rpow hbase hlebase hq.le
  have hpowhi : (r+delta)^(1+epsilon) ≤ (L+1)^(1+epsilon) :=
    Real.rpow_le_rpow hbasepos htop hq.le
  have hprof := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_regularized_test_profile epsilon delta he0 he1 hdelta
  have hformula : coldPowerPrimitive epsilon delta r =
      ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon) :=
    hprof.2.2.2.2.2.2.2 r (le_trans (by norm_num) hr)
  rw [show coldPowerPrimitive epsilon delta r =
      ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon) by
        exact hformula]
  have hdeltaPow : 0 ≤ delta^(1+epsilon) := Real.rpow_nonneg hdelta.le _
  rw [abs_of_nonneg]
  · calc
      ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon)
          ≤ (r+delta)^(1+epsilon)/(1+epsilon) :=
            div_le_div_of_nonneg_right (sub_le_self _ hdeltaPow) hq.le
      _ ≤ (L+1)^(1+epsilon)/(1+epsilon) :=
        div_le_div_of_nonneg_right hpowhi hq.le
  · exact div_nonneg (sub_nonneg.mpr hpowlow) hq.le

private theorem cold_HC08_weighted_primitive_integral_limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (epsilon L : ℝ) (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (v w : α → ℝ) (hw : Integrable w μ)
    (hvRange : ∀ᵐ x ∂μ, 1 ≤ v x ∧ v x ≤ L)
    (hMeas : ∀ᶠ delta in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (fun x => coldPowerPrimitive epsilon delta (v x)*w x) μ) :
    Tendsto (fun delta => ∫ x,
      coldPowerPrimitive epsilon delta (v x)*w x ∂μ)
      (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, v x^(1+epsilon)/(1+epsilon)*w x ∂μ)) := by
  let L' := max L 1
  let C : ℝ := (L'+1)^(1+epsilon)/(1+epsilon)
  have hL' : 1 ≤ L' := le_max_right _ _
  have hδsmall : ∀ᶠ delta in 𝓝[>] (0:ℝ), delta ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))
        (fun delta hdelta => hdelta.le))
  have hbound : ∀ᶠ delta in 𝓝[>] (0:ℝ), ∀ᵐ x ∂μ,
      ‖coldPowerPrimitive epsilon delta (v x)*w x‖ ≤ C*‖w x‖ := by
    filter_upwards [self_mem_nhdsWithin, hδsmall] with delta hdeltaPos hdelta
    filter_upwards [hvRange] with x hx
    have hrL' : v x ≤ L' := hx.2.trans (le_max_left _ _)
    have hprim := cold_HC08_primitive_bound epsilon L' (v x) delta
      he0 he1 hdeltaPos hdelta hx.1 hrL'
    have hprim' : |coldPowerPrimitive epsilon delta (v x)| ≤ C := by
      simpa only [C] using hprim
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hprim' (abs_nonneg _)
  have hboundInt : Integrable (fun x => C*‖w x‖) μ :=
    hw.norm.const_mul C
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun delta =>
      coldPowerPrimitive epsilon delta (v x)*w x) (𝓝[>] (0:ℝ))
      (𝓝 (v x^(1+epsilon)/(1+epsilon)*w x)) := by
    filter_upwards [hvRange] with x hx
    have hs := cold_HC08_primitive_scalar_limit epsilon (v x) he0 he1
      (lt_of_lt_of_le zero_lt_one hx.1)
    exact hs.mul_const (w x)
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x => C*‖w x‖) hMeas hbound hboundInt hlim

private theorem cold_HC08_dominated_lp_limit {α X ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup X] {μ : Measure α} {l : Filter ι}
    [l.IsCountablyGenerated] (p : PParabolic.Exponent) {F : ι → α → X} {f : α → X} {B : α → ℝ}
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ)
    (hf : AEStronglyMeasurable f μ) (hBmem : MemLp B p.q μ)
    (hBnonneg : ∀ x, 0 ≤ B x)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x-f x‖ ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => eLpNorm (fun x => F i x-f x) p.q μ) l (𝓝 0) := by
  have hp0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hpTop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  let bound : α → ℝ≥0∞ := fun x => ‖B x‖ₑ ^ p.val
  have hboundInt : ∫⁻ x, bound x ∂μ ≠ ∞ := by
    apply ne_of_lt
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpTop hBmem.eLpNorm_lt_top
    simpa only [bound, p.q_toReal] using h
  have hpowMeas : ∀ᶠ i in l,
      AEMeasurable (fun x => ‖F i x-f x‖ₑ ^ p.val) μ := by
    filter_upwards [hF] with i hi
    exact (ENNReal.continuous_rpow_const (y := p.val)).measurable.comp_aemeasurable
      ((hi.sub hf).enorm)
  have hpowBound : ∀ᶠ i in l, ∀ᵐ x ∂μ,
      ‖F i x-f x‖ₑ ^ p.val ≤ bound x := by
    filter_upwards [hbound] with i hi
    filter_upwards [hi] with x hx
    calc
      ‖F i x-f x‖ₑ ^ p.val = ENNReal.ofReal ‖F i x-f x‖ ^ p.val := by
        exact congrArg (fun y : ℝ≥0∞ => y ^ p.val) (ofReal_norm (F i x-f x)).symm
      _ ≤ ENNReal.ofReal (B x) ^ p.val :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) p.pos.le
      _ = ‖B x‖ₑ ^ p.val := by
        exact congrArg (fun y : ℝ≥0∞ => y ^ p.val)
          (Real.enorm_of_nonneg (hBnonneg x)).symm
  have hpowLim : ∀ᵐ x ∂μ,
      Tendsto (fun i => ‖F i x-f x‖ₑ ^ p.val) l (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have hnorm : Tendsto (fun i => ‖F i x-f x‖) l (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hx
      simpa only [sub_self] using hx
    have hof : Tendsto (fun i => ENNReal.ofReal ‖F i x-f x‖) l (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    have heq : (fun i => ENNReal.ofReal ‖F i x-f x‖) =
        (fun i => ‖F i x-f x‖ₑ) := funext fun i => ofReal_norm _
    rw [heq] at hof
    have hrpow := (ENNReal.continuous_rpow_const (y := p.val)).tendsto 0 |>.comp hof
    change Tendsto (fun i => ‖F i x-f x‖ₑ ^ p.val) l (𝓝 (0 ^ p.val)) at hrpow
    simpa only [ENNReal.zero_rpow_of_pos p.pos] using hrpow
  have hlin : Tendsto (fun i => ∫⁻ x, ‖F i x-f x‖ₑ ^ p.val ∂μ) l (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence' bound hpowMeas hpowBound
        hboundInt hpowLim
  have hroot : Tendsto (fun i =>
      (∫⁻ x, ‖F i x-f x‖ₑ ^ p.val ∂μ)^(1/p.val)) l (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := 1/p.val)).tendsto 0 |>.comp hlin
    change Tendsto (fun i =>
      (∫⁻ x, ‖F i x-f x‖ₑ ^ p.val ∂μ)^(1/p.val)) l
      (𝓝 ((0 : ℝ≥0∞)^(1/p.val))) at h
    simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] using h
  have hnorm (i : ι) : eLpNorm (fun x => F i x-f x) p.q μ =
      (∫⁻ x, ‖F i x-f x‖ₑ ^ p.val ∂μ)^(1/p.val) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop, p.q_toReal]
  simpa only [hnorm] using hroot

end Wiener.LocalEnergy.Degenerate
