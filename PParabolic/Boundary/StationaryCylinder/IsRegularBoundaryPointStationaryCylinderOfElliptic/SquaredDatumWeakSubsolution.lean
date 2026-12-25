/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Elliptic.Explicit.SquaredRadialFlux

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumFluxDivergence
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredRadialDatum
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierE

set_option linter.style.haveILetI false in
private theorem c_te_e2a_radial_subsolution_tendsto_integral_bilin
    {α E Q : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {μ : Measure α} (p : PParabolic.Exponent)
    (B : E →L[ℝ] Q →L[ℝ] ℝ)
    (f : α → E) (hf : MemLp f (ENNReal.ofReal p.conjugate) μ)
    (g : α → Q) (hg : MemLp g p.q μ)
    (gs : ℕ → α → Q) (hgs : ∀ k, MemLp (gs k) p.q μ)
    (ht : Tendsto (fun k => eLpNorm (fun x => gs k x - g x) p.q μ)
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, B (f x) (gs k x) ∂μ) atTop
      (𝓝 (∫ x, B (f x) (g x) ∂μ)) := by
  letI c_te_e2a_radial_subsolution_holderConjugate :
      ENNReal.HolderConjugate (ENNReal.ofReal p.conjugate) p.q :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal.symm
  letI c_te_e2a_radial_subsolution_holderFact :
      Fact (1 ≤ ENNReal.ofReal p.conjugate) :=
    ⟨ENNReal.one_le_ofReal.mpr
      (Real.HolderConjugate.conjExponent p.one_lt).symm.lt.le⟩
  let P := B.lpPairing μ (ENNReal.ofReal p.conjugate) p.q
  have hclass := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gs hgs g hg).2 ht
  have hlim := ((P (hf.toLp f)).continuous.tendsto (hg.toLp g)).comp hclass
  have he (v : α → Q) (hv : MemLp v p.q μ) :
      P (hf.toLp f) (hv.toLp v) = ∫ x, B (f x) (v x) ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  simpa only [Function.comp_def, he] using hlim

private theorem c_te_e2a_radial_subsolution_divergence_continuous
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    Continuous (te_e2a_fluxDivergence (n := n) p) := by
  have hlength : Continuous (PParabolic.spatialLength : Space n → ℝ) := by
    have heq : PParabolic.spatialLength = fun x : Space n =>
        ‖PParabolic.HilbertVec.ofVecL n x‖ := by
      funext x
      exact PParabolic.Analysis.spatialLength_eq_norm x
    rw [heq]
    exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hexp : 0 ≤ p.val - 2 := le_of_lt (sub_pos.mpr hp)
  have hpow : Continuous
      (fun x : Space n => PParabolic.spatialLength x ^ (p.val - 2)) :=
    (Real.continuous_rpow_const hexp).comp hlength
  have hformula : te_e2a_fluxDivergence (n := n) p =
      fun x => 2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
        PParabolic.spatialLength x ^ (p.val - 2) := by
    funext x
    exact (te_e2a_radial_flux hn p hp).1 x
  rw [hformula]
  exact continuous_const.mul hpow

set_option linter.style.haveILetI false in
private theorem c_te_e2a_radial_subsolution_divergence_memLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    MemLp (te_e2a_fluxDivergence (n := n) p)
      (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  letI c_te_e2a_radial_subsolution_divergence_finiteMeasure : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hcont := c_te_e2a_radial_subsolution_divergence_continuous hn p hp
  have hcompact : IsCompact (closure D) := hDb.isCompact_closure
  have himage : IsCompact
      (te_e2a_fluxDivergence (n := n) p '' closure D) := hcompact.image hcont
  obtain ⟨C, hC⟩ := himage.isBounded.subset_closedBall (0 : ℝ)
  have hbound : ∀ᵐ x ∂μ,
      te_e2a_fluxDivergence p x ∈ Set.Icc (-C) C := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hximage : te_e2a_fluxDivergence p x ∈
        Metric.closedBall (0 : ℝ) C :=
      hC ⟨x, subset_closure hx, rfl⟩
    have habs : |te_e2a_fluxDivergence p x| ≤ C := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hximage
    exact abs_le.mp habs
  have hsm : AEStronglyMeasurable
      (te_e2a_fluxDivergence (n := n) p) μ := hcont.aestronglyMeasurable.restrict
  exact MeasureTheory.memLp_of_bounded hbound hsm (ENNReal.ofReal p.conjugate)

set_option linter.style.haveILetI false in
private theorem c_te_e2a_radial_subsolution_signed {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (φ : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∫ x, inner ℝ (te_e2a_flux p x)
        (PParabolic.HilbertVec.ofVec (φ.grad x))
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, te_e2a_fluxDivergence p x * φ.toFun x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  letI c_te_e2a_radial_subsolution_test_finiteMeasure : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨_, _, _, _, _, hdatum⟩ := te_e2a_datum (n := n)
  obtain ⟨g, _, hg⟩ := hdatum p D hD hDb
  have hgLp : MemLp (fun x => PParabolic.HilbertVec.ofVec (g.grad x)) p.q μ :=
    MemLp.of_eval_piLp g.gradMemLp
  have hdatumSm : AEStronglyMeasurable
      (fun x => (2 : ℝ) • PParabolic.HilbertVec.ofVec x) μ :=
    hgLp.aestronglyMeasurable.congr (ae_of_all μ fun x => hg x)
  have hgradDatumLp : MemLp
      (fun x => (2 : ℝ) • PParabolic.HilbertVec.ofVec x) p.q μ :=
    hgLp.congr_norm hdatumSm
      (ae_of_all μ fun x => congrArg norm (hg x))
  have hfluxLp : MemLp (fun x => te_e2a_flux p x)
      (ENNReal.ofReal p.conjugate) μ :=
    PParabolic.Equation.Internal.memLp_pFlux p hgradDatumLp
  have hφgradLp : MemLp
      (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) p.q μ :=
    MemLp.of_eval_piLp φ.gradMemLp
  have happGradLp (k : ℕ) : MemLp
      (PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k)) p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
      (φ.approx_smooth k) (φ.approx_hasCompactSupport k)
  have hgradCoord (i : Fin n) : Tendsto
      (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k) x i -
          PParabolic.HilbertVec.ofVec (φ.grad x) i) p.q μ)
      atTop (𝓝 0) := by
    simpa only [PParabolic.FunctionSpaces.smoothSpatialGradient,
      PParabolic.HilbertVec.ofVec, PiLp.toLp_apply] using φ.tendsto_approx_grad i
  have hgradConv : Tendsto
      (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k) x -
          PParabolic.HilbertVec.ofVec (φ.grad x)) p.q μ)
      atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => (happGradLp k).sub hφgradLp |>.aestronglyMeasurable) hgradCoord
  have hfluxLimit := c_te_e2a_radial_subsolution_tendsto_integral_bilin p
    (innerSL ℝ) (fun x => te_e2a_flux p x) hfluxLp
    (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) hφgradLp
    (fun k => PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k))
    happGradLp hgradConv
  have hdivLp := c_te_e2a_radial_subsolution_divergence_memLp hn p hp hD hDb
  letI c_te_e2a_radial_subsolution_holderTriple :
      ENNReal.HolderTriple (ENNReal.ofReal p.conjugate) p.q 1 :=
    p.real_holder_conjugate.symm.ennrealOfReal
  have happValLp (k : ℕ) : MemLp (φ.approx k) p.q μ :=
    ((φ.approx_smooth k).continuous.memLp_of_hasCompactSupport
      (φ.approx_hasCompactSupport k)).restrict D
  have hvalueLimit := c_te_e2a_radial_subsolution_tendsto_integral_bilin p
    (ContinuousLinearMap.mul ℝ ℝ)
    (te_e2a_fluxDivergence p) hdivLp
    φ.toFun φ.memLp (fun k => φ.approx k) happValLp φ.tendsto_approx
  have hvalueLimit' : Tendsto
      (fun k => ∫ x, te_e2a_fluxDivergence p x * φ.approx k x ∂μ)
      atTop (𝓝 (∫ x, te_e2a_fluxDivergence p x * φ.toFun x ∂μ)) := by
    simpa only [ContinuousLinearMap.mul_apply', one_mul] using hvalueLimit
  have hsource (k : ℕ) := te_e2a_flux_green_identity p hp D hD
    (φ.approx k) (φ.approx_smooth k) (φ.approx_hasCompactSupport k)
    (φ.approx_support_subset k)
  have hleftLimit : Tendsto
      (fun k => ∫ x, inner ℝ (te_e2a_flux p x)
        (PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k) x) ∂μ)
      atTop (𝓝 (∫ x, inner ℝ (te_e2a_flux p x)
        (PParabolic.HilbertVec.ofVec (φ.grad x)) ∂μ)) := by
    apply hfluxLimit.congr
    intro k
    apply integral_congr_ae
    filter_upwards [] with x
    exact innerSL_apply_apply ℝ _ _
  have hsigned : (∫ x, inner ℝ (te_e2a_flux p x)
      (PParabolic.HilbertVec.ofVec (φ.grad x)) ∂μ) =
      -(∫ x, te_e2a_fluxDivergence p x * φ.toFun x ∂μ) := by
    apply tendsto_nhds_unique
      (Tendsto.congr' (Eventually.of_forall fun k => hsource k) hleftLimit)
      hvalueLimit'.neg
  exact hsigned

/-- The signed distributional identity
for the squared datum holds for every zero-trace Sobolev test, and every
nonnegative such test gives the weak subsolution inequality. -/
theorem te_e2a_radial_subsolution {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x, inner ℝ (te_e2a_flux p x)
          (PParabolic.HilbertVec.ofVec (φ.grad x))
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, te_e2a_fluxDivergence p x * φ.toFun x
          ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      0 ≤ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ.toFun →
      (∫ x, inner ℝ (te_e2a_flux p x)
          (PParabolic.HilbertVec.ofVec (φ.grad x))
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0) := @PParabolic.Elliptic.squared_radial_datum_weak_subsolution n hn p hp D hD hDb


end PParabolic.Internal.TierE
end
