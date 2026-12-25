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
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_shifted_negative_power_extension (epsilon delta : ℝ)
    (he0 : -1 < epsilon) (he1 : epsilon < 0) (hd : 0 < delta) :
    ∃ (T : ℝ → ℝ) (A : ℝ), ContDiff ℝ 1 T ∧ 0 ≤ A ∧
      (∀ r, |deriv T r| ≤ A) ∧
      ∀ r : ℝ, 1 ≤ r → T r = (r+delta)^epsilon ∧
        deriv T r = epsilon*(r+delta)^(epsilon-1) := by
  obtain ⟨_,N,A,_,hN,_,_,hA0,hA,_,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reflected_power_extension epsilon he0 he1
  let T : ℝ → ℝ := fun r => N (1-r-delta)
  have hT : ContDiff ℝ 1 T := hN.comp ((contDiff_const.sub contDiff_id).sub contDiff_const)
  have hTd (r : ℝ) : HasDerivAt T (-deriv N (1-r-delta)) r := by
    have ha : HasDerivAt (fun s : ℝ => 1-s-delta) (-1) r := by
      convert! (((hasDerivAt_const r 1).sub (hasDerivAt_id r)).sub_const delta) using 1
      norm_num
    convert! ((hN.differentiable (by norm_num) (1-r-delta)).hasDerivAt.comp r ha) using 1
    ring
  refine ⟨T,A,hT,hA0,?_,?_⟩
  · intro r
    rw [(hTd r).deriv,abs_neg]
    exact hA _
  · intro r hr
    have hx : 1-r-delta ≤ 0 := by linarith only [hr,hd]
    obtain ⟨_,hNr,hNdr⟩ := hagree (1-r-delta) hx
    have heq : 1-(1-r-delta) = r+delta := by ring
    rw [heq] at hNr hNdr
    refine ⟨hNr,?_⟩
    rw [(hTd r).deriv,hNdr]
    ring

private theorem tendsto_deriv_smul_filter
    {α X ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] (p : PParabolic.Exponent)
    {us : ι → α → ℝ} {u : α → ℝ} {gs : ι → α → X} {g : α → X}
    (hus : ∀ i, AEStronglyMeasurable (us i) μ) (hu : AEStronglyMeasurable u μ)
    (hgs : ∀ i, MemLp (gs i) p.q μ) (hg : MemLp g p.q μ)
    (htu : Tendsto (fun i => eLpNorm (fun x => us i x-u x) p.q μ) l (𝓝 0))
    (htg : Tendsto (fun i => eLpNorm (fun x => gs i x-g x) p.q μ) l (𝓝 0))
    {T : ℝ → ℝ} (hT : ContDiff ℝ 1 T) {A : ℝ}
    (hA : ∀ r, |deriv T r| ≤ A) :
    Tendsto (fun i => eLpNorm
      (fun x => deriv T (us i x) • gs i x-deriv T (u x) • g x) p.q μ) l (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro s hs
  exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p (fun k => hus (s k)) hu
    (fun k => hgs (s k)) hg (htu.comp hs) (htg.comp hs) hT hA

private theorem tendsto_eLpNorm_of_bound
    {α X Y ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {μ : Measure α} {r : ℝ≥0∞} {l : Filter ι}
    {f : ι → α → X} {g : ι → α → Y} {C : ℝ}
    (hg : Tendsto (fun i => eLpNorm (g i) r μ) l (𝓝 0))
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C*‖g i x‖)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    Tendsto (fun i => eLpNorm (f i) r μ) l (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hg
    (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ht) (fun _ => zero_le)
  exact fun i => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf i) (hb i) r

private theorem tendsto_integral_dual_mul
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    (p : PParabolic.Exponent) {F V : α → ℝ} {Fs Vs : ι → α → ℝ}
    (hF : MemLp F p.dual.q μ) (hV : MemLp V p.q μ)
    (hFs : ∀ i, MemLp (Fs i) p.dual.q μ) (hVs : ∀ i, MemLp (Vs i) p.q μ)
    (htF : Tendsto (fun i => eLpNorm (fun x => Fs i x-F x) p.dual.q μ) l (𝓝 0))
    (htV : Tendsto (fun i => eLpNorm (fun x => Vs i x-V x) p.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, Fs i x*Vs i x ∂μ) l (𝓝 (∫ x, F x*V x ∂μ)) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
  have htF' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Fs hFs F hF).2 htF
  have htV' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Vs hVs V hV).2 htV
  have ht := P.continuous₂.tendsto (hF.toLp F,hV.toLp V) |>.comp
    (htF'.prodMk_nhds htV')
  have heq (f g : α → ℝ) (hf : MemLp f p.dual.q μ) (hg : MemLp g p.q μ) :
      P (hf.toLp f) (hg.toLp g) = ∫ x, f x*g x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hfx hgx
    change hf.toLp f x * hg.toLp g x = _
    rw [hfx,hgx]
  simpa only [Function.comp_def,Function.uncurry_apply_pair,heq] using ht

private theorem lipschitz_spatial_gradient_data {n : ℕ}
    {phi : PParabolic.Space n × ℝ → ℝ} {L : ℝ≥0} (hphi : LipschitzWith L phi)
    (μ : Measure (PParabolic.Space n × ℝ)) :
    MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) ∞ μ ∧
    ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ (n : ℝ)*(L : ℝ) := by
  have hcoord (z : PParabolic.Space n × ℝ) (i : Fin n) :
      ‖fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i,0)‖ ≤ (L : ℝ) := by
    have hdir : ‖(PParabolic.FunctionSpaces.Internal.basisVec i,(0 : ℝ))‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec,Pi.norm_single]
    calc
      _ ≤ ‖fderiv ℝ phi z‖*‖(PParabolic.FunctionSpaces.Internal.basisVec i,(0 : ℝ))‖ :=
        (fderiv ℝ phi z).le_opNorm _
      _ ≤ (L : ℝ)*1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hphi)
        hdir (norm_nonneg _) L.coe_nonneg
      _ = (L : ℝ) := mul_one _
  refine ⟨?_,?_⟩
  · apply MemLp.of_eval_piLp
    intro i
    exact memLp_top_of_bound
      (measurable_fderiv_apply_const ℝ phi (PParabolic.FunctionSpaces.Internal.basisVec i,0)).aestronglyMeasurable
      (L : ℝ) (Eventually.of_forall fun z => hcoord z i)
  · intro z
    calc
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤
          ∑ i : Fin n, |fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i,0)| := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
      _ ≤ ∑ _i : Fin n, (L : ℝ) := Finset.sum_le_sum fun i _ => by
        simpa only [Real.norm_eq_abs] using hcoord z i
      _ = (n : ℝ)*(L : ℝ) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Wiener.LocalEnergy.Degenerate
