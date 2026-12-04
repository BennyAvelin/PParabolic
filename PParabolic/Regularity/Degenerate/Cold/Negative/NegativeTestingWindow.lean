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
import all PParabolic.Regularity.Degenerate.Cold.NegativeMixedFlux
import all PParabolic.Regularity.Degenerate.Cold.NegativeAveragedTest
import all PParabolic.Regularity.Degenerate.Cold.NegativePrimitiveLimit
import all PParabolic.Regularity.Degenerate.Cold.NegativeTruncationRemoval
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

private theorem cold_HC09_compact_support_neighborhood {n : ℕ}
    {K D : Set (PParabolic.Space n)} (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D) :
    ∃ E : Set (PParabolic.Space n), IsOpen E ∧ Bornology.IsBounded E ∧
      IsCompact (closure E) ∧ K ⊆ E ∧ closure E ⊆ D := by
  obtain ⟨V, hV, hKV, hVcompact⟩ :=
    exists_isOpen_superset_and_isCompact_closure hK
  have hDnhds : D ∈ 𝓝ˢ K := hD.mem_nhdsSet.mpr hKD
  obtain ⟨U, hU, hKU, hUclD⟩ := hK.exists_isOpen_closure_subset hDnhds
  let E : Set (PParabolic.Space n) := U ∩ V
  have hE : IsOpen E := hU.inter hV
  have hEcompact : IsCompact (closure E) :=
    hVcompact.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  refine ⟨E, hE, hEcompact.isBounded.subset subset_closure, hEcompact, ?_, ?_⟩
  · exact fun x hx => ⟨hKU hx, hKV hx⟩
  · exact (closure_mono inter_subset_left).trans hUclD

private theorem cold_HC09_cutoff_zero_away_support {n : ℕ} (p : PParabolic.Exponent)
    {a b : ℝ} {K : Set (PParabolic.Space n)} {phi : PParabolic.Space n × ℝ → ℝ}
    (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K)
    (x : PParabolic.Space n) (hx : x ∉ K) (t : ℝ) (ht : t ∈ Ioo a b) :
    phi (x,t) = 0 ∧ PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t) = 0 ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y ^ p.val) (x,t) = 0 := by
  have hphiZero (xx : PParabolic.Space n) (hxx : xx ∉ K) (s : ℝ)
      (hs : s ∈ Icc a b) : phi (xx,s) = 0 := by
    have hnot : xx ∉ tsupport (fun y => phi (y,s)) := fun hm => hxx (hsupport s hs hm)
    have hnotSupport : xx ∉ Function.support (fun y => phi (y,s)) := by
      intro hsx
      exact hnot (subset_closure hsx)
    exact Function.notMem_support.mp hnotSupport
  have hneigh : (Kᶜ ×ˢ Ioo a b) ∈ 𝓝 (x,t) :=
    (hK.isClosed.isOpen_compl.prod isOpen_Ioo).mem_nhds ⟨hx,ht⟩
  have hphiNear : phi =ᶠ[𝓝 (x,t)] 0 := by
    filter_upwards [hneigh] with y hy
    change phi (y.1,y.2) = 0
    exact hphiZero y.1 hy.1 y.2 ⟨hy.2.1.le, hy.2.2.le⟩
  have hpowerNear : (fun y => phi y ^ p.val) =ᶠ[𝓝 (x,t)] 0 := by
    filter_upwards [hphiNear] with y hy
    have hy0 : phi y = 0 := by simpa only [Pi.zero_apply] using hy
    change phi y ^ p.val = 0
    rw [hy0, Real.zero_rpow p.pos.ne']
  refine ⟨hphiZero x hx t ⟨ht.1.le,ht.2.le⟩, ?_, ?_⟩
  · apply PiLp.ext
    intro i
    change fderiv ℝ phi (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [hphiNear.fderiv_eq]
    simp
  · change fderiv ℝ (fun y => phi y ^ p.val) (x,t) (0,1) = 0
    rw [hpowerNear.fderiv_eq]
    simp

private theorem cold_HC09_young_mixed_flux {n : ℕ} (p : PParabolic.Exponent)
    (C0 : ℝ)
    (hYoung : ∀ (eps v g c d : ℝ), 0 < eps → 0 < v → 0 ≤ g → 0 ≤ c → 0 ≤ d →
      p.val * v ^ eps * g ^ (p.val - 1) * c ^ (p.val - 1) * d ≤
        (eps / 2) * v ^ (eps - 1) * g ^ p.val * c ^ p.val +
          C0 * eps ^ (1 - p.val) * v ^ (p.val - 1 + eps) * d ^ p.val)
    (epsilon v : ℝ) (G grad : PParabolic.HilbertVec n) (phi : ℝ)
    (heps : 0 < |epsilon|) (hv : 0 < v) (hphi : 0 ≤ phi) :
    p.val * v ^ epsilon * phi ^ (p.val - 1) *
        inner ℝ (PParabolic.Equation.pFlux p G) grad ≤
      (|epsilon| / 2) * v ^ (epsilon - 1) * ‖G‖ ^ p.val * phi ^ p.val +
        C0 * |epsilon| ^ (1 - p.val) *
          v ^ (p.val - 1 + epsilon) * ‖grad‖ ^ p.val := by
  let g₀ := v ^ ((epsilon - 1) / p.val) * ‖G‖
  let d₀ := v ^ ((p.val - 1 + epsilon) / p.val) * ‖grad‖
  have hg₀ : 0 ≤ g₀ := mul_nonneg (Real.rpow_nonneg hv.le _) (norm_nonneg _)
  have hd₀ : 0 ≤ d₀ := mul_nonneg (Real.rpow_nonneg hv.le _) (norm_nonneg _)
  have h := hYoung |epsilon| 1 g₀ phi d₀ heps one_pos hg₀ hphi hd₀
  have hGpow : g₀ ^ p.val = v ^ (epsilon - 1) * ‖G‖ ^ p.val := by
    dsimp [g₀]
    rw [Real.mul_rpow (Real.rpow_nonneg hv.le _) (norm_nonneg _),
      ← Real.rpow_mul hv.le]
    congr 1
    field_simp [p.pos.ne']
  have hdPow : d₀ ^ p.val = v ^ (p.val - 1 + epsilon) * ‖grad‖ ^ p.val := by
    dsimp [d₀]
    rw [Real.mul_rpow (Real.rpow_nonneg hv.le _) (norm_nonneg _),
      ← Real.rpow_mul hv.le]
    congr 1
    field_simp [p.pos.ne']
  have hCross : g₀ ^ (p.val - 1) * d₀ = v ^ epsilon *
      ‖G‖ ^ (p.val - 1) * ‖grad‖ := by
    dsimp [g₀, d₀]
    rw [Real.mul_rpow (Real.rpow_nonneg hv.le _) (norm_nonneg _)]
    have hExp : ((epsilon - 1) / p.val) * (p.val - 1) +
        (p.val - 1 + epsilon) / p.val = epsilon := by
      field_simp [p.pos.ne']
      ring
    calc
      _ = (v ^ (((epsilon - 1) / p.val) * (p.val - 1)) *
          v ^ ((p.val - 1 + epsilon) / p.val)) *
          (‖G‖ ^ (p.val - 1) * ‖grad‖) := by
            rw [← Real.rpow_mul hv.le]
            ring
      _ = v ^ epsilon * (‖G‖ ^ (p.val - 1) * ‖grad‖) := by
        rw [← Real.rpow_add hv, hExp]
      _ = _ := by ring
  have hi : inner ℝ (PParabolic.Equation.pFlux p G) grad ≤ ‖G‖ ^ (p.val - 1) * ‖grad‖ := by
    calc
      inner ℝ (PParabolic.Equation.pFlux p G) grad ≤ |inner ℝ (PParabolic.Equation.pFlux p G) grad| := le_abs_self _
      _ ≤ ‖G‖ ^ (p.val - 1) * ‖grad‖ := by
        simpa only [PParabolic.Equation.Internal.norm_pFlux] using abs_real_inner_le_norm (PParabolic.Equation.pFlux p G) grad
  have hcoef : 0 ≤ p.val * v ^ epsilon * phi ^ (p.val - 1) :=
    mul_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg hv.le epsilon))
      (Real.rpow_nonneg hphi (p.val - 1))
  have hYoung' : p.val * g₀ ^ (p.val - 1) * phi ^ (p.val - 1) * d₀ ≤
      (|epsilon| / 2) * g₀ ^ p.val * phi ^ p.val +
        C0 * |epsilon| ^ (1 - p.val) * d₀ ^ p.val := by
    simpa only [Real.one_rpow, one_mul, mul_one] using h
  calc
    _ ≤ p.val * v ^ epsilon * phi ^ (p.val - 1) *
        (‖G‖ ^ (p.val - 1) * ‖grad‖) := mul_le_mul_of_nonneg_left hi hcoef
    _ = p.val * g₀ ^ (p.val - 1) * phi ^ (p.val - 1) * d₀ := by
      calc
        _ = p.val * (v ^ epsilon * ‖G‖ ^ (p.val - 1) * ‖grad‖) *
            phi ^ (p.val - 1) := by ring
        _ = p.val * (g₀ ^ (p.val - 1) * d₀) * phi ^ (p.val - 1) := by rw [← hCross]
        _ = _ := by ring
    _ ≤ (|epsilon| / 2) * g₀ ^ p.val * phi ^ p.val +
        C0 * |epsilon| ^ (1 - p.val) * d₀ ^ p.val := hYoung'
    _ = _ := by rw [hGpow, hdPow]; ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_interior_window_pairing {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G)
    (henergy : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D a b v G)
    (hpath : coldLocalL2Path D a b v)
    (hbound : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L)
    (epsilon : ℝ) (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (E : Set (PParabolic.Space n)) (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ∃ K : ℝ≥0, LipschitzWith K phi)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1)
    (hsupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ E ∧
      ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K)
    (c d : ℝ) (hac : a < c) (hcd : c < d) (hdb : d < b) :
    let Q := E ×ˢ Ioo c d
    let P := fun z => (v z)^(1+epsilon)/(1+epsilon) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z
    let H0 := fun z => (epsilon*(v z)^(epsilon-1)*(phi z)^p.val) • G z +
      (p.val*(v z)^epsilon*(phi z)^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
    let F0 := fun t => ∫ x in E, (v (x,t))^(1+epsilon)/(1+epsilon)*(phi (x,t))^p.val
    (∫ z in Q, P z) ≤ F0 d - F0 c +
      ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H0 z) := by
  dsimp only
  let Q : Set (PParabolic.Space n × ℝ) := E ×ˢ Ioo c d
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let P₀ : PParabolic.Space n × ℝ → ℝ := fun z =>
    v z ^ (1 + epsilon) / (1 + epsilon) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y ^ p.val) z
  let H₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (epsilon * v z ^ (epsilon - 1) * phi z ^ p.val) • G z +
      (p.val * v z ^ epsilon * phi z ^ (p.val - 1)) •
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  let F₀ : ℝ → ℝ := fun t =>
    ∫ x in E, v (x,t) ^ (1 + epsilon) / (1 + epsilon) * phi (x,t) ^ p.val
  have htr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_truncation_removal n hn p hp hpembed D hD a b hab
    v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi
    hphi01 hsupport c d hac hcd hdb
  have hPrim := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_averaged_primitive_limit n hn p hp hpembed D hD a b hab
    v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi
    hphi01 hsupport c d hac hcd hdb
  have hMix := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_averaged_mixed_flux_limit n hn p hp hpembed D hD a b hab
    v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi
    hphi01 hsupport c d hac hcd hdb
  have hbd : 0 < b - d := sub_pos.mpr hdb
  have hWindow (delta : ℝ) (hdelta : 0 < delta) :
      (∫ z in Q, (coldPowerPrimitive epsilon delta (v z)) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y ^ p.val) z) ≤
      (∫ x in E, coldPowerPrimitive epsilon delta (v (x,d)) * phi (x,d)^p.val) -
        (∫ x in E, coldPowerPrimitive epsilon delta (v (x,c)) * phi (x,c)^p.val) +
          ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z))
            ((epsilon*(v z+delta)^(epsilon-1)*(phi z)^p.val) • G z +
              (p.val*coldPowerCutoff epsilon delta (v z)*(phi z)^(p.val-1)) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) := by
    let vh : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z =>
      h⁻¹ * ∫ t in z.2..z.2+h, v (z.1,t)
    let Gh : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z =>
      h⁻¹ • ∫ t in z.2..z.2+h, G (z.1,t)
    let Ah : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z =>
      h⁻¹ • ∫ t in z.2..z.2+h, PParabolic.Equation.pFlux p (G (z.1,t))
    let dvh : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z =>
      h⁻¹ * (v (z.1,z.2+h)-v z)
    let Nδ : ℝ → ℝ := fun r => (max r 0 + delta)^epsilon
    let Fδ : ℝ → ℝ := fun r => ∫ s in (0:ℝ)..r, (max s 0 + delta)^epsilon
    let Pδ : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z =>
      Fδ (vh h z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y ^ p.val) z
    let Hδ : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z =>
      (phi z ^ p.val * epsilon * (vh h z + delta)^(epsilon-1)) • Gh h z +
        (p.val * phi z^(p.val-1) * Nδ (vh h z)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
    let Rδ : ℝ → ℝ := fun h =>
      (∫ x in E, Fδ (vh h (x,d)) * phi (x,d)^p.val) -
        (∫ x in E, Fδ (vh h (x,c)) * phi (x,c)^p.val) +
          ∫ z in Q, inner ℝ (Ah h z) (Hδ h z)
    have hAvg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_averaged_test n hn p hp hpembed D hD a b hab
      v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi
      hphi01 hsupport c d hac hcd hdb delta hdelta
    have hPrimδ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_averaged_primitive_limit n hn p hp hpembed D hD a b hab
      v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi
      hphi01 hsupport c d hac hcd hdb delta hdelta
    have hMixδ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_averaged_mixed_flux_limit n hn p hp hpembed D hD a b hab
      v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi
      hphi01 hsupport c d hac hcd hdb delta hdelta
    have hLeft : Tendsto (fun h => ∫ z in Q, Pδ h z) (𝓝[>] 0)
        (𝓝 (∫ z in Q, Fδ (v z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun y => phi y ^ p.val) z)) := by
      simpa only [Pδ, Fδ] using hPrimδ.2.2
    have hSliceC : Tendsto
        (fun h => ∫ x in E, Fδ (vh h (x,c)) * phi (x,c)^p.val)
        (𝓝[>] 0) (𝓝 (∫ x in E, Fδ (v (x,c)) * phi (x,c)^p.val)) := by
      simpa only [vh, Fδ] using (hPrimδ.1 c ⟨hac, lt_trans hcd hdb⟩).2
    have hSliceD : Tendsto
        (fun h => ∫ x in E, Fδ (vh h (x,d)) * phi (x,d)^p.val)
        (𝓝[>] 0) (𝓝 (∫ x in E, Fδ (v (x,d)) * phi (x,d)^p.val)) := by
      simpa only [vh, Fδ] using (hPrimδ.1 d ⟨lt_trans hac hcd, hdb⟩).2
    have hFlux : Tendsto (fun h => ∫ z in Q, inner ℝ (Ah h z) (Hδ h z))
        (𝓝[>] 0) (𝓝 (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z))
          ((epsilon*(v z+delta)^(epsilon-1)*(phi z)^p.val) • G z +
            (p.val*coldPowerCutoff epsilon delta (v z)*(phi z)^(p.val-1)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))) := by
      simpa only [Q, Ah, Hδ, vh, Gh, Nδ, mul_assoc, mul_comm, mul_left_comm]
        using hMixδ.2.2.2.2.2.2.2.2.2
    have hRight : Tendsto Rδ (𝓝[>] 0)
        (𝓝 ((∫ x in E, Fδ (v (x,d)) * phi (x,d)^p.val) -
          (∫ x in E, Fδ (v (x,c)) * phi (x,c)^p.val) +
            ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z))
              ((epsilon*(v z+delta)^(epsilon-1)*(phi z)^p.val) • G z +
                (p.val*coldPowerCutoff epsilon delta (v z)*(phi z)^(p.val-1)) •
                  PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))) := by
      simpa only [Rδ] using (hSliceD.sub hSliceC).add hFlux
    have hEventually : ∀ᶠ h in 𝓝[>] 0,
        (∫ z in Q, Pδ h z) ≤ Rδ h := by
      filter_upwards [(eventually_lt_nhds hbd).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hsmall hpos
      have hh : 0 < h := hpos
      rcases hAvg h hh hsmall with ⟨_,_,_,_,_,_,_,_,_,_,_,hineq⟩
      simpa only [Pδ, Rδ, vh, Gh, Ah, dvh, Nδ, Fδ, Hδ] using hineq
    have := le_of_tendsto_of_tendsto hLeft hRight hEventually
    simpa only [Pδ, Rδ, Fδ] using this
  have hPδ : Tendsto
      (fun delta => ∫ z in Q, coldPowerPrimitive epsilon delta (v z) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y ^ p.val) z)
      (𝓝[>] 0) (𝓝 (∫ z in Q, P₀ z)) := by
    simpa only [P₀] using htr.2.2.2.2.2.1
  have hFluxδ : Tendsto
      (fun delta => ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z))
        ((epsilon*(v z+delta)^(epsilon-1)*(phi z)^p.val) • G z +
          (p.val*coldPowerCutoff epsilon delta (v z)*(phi z)^(p.val-1)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))
      (𝓝[>] 0) (𝓝 (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H₀ z))) := by
    simpa only [H₀] using htr.2.2.2.2.1
  have hSliceCδ : Tendsto
      (fun delta => ∫ x in E, coldPowerPrimitive epsilon delta (v (x,c)) * phi (x,c)^p.val)
      (𝓝[>] 0) (𝓝 (F₀ c)) := by
    simpa only [F₀] using (htr.2.2.2.2.2.2 c ⟨hac.le, lt_trans hcd hdb⟩).2
  have hSliceDδ : Tendsto
      (fun delta => ∫ x in E, coldPowerPrimitive epsilon delta (v (x,d)) * phi (x,d)^p.val)
      (𝓝[>] 0) (𝓝 (F₀ d)) := by
    simpa only [F₀] using (htr.2.2.2.2.2.2 d ⟨(lt_trans hac hcd).le, hdb⟩).2
  have hRightδ : Tendsto
      (fun delta =>
        (∫ x in E, coldPowerPrimitive epsilon delta (v (x,d)) * phi (x,d)^p.val) -
          (∫ x in E, coldPowerPrimitive epsilon delta (v (x,c)) * phi (x,c)^p.val) +
            ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z))
              ((epsilon*(v z+delta)^(epsilon-1)*(phi z)^p.val) • G z +
                (p.val*coldPowerCutoff epsilon delta (v z)*(phi z)^(p.val-1)) •
                  PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))
      (𝓝[>] 0) (𝓝 (F₀ d - F₀ c + ∫ z in Q,
        inner ℝ (PParabolic.Equation.pFlux p (G z)) (H₀ z))) := by
    simpa only [sub_eq_add_neg, add_assoc] using (hSliceDδ.sub hSliceCδ).add hFluxδ
  have hEventuallyδ : ∀ᶠ delta in 𝓝[>] 0,
      (∫ z in Q, coldPowerPrimitive epsilon delta (v z) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y ^ p.val) z) ≤
        (∫ x in E, coldPowerPrimitive epsilon delta (v (x,d)) * phi (x,d)^p.val) -
          (∫ x in E, coldPowerPrimitive epsilon delta (v (x,c)) * phi (x,c)^p.val) +
            ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z))
              ((epsilon*(v z+delta)^(epsilon-1)*(phi z)^p.val) • G z +
                (p.val*coldPowerCutoff epsilon delta (v z)*(phi z)^(p.val-1)) •
                  PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) := by
    filter_upwards [self_mem_nhdsWithin] with delta hdelta
    exact hWindow delta hdelta
  have := le_of_tendsto_of_tendsto hPδ hRightδ hEventuallyδ
  simpa only [P₀, F₀] using this

end Wiener.LocalEnergy.Degenerate
