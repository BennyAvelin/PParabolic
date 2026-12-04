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
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingLimits
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingEndpoints
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingWindow
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingIntegrability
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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_source_window (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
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
    (C : ℝ) (hYoung : ∀ (eps v g c d : ℝ), 0 < eps → 0 < v → 0 ≤ g → 0 ≤ c → 0 ≤ d →
      p.val*v^eps*g^(p.val-1)*c^(p.val-1)*d ≤
        (eps/2)*v^(eps-1)*g^p.val*c^p.val+C*eps^(1-p.val)*v^(p.val-1+eps)*d^p.val)
    (htop : ∀ x ∈ D, phi (x,b) = 0)
    (c d : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d < b) :
    let A := fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val
    let B := fun z => v z^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val
    let M := fun z => p.val*v z^epsilon*phi z^(p.val-1)*
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
    let P := fun z => v z^(1+epsilon)/(1+epsilon)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z
    let F := fun t => ∫ x in E,v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val
    (∫ z in E ×ˢ Ioo c d,P z) ≤ F d-F c+
      epsilon*(∫ z in E ×ˢ Ioo c d,A z)+(∫ z in E ×ˢ Ioo c d,M z) ∧
    (∫ z in E ×ˢ Ioo c d,M z) ≤ |epsilon|/2*(∫ z in E ×ˢ Ioo c d,A z)+
      C*|epsilon|^(1-p.val)*(∫ z in E ×ˢ Ioo c d,B z) := by
  dsimp only
  let A := fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val
  let B := fun z => v z^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val
  let M := fun z => p.val*v z^epsilon*phi z^(p.val-1)*
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
  let P := fun z => v z^(1+epsilon)/(1+epsilon)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z
  let F := fun t => ∫ x in E,v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val
  obtain ⟨hAi,hBi,hMi,hPi⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_global_densities n hn p hp hpembed D hD a b hab
    v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi hphi01 hsupport
  have hinterior (s t : ℝ) (has : a < s) (hst : s < t) (htb : t < b) :
      (∫ z in E ×ˢ Ioo s t,P z) ≤ F t-F s+
        epsilon*(∫ z in E ×ˢ Ioo s t,A z)+(∫ z in E ×ˢ Ioo s t,M z) := by
    have hsub : E ×ˢ Ioo s t ⊆ E ×ˢ Ioo a b :=
      fun z hz => ⟨hz.1,has.trans hz.2.1,hz.2.2.trans htb⟩
    have haint := hAi.mono_set hsub
    have hmint := hMi.mono_set hsub
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_interior_window_pairing hn p hp hpembed D hD a b hab
      v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi hphi01 hsupport
      s t has hst htb
    have hFluxEq : (∫ z in E ×ˢ Ioo s t,inner ℝ (PParabolic.Equation.pFlux p (G z))
        ((epsilon*v z^(epsilon-1)*phi z^p.val) • G z+
          (p.val*v z^epsilon*phi z^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) =
        epsilon*(∫ z in E ×ˢ Ioo s t,A z)+(∫ z in E ×ˢ Ioo s t,M z) := by
      simp_rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_flux_pairing_identity]
      exact integral_add (haint.const_mul epsilon) hmint |>.trans (by rw [integral_const_mul])
    change (∫ z in E ×ˢ Ioo s t,P z) ≤ F t-F s+_ at h
    rw [hFluxEq] at h
    linarith only [h]
  constructor
  · rcases lt_or_eq_of_le hac with hac'|rfl
    · exact hinterior c d hac' hcd hdb
    · obtain ⟨L,hL⟩ := hbound
      obtain ⟨Kphi,hphiLip⟩ := hphi
      have hFlow : Tendsto F (𝓝[>] a) (𝓝 (F a)) :=
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_initial_integral_limit p hab hE hEb hEc hED v hpath hL
          epsilon he0 he1 phi hphiLip hphi01 htop
      have hPl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_lower_window_limit hE.measurableSet hdb.le hPi
      have hAl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_lower_window_limit hE.measurableSet hdb.le hAi
      have hMl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_lower_window_limit hE.measurableSet hdb.le hMi
      have hRight : Tendsto (fun t => F d-F t+
          epsilon*(∫ z in E ×ˢ Ioo t d,A z)+(∫ z in E ×ˢ Ioo t d,M z))
          (𝓝[>] a) (𝓝 (F d-F a+epsilon*(∫ z in E ×ˢ Ioo a d,A z)+
            (∫ z in E ×ˢ Ioo a d,M z))) :=
        ((tendsto_const_nhds.sub hFlow).add (hAl.const_mul epsilon)).add hMl
      apply le_of_tendsto_of_tendsto hPl hRight
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hcd).filter_mono nhdsWithin_le_nhds] with t hat htd
      exact hinterior t d hat htd hdb
  · have hsub : E ×ˢ Ioo c d ⊆ E ×ˢ Ioo a b :=
      fun z hz => ⟨hz.1,hac.trans_lt hz.2.1,hz.2.2.trans hdb⟩
    have haint := hAi.mono_set hsub
    have hbint := hBi.mono_set hsub
    have hmint := hMi.mono_set hsub
    obtain ⟨L,hL⟩ := hbound
    have hsource : E ×ˢ Ioo c d ⊆ D ×ˢ Ioo a b :=
      fun z hz => ⟨hED (subset_closure hz.1),hac.trans_lt hz.2.1,hz.2.2.trans hdb⟩
    have hrange := hL.filter_mono (ae_mono (Measure.restrict_mono hsource le_rfl))
    have hpoint : ∀ᵐ z ∂volume.restrict (E ×ˢ Ioo c d),
        M z ≤ |epsilon|/2*A z+(C*|epsilon|^(1-p.val))*B z := by
      filter_upwards [hrange,ae_restrict_mem (hE.prod isOpen_Ioo).measurableSet] with z hvz hz
      have hphiz := hphi01 z ⟨hED (subset_closure hz.1),
        (hac.trans_lt hz.2.1).le,(hz.2.2.trans hdb).le⟩
      have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_abs_mixed_flux p C hYoung epsilon (v z) (phi z)
        (G z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) (abs_pos.mpr (ne_of_lt he1))
          (zero_lt_one.trans_le hvz.1) hphiz.1
      exact (le_abs_self (M z)).trans (by simpa only [A,B,M,mul_assoc] using h)
    have h := integral_mono_ae hmint
      ((haint.const_mul (|epsilon|/2)).add (hbint.const_mul (C*|epsilon|^(1-p.val)))) hpoint
    simp only [Pi.add_apply] at h
    rwa [integral_add (haint.const_mul (|epsilon|/2)) (hbint.const_mul (C*|epsilon|^(1-p.val))),
      integral_const_mul,integral_const_mul] at h

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_retained_source_test (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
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
    (C : ℝ) (hYoung : ∀ (eps v g c d : ℝ), 0 < eps → 0 < v → 0 ≤ g → 0 ≤ c → 0 ≤ d →
      p.val*v^eps*g^(p.val-1)*c^(p.val-1)*d ≤
        (eps/2)*v^(eps-1)*g^p.val*c^p.val+C*eps^(1-p.val)*v^(p.val-1+eps)*d^p.val)
    (htop : ∀ x ∈ D,phi (x,b) = 0) :
    |epsilon| *(∫ z in E ×ˢ Ioo a b,v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val)+
      (∫ x in E,v (x,a)^(1+epsilon)/(1+epsilon)*phi (x,a)^p.val) ≤
    (∫ z in E ×ˢ Ioo a b,p.val*v z^epsilon*phi z^(p.val-1)*
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))-
    (∫ z in E ×ˢ Ioo a b,v z^(1+epsilon)/(1+epsilon)*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) := by
  let A := fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val
  let M := fun z => p.val*v z^epsilon*phi z^(p.val-1)*
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
  let P := fun z => v z^(1+epsilon)/(1+epsilon)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z
  let F := fun t => ∫ x in E,v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val
  obtain ⟨hAi,_hBi,hMi,hPi⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_global_densities n hn p hp hpembed D hD a b hab
    v G hv henergy hpath hbound epsilon he0 he1 E hE hEb hEc hED phi hphi hphi01 hsupport
  obtain ⟨L,hL⟩ := hbound
  obtain ⟨Kphi,hphiLip⟩ := hphi
  have hFtop : Tendsto F (𝓝[<] b) (𝓝 0) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_terminal_integral_zero p hab hE hEb hEc hED v hpath hL
      epsilon he0 phi hphiLip hphi01 htop).2
  have hPl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_upper_window_limit hE.measurableSet le_rfl hPi
  have hAl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_upper_window_limit hE.measurableSet le_rfl hAi
  have hMl := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_upper_window_limit hE.measurableSet le_rfl hMi
  have hRight : Tendsto (fun t => F t-F a+epsilon*(∫ z in E ×ˢ Ioo a t,A z)+
      (∫ z in E ×ˢ Ioo a t,M z)) (𝓝[<] b)
      (𝓝 (0-F a+epsilon*(∫ z in E ×ˢ Ioo a b,A z)+(∫ z in E ×ˢ Ioo a b,M z))) :=
    ((hFtop.sub_const (F a)).add (hAl.const_mul epsilon)).add hMl
  have hEventually : ∀ᶠ t in 𝓝[<] b,(∫ z in E ×ˢ Ioo a t,P z) ≤
      F t-F a+epsilon*(∫ z in E ×ˢ Ioo a t,A z)+(∫ z in E ×ˢ Ioo a t,M z) := by
    filter_upwards [(eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hat htb
    exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_source_window n hn p hp hpembed D hD a b hab
      v G hv henergy hpath ⟨L,hL⟩ epsilon he0 he1 E hE hEb hEc hED phi
      ⟨Kphi,hphiLip⟩ hphi01 hsupport C hYoung htop a t le_rfl hat htb).1
  have hLimit := le_of_tendsto_of_tendsto hPl hRight hEventually
  change |epsilon| *(∫ z in E ×ˢ Ioo a b,A z)+F a ≤
    (∫ z in E ×ˢ Ioo a b,M z)-(∫ z in E ×ˢ Ioo a b,P z)
  rw [abs_of_neg he1]
  linarith only [hLimit]

end Wiener.LocalEnergy.Degenerate
