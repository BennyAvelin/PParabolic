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
import all PParabolic.Regularity.Degenerate.Cold.Negative.SupportTransfer
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingEndpoints
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingWindow
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingIntegrability
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingSourceFaces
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

local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_negative_test_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n : ℝ)/((n : ℝ)+2) < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ a b : ℝ, a < b → ∀ (v : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D a b v G →
      coldLocalL2Path D a b v →
      (∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L) →
      ∀ epsilon : ℝ, -1 < epsilon → epsilon < 0 →
      ∀ phi : PParabolic.Space n × ℝ → ℝ,
      (∃ K : ℝ≥0, LipschitzWith K phi) →
      (∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1) →
      (∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K) →
      (∀ x ∈ D, phi (x,b) = 0) →
      let Q := D ×ˢ Ioo a b
      let A := fun z => (v z)^(epsilon-1)*‖G z‖^p.val*(phi z)^p.val
      let B := fun z => (v z)^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val
      let M := fun z => p.val*(v z)^epsilon*(phi z)^(p.val-1)*
        inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
      let P := fun z => (v z)^(1+epsilon)/(1+epsilon)*
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z
      let F := fun t => ∫ x in D, (v (x,t))^(1+epsilon)/(1+epsilon)*(phi (x,t))^p.val
      let H := fun z => (epsilon*(v z)^(epsilon-1)*(phi z)^p.val) • G z +
        (p.val*(v z)^epsilon*(phi z)^(p.val-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
      IntegrableOn A Q ∧ IntegrableOn B Q ∧ IntegrableOn M Q ∧ IntegrableOn P Q ∧
      (∀ t ∈ Ico a b, IntegrableOn
        (fun x => (v (x,t))^(1+epsilon)*(phi (x,t))^p.val) D) ∧
      (∀ᵐ z ∂volume.restrict Q, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) = epsilon*A z+M z) ∧
      (∀ c d : ℝ, a ≤ c → c < d → d < b →
        (∫ z in D ×ˢ Ioo c d, P z) ≤ F d-F c +
          epsilon*(∫ z in D ×ˢ Ioo c d, A z)+(∫ z in D ×ˢ Ioo c d, M z) ∧
        (∫ z in D ×ˢ Ioo c d, M z) ≤
          (abs epsilon)/2*(∫ z in D ×ˢ Ioo c d, A z) +
          C*(abs epsilon)^(1-p.val)*(∫ z in D ×ˢ Ioo c d, B z)) ∧
      Tendsto F (𝓝[>] a) (𝓝 (F a)) ∧ Tendsto F (𝓝[<] b) (𝓝 0) ∧
      Tendsto (fun t => ∫ z in D ×ˢ Ioo a t, abs (M z)) (𝓝[>] a) (𝓝 0) ∧
      Tendsto (fun t => ∫ z in D ×ˢ Ioo a t, A z) (𝓝[>] a) (𝓝 0) ∧
      (abs epsilon)*(∫ z in Q, A z)+F a ≤ (∫ z in Q, M z)-(∫ z in Q, P z) := by
  obtain ⟨C0,hC0,hYoung0⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_young_constant p
  let C := C0+1
  have hC : 0 < C := by dsimp [C]; linarith only [hC0]
  have hYoung : ∀ (eps v g c d : ℝ), 0 < eps → 0 < v → 0 ≤ g → 0 ≤ c → 0 ≤ d →
      p.val*v^eps*g^(p.val-1)*c^(p.val-1)*d ≤
        (eps/2)*v^(eps-1)*g^p.val*c^p.val+C*eps^(1-p.val)*v^(p.val-1+eps)*d^p.val := by
    intro eps vv gg cc dd he hvv hgg hcc hdd
    have h := hYoung0 eps vv gg cc dd he hvv hgg hcc hdd
    have hcost : 0 ≤ eps^(1-p.val)*vv^(p.val-1+eps)*dd^p.val :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg hvv.le _))
        (Real.rpow_nonneg hdd _)
    have hC0C : C0 ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ (eps/2)*vv^(eps-1)*gg^p.val*cc^p.val+C0*eps^(1-p.val)*vv^(p.val-1+eps)*dd^p.val := h
      _ = (eps/2)*vv^(eps-1)*gg^p.val*cc^p.val+C0*(eps^(1-p.val)*vv^(p.val-1+eps)*dd^p.val) := by ring
      _ ≤ (eps/2)*vv^(eps-1)*gg^p.val*cc^p.val+C*(eps^(1-p.val)*vv^(p.val-1+eps)*dd^p.val) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hC0C hcost)
      _ = _ := by ring
  refine ⟨C,hC,?_⟩
  intro D hD a b hab v G hv henergy hpath hbound epsilon he0 he1 phi hphi hphi01 hsupport htop
  dsimp only
  obtain ⟨K,hK,hKD,hsK⟩ := hsupport
  obtain ⟨E,hE,hEb,hEc,hKE,hED⟩ := Wiener.LocalEnergy.Degenerate.cold_HC09_compact_support_neighborhood hK hD hKD
  have hED0 : E ⊆ D := subset_closure.trans hED
  have hsE : ∃ K : Set (PParabolic.Space n),IsCompact K ∧ K ⊆ E ∧
      ∀ t ∈ Icc a b,tsupport (fun x => phi (x,t)) ⊆ K := ⟨K,hK,hKE,hsK⟩
  obtain ⟨L,hL⟩ := hbound
  obtain ⟨Kphi,hphiLip⟩ := hphi
  let Q := D ×ˢ Ioo a b
  let A := fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val
  let B := fun z => v z^(p.val-1+epsilon)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val
  let M := fun z => p.val*v z^epsilon*phi z^(p.val-1)*
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
  let P := fun z => v z^(1+epsilon)/(1+epsilon)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z
  let F := fun t => ∫ x in D,v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val
  let FE := fun t => ∫ x in E,v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val
  have hZero : ∀ z ∈ Q,z.1 ∉ E → A z = 0 ∧ B z = 0 ∧ M z = 0 ∧ P z = 0 := by
    intro z hz hzE
    have hzK : z.1 ∉ K := fun h => hzE (hKE h)
    obtain ⟨hphi0,hgrad0,htime0⟩ := Wiener.LocalEnergy.Degenerate.cold_HC09_cutoff_zero_away_support p hK hsK z.1 hzK z.2 hz.2
    have hp1 : p.val-1 ≠ 0 := by linarith only [hp]
    simp only [A,B,M,P,hphi0,hgrad0,htime0,norm_zero,
      Real.zero_rpow p.pos.ne',Real.zero_rpow hp1,mul_zero,zero_mul]
    trivial
  have hZA : ∀ z ∈ Q,z.1 ∉ E → A z = 0 := fun z hz hn => (hZero z hz hn).1
  have hZB : ∀ z ∈ Q,z.1 ∉ E → B z = 0 := fun z hz hn => (hZero z hz hn).2.1
  have hZM : ∀ z ∈ Q,z.1 ∉ E → M z = 0 := fun z hz hn => (hZero z hz hn).2.2.1
  have hZP : ∀ z ∈ Q,z.1 ∉ E → P z = 0 := fun z hz hn => (hZero z hz hn).2.2.2
  have hTransfer (f : PParabolic.Space n × ℝ → ℝ) (hzf : ∀ z ∈ Q,z.1 ∉ E → f z = 0)
      (T : Set ℝ) (hTm : MeasurableSet T) (hT : T ⊆ Ioo a b) :
      (IntegrableOn f (E ×ˢ T) ↔ IntegrableOn f (D ×ˢ T)) ∧
        (∫ z in D ×ˢ T,f z) = ∫ z in E ×ˢ T,f z := by
    apply Wiener.LocalEnergy.Degenerate.cold_support_transfer volume (E ×ˢ T) (D ×ˢ T)
      (hE.measurableSet.prod hTm) (hD.measurableSet.prod hTm)
      (fun z hz => ⟨hED0 hz.1,hz.2⟩) f
    intro z hz hzE
    exact hzf z ⟨hz.1,hT hz.2⟩ (fun hx => hzE ⟨hx,hz.2⟩)
  obtain ⟨hAiE,hBiE,hMiE,hPiE⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_global_densities n hn p hp hpembed D hD a b hab
    v G hv henergy hpath ⟨L,hL⟩ epsilon he0 he1 E hE hEb hEc hED phi
    ⟨Kphi,hphiLip⟩ hphi01 hsE
  have hTA := hTransfer A hZA (Ioo a b) measurableSet_Ioo Subset.rfl
  have hTB := hTransfer B hZB (Ioo a b) measurableSet_Ioo Subset.rfl
  have hTM := hTransfer M hZM (Ioo a b) measurableSet_Ioo Subset.rfl
  have hTP := hTransfer P hZP (Ioo a b) measurableSet_Ioo Subset.rfl
  have hAiD : IntegrableOn A Q := hTA.1.mp hAiE
  have hBiD : IntegrableOn B Q := hTB.1.mp hBiE
  have hMiD : IntegrableOn M Q := hTM.1.mp hMiE
  have hPiD : IntegrableOn P Q := hTP.1.mp hPiE
  have hPhiZero (t : ℝ) (ht : t ∈ Icc a b) (x : PParabolic.Space n) (hxD : x ∈ D)
      (hxE : x ∉ E) : phi (x,t) = 0 := by
    have hxK : x ∉ K := fun h => hxE (hKE h)
    exact image_eq_zero_of_notMem_tsupport (f := fun x => phi (x,t))
      (fun h => hxK (hsK t ht h))
  have hFEq (t : ℝ) (ht : t ∈ Icc a b) : F t = FE t := by
    apply (Wiener.LocalEnergy.Degenerate.cold_support_transfer volume E D hE.measurableSet hD.measurableSet hED0
      (fun x => v (x,t)^(1+epsilon)/(1+epsilon)*phi (x,t)^p.val) ?_).2
    intro x hxD hxE
    rw [hPhiZero t ht x hxD hxE,Real.zero_rpow p.pos.ne',mul_zero]
  have hEnd := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_terminal_integral_zero p hab hE hEb hEc hED v hpath hL
    epsilon he0 phi hphiLip hphi01 htop
  have hSliceD : ∀ t ∈ Ico a b,IntegrableOn
      (fun x => v (x,t)^(1+epsilon)*phi (x,t)^p.val) D := by
    intro t ht
    have hq : 1+epsilon ≠ 0 := by linarith only [he0]
    have hiE : IntegrableOn (fun x => v (x,t)^(1+epsilon)*phi (x,t)^p.val) E := by
      apply ((hEnd.1 t ht).const_mul (1+epsilon)).congr
      filter_upwards with x
      field_simp [hq]
    apply (Wiener.LocalEnergy.Degenerate.cold_support_transfer volume E D hE.measurableSet hD.measurableSet hED0
      (fun x => v (x,t)^(1+epsilon)*phi (x,t)^p.val) ?_).1.mp hiE
    intro x hxD hxE
    rw [hPhiZero t ⟨ht.1,ht.2.le⟩ x hxD hxE,Real.zero_rpow p.pos.ne',mul_zero]
  have hWindowsD : ∀ c d : ℝ,a ≤ c → c < d → d < b →
      (∫ z in D ×ˢ Ioo c d,P z) ≤ F d-F c+
        epsilon*(∫ z in D ×ˢ Ioo c d,A z)+(∫ z in D ×ˢ Ioo c d,M z) ∧
      (∫ z in D ×ˢ Ioo c d,M z) ≤ |epsilon|/2*(∫ z in D ×ˢ Ioo c d,A z)+
        C*|epsilon|^(1-p.val)*(∫ z in D ×ˢ Ioo c d,B z) := by
    intro c d hac hcd hdb
    have hT : Ioo c d ⊆ Ioo a b := fun t ht => ⟨hac.trans_lt ht.1,ht.2.trans hdb⟩
    have heqA := (hTransfer A hZA (Ioo c d) measurableSet_Ioo hT).2
    have heqB := (hTransfer B hZB (Ioo c d) measurableSet_Ioo hT).2
    have heqM := (hTransfer M hZM (Ioo c d) measurableSet_Ioo hT).2
    have heqP := (hTransfer P hZP (Ioo c d) measurableSet_Ioo hT).2
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_source_window n hn p hp hpembed D hD a b hab
      v G hv henergy hpath ⟨L,hL⟩ epsilon he0 he1 E hE hEb hEc hED phi
      ⟨Kphi,hphiLip⟩ hphi01 hsE C hYoung htop c d hac hcd hdb
    change (∫ z in E ×ˢ Ioo c d,P z) ≤ FE d-FE c+
        epsilon*(∫ z in E ×ˢ Ioo c d,A z)+(∫ z in E ×ˢ Ioo c d,M z) ∧
      (∫ z in E ×ˢ Ioo c d,M z) ≤ |epsilon|/2*(∫ z in E ×ˢ Ioo c d,A z)+
        C*|epsilon|^(1-p.val)*(∫ z in E ×ˢ Ioo c d,B z) at h
    rw [←heqP,←heqA,←heqM,←heqB,
      ←hFEq d ⟨(hac.trans_lt hcd).le,hdb.le⟩,
      ←hFEq c ⟨hac,(hcd.trans hdb).le⟩] at h
    exact h
  have hAtA : ∀ᶠ t in 𝓝[>] a,t ∈ Ioo a b := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hab).filter_mono nhdsWithin_le_nhds] with t hat htb
    exact ⟨hat,htb⟩
  have hAtB : ∀ᶠ t in 𝓝[<] b,t ∈ Ioo a b := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds] with t htb hat
    exact ⟨hat,htb⟩
  have hInitD : Tendsto F (𝓝[>] a) (𝓝 (F a)) := by
    have h : Tendsto FE (𝓝[>] a) (𝓝 (FE a)) :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_initial_integral_limit p hab hE hEb hEc hED v hpath hL
        epsilon he0 he1 phi hphiLip hphi01 htop
    rw [←hFEq a ⟨le_rfl,hab.le⟩] at h
    apply h.congr'
    filter_upwards [hAtA] with t ht
    exact (hFEq t ⟨ht.1.le,ht.2.le⟩).symm
  have hTopD : Tendsto F (𝓝[<] b) (𝓝 0) := by
    have h : Tendsto FE (𝓝[<] b) (𝓝 0) := hEnd.2
    apply h.congr'
    filter_upwards [hAtB] with t ht
    exact (hFEq t ⟨ht.1.le,ht.2.le⟩).symm
  have hMPrefixD : Tendsto (fun t => ∫ z in D ×ˢ Ioo a t,|M z|) (𝓝[>] a) (𝓝 0) := by
    have h : Tendsto (fun t => ∫ z in E ×ˢ Ioo a t,|M z|) (𝓝[>] a) (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_initial_prefix_zero hE.measurableSet hab hMiE.norm
    apply h.congr'
    filter_upwards [hAtA] with t ht
    have hT : Ioo a t ⊆ Ioo a b := fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
    exact ((hTransfer (fun z => |M z|)
      (fun z hz hn => by rw [hZM z hz hn,abs_zero]) (Ioo a t) measurableSet_Ioo hT).2).symm
  have hAPrefixD : Tendsto (fun t => ∫ z in D ×ˢ Ioo a t,A z) (𝓝[>] a) (𝓝 0) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_initial_prefix_zero hE.measurableSet hab hAiE
    apply h.congr'
    filter_upwards [hAtA] with t ht
    have hT : Ioo a t ⊆ Ioo a b := fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
    exact ((hTransfer A hZA (Ioo a t) measurableSet_Ioo hT).2).symm
  have hRetD : |epsilon| * (∫ z in Q,A z)+F a ≤ (∫ z in Q,M z)-(∫ z in Q,P z) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_retained_source_test n hn p hp hpembed D hD a b hab
      v G hv henergy hpath ⟨L,hL⟩ epsilon he0 he1 E hE hEb hEc hED phi
      ⟨Kphi,hphiLip⟩ hphi01 hsE C hYoung htop
    change |epsilon| * (∫ z in E ×ˢ Ioo a b,A z)+FE a ≤
      (∫ z in E ×ˢ Ioo a b,M z)-(∫ z in E ×ˢ Ioo a b,P z) at h
    rw [←hTA.2,←hTM.2,←hTP.2,←hFEq a ⟨le_rfl,hab.le⟩] at h
    exact h
  refine ⟨hAiD,hBiD,hMiD,hPiD,hSliceD,?_,hWindowsD,hInitD,hTopD,hMPrefixD,hAPrefixD,hRetD⟩
  filter_upwards with z
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_flux_pairing_identity p epsilon (v z) (phi z) (G z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)

end Wiener.LocalEnergy.Degenerate
