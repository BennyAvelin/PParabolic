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
import all PParabolic.Regularity.Degenerate.Cold.Negative.SliceRange
import all PParabolic.Regularity.Degenerate.Cold.Negative.SupportTransfer
import all PParabolic.Regularity.Degenerate.Cold.Negative.NegativeTestingWindow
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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_time_density_identity (g dt q : ℝ) (hg : 0 ≤ g) (hq : 0 < q) :
    g*max (-dt) 0 = q*max (-(g/q*dt)) 0 := by
  have h := mul_max_of_nonneg (-dt) 0 (div_nonneg hg hq.le)
  simp only [mul_neg,mul_zero] at h
  rw [←h]
  field_simp [hq.ne']

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_source_weighted_slice_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (_hab : a < b)
    (v : PParabolic.Space n × ℝ → ℝ) (hpath : coldLocalL2Path D a b v)
    (hbound : ∃ L : ℝ,∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),1 ≤ v z ∧ v z ≤ L)
    (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi01 : ∀ z ∈ D ×ˢ Icc a b,0 ≤ phi z ∧ phi z ≤ 1)
    (hsupport : ∃ K : Set (PParabolic.Space n),IsCompact K ∧ K ⊆ D ∧
      ∀ t ∈ Icc a b,tsupport (fun x => phi (x,t)) ⊆ K)
    (q : ℝ) (hq : 0 < q) (t : ℝ) (ht : t ∈ Ico a b) :
    0 ≤ ∫ x in D,v (x,t)^q/q*phi (x,t)^p.val := by
  obtain ⟨K,hK,hKD,hsK⟩ := hsupport
  obtain ⟨E,hE,hEb,hEc,hKE,hED⟩ := Wiener.LocalEnergy.Degenerate.cold_HC09_compact_support_neighborhood hK hD hKD
  have hED0 : E ⊆ D := subset_closure.trans hED
  have heq : (∫ x in D,v (x,t)^q/q*phi (x,t)^p.val) =
      ∫ x in E,v (x,t)^q/q*phi (x,t)^p.val := by
    apply (Wiener.LocalEnergy.Degenerate.cold_support_transfer volume E D hE.measurableSet hD.measurableSet hED0
      (fun x => v (x,t)^q/q*phi (x,t)^p.val) ?_).2
    intro x _hxD hxE
    have hxK : x ∉ K := fun h => hxE (hKE h)
    have hphi0 : phi (x,t) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun x => phi (x,t)) (fun h => hxK (hsK t ⟨ht.1,ht.2.le⟩ h))
    rw [hphi0,Real.zero_rpow p.pos.ne',mul_zero]
  rw [heq]
  obtain ⟨L,hL⟩ := hbound
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_l2_path_range_every_slice hE hEb hEc hED hpath hL t ht
  apply integral_nonneg_of_ae
  filter_upwards [hr,ae_restrict_mem hE.measurableSet] with x hvx hx
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (zero_le_one.trans hvx.1) _) hq.le)
    (Real.rpow_nonneg (hphi01 (x,t) ⟨hED0 hx,ht.1,ht.2.le⟩).1 _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_energy_coefficients (p : PParabolic.Exponent) {Ct e q B R : ℝ}
    (hCt : 0 ≤ Ct) (he : 0 < e) (he1 : e ≤ 1) (hq : 0 < q)
    (hB : 0 ≤ B) (hR : 0 ≤ R) :
    3*(Ct*e^(1-p.val)*B+R/q) ≤
      (3*(Ct+1)/e^(p.val-1))*B+(3*(Ct+1)/(e*q))*R := by
  let C : ℝ := 3*(Ct+1)
  have hCsp : 3*Ct ≤ C := by dsimp [C]; linarith
  have hC3 : 3 ≤ C := by dsimp [C]; linarith only [hCt]
  have hpw : 0 ≤ e^(1-p.val) := Real.rpow_nonneg he.le _
  have h3e : 3*e ≤ C := (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 3) he1).trans hC3
  have hRcoef : 3/q ≤ C/(e*q) := by
    apply (div_le_div_iff₀ hq (mul_pos he hq)).mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h3e hq.le
  have hpow : e^(1-p.val) = (e^(p.val-1))⁻¹ := by
    rw [show 1-p.val = -(p.val-1) by ring,Real.rpow_neg he.le]
  calc
    _ = (3*Ct)*(e^(1-p.val)*B)+(3/q)*R := by ring
    _ ≤ C*(e^(1-p.val)*B)+(C/(e*q))*R :=
      add_le_add (mul_le_mul_of_nonneg_right hCsp (mul_nonneg hpw hB))
        (mul_le_mul_of_nonneg_right hRcoef hR)
    _ = _ := by rw [hpow]; dsimp only [C]; ring

end Wiener.LocalEnergy.Degenerate
