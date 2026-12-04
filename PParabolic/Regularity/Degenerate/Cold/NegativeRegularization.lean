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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_negative_regularized_test_profile (epsilon delta : ℝ)
    (he0 : -1 < epsilon) (he1 : epsilon < 0) (hd : 0 < delta) :
    let N := coldPowerCutoff epsilon delta
    let F := coldPowerPrimitive epsilon delta
    (∃ L : ℝ≥0, LipschitzWith L N) ∧ Antitone N ∧ ConvexOn ℝ (Ici 0) N ∧
      (∀ r, 0 < N r ∧ N r ≤ delta^epsilon) ∧
      (∀ r, HasDerivAt F (N r) r) ∧ ConvexOn ℝ univ (fun r => -F r) ∧
      (∀ r : ℝ, 0 < r → HasDerivAt N (epsilon*(r+delta)^(epsilon-1)) r) ∧
      (∀ r : ℝ, 0 ≤ r → F r = ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon)) := by
  dsimp only
  let f : ℝ → ℝ := fun x => (x + delta)^epsilon
  let N : ℝ → ℝ := fun x => (max x 0 + delta)^epsilon
  let F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, (max s 0 + delta)^epsilon
  change (∃ L : ℝ≥0, LipschitzWith L N) ∧ Antitone N ∧
    ConvexOn ℝ (Ici 0) N ∧ (∀ r, 0 < N r ∧ N r ≤ delta^epsilon) ∧
    (∀ r, HasDerivAt F (N r) r) ∧ ConvexOn ℝ univ (fun r => -F r) ∧
    (∀ r : ℝ, 0 < r → HasDerivAt N (epsilon*(r+delta)^(epsilon-1)) r) ∧
    (∀ r : ℝ, 0 ≤ r → F r = ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon))
  have heps1 : epsilon - 1 < 0 := by linarith
  have hden : 0 < 1 + epsilon := by linarith
  have hdelta : 0 < delta := hd
  have hbase (x : ℝ) (hx : 0 ≤ x) : 0 < x + delta := add_pos_of_nonneg_of_pos hx hd
  have hfderiv (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt f (epsilon*(x+delta)^(epsilon-1)) x := by
    have hd := ((hasDerivAt_id x).add_const delta).rpow_const
      (p := epsilon) (Or.inl (hbase x hx).ne')
    convert! hd using 1
    simp only [id_eq]
    ring
  have hfcont : ContinuousOn f (Ici 0) :=
    (continuousOn_id.add continuousOn_const).rpow_const
      (fun x hx => Or.inl (hbase x hx).ne')
  let L : ℝ≥0 := ⟨(|epsilon| * delta^(epsilon-1)), by positivity⟩
  have hfbound (x : ℝ) (hx : x ∈ Ici 0) : ‖deriv f x‖₊ ≤ L := by
    change 0 ≤ x at hx
    have hx' : delta ≤ x + delta := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos hdelta hx' (by linarith : epsilon-1 ≤ 0)
    have hn : 0 ≤ |epsilon| := abs_nonneg _
    have habs : |epsilon*(x+delta)^(epsilon-1)| ≤ |epsilon| * delta^(epsilon-1) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hbase x hx).le _)]
      exact mul_le_mul_of_nonneg_left hpow hn
    apply NNReal.coe_le_coe.mpr
    change ‖deriv f x‖ ≤ |epsilon| * delta^(epsilon-1)
    rw [Real.norm_eq_abs, (hfderiv x hx).deriv]
    exact habs
  have hfLip : LipschitzOnWith L f (Ici 0) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun x hx => (hfderiv x hx).differentiableAt) hfbound (convex_Ici 0)
  have hmaxLip : LipschitzWith 1 (fun x : ℝ => max x 0) :=
    LipschitzWith.id.max_const 0
  have hNLip : LipschitzWith L N := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx : max x 0 ∈ Ici (0:ℝ) := by change 0 ≤ max x 0; exact le_max_right x 0
    have hy : max y 0 ∈ Ici (0:ℝ) := by change 0 ≤ max y 0; exact le_max_right y 0
    have hsub := (lipschitzOnWith_iff_dist_le_mul.mp hfLip) (max x 0) hx (max y 0) hy
    have hmax : dist (max x 0) (max y 0) ≤ dist x y := by
      simpa using hmaxLip.dist_le_mul x y
    change dist (f (max x 0)) (f (max y 0)) ≤ (L:ℝ)*dist x y
    calc
      dist (f (max x 0)) (f (max y 0)) ≤ (L:ℝ)*dist (max x 0) (max y 0) := hsub
      _ ≤ (L:ℝ)*dist x y := mul_le_mul_of_nonneg_left hmax (by exact_mod_cast L.2)
  have hNanti : Antitone N := by
    intro x y hxy
    apply Real.rpow_le_rpow_of_nonpos
      (add_pos_of_nonneg_of_pos (le_max_right x 0) hdelta)
      (add_le_add (max_le_max hxy le_rfl) le_rfl)
      (le_of_lt he1)
  have hNderiv {x : ℝ} (hx : 0 < x) :
      HasDerivAt N (epsilon*(x+delta)^(epsilon-1)) x := by
    have hEq : (fun y : ℝ => (max y 0 + delta)^epsilon) =ᶠ[𝓝 x] f := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      dsimp only [f]
      rw [max_eq_left hy.le]
    exact (hfderiv x hx.le).congr_of_eventuallyEq hEq
  have hNdiff : DifferentiableOn ℝ N (Ioi 0) := fun x hx => (hNderiv hx).differentiableAt.differentiableWithinAt
  have hNmonoDeriv : MonotoneOn (deriv N) (Ioi 0) := by
    intro x hx y hy hxy
    rw [(hNderiv hx).deriv, (hNderiv hy).deriv]
    have hxy' : x + delta ≤ y + delta := by linarith
    have hpow : (y+delta)^(epsilon-1) ≤ (x+delta)^(epsilon-1) :=
      Real.rpow_le_rpow_of_nonpos (hbase x hx.le) hxy' (by linarith)
    exact mul_le_mul_of_nonpos_left hpow (le_of_lt he1)
  have hNcont : ContinuousOn N (Ici 0) := hfcont.congr fun x hx => by
    dsimp only [N, f]
    rw [max_eq_left hx]
  have hNconvex : ConvexOn ℝ (Ici 0) N :=
    MonotoneOn.convexOn_of_deriv (convex_Ici 0) hNcont
      (by simpa only [interior_Ici] using hNdiff) (by
        simpa only [interior_Ici] using hNmonoDeriv)
  have hNpos (r : ℝ) : 0 < N r := by
    apply Real.rpow_pos_of_pos
    exact add_pos_of_nonneg_of_pos (le_max_right r 0) hdelta
  have hNle (r : ℝ) : N r ≤ delta^epsilon := by
    dsimp only [N]
    apply Real.rpow_le_rpow_of_nonpos hdelta
      (by calc
        delta = 0 + delta := by ring
        _ ≤ max r 0 + delta := add_le_add (le_max_right r 0) le_rfl)
      (le_of_lt he1)
  have hNc : Continuous N := by
    dsimp only [N]
    exact ((continuous_id.max continuous_const).add continuous_const).rpow_const
      (fun y => Or.inl (add_pos_of_nonneg_of_pos (le_max_right y 0) hdelta).ne')
  have hF (x : ℝ) : HasDerivAt F (N x) x := by
    dsimp only [F]
    simpa only [N, zero_add] using
      (intervalIntegral.integral_hasDerivAt_right (hNc.intervalIntegrable 0 x)
        hNc.aestronglyMeasurable.stronglyMeasurableAtFilter hNc.continuousAt)
  have hnegFderiv (x : ℝ) : HasDerivAt (fun r => -F r) (-N x) x := (hF x).neg
  have hnegFdiff : Differentiable ℝ (fun r => -F r) := fun x => (hnegFderiv x).differentiableAt
  have hnegFmono : Monotone (deriv (fun r => -F r)) := by
    intro x y hxy
    rw [(hnegFderiv x).deriv, (hnegFderiv y).deriv]
    exact neg_le_neg (hNanti hxy)
  have hnegFconvex : ConvexOn ℝ univ (fun r => -F r) :=
    hnegFmono.convexOn_univ_of_deriv hnegFdiff
  have hFformula (r : ℝ) (hr : 0 ≤ r) :
      F r = ((r+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon) := by
    have hD (s : ℝ) (hs : s ∈ uIcc 0 r) :
        HasDerivAt (fun z : ℝ => ((z+delta)^(1+epsilon)-delta^(1+epsilon))/(1+epsilon))
          (N s) s := by
      rw [uIcc_of_le hr] at hs
      have hsp : 0 < s+delta := add_pos_of_nonneg_of_pos hs.1 hdelta
      have hpow := ((hasDerivAt_id s).add_const delta).rpow_const
        (p := 1+epsilon) (Or.inl hsp.ne')
      have hder : HasDerivAt (fun z : ℝ => (z+delta)^(1+epsilon))
          ((1+epsilon)*(s+delta)^epsilon) s := by
        convert! hpow using 1
        simp only [id_eq]
        rw [show 1+epsilon-1=epsilon by ring]
        ring
      have hder' := (hder.sub_const (delta^(1+epsilon))).div_const (1+epsilon)
      have hNs : N s = (s+delta)^epsilon := by
        dsimp only [N]
        rw [max_eq_left hs.1]
      convert! hder' using 1
      rw [hNs]
      field_simp [ne_of_gt hden]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (hNc.intervalIntegrable 0 r)
    dsimp only [F]
    rw [hi]
    simp only [zero_add, sub_self, zero_div, sub_zero]
  refine ⟨⟨L,hNLip⟩,hNanti,hNconvex,?_,?_,hnegFconvex,?_,?_⟩
  · intro r
    exact ⟨hNpos r,hNle r⟩
  · exact hF
  · intro r hr
    exact hNderiv hr
  · exact hFformula

end Wiener.LocalEnergy.Degenerate
