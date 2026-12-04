/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Variational.TruncatedCost
import PParabolic.Capacity.Variational.FiniteTraceEstimate
import PParabolic.Capacity.Capacity.SmoothTestDuality
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction

/-! Large normalized horizons for the finite trace estimate. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

private theorem large_horizon_trace_remainder_decay
    (p : PParabolic.Exponent) (hp : 2 < p.val) (C_D : ℝ) :
    ∃ T_D : ℝ, 0 < T_D ∧
      ∀ T : ℝ, T_D ≤ T → C_D ^ 2 * T ^ (-(2 / p.val)) ≤ 1 := by
  have hpow : Tendsto (fun T : ℝ => T ^ (-(2 / p.val))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by
      have hp0 : 0 < p.val := lt_trans zero_lt_two hp
      positivity)
  have hdecay : Tendsto (fun T : ℝ => C_D ^ 2 * T ^ (-(2 / p.val)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hpow
  have hEventually : ∀ᶠ T : ℝ in atTop,
      C_D ^ 2 * T ^ (-(2 / p.val)) < 1 :=
    hdecay.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨T₀, hT₀⟩ := (eventually_atTop.1 hEventually)
  refine ⟨max 1 (T₀ + 1), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  · intro T hT
    have hT₀' : T₀ ≤ T := by
      have hle : T₀ + 1 ≤ max 1 (T₀ + 1) := le_max_right _ _
      linarith
    exact le_of_lt (hT₀ T hT₀')

private theorem ennreal_rpow_iSup {ι : Sort*}
    (f : ι → ℝ≥0∞) (q : ℝ) (hq : 0 < q) :
    (⨆ i, f i) ^ q = ⨆ i, (f i) ^ q := by
  apply le_antisymm
  · let B := ⨆ i, (f i) ^ q
    have hpow : (B ^ q⁻¹) ^ q = B := by
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    have hbound : ∀ i, f i ≤ B ^ q⁻¹ := by
      intro i
      apply (ENNReal.rpow_le_rpow_iff hq).mp
      rw [hpow]
      exact le_iSup (fun j => (f j) ^ q) i
    calc
      (⨆ i, f i) ^ q ≤ (B ^ q⁻¹) ^ q :=
        ENNReal.rpow_le_rpow (iSup_le hbound) hq.le
      _ = B := hpow
  · exact iSup_le fun i =>
      ENNReal.rpow_le_rpow (le_iSup f i) hq.le

private theorem lintegral_spaceTimeMeasure {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      f (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
    ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
  exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
    (n := n) b T).lintegral_map f).symm

private theorem intrinsicDualCost_eq_action_norm {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (hbt : b < T) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    intrinsicDualCost p D.carrier b T φ =
      ENNReal.ofReal ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
        (n := n) (hn := hn) (p := p) (D := D.carrier)
        (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        b T φ hφ hcφ‖ ^ p.dual.val := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b T
  let SourceTests := {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Q ∧
      (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
            (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ≤ 1}
  let IntrinsicTests := IntrinsicTestClass p D.carrier b T
  have henergy (f : PParabolic.Space n × ℝ → ℝ) :
      (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
            (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ≤ 1 ↔
      intrinsicGradientCost p D.carrier b T f ≤ 1 := by
    unfold intrinsicGradientCost
    have hmap := lintegral_spaceTimeMeasure D.carrier b T
      (fun z => ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val)
    change (∫⁻ z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T,
        (fun z => ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val)
          (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ≤ 1 ↔
      (∫⁻ z, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) ≤ 1
    rw [hmap]
  let toIntrinsic : SourceTests → IntrinsicTests := fun f =>
    ⟨⟨f.val, f.property.1, f.property.2.1,
      by simpa [Q, PParabolic.spaceTimeCylinder] using f.property.2.2.1⟩,
      (henergy f.val).1 f.property.2.2.2⟩
  let toSource : IntrinsicTests → SourceTests := fun f =>
    ⟨f.val.val, f.val.property.1, f.val.property.2.1,
      by simpa [Q, PParabolic.spaceTimeCylinder] using f.val.property.2.2,
      (henergy f.val.val).2 f.property⟩
  have hpair (f : SourceTests) :
      ENNReal.ofReal |∫ z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T,
        φ (z.1, z.2.val) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val
            (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T| =
      ENNReal.ofReal |∫ z,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (toIntrinsic f).val.val z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T| := by
    have hint := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
      D.carrier b T
      (fun z => φ z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val z)
    change ENNReal.ofReal |∫ z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T,
        (fun z => φ z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val z)
          (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T| =
      ENNReal.ofReal |∫ z,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T|
    rw [hint]
  have hsup :
      (⨆ f : SourceTests, ENNReal.ofReal |∫ z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T,
        φ (z.1, z.2.val) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val
            (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T|) =
      (⨆ f : IntrinsicTests, ENNReal.ofReal |∫ z,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          f.val.val z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T|) := by
    apply le_antisymm
    · refine iSup_le fun f => ?_
      rw [hpair f]
      exact le_iSup_of_le (toIntrinsic f) le_rfl
    · refine iSup_le fun f => ?_
      let g := toSource f
      have hpair' :
          ENNReal.ofReal |∫ z : PParabolic.Space n ×
            PParabolic.FunctionSpaces.Evolution.Time b T,
            φ (z.1, z.2.val) *
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g.val
                (z.1, z.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T| =
          ENNReal.ofReal |∫ z,
            φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              f.val.val z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T| := by
        have hint := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
          D.carrier b T
          (fun z => φ z *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val.val z)
        change ENNReal.ofReal |∫ z : PParabolic.Space n ×
            PParabolic.FunctionSpaces.Evolution.Time b T,
            (fun z => φ z *
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val.val z)
              (z.1, z.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T| =
          ENNReal.ofReal |∫ z,
            φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val.val z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T|
        rw [hint]
      rw [← hpair']
      exact le_iSup_of_le g le_rfl
  have hnorm := PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_norm_eq_iSup_tests
    (n := n) (hn := hn) (p := p) (D := D.carrier)
    (ho := D.geometry.1) (hb := D.geometry.2.2.1)
    b T hbt φ hφ hcφ
  have hnorm' : ENNReal.ofReal ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      b T φ hφ hcφ‖ =
      ⨆ f : SourceTests, ENNReal.ofReal |∫ z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T,
        φ (z.1, z.2.val) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val
            (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T| := by
    simpa [SourceTests, Q] using hnorm
  unfold intrinsicDualCost
  calc
    _ = (⨆ f : IntrinsicTests, ENNReal.ofReal |∫ z,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            f.val.val z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T|) ^
        p.dual.val := by
      exact (ennreal_rpow_iSup
        (fun f : IntrinsicTests => ENNReal.ofReal |∫ z,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            f.val.val z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T|)
        p.dual.val p.dual.pos).symm
    _ = _ := by rw [← hsup, ← hnorm']

private theorem truncated_wcost_eq_intrinsic_costs {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) :
    truncatedWCost p D b T φ =
      intrinsicGradientCost p D.carrier b T φ +
        intrinsicDualCost p D.carrier b T φ := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b T
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier b T = volume.restrict Q := by
    dsimp [Q, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let RootTests := {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Q ∧
      (∫⁻ z in Q, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
        ∂volume) ≤ 1}
  let IntrinsicTests := IntrinsicTestClass p D.carrier b T
  have henergy (f : PParabolic.Space n × ℝ → ℝ) :
      (∫⁻ z, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) ≤ 1 ↔
      (∫⁻ z in Q, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
        ∂volume) ≤ 1 := by
    rw [hmeasure]
  let toIntrinsic : RootTests → IntrinsicTests := fun f =>
    ⟨⟨f.val, f.property.1, f.property.2.1,
      by simpa [Q, PParabolic.spaceTimeCylinder] using f.property.2.2.1⟩,
      (henergy f.val).2 f.property.2.2.2⟩
  let toRoot : IntrinsicTests → RootTests := fun f =>
    ⟨f.val.val, f.val.property.1, f.val.property.2.1,
      by simpa [Q, PParabolic.spaceTimeCylinder] using f.val.property.2.2,
      (henergy f.val.val).1 f.property⟩
  have hpair (f : RootTests) :
      ENNReal.ofReal |∫ z in Q,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val z
        ∂volume| =
      ENNReal.ofReal |∫ z,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (toIntrinsic f).val.val z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T| := by
    rw [hmeasure]
  have hdualRaw :
      (⨆ f : RootTests, ENNReal.ofReal |∫ z in Q,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val z
        ∂volume|) =
      (⨆ f : IntrinsicTests, ENNReal.ofReal |∫ z,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          f.val.val z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          D.carrier b T|) := by
    apply le_antisymm
    · refine iSup_le fun f => ?_
      rw [hpair f]
      exact le_iSup_of_le (toIntrinsic f) le_rfl
    · refine iSup_le fun f => ?_
      let g := toRoot f
      have hpair' :
          ENNReal.ofReal |∫ z in Q,
            φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g.val z
            ∂volume| =
          ENNReal.ofReal |∫ z,
            φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              f.val.val z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T| := by
        rw [hmeasure]
      rw [← hpair']
      exact le_iSup_of_le g le_rfl
  have hdualPower :
      (⨆ f : RootTests, ENNReal.ofReal |∫ z in Q,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val z
        ∂volume|) ^ p.dual.val =
      intrinsicDualCost p D.carrier b T φ := by
    rw [hdualRaw]
    unfold intrinsicDualCost
    exact ennreal_rpow_iSup _ _ p.dual.pos
  have hgrad :
      (∫⁻ z in Q, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
        ∂volume) = intrinsicGradientCost p D.carrier b T φ := by
    unfold intrinsicGradientCost
    rw [hmeasure]
  change (∫⁻ z in Q, ENNReal.ofReal
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
      ∂volume) +
      (⨆ f : RootTests, ENNReal.ofReal |∫ z in Q,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val z
        ∂volume|) ^ p.dual.val = _
  rw [hgrad, hdualPower]

private theorem finite_trace_cost_eq_wcost_toReal {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T S : ℝ)
    (hT : 0 < T) (hS : 0 < S)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : tsupport v ⊆ D.carrier ×ˢ Set.Iio S) :
    finiteTraceCost hn p D T v hv hcv =
      (truncatedWCost p D 0 T v).toReal := by
  let G : ℝ≥0∞ := ∫⁻ z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
          (z.1, z.2.val)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T
  let A := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
    (n := n) (hn := hn) (p := p) (D := D.carrier)
    (ho := D.geometry.1) (hb := D.geometry.2.2.1) 0 T v hv hcv
  have hG : G = intrinsicGradientCost p D.carrier 0 T v := by
    dsimp [G, intrinsicGradientCost]
    exact lintegral_spaceTimeMeasure D.carrier 0 T
      (fun z => ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z‖ ^ p.val)
  have hfinite : truncatedWCost p D 0 T v ≠ ⊤ :=
    truncatedWCost_ne_top_of_smooth_compact_support
      hn p D 0 S hS v hv hcv hsv T
  have hparts := truncated_wcost_eq_intrinsic_costs p D 0 T v
  have hpartsFinite :
      intrinsicGradientCost p D.carrier 0 T v ≠ ⊤ ∧
      intrinsicDualCost p D.carrier 0 T v ≠ ⊤ := by
    rw [hparts] at hfinite
    exact ENNReal.add_ne_top.mp hfinite
  have hGfinite : G ≠ ⊤ := by rw [hG]; exact hpartsFinite.1
  have hdual := intrinsicDualCost_eq_action_norm
    hn p D 0 T hT v hv hcv
  have hcostExtended :
      ENNReal.ofReal (G.toReal + ‖A‖ ^ p.dual.val) =
        truncatedWCost p D 0 T v := by
    have hpowNonneg : 0 ≤ ‖A‖ ^ p.dual.val :=
      Real.rpow_nonneg (norm_nonneg _) _
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hpowNonneg,
      ENNReal.ofReal_toReal hGfinite, hG,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.dual.pos.le,
      ← hdual]
    exact hparts.symm
  have hsumNonneg : 0 ≤ G.toReal + ‖A‖ ^ p.dual.val :=
    add_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  unfold finiteTraceCost
  change G.toReal + ‖A‖ ^ p.dual.val =
    (truncatedWCost p D 0 T v).toReal
  calc
    _ = (ENNReal.ofReal (G.toReal + ‖A‖ ^ p.dual.val)).toReal :=
      (ENNReal.toReal_ofReal hsumNonneg).symm
    _ = _ := by rw [hcostExtended]

/-- AKP: one domain-
dependent horizon threshold makes the finite-trace remainder at most one for
every smooth compactly supported competitor whose intrinsic truncated cost is
one.
The resulting trace coefficient is `2 ^ p.dual.val + 1`, independent of the
reference domain. -/
theorem slice_energy_le_const_of_large_horizon_and_unit_cost {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) :
    ∃ T_D : ℝ, 0 < T_D ∧
      ∀ T : ℝ, T_D ≤ T →
        ∀ (v : PParabolic.Space n × ℝ → ℝ)
          (_hv : ContDiff ℝ (∞ : ℕ∞ω) v) (_hcv : HasCompactSupport v)
          (_hsv : tsupport v ⊆ D.carrier ×ˢ (Set.univ : Set ℝ)),
          truncatedWCost p D 0 T v = 1 →
          ∀ t : Set.Icc (0 : ℝ) T,
            (∫ x, v (x, t.1) ^ 2
              ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤
                (2 : ℝ) ^ p.dual.val + 1 := by
  obtain ⟨C_D, _hC_D, htrace⟩ :=
    slice_energy_le_finiteTraceCost_add_remainder hn p hp D
  obtain ⟨T_D, hT_D, hdecay⟩ :=
    large_horizon_trace_remainder_decay p hp C_D
  refine ⟨T_D, hT_D, ?_⟩
  intro T hT v hv hcv hsv hcost t
  obtain ⟨S, hS, htime⟩ := PParabolic.Capacity.Internal.Capacity.exists_source_horizon (n := n) 0 v hcv
  have hsv' : tsupport v ⊆ D.carrier ×ˢ Set.Iio S := by
    intro z hz
    refine ⟨(hsv hz).1, ?_⟩
    exact (htime hz).2
  have htraceCost := finite_trace_cost_eq_wcost_toReal
    hn p D T S (lt_of_lt_of_le hT_D hT) hS v hv hcv hsv'
  have hfiniteTraceCost : finiteTraceCost hn p D T v hv hcv = 1 := by
    rw [htraceCost, hcost]
    simp
  have hbound := htrace T (lt_of_lt_of_le hT_D hT) v hv hcv hsv t
  rw [hfiniteTraceCost] at hbound
  have hsmall := hdecay T hT
  have hbound' :
    (∫ x, v (x, t.1) ^ 2
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤
        (2 : ℝ) ^ p.dual.val + C_D ^ 2 * T ^ (-(2 / p.val)) := by
    simpa using hbound
  exact hbound'.trans (by
    simpa [add_comm] using
      add_le_add_right hsmall ((2 : ℝ) ^ p.dual.val))


end PParabolic.GeneralReference
