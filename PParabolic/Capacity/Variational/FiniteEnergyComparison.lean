/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.GeneralReference.VariationalCapacity
public import PParabolic.Capacity.Variational.EnergyCompetitors
public import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
public import PParabolic.Existence.HomogeneousReplacement.Terminal.UniformEnergy
import PParabolic.Capacity.Variational.BackwardCompetitor
public import PParabolic.Capacity.Variational.TruncatedCost
import PParabolic.Capacity.Variational.IntrinsicNormalization
import PParabolic.Capacity.Variational.SmoothMajorant
import PParabolic.Capacity.Variational.FiniteTraceEstimate
import PParabolic.Capacity.Capacity.SmoothTestDuality
import PParabolic.Existence.HomogeneousReplacement.Terminal.DualTesting
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-horizon variational capacity compared with intrinsic energy. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

/-- AKP Definition 2.6: the finite-horizon intrinsic variational capacity is
the infimum of the squared nonnegative intrinsic roots of smooth compactly
supported majorants. The parameter `S` records a strict finite upper time
bound for the support; the root equation is independent of that bound when
the root is positive. -/
def finiteVariationalCapacity {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ)
    (K : Set (PParabolic.Space n × ℝ)) : ℝ≥0∞ :=
  sInf {a : ℝ≥0∞ | ∃ (φ : PParabolic.Space n × ℝ → ℝ) (S lam : ℝ),
    ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ D.carrier ×ˢ Set.Iio S ∧ 0 < S ∧
    (∀ z, Set.indicator K (fun _ => (1 : ℝ)) z ≤ φ z) ∧ 0 ≤ lam ∧
    a = ENNReal.ofReal (lam ^ 2) ∧
    ENNReal.ofReal (lam ^ 2) =
      PParabolic.GeneralReference.intrinsicEquationCost p D T S φ lam}

/-- AKP Theorem 4.6. Build the finite energy datum on the intrinsic root window while
retaining the same domain, compact set and height field. -/
def intrinsicEnergyDatum {n : ℕ}
    (d : PParabolic.GeneralReference.CapacityDatum n) (p : PParabolic.Exponent)
    (lam : ℝ) (hbottom : d.bottom = 0) (hlam : 0 < lam)
    (htrans : d.compactSet ⊆ d.domain.carrier ×ˢ
      Set.Ioo 0 (d.top * Real.rpow lam (2 - p.val))) :
    PParabolic.GeneralReference.CapacityDatum n :=
  { toReferenceCylinder :=
      { domain := d.domain
        bottom := 0
        top := d.top * Real.rpow lam (2 - p.val)
        bottom_lt_top := by
          have hT : 0 < d.top := by rw [← hbottom]; exact d.bottom_lt_top
          exact mul_pos hT (Real.rpow_pos_of_pos hlam _) }
    height := d.height
    compactSet := d.compactSet
    height_pos := d.height_pos
    isCompact := d.isCompact
    subset := by
      simpa [PParabolic.GeneralReference.cylinder,
        PParabolic.spaceTimeCylinder] using htrans }

private theorem energy_var_ennreal_rpow_i_sup {ι : Sort*}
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

private theorem energy_var_lintegral_space_time_measure {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      f (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
    ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
  exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
    (n := n) b T).lintegral_map f).symm

private theorem energy_var_intrinsic_dual_cost_eq_action_norm {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (hbt : b < T) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    PParabolic.GeneralReference.intrinsicDualCost p D.carrier b T φ =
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
  let IntrinsicTests := PParabolic.GeneralReference.IntrinsicTestClass p D.carrier b T
  have henergy (f : PParabolic.Space n × ℝ → ℝ) :
      (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
            (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ≤ 1 ↔
      PParabolic.GeneralReference.intrinsicGradientCost p D.carrier b T f ≤ 1 := by
    unfold PParabolic.GeneralReference.intrinsicGradientCost
    have hmap := energy_var_lintegral_space_time_measure D.carrier b T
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
  unfold PParabolic.GeneralReference.intrinsicDualCost
  calc
    _ = (⨆ f : IntrinsicTests, ENNReal.ofReal |∫ z,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            f.val.val z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T|) ^
        p.dual.val := by
      exact (energy_var_ennreal_rpow_i_sup
        (fun f : IntrinsicTests => ENNReal.ofReal |∫ z,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            f.val.val z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T|)
        p.dual.val p.dual.pos).symm
    _ = _ := by rw [← hsup, ← hnorm']

private theorem energy_var_truncated_wcost_eq_intrinsic_costs {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.GeneralReference.truncatedWCost p D b T φ =
      PParabolic.GeneralReference.intrinsicGradientCost p D.carrier b T φ +
        PParabolic.GeneralReference.intrinsicDualCost p D.carrier b T φ := by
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
  let IntrinsicTests := PParabolic.GeneralReference.IntrinsicTestClass p D.carrier b T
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
      PParabolic.GeneralReference.intrinsicDualCost p D.carrier b T φ := by
    rw [hdualRaw]
    unfold PParabolic.GeneralReference.intrinsicDualCost
    exact energy_var_ennreal_rpow_i_sup _ _ p.dual.pos
  have hgrad :
      (∫⁻ z in Q, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
        ∂volume) = PParabolic.GeneralReference.intrinsicGradientCost p D.carrier b T φ := by
    unfold PParabolic.GeneralReference.intrinsicGradientCost
    rw [hmeasure]
  change (∫⁻ z in Q, ENNReal.ofReal
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
      ∂volume) +
      (⨆ f : RootTests, ENNReal.ofReal |∫ z in Q,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f.val z
        ∂volume|) ^ p.dual.val = _
  rw [hgrad, hdualPower]

private theorem energy_var_finite_trace_cost_eq_wcost_to_real {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T S : ℝ)
    (hT : 0 < T) (hS : 0 < S)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v)
    (hsv : tsupport v ⊆ D.carrier ×ˢ Set.Iio S) :
    PParabolic.GeneralReference.finiteTraceCost hn p D T v hv hcv =
      (PParabolic.GeneralReference.truncatedWCost p D 0 T v).toReal := by
  let G : ℝ≥0∞ := ∫⁻ z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
          (z.1, z.2.val)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T
  let A := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
    (n := n) (hn := hn) (p := p) (D := D.carrier)
    (ho := D.geometry.1) (hb := D.geometry.2.2.1) 0 T v hv hcv
  have hG : G = PParabolic.GeneralReference.intrinsicGradientCost p D.carrier 0 T v := by
    dsimp [G, PParabolic.GeneralReference.intrinsicGradientCost]
    exact energy_var_lintegral_space_time_measure D.carrier 0 T
      (fun z => ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z‖ ^ p.val)
  have hfinite : PParabolic.GeneralReference.truncatedWCost p D 0 T v ≠ ⊤ :=
    PParabolic.GeneralReference.truncatedWCost_ne_top_of_smooth_compact_support
      hn p D 0 S hS v hv hcv hsv T
  have hparts := energy_var_truncated_wcost_eq_intrinsic_costs p D 0 T v
  have hpartsFinite :
      PParabolic.GeneralReference.intrinsicGradientCost p D.carrier 0 T v ≠ ⊤ ∧
      PParabolic.GeneralReference.intrinsicDualCost p D.carrier 0 T v ≠ ⊤ := by
    rw [hparts] at hfinite
    exact ENNReal.add_ne_top.mp hfinite
  have hGfinite : G ≠ ⊤ := by rw [hG]; exact hpartsFinite.1
  have hdual := energy_var_intrinsic_dual_cost_eq_action_norm
    hn p D 0 T hT v hv hcv
  have hcostExtended :
      ENNReal.ofReal (G.toReal + ‖A‖ ^ p.dual.val) =
        PParabolic.GeneralReference.truncatedWCost p D 0 T v := by
    have hpowNonneg : 0 ≤ ‖A‖ ^ p.dual.val :=
      Real.rpow_nonneg (norm_nonneg _) _
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hpowNonneg,
      ENNReal.ofReal_toReal hGfinite, hG,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.dual.pos.le,
      ← hdual]
    exact hparts.symm
  have hsumNonneg : 0 ≤ G.toReal + ‖A‖ ^ p.dual.val :=
    add_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  unfold PParabolic.GeneralReference.finiteTraceCost
  change G.toReal + ‖A‖ ^ p.dual.val =
    (PParabolic.GeneralReference.truncatedWCost p D 0 T v).toReal
  calc
    _ = (ENNReal.ofReal (G.toReal + ‖A‖ ^ p.dual.val)).toReal :=
      (ENNReal.toReal_ofReal hsumNonneg).symm
    _ = _ := by rw [hcostExtended]

private theorem energy_var_gradient_lintegral_to_real {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T : ℝ)
    (_hT : 0 < T) (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) (hcv : HasCompactSupport v) :
    (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
          (z.1, z.2.val)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T).toReal =
    ∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
        (z.1, z.2.val)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier 0 T
  let g := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v
  let : IsFiniteMeasure μ :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      D.geometry.2.2.1 0 T
  let gT := fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time 0 T => g (z.1, z.2.val)
  have hgcont : Continuous g :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hv.of_le (by norm_num))
  have hgcomp : HasCompactSupport g :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcv
  obtain ⟨C, hC⟩ := hgcomp.exists_bound_of_continuous hgcont
  have hmap : Continuous (fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time 0 T => (z.1, z.2.val)) := by fun_prop
  have hmem : MemLp gT p.q μ := by
    apply MemLp.of_bound ((hgcont.comp hmap).aestronglyMeasurable) C
    filter_upwards with z
    exact hC (z.1, z.2.val)
  have hint : Integrable (fun z => ‖gT z‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ ‖gT z‖ ^ p.val :=
    Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hpoint (z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      ENNReal.ofReal (‖gT z‖ ^ p.val) = ENNReal.ofReal ‖gT z‖ ^ p.val := by
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hlin :
      (∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ENNReal.ofReal ‖gT z‖ ^ p.val ∂μ) =
      ENNReal.ofReal (∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ‖gT z‖ ^ p.val ∂μ) := by
    calc
      _ = ∫⁻ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ENNReal.ofReal (‖gT z‖ ^ p.val) ∂μ := by
        apply lintegral_congr_ae
        exact Filter.Eventually.of_forall fun z => (hpoint z).symm
      _ = ENNReal.ofReal (∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ‖gT z‖ ^ p.val ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm
  have hreal_nonneg : 0 ≤
      ∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ‖gT z‖ ^ p.val ∂μ := integral_nonneg_of_ae hnonneg
  rw [hlin, ENNReal.toReal_ofReal hreal_nonneg]

/-- For a literal finite union of solid cylinders and any genuine finite-energy
competitor, the corrected backward-order construction and the uniform
smoother select one actual smooth majorant. Its finite gradient-plus-dual
cost is bounded by a coefficient depending only on `n` and `p` times the
original competitor cost. This is the same-witness estimate used in the
intrinsic-root comparison. -/

theorem energy_variational_forward_smooth_of_competitor
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (m : ℕ) (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ j i, lo j i < hi j i) (htime : ∀ j, s j < t j)
    (hK : d.compactSet = ⋃ j : Fin m,
      Set.Icc (lo j) (hi j) ×ˢ Set.Icc (s j) (t j))
    (u₀ : PParabolic.Space n × ℝ → ℝ)
    (G₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hcompetitor : PParabolic.GeneralReference.IsEnergyCompetitor p d u₀ G₀) :
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ∃ hw : ContDiff ℝ (∞ : ℕ∞ω) w,
      ∃ hc : HasCompactSupport w,
        tsupport w ⊆ d.domain.carrier ×ˢ (Set.univ : Set ℝ) ∧
        (∀ z, 0 ≤ w z) ∧ (∀ z ∈ d.compactSet, 1 ≤ w z) ∧
        let A := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := d.domain.carrier)
          (ho := d.domain.geometry.1) (hb := d.domain.geometry.2.2.1)
          d.bottom d.top w hw hc
        (∫ z,
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
            (z.1, z.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
            d.domain.carrier d.bottom d.top) +
            ‖A‖ ^ p.dual.val ≤
          (12 * (2 * 8 ^ n) ^ p.val * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p) *
            (PParabolic.GeneralReference.energyCost p d u₀ G₀).toReal := by
  have hback := PParabolic.Capacity.Internal.Variational.exists_ordered_backward_competitor hn p hp2
  rcases hback with ⟨hCpos, hback⟩
  rcases hback d u₀ G₀ hcompetitor with
    ⟨Gc, hclip, hclipCost, U, HU, w₀, hagree, hweak, hgradientOld,
      hw₀, hwvalue, hbounded, hHray, τ, hTτ, hτwindow, huτ, hMS,
      hUenergy, hwgradient, hET, V, z, dTilde, v, Gv,
      hproducer, horder, hderivativeCost, hgradientCost, hrest⟩
  rcases hrest with ⟨hzT, hdT, hafterProfiles⟩
  rcases hafterProfiles with ⟨hjointT, hafterJoint⟩
  rcases hafterJoint with ⟨hvT, hafterValue⟩
  rcases hafterValue with ⟨hGT, hafterGradient⟩
  rcases hafterGradient with ⟨hsharedT, hafterShared⟩
  rcases hafterShared with ⟨hderivT, hafterDerivative⟩
  rcases hafterDerivative with ⟨heqT, hafterEquation⟩
  rcases hafterEquation with ⟨hweakT, hafterWeakTest⟩
  rcases hafterWeakTest with ⟨hW, hafterMajorant⟩
  rcases hafterMajorant with ⟨hmajor, hbackCost⟩
  let ι : PParabolic.FunctionSpaces.Evolution.Time d.bottom d.top →
      PParabolic.FunctionSpaces.Evolution.Time d.bottom τ :=
    PParabolic.Existence.Evolution.horizonTimeInclusion (b := d.bottom)
      (le_of_lt hTτ)
  let zTfun := fun t => z (ι t)
  let dTfun := fun t => dTilde (ι t)
  let zT := hzT.toLp zTfun
  let dT' := hdT.toLp dTfun
  let L_T := PParabolic.Existence.Internal.Replacement.backwardDerivativeFunctional hn p d.domain
    d.bottom d.top dT'
  have hW' := hW
  have hmajor' := hmajor
  obtain ⟨w, hw, hc, hsupport, hnonneg, hcontact, hsmoothCost, _hdual⟩ :=
    PParabolic.GeneralReference.exists_smooth_majorant_with_action_and_gradient_bounds hn p hp2 d.domain d.bottom_lt_top
      m lo hi s t hbox htime d.compactSet hK d.isCompact d.subset
      zT L_T hW' hmajor'
  refine ⟨w, hw, hc, hsupport, hnonneg, hcontact, ?_⟩
  dsimp only
  calc
    (∫ z,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          d.domain.carrier d.bottom d.top) +
        ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := d.domain.carrier)
          (ho := d.domain.geometry.1) (hb := d.domain.geometry.2.2.1)
          d.bottom d.top w hw hc‖ ^ p.dual.val ≤
      2 * (2 * 8 ^ n) ^ p.val * (‖zT‖ ^ p.val + ‖L_T‖ ^ p.dual.val) :=
        hsmoothCost
    _ ≤ 2 * (2 * 8 ^ n) ^ p.val *
        (6 * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
          (PParabolic.GeneralReference.energyCost p d u₀ G₀).toReal) := by
      exact mul_le_mul_of_nonneg_left hbackCost (by positivity)
    _ = (12 * (2 * 8 ^ n) ^ p.val * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p) *
        (PParabolic.GeneralReference.energyCost p d u₀ G₀).toReal := by ring

/-- AKP Theorem 4.6. For a finite union of solid cylinders, a positive intrinsic root,
and the associated transformed finite energy datum, the finite-horizon
variational capacity is bounded by a coefficient depending only on `n,p`
times the genuine energy capacity. -/

theorem finiteVariationalCapacity_le_energyCapacity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hbottom : d.bottom = 0) (hheight : d.height = 1)
    (m : ℕ) (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ j i, lo j i < hi j i) (htime : ∀ j, s j < t j)
    (hK : d.compactSet = ⋃ j : Fin m,
      Set.Icc (lo j) (hi j) ×ˢ Set.Icc (s j) (t j))
    (lam : ℝ) (hlam : 0 < lam)
    (hroot : ENNReal.ofReal (lam ^ 2) =
      finiteVariationalCapacity p d.domain d.top d.compactSet)
    (htrans : d.compactSet ⊆ d.domain.carrier ×ˢ
      Set.Ioo 0 (d.top * Real.rpow lam (2 - p.val))) :
    finiteVariationalCapacity p d.domain d.top d.compactSet ≤
      ENNReal.ofReal
        (12 * (2 * 8 ^ n) ^ p.val * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p) *
        PParabolic.GeneralReference.energyCapacity p
          (intrinsicEnergyDatum d p lam hbottom hlam htrans) := by
  let e := intrinsicEnergyDatum d p lam hbottom hlam htrans
  let V := finiteVariationalCapacity p d.domain d.top d.compactSet
  let E := PParabolic.GeneralReference.energyCapacity p e
  let B : ℝ := 12 * (2 * 8 ^ n) ^ p.val * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p
  change V ≤ ENNReal.ofReal B * E
  have hCp' := PParabolic.Existence.Internal.Replacement.backward_energy_order_cp_pos p
  have hBpos : 0 < B := by
    dsimp [B]
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)) hCp'
  have hBnonneg : 0 ≤ B := le_of_lt hBpos
  have hTpos : 0 < d.top := by rw [← hbottom]; exact d.bottom_lt_top
  have heHeight : e.height = 1 := by simp [e, intrinsicEnergyDatum, hheight]
  have heK : e.compactSet = ⋃ j : Fin m,
      Set.Icc (lo j) (hi j) ×ˢ Set.Icc (s j) (t j) := by
    simpa [e, intrinsicEnergyDatum] using hK
  by_cases hEtop : E = ⊤
  · rw [hEtop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hBpos))]
    exact le_top
  · have hEfinite : E ≠ ⊤ := hEtop
    have hVreal : V.toReal = lam ^ 2 := by
      change (finiteVariationalCapacity p d.domain d.top d.compactSet).toReal = _
      rw [← hroot]
      exact ENNReal.toReal_ofReal (sq_nonneg lam)
    have hVrealBound : lam ^ 2 ≤ B * E.toReal := by
      by_contra hnot
      have hgap : 0 < lam ^ 2 - B * E.toReal := by linarith
      let ε : ℝ := (lam ^ 2 - B * E.toReal) / (2 * B)
      have hε : 0 < ε := by
        dsimp [ε]
        exact div_pos hgap (mul_pos (by norm_num) hBpos)
      have hEadd : E < ENNReal.ofReal (E.toReal + ε) := by
        calc
          E = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hEfinite).symm
          _ < ENNReal.ofReal (E.toReal + ε) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
      obtain ⟨cost, hcost, hcostlt⟩ := (sInf_lt_iff).mp hEadd
      have hcost' : cost ∈
          (fun q : (PParabolic.Space n × ℝ → ℝ) ×
            (PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =>
              PParabolic.GeneralReference.energyCost p e q.1 q.2) ''
            {q | PParabolic.GeneralReference.IsEnergyCompetitor p e q.1 q.2} := by
        simpa [E, PParabolic.GeneralReference.energyCapacity] using hcost
      rcases (Set.mem_image _ _ _).mp hcost' with ⟨q, hq, hcostEq⟩
      rcases hq with ⟨hsp, hzero, hgrad, hnonneg, hcontact, hcostFinite⟩
      have hcostFinite' : PParabolic.GeneralReference.energyCost p e q.1 q.2 ≠ ⊤ := ne_of_lt hcostFinite
      have hcostRealLt : (PParabolic.GeneralReference.energyCost p e q.1 q.2).toReal <
          E.toReal + ε := by
        have hcostlt' : PParabolic.GeneralReference.energyCost p e q.1 q.2 <
            ENNReal.ofReal (E.toReal + ε) := by
          calc
            PParabolic.GeneralReference.energyCost p e q.1 q.2 = cost := hcostEq
            _ < ENNReal.ofReal (E.toReal + ε) := hcostlt
        have h := (ENNReal.toReal_lt_toReal hcostFinite' ENNReal.ofReal_ne_top).mpr hcostlt'
        rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ E.toReal + ε)] at h
        exact h
      obtain ⟨w, hw, hc, hsupport, hnonnegW, hcontactW, hsmoothCost⟩ :=
        energy_variational_forward_smooth_of_competitor
          hn p hp2 e m lo hi s t hbox htime heK
          q.1 q.2 (by
            refine ⟨hsp, hzero, hgrad, hnonneg, hcontact, ?_⟩
            simpa [e, intrinsicEnergyDatum] using hcostFinite)
      have heTop : e.top = d.top * Real.rpow lam (2 - p.val) := by
        simp [e, intrinsicEnergyDatum]
      have heTopPos : 0 < e.top := by
        rw [heTop]
        exact mul_pos hTpos (Real.rpow_pos_of_pos hlam _)
      obtain ⟨S, hS, htimeS⟩ := PParabolic.Capacity.Internal.Capacity.exists_source_horizon 0 w hc
      have hsupportS : tsupport w ⊆ e.domain.carrier ×ˢ Set.Iio S := by
        intro z hz
        exact ⟨(hsupport hz).1, (htimeS hz).2⟩
      rcases (PParabolic.GeneralReference.existsUnique_intrinsic_clock_root hn p hp2 e.domain d.top S
        hTpos hS w hw hc hsupportS).1 with ⟨lamW, hlamW, _hunique⟩
      have hrootW := hlamW.2
      have hmajor : ∀ z, Set.indicator e.compactSet (fun _ => (1 : ℝ)) z ≤ w z := by
        intro z
        by_cases hz : z ∈ e.compactSet
        · rw [Set.indicator_of_mem hz]
          exact hcontactW z (by simpa [e] using hz)
        · rw [Set.indicator_of_notMem hz]
          exact hnonnegW z
      have hcandidate : ENNReal.ofReal (lamW ^ 2) ∈
          {a : ℝ≥0∞ | ∃ (φ : PParabolic.Space n × ℝ → ℝ) (S lam : ℝ),
            ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
            tsupport φ ⊆ e.domain.carrier ×ˢ Set.Iio S ∧ 0 < S ∧
            (∀ z, Set.indicator e.compactSet (fun _ => (1 : ℝ)) z ≤ φ z) ∧
            0 ≤ lam ∧ a = ENNReal.ofReal (lam ^ 2) ∧
            ENNReal.ofReal (lam ^ 2) =
              PParabolic.GeneralReference.intrinsicEquationCost p e.domain d.top S φ lam} := by
        exact ⟨w, S, lamW, hw, hc, hsupportS, hS, hmajor,
          hlamW.1, rfl, hrootW⟩
      have hVleRoot : V ≤ ENNReal.ofReal (lamW ^ 2) := by
        have hcand' : ENNReal.ofReal (lamW ^ 2) ∈
            {a : ℝ≥0∞ | ∃ (φ : PParabolic.Space n × ℝ → ℝ) (S lam : ℝ),
              ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
              tsupport φ ⊆ d.domain.carrier ×ˢ Set.Iio S ∧ 0 < S ∧
              (∀ z, Set.indicator d.compactSet (fun _ => (1 : ℝ)) z ≤ φ z) ∧
              0 ≤ lam ∧ a = ENNReal.ofReal (lam ^ 2) ∧
              ENNReal.ofReal (lam ^ 2) =
                PParabolic.GeneralReference.intrinsicEquationCost p d.domain d.top S φ lam} := by
          simpa [e, intrinsicEnergyDatum] using hcandidate
        change finiteVariationalCapacity p d.domain d.top d.compactSet ≤ _
        exact sInf_le hcand'
      have hsqLe : lam ^ 2 ≤ lamW ^ 2 := by
        apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg lamW)).mp
        calc
          ENNReal.ofReal (lam ^ 2) = V := by simpa [V] using hroot
          _ ≤ ENNReal.ofReal (lamW ^ 2) := hVleRoot
      have hlamLe : lam ≤ lamW := by
        nlinarith [sq_nonneg (lam - lamW)]
      have hlamWpos : 0 < lamW := lt_of_lt_of_le hlam hlamLe
      have hrootW' : ENNReal.ofReal (lamW ^ 2) =
          PParabolic.GeneralReference.truncatedWCost p e.domain 0
            (d.top * Real.rpow lamW (2 - p.val)) w := by
        simpa [PParabolic.GeneralReference.intrinsicEquationCost, hlamWpos] using hrootW
      have htimeLe : d.top * Real.rpow lamW (2 - p.val) ≤ e.top := by
        rw [heTop]
        apply mul_le_mul_of_nonneg_left _ hTpos.le
        exact Real.rpow_le_rpow_of_nonpos hlam hlamLe (by linarith)
      have hcostWmono :
          PParabolic.GeneralReference.truncatedWCost p e.domain 0
            (d.top * Real.rpow lamW (2 - p.val)) w ≤
          PParabolic.GeneralReference.truncatedWCost p e.domain 0 e.top w :=
        PParabolic.GeneralReference.truncatedWCost_mono p e.domain 0 _ e.top htimeLe w
      have hcostTopFinite : PParabolic.GeneralReference.truncatedWCost p e.domain 0 e.top w ≠ ⊤ :=
        PParabolic.GeneralReference.truncatedWCost_ne_top_of_smooth_compact_support
          hn p e.domain 0 S hS w hw hc hsupportS e.top
      have hrootLEcost : ENNReal.ofReal (lamW ^ 2) ≤
          PParabolic.GeneralReference.truncatedWCost p e.domain 0 e.top w :=
        hrootW'.trans_le hcostWmono
      have hsqCost : lamW ^ 2 ≤
          (PParabolic.GeneralReference.truncatedWCost p e.domain 0 e.top w).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hcostTopFinite).mp hrootLEcost
      have htrace := energy_var_finite_trace_cost_eq_wcost_to_real
        hn p e.domain e.top S heTopPos hS w hw hc hsupportS
      have hgradientConversion := energy_var_gradient_lintegral_to_real
        p e.domain e.top heTopPos w hw hc
      have htraceSmooth :
          (∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 e.top,
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
              (z.1, z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure e.domain.carrier 0 e.top) +
            ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
              (n := n) (hn := hn) (p := p) (D := e.domain.carrier)
              (ho := e.domain.geometry.1) (hb := e.domain.geometry.2.2.1)
              0 e.top w hw hc‖ ^ p.dual.val =
          (PParabolic.GeneralReference.truncatedWCost p e.domain 0 e.top w).toReal := by
        calc
          _ = PParabolic.GeneralReference.finiteTraceCost hn p e.domain e.top w hw hc := by
            dsimp [PParabolic.GeneralReference.finiteTraceCost]
            rw [hgradientConversion]
          _ = _ := htrace
      have hsmoothCost0 :
          (∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 e.top,
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
              (z.1, z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure e.domain.carrier 0 e.top) +
            ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
              (n := n) (hn := hn) (p := p) (D := e.domain.carrier)
              (ho := e.domain.geometry.1) (hb := e.domain.geometry.2.2.1)
              0 e.top w hw hc‖ ^ p.dual.val ≤
          (12 * (2 * 8 ^ n) ^ p.val * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p) *
            (PParabolic.GeneralReference.energyCost p e q.1 q.2).toReal := by
        exact hsmoothCost
      have hcompetitorBound : lam ^ 2 ≤ B * (PParabolic.GeneralReference.energyCost p e q.1 q.2).toReal := by
        have hWleSmooth : lamW ^ 2 ≤
            (∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 e.top,
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
                (z.1, z.2.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure e.domain.carrier 0 e.top) +
              ‖PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
                (n := n) (hn := hn) (p := p) (D := e.domain.carrier)
                (ho := e.domain.geometry.1) (hb := e.domain.geometry.2.2.1)
                0 e.top w hw hc‖ ^ p.dual.val := by
          calc
            lamW ^ 2 ≤ (PParabolic.GeneralReference.truncatedWCost p e.domain 0 e.top w).toReal := hsqCost
            _ = _ := htraceSmooth.symm
        calc
          lam ^ 2 ≤ lamW ^ 2 := hsqLe
          _ ≤ _ := hWleSmooth.trans hsmoothCost0
      have hcompetitorBound' : lam ^ 2 ≤
          B * (PParabolic.GeneralReference.energyCost p e q.1 q.2).toReal := by
        simpa [B] using hcompetitorBound
      have hrootBound : lam ^ 2 ≤ B * (E.toReal + ε) := by
        have hmul := mul_lt_mul_of_pos_left hcostRealLt hBpos
        exact le_of_lt (hcompetitorBound'.trans_lt (by simpa using hmul))
      have hεeq : B * (E.toReal + ε) =
          (lam ^ 2 + B * E.toReal) / 2 := by
        dsimp [ε]
        field_simp
        ring
      linarith
    have hfinalReal : lam ^ 2 ≤ B * E.toReal := hVrealBound
    calc
      V = ENNReal.ofReal (lam ^ 2) := hroot.symm
      _ ≤ ENNReal.ofReal (B * E.toReal) := ENNReal.ofReal_le_ofReal hfinalReal
      _ = ENNReal.ofReal B * E := by
        rw [ENNReal.ofReal_mul hBnonneg, ENNReal.ofReal_toReal hEfinite]

end PParabolic.GeneralReference

end
