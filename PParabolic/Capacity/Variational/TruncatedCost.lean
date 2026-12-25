/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.Continuation
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Real.MonotoneRoots
import PParabolic.Analysis.TestFunctions.SupportBounds
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.Testing.TestDerivatives
import PParabolic.Equation.Weak.Testing.TestTimeDerivative
import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
import PParabolic.Regularity.Power.JointCutoff

/-! Smooth gradient costs and truncated variational costs used in intrinsic normalization. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference


/-- Multiplication by a time cutoff in `[0,1]` cannot increase the spatial
gradient cost on the continuation of a reference domain. -/
theorem lintegral_testSpatialGradient_mul_time_le {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b : ℝ) (χ : ℝ → ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hχ01 : ∀ s, χ s ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun y => χ y.2 * v y) z‖ ^ p.val) ≤
    ∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z‖ ^ p.val := by
  apply setLIntegral_mono_ae'
    (D.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet)
  filter_upwards with z
  rw [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient_mul_time χ v hχ hv z, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (hχ01 z.2).1]
  intro _
  rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (hχ01 z.2).1 (norm_nonneg _)) p.pos.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow
    (mul_nonneg (hχ01 z.2).1 (norm_nonneg _)) ?_ p.pos.le
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 z.2).2

/-- AKP: the literal
spatial-gradient energy on one finite cylinder. -/
def intrinsicGradientCost {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T

/-- AKP: normalized
smooth tests on one finite cylinder. -/
def IntrinsicTestClass {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ) :=
  {ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) //
    intrinsicGradientCost p D b T ψ.val ≤ 1}

/-- AKP: the `p'` power
of the normalized smooth-test dual supremum on a finite cylinder. -/
def intrinsicDualCost {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ ψ : IntrinsicTestClass p D b T,
    ENNReal.ofReal |∫ z, φ z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val.val z
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T| ^ p.dual.val


/-- For a smooth compactly supported profile, the intrinsic gradient cost is
the real cylinder integral of the gradient norm to the power p, converted to ℝ≥0∞. -/
theorem intrinsicGradientCost_eq_ofReal_integral {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    intrinsicGradientCost p D b T φ =
      ENNReal.ofReal (∫ z,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ
  have hG : MemLp G p.q μ := by
    have hμ : μ = (volume.prod volume).restrict
        (PParabolic.spaceTimeCylinder D b T) := by
      change (volume.restrict D).prod (volume.restrict (Set.Ioo b T)) = _
      rw [Measure.prod_restrict]
      simp only [PParabolic.spaceTimeCylinder]
    rw [hμ]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      hφ hcφ p.q (volume.prod volume)).restrict _
  have hGpow : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hGpow0 : ∀ᵐ z ∂μ, 0 ≤ ‖G z‖ ^ p.val :=
    Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hpoint : ∀ z, ENNReal.ofReal ‖G z‖ ^ p.val =
      ENNReal.ofReal (‖G z‖ ^ p.val) := by
    intro z
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le
  calc
    intrinsicGradientCost p D b T φ =
        ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂μ := by
          unfold intrinsicGradientCost
          exact lintegral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ENNReal.ofReal (∫ z, ‖G z‖ ^ p.val ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hGpow hGpow0).symm

/-- AKP Definition 2.6 and Section 2.3: the literal truncated gradient plus smooth-test dual
cost on a finite time interval. -/
def truncatedWCost {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ z in D.carrier ×ˢ Set.Ioo b T,
    ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) +
  (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ Set.Ioo b T ∧
        (∫⁻ z in D.carrier ×ˢ Set.Ioo b T,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
    ENNReal.ofReal |∫ z in D.carrier ×ˢ Set.Ioo b T,
      φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
    p.dual.val

/-- AKP Definition 2.6 and Section 2.3: the scalar intrinsic equation, with the zero-scale
right-hand side interpreted by the full finite-time-support cost at `S`. -/
def intrinsicEquationCost {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T S : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (lam : ℝ) : ℝ≥0∞ :=
  if 0 < lam then
    truncatedWCost p D 0 (T * Real.rpow lam (2 - p.val)) φ
  else
    truncatedWCost p D 0 S φ

/-- AKP Definition 2.6 and Section 2.3: at the bottom horizon, the literal truncated cost is
zero for every profile. -/
theorem truncatedWCost_eq_zero_at_bottom {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) :
    truncatedWCost p D b b φ = 0 := by
  classical
  have hpdual : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  simp [truncatedWCost, hpdual]


private theorem set_lintegral_eq_spaceTimeMeasure {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    ∫⁻ z in D.carrier ×ˢ Set.Ioo b T, f z =
      ∫⁻ z, f (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
  have hmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        (volume.prod volume).restrict (D.carrier ×ˢ Set.Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  calc
    _ = ∫⁻ z, f z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
          rw [hmeasure]
          rfl
    _ = ∫⁻ z, f (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
          rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
          exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
            (n := n) b T).lintegral_map f

set_option linter.style.haveILetI false in

/-- AKP Definition 2.6 and Section 2.3: a smooth compactly supported competitor has finite
literal truncated cost on every finite cylinder. -/
theorem truncatedWCost_ne_top_of_smooth_compact {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (hbt : b < T) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    truncatedWCost p D b T φ ≠ ⊤ := by
  classical
  let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b T
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
  letI : IsFiniteMeasure μ :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      D.geometry.2.2.1 b T
  let grad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ
  have hgradCont : Continuous grad :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hφ.of_le (by norm_num))
  have hgradCompact : HasCompactSupport grad :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient
      hcφ
  obtain ⟨C, hC⟩ := hgradCont.bounded_above_of_compact_support hgradCompact
  let gradSub : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n := fun z => grad (z.1, z.2.val)
  have hgradSubCont : Continuous gradSub := by
    exact hgradCont.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hgradSubBound (z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T) : ‖gradSub z‖ ≤ max C 0 := by
    exact (hC (z.1, z.2.val)).trans (le_max_left _ _)
  have hgradMem : MemLp gradSub p.q μ :=
    MemLp.of_bound hgradSubCont.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall hgradSubBound)
  have hgradPowerInt : Integrable (fun z => ‖gradSub z‖ ^ p.val) μ := by
    have hpow := hgradMem.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne'
      ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [PParabolic.Exponent.q_toReal] using hpow)
  have hgradSubIntegral :
      (∫⁻ z,
        ENNReal.ofReal ‖gradSub z‖ ^ p.val ∂μ) =
        ENNReal.ofReal (∫ z, ‖gradSub z‖ ^ p.val ∂μ) := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (‖gradSub z‖ ^ p.val) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (gradSub z)) p.pos.le]
      _ = _ :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgradPowerInt
          (Filter.Eventually.of_forall fun z => by positivity)).symm
  have hgradFinite :
      (∫⁻ z in A,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) < ⊤ := by
    calc
      _ = ∫⁻ z,
          ENNReal.ofReal ‖gradSub z‖ ^ p.val ∂μ :=
        set_lintegral_eq_spaceTimeMeasure D b T (fun z =>
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val)
      _ = ENNReal.ofReal (∫ z, ‖gradSub z‖ ^ p.val ∂μ) := hgradSubIntegral
      _ < ⊤ := lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  let L := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
    (n := n) (hn := hn) (p := p) (D := D.carrier)
    (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T φ hφ hcφ
  have hdualBound :
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ A ∧
          (∫⁻ z in A,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in A, φ z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ≤
        ENNReal.ofReal ‖L‖ := by
    refine iSup_le fun ψ => ?_
    obtain ⟨U, _, henergy, haction⟩ :=
      PParabolic.FunctionSpaces.Internal.Evolution.exists_finite_profile_of_smooth_test
        (n := n) (hn := hn) (p := p) (D := D.carrier)
        (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        b T hbt φ hφ hcφ ψ.val ψ.property.1 ψ.property.2.1 ψ.property.2.2.1
    have hpow : ‖U‖ ^ p.val ≤ 1 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
      simpa only [← ENNReal.ofReal_one] using (calc
        ENNReal.ofReal (‖U‖ ^ p.val) = ENNReal.ofReal ‖U‖ ^ p.val := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg U) p.pos.le]
        _ = ∫⁻ z,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
                (z.1, z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := henergy
        _ = ∫⁻ z in A,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val :=
          (set_lintegral_eq_spaceTimeMeasure D b T (fun z =>
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val)).symm
        _ ≤ 1 := ψ.property.2.2.2)
    have hUnorm : ‖U‖ ≤ 1 := by
      by_contra hnot
      have hgt : 1 < ‖U‖ := lt_of_not_ge hnot
      have hpowgt : 1 < ‖U‖ ^ p.val := Real.one_lt_rpow hgt p.pos
      exact (not_lt_of_ge hpow) hpowgt
    have hmeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
          (volume.prod volume).restrict (D.carrier ×ˢ Set.Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    have hspaceTime :
        ∫ z in A, φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z =
          ∫ z, φ (z.1, z.2.val) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (z.1, z.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
      calc
        _ = ∫ z, φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
              rw [hmeasure]
              rfl
        _ = _ := by
          symm
          exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
            (n := n) D.carrier b T (E := ℝ)
            (fun z => φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z)
    have hactionRaw : L U = ∫ z in A, φ z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z :=
      haction.trans hspaceTime.symm
    apply ENNReal.ofReal_le_ofReal
    calc
      |∫ z in A, φ z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z| = ‖L U‖ := by
        rw [← hactionRaw, Real.norm_eq_abs]
      _ ≤ ‖L‖ * ‖U‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L‖ := by
        exact mul_le_of_le_one_right (norm_nonneg L) hUnorm
  have hdualFinite :
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ A ∧
          (∫⁻ z in A,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in A, φ z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ≠ ⊤ := by
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdualBound
  have hdualPowFinite :
      ((⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ A ∧
          (∫⁻ z in A,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in A, φ z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
        p.dual.val) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (le_of_lt p.dual.pos) hdualFinite
  change _ + _ ^ p.dual.val ≠ ⊤
  dsimp [truncatedWCost, A]
  exact ENNReal.add_ne_top.mpr ⟨ne_of_lt hgradFinite, ne_of_lt hdualPowFinite⟩

/-- AKP Definition 2.6 and Section 2.3: enlarging the finite horizon can only increase the
literal truncated smooth variational cost. -/
theorem truncatedWCost_mono {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b s t : ℝ)
    (hst : s ≤ t) (φ : PParabolic.Space n × ℝ → ℝ) :
    truncatedWCost p D b s φ ≤ truncatedWCost p D b t φ := by
  let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b s
  let B : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b t
  have hAB : A ⊆ B := Set.prod_mono (Subset.rfl) (by
    intro x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hst⟩)
  have hgrad :
      (∫⁻ z in A,
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) ≤
      ∫⁻ z in B,
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val :=
    lintegral_mono_set hAB
  let TestA := {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ A ∧
      (∫⁻ z in A,
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}
  let TestB := {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ B ∧
      (∫⁻ z in B,
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}
  let gradCost (f : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
  let pair (f : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
    φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z
  have hsup :
      (⨆ ψ : TestA, ENNReal.ofReal |∫ z in A, pair ψ.val z|) ≤
      ⨆ ψ : TestB, ENNReal.ofReal |∫ z in B, pair ψ.val z| := by
    refine iSup_le fun ψ => ?_
    have hgradSupport : Function.support (gradCost ψ.val) ⊆ A := by
      intro z hz
      have hzgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z ≠ 0 := by
        intro hzero
        apply hz
        simp [gradCost, hzero]
        exact p.pos
      exact ψ.property.2.2.1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset
          ψ.val (subset_tsupport _ (Function.mem_support.mpr hzgrad)))
    have hgradEq : (∫⁻ z in B, gradCost ψ.val z) = ∫⁻ z in A, gradCost ψ.val z := by
      exact (setLIntegral_eq_of_support_subset (hgradSupport.trans hAB)).trans
        (setLIntegral_eq_of_support_subset hgradSupport).symm
    let ψB : TestB := ⟨ψ.val,
      ⟨ψ.property.1, ⟨ψ.property.2.1, ⟨ψ.property.2.2.1.trans hAB, by
        simpa only [gradCost] using hgradEq ▸ ψ.property.2.2.2⟩⟩⟩⟩
    have hpairSupport : Function.support (pair ψ.val) ⊆ A := by
      intro z hz
      have hderiv : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ≠ 0 := by
        intro hzero
        apply hz
        simp [pair, hzero]
      have hderivts :
          tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val) ⊆
            tsupport ψ.val := by
        change tsupport (fderiv ℝ ψ.val · (0, 1)) ⊆ tsupport ψ.val
        exact tsupport_fderiv_apply_subset ℝ (0, 1)
      exact ψ.property.2.2.1
        (hderivts (subset_tsupport _ (Function.mem_support.mpr hderiv)))
    have hpairEq : (∫ z in B, pair ψ.val z) = ∫ z in A, pair ψ.val z := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (D.geometry.1.measurableSet.prod measurableSet_Ioo) hAB
      intro z hz
      by_contra hne
      exact hz.2 (hpairSupport (Function.mem_support.mpr hne))
    rw [← hpairEq]
    exact le_iSup_of_le ψB le_rfl
  change _ ≤ _
  dsimp [truncatedWCost]
  apply add_le_add hgrad
  exact ENNReal.rpow_le_rpow hsup p.dual.pos.le


private def tailTimeCutoff (a c t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - a) / (c - a))


private theorem tail_time_cutoff_contDiff (a c : ℝ) (hac : a < c) :
    ContDiff ℝ (∞ : ℕ∞ω) (tailTimeCutoff a c) := by
  unfold tailTimeCutoff
  have hden : c - a ≠ 0 := ne_of_gt (sub_pos.mpr hac)
  fun_prop (disch := norm_num [hden])


private theorem tail_time_cutoff_range (a c t : ℝ) :
    0 ≤ tailTimeCutoff a c t ∧ tailTimeCutoff a c t ≤ 1 := by
  constructor
  · dsimp [tailTimeCutoff]
    linarith [Real.smoothTransition.le_one ((t - a) / (c - a))]
  · dsimp [tailTimeCutoff]
    linarith [Real.smoothTransition.nonneg ((t - a) / (c - a))]


private theorem tail_time_cutoff_eq_one {a c t : ℝ} (hac : a < c)
    (ht : t ≤ a) : tailTimeCutoff a c t = 1 := by
  dsimp [tailTimeCutoff]
  rw [Real.smoothTransition.zero_of_nonpos]
  · ring
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hac.le)


private theorem tail_time_cutoff_eq_zero {a c t : ℝ} (hac : a < c)
    (ht : c ≤ t) : tailTimeCutoff a c t = 0 := by
  dsimp [tailTimeCutoff]
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (sub_pos.mpr hac)]
    linarith


private theorem tail_time_cutoff_deriv_eq_zero {a c t : ℝ} (hac : a < c)
    (ht : t < a) : deriv (tailTimeCutoff a c) t = 0 := by
  have he : tailTimeCutoff a c =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact tail_time_cutoff_eq_one hac hy.le
  exact he.deriv_eq.trans (deriv_const t 1)


private theorem testSpatialGradient_temporal_mul {n : ℕ}
    (q : ℝ → ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun y => q y.2 * ψ y) z =
      q z.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z := by
  apply PiLp.ext
  intro i
  have hqd : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => q y.2) z :=
    (hq.differentiable (by simp)).differentiableAt.comp z differentiableAt_snd
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
  have hdt : fderiv ℝ (fun y : PParabolic.Space n × ℝ => q y.2) z =
      (fderiv ℝ q z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hq.differentiable (by simp)).differentiableAt differentiableAt_snd)
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => q y.2) * ψ) z)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  rw [fderiv_mul hqd hψd, hdt]
  change q z.2 * (fderiv ℝ ψ z)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) +
      ψ z * (fderiv ℝ q z.2) 0 = _
  rw [map_zero, mul_zero, add_zero]
  rfl


private theorem testTimeDerivative_temporal_mul {n : ℕ}
    (q : ℝ → ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (fun y => q y.2 * ψ y) z =
      deriv q z.2 * ψ z + q z.2 *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z := by
  have hqd : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => q y.2) z :=
    (hq.differentiable (by simp)).differentiableAt.comp z differentiableAt_snd
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
  have hdt : fderiv ℝ (fun y : PParabolic.Space n × ℝ => q y.2) z =
      (fderiv ℝ q z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hq.differentiable (by simp)).differentiableAt differentiableAt_snd)
  change (fderiv ℝ ((fun y : PParabolic.Space n × ℝ => q y.2) * ψ) z) (0, 1) = _
  rw [fderiv_mul hqd hψd, hdt]
  change q z.2 * (fderiv ℝ ψ z) (0, 1) +
    ψ z * (fderiv ℝ q z.2) 1 = _
  rw [fderiv_apply_one_eq_deriv]
  dsimp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative]
  ring


private theorem intrinsic_integral_by_parts
    {n : ℕ} (D : Set (PParabolic.Space n)) (b s : ℝ)
    (φ ψ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Set.Ioo b s) :
    ∫ z in D ×ˢ Set.Ioo b s,
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ z =
    ∫ z in D ×ˢ Set.Ioo b s,
      φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z := by
  let dφ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
  let dψ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b s
  have hzero := PParabolic.Equation.LocalEnergy.Weak.integral_timeDerivative_cylinder_eq_zero
    (D := D) (a := b) (b := s) ((hφ.mul hψ).of_le (by norm_num))
    (hcψ.mono' (by
      intro z hz
      apply subset_tsupport ψ
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa using hz))))
    (tsupport_mul_subset_right.trans hsψ)
  have hdφCont : Continuous dφ := by
    change Continuous (fun z => fderiv ℝ φ z (0, 1))
    exact (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hdψCont : Continuous dψ := by
    change Continuous (fun z => fderiv ℝ ψ z (0, 1))
    exact (hψ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hdφCompact : HasCompactSupport dφ := hcφ.fderiv_apply ℝ (0, 1)
  have hdψCompact : HasCompactSupport dψ := hcψ.fderiv_apply ℝ (0, 1)
  have hμle : μ ≤ volume.prod volume := by
    dsimp [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hI₁ : Integrable (fun z => dφ z * ψ z) μ := by
    have hcont : Continuous (fun z => dφ z * ψ z) := hdφCont.mul hψ.continuous
    have hcompact : HasCompactSupport (fun z => dφ z * ψ z) := hcψ.mono' (by
      intro z hz
      apply subset_tsupport ψ
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa using hz)))
    exact (hcont.integrable_of_hasCompactSupport hcompact).mono_measure hμle
  have hI₂ : Integrable (fun z => φ z * dψ z) μ := by
    have hcont : Continuous (fun z => φ z * dψ z) := hφ.continuous.mul hdψCont
    have hcompact : HasCompactSupport (fun z => φ z * dψ z) := hcφ.mono' (by
      intro z hz
      apply subset_tsupport φ
      apply Function.mem_support.mpr
      exact left_ne_zero_of_mul (Function.mem_support.mp (by simpa using hz)))
    exact (hcont.integrable_of_hasCompactSupport hcompact).mono_measure hμle
  have hderiv (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ * ψ) z =
        dφ z * ψ z + φ z * dψ z :=
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative_mul φ ψ hφ hψ z
  have hsum :
      (∫ z, dφ z * ψ z ∂μ) + ∫ z, φ z * dψ z ∂μ = 0 := by
    have hsum' : ∫ z, (dφ z * ψ z + φ z * dψ z) ∂μ = 0 := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (φ * ψ) z ∂μ := integral_congr_ae (Eventually.of_forall fun z => (hderiv z).symm)
        _ = 0 := hzero
    rw [integral_add hI₁ hI₂] at hsum'
    exact hsum'
  have hset : μ = (volume.prod volume).restrict (D ×ˢ Set.Ioo b s) := by
    dsimp [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  calc
    _ = ∫ z, -dφ z * ψ z ∂μ := by
      rw [hset]
      rfl
    _ = -∫ z, dφ z * ψ z ∂μ := by
      rw [show (fun z => -dφ z * ψ z) = (fun z => -(dφ z * ψ z)) by
        funext z
        ring, integral_neg]
    _ = ∫ z, φ z * dψ z ∂μ := by linarith
    _ = _ := by
      rw [hset]
      rfl


private def intrinsicRestrictedDelta (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1)


private theorem intrinsic_restricted_delta_pos (k : ℕ) :
    0 < intrinsicRestrictedDelta k := by
  dsimp [intrinsicRestrictedDelta]
  positivity


private theorem intrinsic_restricted_delta_tendsto :
    Tendsto intrinsicRestrictedDelta atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

set_option linter.unusedVariables false in

/-- AKP Definition 2.6: a longer-horizon normalized smooth test has its restricted
source-derivative pairing bounded by the literal shorter-horizon dual
supremum. -/
theorem truncated_restricted_pairing_le
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b s t : ℝ) (hbs : b ≤ s) (hst : s ≤ t)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (ψ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ Set.Ioo b t ∧
        (∫⁻ z in D.carrier ×ˢ Set.Ioo b t,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}) :
    ENNReal.ofReal |∫ z in D.carrier ×ˢ Set.Ioo b s,
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ.val z| ≤
    ⨆ η : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ Set.Ioo b s ∧
        (∫⁻ z in D.carrier ×ˢ Set.Ioo b s,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in D.carrier ×ˢ Set.Ioo b s,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| := by
  classical
  by_cases hbs' : b < s
  · let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b s
    let B : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b t
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b s
    let dφ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
    let F : PParabolic.Space n × ℝ → ℝ := fun z => -dφ z * ψ.val z
    let bound : PParabolic.Space n × ℝ → ℝ := fun z => |dφ z * ψ.val z|
    let target : PParabolic.Space n × ℝ → ℝ := fun z =>
      if z.2 < s then F z else 0
    let q (k : ℕ) : ℝ → ℝ :=
      tailTimeCutoff (s - intrinsicRestrictedDelta k)
        (s - intrinsicRestrictedDelta k / 2)
    have hA : MeasurableSet A := by
      dsimp [A]
      exact D.geometry.1.measurableSet.prod measurableSet_Ioo
    have hAB : A ⊆ B := by
      dsimp [A, B]
      exact Set.prod_mono (Subset.rfl) (Ioo_subset_Ioo le_rfl hst)
    have hμset : μ = (volume.prod volume).restrict A := by
      dsimp [μ, A]
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    have hμle : μ ≤ volume.prod volume := by
      rw [hμset]
      exact Measure.restrict_le_self
    have hdφCont : Continuous dφ := by
      change Continuous (fun z => fderiv ℝ φ z (0, 1))
      exact (hφ.continuous_fderiv_apply (by simp)).comp
        (continuous_id.prodMk continuous_const)
    have hdφCompact : HasCompactSupport dφ := by
      change HasCompactSupport (fun z => fderiv ℝ φ z (0, 1))
      exact hcφ.fderiv_apply ℝ (0, 1)
    have hFcont : Continuous F := by
      dsimp [F]
      exact hdφCont.neg.mul ψ.property.1.continuous
    have hFcompact : HasCompactSupport F := by
      apply hdφCompact.mono'
      intro z hz
      have hFne : F z ≠ 0 := Function.mem_support.mp hz
      have hprodne : -dφ z * ψ.val z ≠ 0 := by simpa [F] using hFne
      have hdφne : dφ z ≠ 0 := by
        intro hz0
        apply hprodne
        simp [hz0]
      apply subset_tsupport dφ
      apply Function.mem_support.mpr
      exact hdφne
    have hboundInt : Integrable bound μ := by
      have hcont : Continuous bound := by
        dsimp [bound]
        exact (hdφCont.mul ψ.property.1.continuous).abs
      have hcompact : HasCompactSupport bound := by
        apply hFcompact.mono'
        intro z hz
        have hbne : bound z ≠ 0 := Function.mem_support.mp hz
        have habsne : |dφ z * ψ.val z| ≠ 0 := by simpa [bound] using hbne
        have hprodne : dφ z * ψ.val z ≠ 0 := abs_ne_zero.mp habsne
        have hFne : F z ≠ 0 := by simpa [F] using neg_ne_zero.mpr hprodne
        apply subset_tsupport F
        apply Function.mem_support.mpr
        exact hFne
      have hInt : Integrable bound (volume.prod volume) :=
        hcont.integrable_of_hasCompactSupport hcompact
      exact hInt.mono_measure hμle
    have hseqMeas (k : ℕ) : AEStronglyMeasurable (fun z => q k z.2 * F z) μ := by
      have hq : ContDiff ℝ (∞ : ℕ∞ω) (q k) := by
        apply tail_time_cutoff_contDiff
        have hδ := intrinsic_restricted_delta_pos k
        linarith
      have hcont : Continuous (fun z : PParabolic.Space n × ℝ => q k z.2 * F z) :=
        (hq.continuous.comp continuous_snd).mul hFcont
      exact hcont.aestronglyMeasurable
    have hseqBound (k : ℕ) : ∀ᵐ z ∂μ, ‖q k z.2 * F z‖ ≤ bound z := by
      filter_upwards with z
      have hq := tail_time_cutoff_range
        (s - intrinsicRestrictedDelta k)
        (s - intrinsicRestrictedDelta k / 2) z.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq.1]
      calc
        q k z.2 * |F z| ≤ 1 * |F z| :=
          mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _)
        _ = bound z := by simp [bound, F, abs_mul, abs_neg]
    have hqTendstoOne (u : ℝ) (hus : u < s) :
        Tendsto (fun k => q k u) atTop (𝓝 1) := by
      have hevent : ∀ᶠ k : ℕ in atTop,
          intrinsicRestrictedDelta k < s - u :=
        (intrinsic_restricted_delta_tendsto.eventually
          (Iio_mem_nhds (by linarith)))
      apply tendsto_const_nhds.congr'
      filter_upwards [hevent] with k hk
      have hq := tail_time_cutoff_eq_one
        (a := s - intrinsicRestrictedDelta k)
        (c := s - intrinsicRestrictedDelta k / 2)
        (t := u) (by
          have hδ := intrinsic_restricted_delta_pos k
          linarith) (by linarith)
      simpa [q] using hq.symm
    have hqTendstoZero (u : ℝ) (hus : ¬ u < s) :
        ∀ k, q k u = 0 := by
      intro k
      apply tail_time_cutoff_eq_zero
      ·
        have hδ := intrinsic_restricted_delta_pos k
        linarith
      · have hδ := intrinsic_restricted_delta_pos k
        linarith [le_of_not_gt hus]
    have hlimit (z : PParabolic.Space n × ℝ) :
        Tendsto (fun k => q k z.2 * F z) atTop (𝓝 (target z)) := by
      by_cases hus : z.2 < s
      · have hq := hqTendstoOne z.2 hus
        simpa [target, hus] using hq.mul_const (F z)
      · have hq := hqTendstoZero z.2 hus
        apply tendsto_const_nhds.congr'
        filter_upwards [Eventually.of_forall hq] with k hk
        simp [target, hus, hk]
    have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
      bound hseqMeas hboundInt hseqBound (Eventually.of_forall hlimit)
    have htargetEq : (∫ z, target z ∂μ) = ∫ z, F z ∂μ := by
      apply integral_congr_ae
      rw [hμset]
      filter_upwards [ae_restrict_mem hA] with z hz
      simp [target, hz.2.2]
    have hDCT' : Tendsto (fun k => ∫ z, q k z.2 * F z ∂μ) atTop
        (𝓝 (∫ z, F z ∂μ)) := by
      simpa only [htargetEq] using hDCT
    have hcutBound (k : ℕ) :
        ENNReal.ofReal |∫ z, q k z.2 * F z ∂μ| ≤
          ⨆ η : {f : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
              tsupport f ⊆ A ∧
              (∫⁻ z in A,
                ENNReal.ofReal
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
            ENNReal.ofReal |∫ z in A,
              φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| := by
      let ρ : ℝ → ℝ := q k
      let η : PParabolic.Space n × ℝ → ℝ := fun z => ρ z.2 * ψ.val z
      have hρsmooth : ContDiff ℝ (∞ : ℕ∞ω) ρ := by
        apply tail_time_cutoff_contDiff
        have hδ := intrinsic_restricted_delta_pos k
        linarith
      have hηsmooth : ContDiff ℝ (∞ : ℕ∞ω) η := by
        dsimp [η]
        exact (hρsmooth.comp contDiff_snd).mul ψ.property.1
      have hηcompact : HasCompactSupport η := by
        apply ψ.property.2.1.mono'
        intro z hz
        apply subset_tsupport ψ.val
        apply Function.mem_support.mpr
        exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa [η] using hz))
      have hηsupport : tsupport η ⊆ A := by
        let S : Set (PParabolic.Space n × ℝ) :=
          tsupport ψ.val ∩ (Set.univ ×ˢ Set.Iic
            (s - intrinsicRestrictedDelta k / 2))
        have hSclosed : IsClosed S := by
          dsimp [S]
          exact isClosed_closure.inter (isClosed_univ.prod isClosed_Iic)
        have hsupport : Function.support η ⊆ S := by
          intro z hz
          have hηne : ρ z.2 * ψ.val z ≠ 0 := by
            simpa [η] using (Function.mem_support.mp hz)
          have hψne : ψ.val z ≠ 0 := right_ne_zero_of_mul hηne
          have hρne : ρ z.2 ≠ 0 := left_ne_zero_of_mul hηne
          have htlt : z.2 < s - intrinsicRestrictedDelta k / 2 := by
            by_contra ht
            have hzero := tail_time_cutoff_eq_zero
              (show s - intrinsicRestrictedDelta k <
                s - intrinsicRestrictedDelta k / 2 by
                  have hδ := intrinsic_restricted_delta_pos k
                  linarith)
              (le_of_not_gt ht)
            exact hρne (by simpa [ρ, q] using hzero)
          exact ⟨subset_tsupport ψ.val (Function.mem_support.mpr hψne),
            Set.mem_prod.mpr ⟨Set.mem_univ _, le_of_lt htlt⟩⟩
        have hηtsupport : tsupport η ⊆ S := by
          change closure (Function.support η) ⊆ S
          exact closure_minimal hsupport hSclosed
        intro z hz
        rcases hηtsupport hz with ⟨hzψ, hzc⟩
        rcases ψ.property.2.2.1 hzψ with ⟨hx, ht⟩
        have hcs : s - intrinsicRestrictedDelta k / 2 < s := by
          have hδ := intrinsic_restricted_delta_pos k
          linarith
        exact ⟨hx, ⟨ht.1, lt_of_le_of_lt hzc.2 hcs⟩⟩
      have hηenergy :
          (∫⁻ z in A,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ^ p.val) ≤ 1 := by
        calc
          _ ≤ ∫⁻ z in A,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val := by
            apply setLIntegral_mono' hA
            intro z hz
            have hq := tail_time_cutoff_range
              (s - intrinsicRestrictedDelta k)
              (s - intrinsicRestrictedDelta k / 2) z.2
            have hgrad := testSpatialGradient_temporal_mul
              (q k) ψ.val hρsmooth ψ.property.1 z
            have hnorm :
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ := by
              rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq.1]
              exact mul_le_of_le_one_left (norm_nonneg _) hq.2
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm) p.pos.le
          _ ≤ ∫⁻ z in B,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val :=
              lintegral_mono_set hAB
          _ ≤ 1 := ψ.property.2.2.2
      let ηtest : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ A ∧
            (∫⁻ z in A,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1} :=
        ⟨η, hηsmooth, hηcompact, hηsupport, hηenergy⟩
      have hparts := intrinsic_integral_by_parts D.carrier b s φ η hφ hcφ
        hηsmooth hηcompact hηsupport
      have hcutEq :
          (∫ z, q k z.2 * F z ∂μ) =
            ∫ z in A,
              -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * η z := by
        rw [hμset]
        apply integral_congr_ae
        filter_upwards with z
        dsimp [F, η, ρ]
        ring
      calc
        _ = ENNReal.ofReal |∫ z in A,
              φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| := by
          congr 2
          exact hcutEq.trans hparts
        _ ≤ _ := le_iSup_of_le ηtest le_rfl
    have hlimEnn : Tendsto
        (fun k => ENNReal.ofReal |∫ z, q k z.2 * F z ∂μ|) atTop
        (𝓝 (ENNReal.ofReal |∫ z, F z ∂μ|)) := by
      have hlimAbs := (continuous_abs.tendsto _).comp hDCT'
      exact (ENNReal.continuous_ofReal.tendsto _).comp hlimAbs
    have hboundLimit : ENNReal.ofReal |∫ z, F z ∂μ| ≤
        ⨆ η : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ A ∧
            (∫⁻ z in A,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
          ENNReal.ofReal |∫ z in A,
            φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| := by
      exact isClosed_Iic.mem_of_tendsto hlimEnn (Eventually.of_forall hcutBound)
    have hleftEq :
        (∫ z in A, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ.val z) =
          ∫ z, F z ∂μ := by
      rw [hμset]
      rfl
    simpa only [A, B, hleftEq] using hboundLimit
  · have hs : s = b := le_antisymm (le_of_not_gt hbs') hbs
    subst s
    simp

/-- AKP Definition 2.6 and Section 2.3: compact time support makes the literal truncated cost
eventually constant in its upper horizon. -/
theorem truncatedWCost_eventually_constant {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b S : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Set.Iio S) :
    ∀ t : ℝ, S ≤ t →
      truncatedWCost p D b t φ = truncatedWCost p D b S φ := by
  classical
  let K : Set ℝ := Prod.snd '' tsupport φ
  have hKcompact : IsCompact K := hcφ.isCompact.image continuous_snd
  have hKsubset : K ⊆ Set.Iio S := by
    intro t ht
    rcases ht with ⟨z, hz, rfl⟩
    exact (hsφ hz).2
  by_cases hKempty : K = ∅
  · have hφzero : φ = 0 := by
      funext z
      by_contra hne
      have hz : z ∈ tsupport φ :=
        subset_tsupport φ (Function.mem_support.mpr hne)
      have hzK : z.2 ∈ K := ⟨z, hz, rfl⟩
      simp [hKempty] at hzK
    intro t ht
    simp [truncatedWCost, hφzero,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
      PParabolic.HilbertVec.ofVec_zero]
    simp only [ENNReal.zero_rpow_of_pos p.pos, zero_mul, zero_add]
  · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
    obtain ⟨m, hmK, hmmax⟩ := hKcompact.exists_isMaxOn hKne continuous_id.continuousOn
    have hmS : m < S := hKsubset hmK
    let a : ℝ := (2 * m + S) / 3
    let c : ℝ := (m + 2 * S) / 3
    have hma : m < a := by dsimp [a]; linarith
    have hac : a < c := by dsimp [a, c]; linarith
    have hcS : c < S := by dsimp [c]; linarith
    let q : ℝ → ℝ := tailTimeCutoff a c
    have hq : ContDiff ℝ (∞ : ℕ∞ω) q := tail_time_cutoff_contDiff a c hac
    have hqrange (u : ℝ) : 0 ≤ q u ∧ q u ≤ 1 := tail_time_cutoff_range a c u
    have hqone (u : ℝ) (hu : u ≤ m) : q u = 1 :=
      tail_time_cutoff_eq_one hac (hu.trans hma.le)
    have hqzero (u : ℝ) (hu : c ≤ u) : q u = 0 :=
      tail_time_cutoff_eq_zero hac hu
    have hqderiv (u : ℝ) (hu : u ≤ m) : deriv q u = 0 :=
      tail_time_cutoff_deriv_eq_zero hac (lt_of_le_of_lt hu hma)
    intro t ht
    let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b S
    let B : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b t
    have hAB : A ⊆ B := Set.prod_mono (Subset.rfl) (by
      intro u hu
      exact ⟨hu.1, lt_of_lt_of_le hu.2 ht⟩)
    let TestS := {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ A ∧
        (∫⁻ z in A,
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}
    let TestT := {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ B ∧
        (∫⁻ z in B,
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}
    let pair (f : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
      φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z
    let gradCost (f : PParabolic.Space n × ℝ → ℝ)
        (z : PParabolic.Space n × ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
    let Q : PParabolic.Space n × ℝ → ℝ := fun z => q z.2
    have hQ : ContDiff ℝ (∞ : ℕ∞ω) Q := hq.comp contDiff_snd
    have hQsupport (ψ : TestT) :
        Function.support (fun z => Q z * ψ.val z) ⊆
          (Set.univ : Set (PParabolic.Space n)) ×ˢ Set.Iio c := by
      intro z hz
      have hprod : Q z * ψ.val z ≠ 0 := Function.mem_support.mp hz
      have hqz : q z.2 ≠ 0 := fun heq => hprod (by simp [Q, heq])
      have hzc : z.2 < c := by
        by_contra hnot
        exact hqz (hqzero z.2 (le_of_not_gt hnot))
      exact ⟨Set.mem_univ _, hzc⟩
    have hQtsupport (ψ : TestT) :
        tsupport (fun z => Q z * ψ.val z) ⊆
          (Set.univ : Set (PParabolic.Space n)) ×ˢ Set.Iic c := by
      change closure (Function.support (fun z => Q z * ψ.val z)) ⊆ _
      exact closure_minimal
        ((hQsupport ψ).trans (Set.prod_mono (Set.Subset.rfl) Iio_subset_Iic_self))
        (isClosed_univ.prod isClosed_Iic)
    have hψcompact (ψ : TestT) : HasCompactSupport (fun z => Q z * ψ.val z) :=
      ψ.property.2.1.mono' (by
        intro z hz
        apply subset_tsupport ψ.val
        apply Function.mem_support.mpr
        exact right_ne_zero_of_mul (Function.mem_support.mp hz))
    have hψsmooth (ψ : TestT) :
        ContDiff ℝ (∞ : ℕ∞ω) (fun z => Q z * ψ.val z) := hQ.mul ψ.property.1
    have hψsupport (ψ : TestT) :
        tsupport (fun z => Q z * ψ.val z) ⊆ A := by
      intro z hz
      have hzψ := (tsupport_mul_subset_right (f := Q) (g := ψ.val)) hz
      rcases ψ.property.2.2.1 hzψ with ⟨hzD, hzb, hzt⟩
      have hzc := hQtsupport ψ hz
      exact ⟨hzD, hzb, lt_of_le_of_lt hzc.2 hcS⟩
    have htestMap (ψ : TestT) :
        ∃ ψS : TestS,
          (∫ z in A, pair ψS.val z) = ∫ z in B, pair ψ.val z := by
      let f : PParabolic.Space n × ℝ → ℝ := fun z => Q z * ψ.val z
      have hgradFormula (z : PParabolic.Space n × ℝ) :
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z =
            q z.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z :=
        testSpatialGradient_temporal_mul q ψ.val hq ψ.property.1 z
      have hgradLe (z : PParabolic.Space n × ℝ) :
          gradCost f z ≤ gradCost ψ.val z := by
        dsimp [gradCost]
        rw [hgradFormula, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hqrange z.2).1]
        have hnorm : 0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ :=
          norm_nonneg _
        have hnormle : q z.2 * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ≤
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ := by
          simpa [mul_comm] using
            mul_le_of_le_one_right hnorm (hqrange z.2).2
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnormle) p.pos.le
      have henergy : ∫⁻ z in A, gradCost f z ≤ 1 := by
        calc
          _ ≤ ∫⁻ z in A, gradCost ψ.val z := lintegral_mono hgradLe
          _ ≤ ∫⁻ z in B, gradCost ψ.val z := lintegral_mono_set hAB
          _ ≤ 1 := ψ.property.2.2.2
      let ψS : TestS := ⟨f, hψsmooth ψ, hψcompact ψ, hψsupport ψ, henergy⟩
      let g : PParabolic.Space n × ℝ → ℝ := pair ψ.val
      have hgzero : ∀ z ∈ B \ A, g z = 0 := by
        intro z hz
        have hzB : z ∈ B := hz.1
        have hzNotA : z ∉ A := hz.2
        have htime : S ≤ z.2 := by
          have hzb : b < z.2 := hzB.2.1
          have hnot : ¬ z.2 < S := by
            intro hlt
            exact hzNotA ⟨hzB.1, hzb, hlt⟩
          exact le_of_not_gt hnot
        have hφzero : φ z = 0 := by
          by_contra hne
          have hts := hsφ (subset_tsupport φ (Function.mem_support.mpr hne))
          exact (not_lt_of_ge htime) hts.2
        simp [g, pair, hφzero]
      have hpairOld : (∫ z in B, g z) = ∫ z in A, g z := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (D.geometry.1.measurableSet.prod measurableSet_Ioo) hAB hgzero
      have hpairPoint (z : PParabolic.Space n × ℝ) :
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z =
            pair ψ.val z := by
        by_cases hφz : φ z = 0
        · simp [hφz, pair]
        · have hzts := subset_tsupport φ (Function.mem_support.mpr hφz)
          have hzK : z.2 ∈ K := ⟨z, hzts, rfl⟩
          have hzm : z.2 ≤ m := hmmax hzK
          have hqonez := hqone z.2 hzm
          have hqderivz := hqderiv z.2 hzm
          rw [testTimeDerivative_temporal_mul q ψ.val hq ψ.property.1 z]
          simp [pair, hqonez, hqderivz]
      refine ⟨ψS, ?_⟩
      calc
        (∫ z in A, pair f z) = ∫ z in A, g z := by
          apply integral_congr_ae
          filter_upwards with z
          exact hpairPoint z
        _ = ∫ z in B, g z := hpairOld.symm
    have hdualEq :
        (⨆ ψ : TestS, ENNReal.ofReal |∫ z in A, pair ψ.val z|) =
        ⨆ ψ : TestT, ENNReal.ofReal |∫ z in B, pair ψ.val z| := by
      apply le_antisymm
      · refine iSup_le fun ψ => ?_
        have hgradSupport : Function.support (gradCost ψ.val) ⊆ A := by
          intro z hz
          have hzgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z ≠ 0 := by
            intro hzero
            apply hz
            simp [gradCost, hzero, p.pos]
          exact ψ.property.2.2.1
            (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset
              ψ.val (subset_tsupport _ (Function.mem_support.mpr hzgrad)))
        have hgradA :
            (∫⁻ z in B, gradCost ψ.val z) = ∫⁻ z in A, gradCost ψ.val z := by
          exact (setLIntegral_eq_of_support_subset (hgradSupport.trans hAB)).trans
            (setLIntegral_eq_of_support_subset hgradSupport).symm
        let ψT : TestT := ⟨ψ.val,
          ⟨ψ.property.1, ⟨ψ.property.2.1, ⟨ψ.property.2.2.1.trans hAB,
            by simpa only [gradCost] using hgradA ▸ ψ.property.2.2.2⟩⟩⟩⟩
        have hpairSupport : Function.support (pair ψ.val) ⊆ A := by
          intro z hz
          have hderiv : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ≠ 0 := by
            intro hzero
            apply hz
            simp [pair, hzero]
          have hderivts : tsupport
              (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val) ⊆ tsupport ψ.val := by
            change tsupport (fderiv ℝ ψ.val · (0, 1)) ⊆ tsupport ψ.val
            exact tsupport_fderiv_apply_subset ℝ (0, 1)
          exact ψ.property.2.2.1
            (hderivts (subset_tsupport _ (Function.mem_support.mpr hderiv)))
        have hpairEq : (∫ z in B, pair ψ.val z) = ∫ z in A, pair ψ.val z := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            (D.geometry.1.measurableSet.prod measurableSet_Ioo) hAB
          intro z hz
          by_contra hne
          exact hz.2 (hpairSupport (Function.mem_support.mpr hne))
        exact le_iSup_of_le ψT (by rw [← hpairEq])
      · refine iSup_le fun ψ => ?_
        obtain ⟨ψS, hpair⟩ := htestMap ψ
        exact le_iSup_of_le ψS (by rw [hpair])
    have hgradEq :
        (∫⁻ z in B, ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) =
          ∫⁻ z in A, ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := by
      let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
      have hFzero : ∀ z ∈ B \ A, F z = 0 := by
        intro z hz
        have htime : S ≤ z.2 := by
          have hnot : ¬ z.2 < S := by
            intro hlt
            exact hz.2 ⟨hz.1.1, hz.1.2.1, hlt⟩
          exact le_of_not_gt hnot
        have hderivzero : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
          have hzφ : z ∉ tsupport φ := by
            intro hts
            have hts' := hsφ hts
            exact (not_lt_of_ge htime) hts'.2
          have hzgrad : z ∉ tsupport
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) := by
            intro hg
            exact hzφ (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset φ hg)
          by_contra hne
          exact hzgrad (subset_tsupport _ (Function.mem_support.mpr hne))
        simp [F, hderivzero, p.pos]
      have hsplit :
          (∫⁻ z in B ∩ A, F z) + (∫⁻ z in B \ A, F z) = ∫⁻ z in B, F z := by
        exact lintegral_inter_add_sdiff (μ := volume) F B
          (D.geometry.1.measurableSet.prod measurableSet_Ioo)
      have hdiff : ∫⁻ z in B \ A, F z = 0 := by
        calc
          _ = ∫⁻ z in B \ A, (0 : ℝ≥0∞) := by
            apply lintegral_congr_ae
            have hdiffMeas : MeasurableSet (B \ A) :=
              (D.geometry.1.measurableSet.prod measurableSet_Ioo).diff
                (D.geometry.1.measurableSet.prod measurableSet_Ioo)
            filter_upwards [ae_restrict_mem hdiffMeas] with z hz
            exact hFzero z hz
          _ = 0 := by simp
      have hint : B ∩ A = A := Set.inter_eq_right.mpr hAB
      rw [hint] at hsplit
      rw [hdiff, add_zero] at hsplit
      exact hsplit.symm
    change _ = _
    dsimp [truncatedWCost]
    rw [hgradEq, hdualEq]

/-- AKP Definition 2.6 and Section 2.3: compact finite-time support makes the literal cost
finite at every finite upper horizon. -/
theorem truncatedWCost_ne_top_of_smooth_compact_support {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b S : ℝ)
    (hbs : b < S) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Set.Iio S) (t : ℝ) :
    truncatedWCost p D b t φ ≠ ⊤ := by
  have hbase := truncatedWCost_ne_top_of_smooth_compact
    hn p D b S hbs φ hφ hcφ
  rcases le_total t S with hle | hle
  · exact ne_top_of_le_ne_top hbase
      (truncatedWCost_mono p D b t S hle φ)
  ·
    rw [truncatedWCost_eventually_constant
      p D b S φ hcφ hsφ t hle]
    exact hbase

/-- AKP Definition 2.6 and Section 2.3: zero full-horizon cost has exactly the zero-scale
solution, without assuming any positive-scale root exists. -/
theorem intrinsic_zero_root_unique {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T S : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Set.Iio S)
    (hcost : truncatedWCost p D 0 S φ = 0) :
    ∃! lam : ℝ, 0 ≤ lam ∧
      ENNReal.ofReal (lam ^ 2) =
        intrinsicEquationCost p D T S φ lam := by
  have hsupper : tsupport φ ⊆ D.carrier ×ˢ Set.Iio S := hsφ
  have hcostall (s : ℝ) : truncatedWCost p D 0 s φ = 0 := by
    rcases le_total s S with hle | hle
    · have hmono := truncatedWCost_mono p D 0 s S hle φ
      rw [hcost] at hmono
      exact le_antisymm hmono bot_le
    · calc
        truncatedWCost p D 0 s φ =
            truncatedWCost p D 0 S φ :=
          truncatedWCost_eventually_constant
            p D 0 S φ hcφ hsupper s hle
        _ = 0 := hcost
  refine ⟨0, ?_, ?_⟩
  · constructor
    · norm_num
    · simp [intrinsicEquationCost, hcost]
  · intro lam hlam
    by_cases hlam0 : lam = 0
    · exact hlam0
    · have hlampos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hlam0)
      have hcostlam := hcostall (T * Real.rpow lam (2 - p.val))
      have heq : ENNReal.ofReal (lam ^ 2) = 0 := by
        calc
          ENNReal.ofReal (lam ^ 2) =
              truncatedWCost p D 0
                (T * Real.rpow lam (2 - p.val)) φ := by
            simpa [intrinsicEquationCost, hlampos] using hlam.2
          _ = 0 := hcostlam
      have hsq : lam ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp heq
      nlinarith [sq_nonneg lam]

/-- AKP Definition 2.6 and Section 2.3: if the source vanishes on an initial time slab, then
the literal truncated cost is zero before that slab ends. -/
theorem truncatedWCost_eq_zero_of_tsupport_after {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hsφ : tsupport φ ⊆ Set.univ ×ˢ Set.Ioi a) (hTa : T ≤ a) :
    truncatedWCost p D b T φ = 0 := by
  classical
  let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b T
  have hA : MeasurableSet A := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hφzero (z : PParabolic.Space n × ℝ) (hz : z ∈ A) : φ z = 0 := by
    by_contra hne
    have hzt : z ∈ tsupport φ :=
      subset_tsupport φ (Function.mem_support.mpr hne)
    have hza := (hsφ hzt).2
    have htime := lt_trans hza hz.2.2
    exact (not_lt_of_ge hTa) htime
  have hgradzero (z : PParabolic.Space n × ℝ) (hz : z ∈ A) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
    by_contra hne
    have hzg : z ∈ tsupport
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) :=
      subset_tsupport _ (Function.mem_support.mpr hne)
    have hzt := PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset
      φ hzg
    have hza := (hsφ hzt).2
    have htime := lt_trans hza hz.2.2
    exact (not_lt_of_ge hTa) htime
  have hgradCost :
      (∫⁻ z in A,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) = 0 := by
    calc
      _ = ∫⁻ z in A, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hA] with z hz
        simp [hgradzero z hz, p.pos]
      _ = 0 := by simp
  have hpair (ψ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ A ∧
        (∫⁻ z in A,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}) :
      ∫ z in A, φ z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z = 0 := by
    calc
      _ = ∫ z in A, (0 : PParabolic.Space n × ℝ → ℝ) z := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hA] with z hz
        simp [hφzero z hz]
      _ = 0 := by simp
  have hdual :
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ A ∧
          (∫⁻ z in A,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in A, φ z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) = 0 := by
    apply le_antisymm
    · refine iSup_le fun ψ => ?_
      rw [hpair ψ]
      simp
    · exact bot_le
  change _ + _ ^ p.dual.val = 0
  dsimp [truncatedWCost, A]
  rw [hgradCost, hdual]
  rw [zero_add]
  have hpdual : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  rw [ENNReal.zero_rpow_of_pos hpdual]

/-- AKP Definition 2.6 and Section 2.3: compact support strictly above the bottom gives a
uniform initial interval on which the actual truncated cost is zero. -/
theorem truncatedWCost_eventually_eq_zero_at_bottom {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b S : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Set.Ioo b S) :
    ∃ a : ℝ, b < a ∧ ∀ T : ℝ, T ≤ a →
      truncatedWCost p D b T φ = 0 := by
  obtain ⟨a, hba, hsa⟩ := PParabolic.Analysis.exists_tsupport_subset_time_gt_of_subset_cylinder D b S φ hcφ hsφ
  refine ⟨a, hba, ?_⟩
  intro T hTa
  exact truncatedWCost_eq_zero_of_tsupport_after
    p D b T a φ hsa hTa

/-- AKP Definition 2.6 and Section 2.3: the actual literal truncated cost converges to its
full finite-time-support value as the upper horizon tends to infinity. -/
theorem tendsto_truncatedWCost_atTop {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b S : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Set.Iio S) :
    Tendsto (fun t : ℝ => truncatedWCost p D b t φ)
      atTop (𝓝 (truncatedWCost p D b S φ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop S] with t ht
  exact (truncatedWCost_eventually_constant
    p D b S φ hcφ hsφ t ht).symm

/-- AKP Definition 2.6 and Section 2.3: the intrinsic cost side has its full-horizon endpoint
as the positive scale tends to zero. -/
theorem intrinsic_cost_tendsto_atZero {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T S : ℝ)
    (hT : 0 < T) (φ : PParabolic.Space n × ℝ → ℝ)
    (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Set.Iio S) :
    Tendsto (fun lam : ℝ =>
      truncatedWCost p D b (T * Real.rpow lam (2 - p.val)) φ)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (truncatedWCost p D b S φ)) := by
  have hpow : Tendsto (fun lam : ℝ => Real.rpow lam (2 - p.val))
      (nhdsWithin 0 (Ioi 0)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith : 2 - p.val < 0)
  have hhor : Tendsto (fun lam : ℝ => T * Real.rpow lam (2 - p.val))
      (nhdsWithin 0 (Ioi 0)) atTop := Tendsto.const_mul_atTop hT hpow
  exact (tendsto_truncatedWCost_atTop p D b S φ hcφ hsφ).comp hhor

/-- AKP Definition 2.6 and Section 2.3: for the actual truncated cost, any positive intrinsic
root is unique. -/
theorem intrinsic_positive_root_unique {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (hT : 0 < T) (φ : PParabolic.Space n × ℝ → ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hroot1 : ENNReal.ofReal (lam1 ^ 2) =
      truncatedWCost p D b (T * Real.rpow lam1 (2 - p.val)) φ)
    (hroot2 : ENNReal.ofReal (lam2 ^ 2) =
      truncatedWCost p D b (T * Real.rpow lam2 (2 - p.val)) φ) :
    lam1 = lam2 := by
  rcases lt_trichotomy lam1 lam2 with hlt | heq | hgt
  · have hscale : T * Real.rpow lam2 (2 - p.val) ≤ T * Real.rpow lam1 (2 - p.val) := by
      apply mul_le_mul_of_nonneg_left _ hT.le
      exact Real.rpow_le_rpow_of_nonpos hlam1 hlt.le (by linarith)
    have hcost := truncatedWCost_mono p D b
      (T * Real.rpow lam2 (2 - p.val)) (T * Real.rpow lam1 (2 - p.val)) hscale φ
    have hsq : lam2 ^ 2 ≤ lam1 ^ 2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg lam1)).mp
      calc
        ENNReal.ofReal (lam2 ^ 2) =
            truncatedWCost p D b (T * Real.rpow lam2 (2 - p.val)) φ := hroot2
        _ ≤ truncatedWCost p D b (T * Real.rpow lam1 (2 - p.val)) φ := hcost
        _ = ENNReal.ofReal (lam1 ^ 2) := hroot1.symm
    have hstrict : lam1 ^ 2 < lam2 ^ 2 := by
      have hdiff : 0 < (lam2 - lam1) * (lam2 + lam1) :=
        mul_pos (sub_pos.mpr hlt) (by linarith)
      nlinarith
    exact False.elim ((not_lt_of_ge hsq) hstrict)
  · exact heq
  · have hscale : T * Real.rpow lam1 (2 - p.val) ≤ T * Real.rpow lam2 (2 - p.val) := by
      apply mul_le_mul_of_nonneg_left _ hT.le
      exact Real.rpow_le_rpow_of_nonpos hlam2 hgt.le (by linarith)
    have hcost := truncatedWCost_mono p D b
      (T * Real.rpow lam1 (2 - p.val)) (T * Real.rpow lam2 (2 - p.val)) hscale φ
    have hsq : lam1 ^ 2 ≤ lam2 ^ 2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg lam2)).mp
      calc
        ENNReal.ofReal (lam1 ^ 2) =
            truncatedWCost p D b (T * Real.rpow lam1 (2 - p.val)) φ := hroot1
        _ ≤ truncatedWCost p D b (T * Real.rpow lam2 (2 - p.val)) φ := hcost
        _ = ENNReal.ofReal (lam2 ^ 2) := hroot2.symm
    have hstrict : lam2 ^ 2 < lam1 ^ 2 := by
      have hdiff : 0 < (lam1 - lam2) * (lam1 + lam2) :=
        mul_pos (sub_pos.mpr hgt) (by linarith)
      nlinarith
    exact False.elim ((not_lt_of_ge hsq) hstrict)


private theorem normLp_eq_integral_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {q : ℝ} (hq : 0 < q)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (.ofReal q) μ).toReal =
      (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by simp [hq.not_ge]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le, one_div]


private theorem root_bound_raise {a b A q : ℝ}
    (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (h : a ^ (1 / q) ≤ A * b ^ (1 / q)) :
    a ≤ A ^ q * b := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hq.le
  calc
    a = (a ^ (1 / q)) ^ q := by
      rw [← Real.rpow_mul ha, one_div_mul_cancel hq.ne', Real.rpow_one]
    _ ≤ (A * b ^ (1 / q)) ^ q := hpow
    _ = A ^ q * b := by
      rw [Real.mul_rpow hA (Real.rpow_nonneg hb _),
        ← Real.rpow_mul hb, one_div_mul_cancel hq.ne', Real.rpow_one]


private theorem smooth_slice_poincare_integral {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (R : ℝ) (hR : 0 < R)
    (hbound : ∀ x ∈ D.carrier, ‖x‖ ≤ R)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D.carrier ×ˢ Set.univ)
    (τ : ℝ) :
    (∫ x, ‖ψ (x, τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤
      (p.val * R) ^ p.val *
        ∫ x, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
          (x, τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let f : PParabolic.Space n → ℝ := fun x => ψ (x, τ)
  let df : PParabolic.Space n → ℝ := fun x =>
    (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  let grad : PParabolic.Space n → PParabolic.HilbertVec n :=
    PParabolic.FunctionSpaces.smoothSpatialGradient f
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hfsmooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    dsimp [f]
    exact hψ.comp (contDiff_id.prodMk contDiff_const)
  have hfcompact : HasCompactSupport f := by
    dsimp [f]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
      hcψ τ
  have hfsupport : tsupport f ⊆ D.carrier := by
    intro x hx
    exact (hsψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
      ψ τ hx)).1
  have hcoord (x : PParabolic.Space n) (hx : x ∈ tsupport f) : |x i| ≤ R := by
    exact (show ‖x i‖ ≤ ‖x‖ from norm_le_pi_norm x i).trans
      (hbound x (hfsupport hx))
  have hPoincare := PParabolic.FunctionSpaces.Internal.smooth_poincare_coord
    (hfsmooth.of_le (by simp)) hfcompact i hR.le hcoord p.one_lt
  have hdfCont : Continuous df := by
    dsimp [df, f]
    exact (hfsmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfRestrict := eLpNorm_restrict_eq_of_support_subset (p := p.q) (μ := volume)
    hfsmooth.continuous.aestronglyMeasurable ((subset_tsupport f).trans hfsupport)
  have hdfRestrict := eLpNorm_restrict_eq_of_support_subset (p := p.q) (μ := volume)
    hdfCont.aestronglyMeasurable (Wiener.deriv_support_subset hfsupport i)
  have hPoincare' :
      (eLpNorm f p.q μ).toReal ≤ p.val * R * (eLpNorm df p.q μ).toReal := by
    dsimp [μ] at *
    rw [hfRestrict, hdfRestrict]
    exact hPoincare
  have hgradId (x : PParabolic.Space n) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (x, τ) = grad x := by
    dsimp [grad, f]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      (hψ.differentiable (by simp) (x, τ))).symm
  have hdfgrad (x : PParabolic.Space n) : ‖df x‖ ≤ ‖grad x‖ := by
    dsimp [df, grad, f]
    rw [PParabolic.FunctionSpaces.smoothSpatialGradient]
    exact PiLp.norm_apply_le
      (PParabolic.HilbertVec.ofVec
        (fun j => (fderiv ℝ (fun y => ψ (y, τ)) x)
          (PParabolic.FunctionSpaces.Internal.basisVec j))) i
  have hdfMem : MemLp df p.q μ := by
    exact (hdfCont.memLp_of_hasCompactSupport
      (hfcompact.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D.carrier
  have hgradMem : MemLp grad p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hfsmooth hfcompact
  have hnormGrad : eLpNorm df p.q μ ≤ eLpNorm grad p.q μ :=
    eLpNorm_mono hdfMem.aestronglyMeasurable hdfgrad
  have hroot :
      (∫ x, ‖f x‖ ^ p.val ∂μ) ^ (1 / p.val) ≤
        (p.val * R) * (∫ x, ‖grad x‖ ^ p.val ∂μ) ^ (1 / p.val) := by
    rw [← normLp_eq_integral_rpow (f := f) (μ := μ) p.pos
        hfsmooth.continuous.aestronglyMeasurable,
      ← normLp_eq_integral_rpow (f := grad) (μ := μ) p.pos
        hgradMem.aestronglyMeasurable]
    exact hPoincare'.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hgradMem.eLpNorm_lt_top.ne hnormGrad) (mul_nonneg p.pos.le hR.le))
  have hleftNonneg : 0 ≤ ∫ x, ‖f x‖ ^ p.val ∂μ :=
    integral_nonneg fun x => by positivity
  have hrightNonneg : 0 ≤ ∫ x, ‖grad x‖ ^ p.val ∂μ :=
    integral_nonneg fun x => by positivity
  have hpower := root_bound_raise p.pos hleftNonneg hrightNonneg
    (mul_nonneg p.pos.le hR.le) hroot
  simpa only [f, grad, hgradId, μ] using hpower


private theorem set_lintegral_mono_time (n : ℕ)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b s t : ℝ) (hbs : b ≤ s) (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    (∫⁻ z in D.carrier ×ˢ Set.Ioo s t, f z) ≤
      ∫⁻ z in D.carrier ×ˢ Set.Ioo b t, f z := by
  apply lintegral_mono_set
  exact Set.prod_mono (Subset.rfl) (Ioo_subset_Ioo_left hbs)


set_option linter.style.haveILetI false in
private theorem smooth_gradient_lintegral_eq_ofReal_integral
    {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b t : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hcψ : HasCompactSupport ψ) :
    (∫⁻ z, ENNReal.ofReal
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
        (z.1, z.2.val)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b t) =
      ENNReal.ofReal (∫ z,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b t) := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b t
  let grad : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t →
      PParabolic.HilbertVec n := fun z =>
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (z.1, z.2.val)
  letI : IsFiniteMeasure μ :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      D.geometry.2.2.1 b t
  have hgradGlobalCont : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hψ.of_le (by norm_num))
  have hgradGlobalCompact : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcψ
  obtain ⟨C, hC⟩ := hgradGlobalCont.bounded_above_of_compact_support hgradGlobalCompact
  have hgradBound (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t) :
      ‖grad z‖ ≤ max C 0 := (hC (z.1, z.2.val)).trans (le_max_left _ _)
  have hgradMem : MemLp grad p.q μ := MemLp.of_bound
    (hgradGlobalCont.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable (max C 0)
    (Filter.Eventually.of_forall hgradBound)
  have hgradPowerInt : Integrable (fun z => ‖grad z‖ ^ p.val) μ := by
    have hpow := hgradMem.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne'
      ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [PParabolic.Exponent.q_toReal] using hpow)
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖grad z‖ ^ p.val) ∂μ := by
      apply lintegral_congr
      intro z
      simpa only [grad] using
        (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (grad z)) p.pos.le)
    _ = ENNReal.ofReal (∫ z, ‖grad z‖ ^ p.val ∂μ) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgradPowerInt
        (Filter.Eventually.of_forall fun z => by positivity)).symm

set_option linter.style.haveILetI false in

/-- AKP Definition 2.6: one fixed constant controls the added-interval source
pairing for every normalized smooth compactly supported test. -/
theorem truncated_added_interval_pairing_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b s t : ℝ, b ≤ s → s ≤ t →
      ∀ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ Set.Ioo b t ∧
          (∫⁻ z in D.carrier ×ˢ Set.Ioo b t,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        |∫ z in D.carrier ×ˢ Set.Ioo s t,
          -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ.val z| ≤
          C * (t - s) ^ (1 / p.dual.val) := by
  classical
  obtain ⟨R, hR, hDnorm⟩ := D.geometry.2.2.1.exists_pos_norm_le
  let A : ℝ := p.val * R
  let μx : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let VD : ℝ := μx.real Set.univ
  have hA : 0 ≤ A := by dsimp [A]; exact mul_nonneg p.pos.le hR.le
  have hVD : 0 ≤ VD := by dsimp [VD]; positivity
  have hDφCont : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := by
    change Continuous (fun z => fderiv ℝ φ z (0, 1))
    exact (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hDφCompact : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := by
    change HasCompactSupport (fun z => fderiv ℝ φ z (0, 1))
    exact hcφ.fderiv_apply ℝ (0, 1)
  obtain ⟨Cφ, hCφ⟩ := hDφCont.bounded_above_of_compact_support hDφCompact
  let B : ℝ := max Cφ 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C : ℝ := B * A * VD ^ (1 / p.dual.val)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b s t hbs hst ψ
  let ν : Measure (PParabolic.FunctionSpaces.Evolution.Time s t) :=
    PParabolic.FunctionSpaces.Evolution.timeMeasure s t
  let μ : Measure (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t) :=
    μx.prod ν
  letI : IsFiniteMeasure μ :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      D.geometry.2.2.1 s t
  have hμEq : μ = PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s t := rfl
  let u : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t → ℝ :=
    fun z => ψ.val (z.1, z.2.val)
  let g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t →
      PParabolic.HilbertVec n := fun z =>
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (z.1, z.2.val)
  let dφ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t → ℝ :=
    fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
      (z.1, z.2.val)
  have hψsup : tsupport ψ.val ⊆ D.carrier ×ˢ Set.univ := by
    intro z hz
    exact ⟨(ψ.property.2.2.1 hz).1, Set.mem_univ _⟩
  have huCont : Continuous u := by
    exact ψ.property.1.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨Cψ, hCψ⟩ :=
    ψ.property.1.continuous.bounded_above_of_compact_support ψ.property.2.1
  have huBound (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t) :
      ‖u z‖ ≤ max Cψ 0 := (hCψ (z.1, z.2.val)).trans (le_max_left _ _)
  have huMem : MemLp u p.q μ :=
    MemLp.of_bound huCont.aestronglyMeasurable (max Cψ 0)
      (Filter.Eventually.of_forall huBound)
  have hDφCont' : Continuous dφ := by
    exact hDφCont.neg.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hDφBound (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t) :
      ‖dφ z‖ ≤ B := by
    calc
      ‖dφ z‖ = ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
          (z.1, z.2.val)‖ := by simp [dφ]
      _ ≤ Cφ := hCφ (z.1, z.2.val)
      _ ≤ B := le_max_left _ _
  have hDφMem : MemLp dφ p.dual.q μ :=
    MemLp.of_bound hDφCont'.aestronglyMeasurable B
      (Filter.Eventually.of_forall hDφBound)
  have hgradGlobalCont : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (ψ.property.1.of_le (by norm_num))
  have hgradGlobalCompact : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient
      ψ.property.2.1
  obtain ⟨Cg, hCg⟩ := hgradGlobalCont.bounded_above_of_compact_support hgradGlobalCompact
  have hgradBound (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t) :
      ‖g z‖ ≤ max Cg 0 := (hCg (z.1, z.2.val)).trans (le_max_left _ _)
  have hgCont : Continuous g := hgradGlobalCont.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hgMem : MemLp g p.q μ :=
    MemLp.of_bound hgCont.aestronglyMeasurable (max Cg 0)
      (Filter.Eventually.of_forall hgradBound)
  have huPowerInt : Integrable (fun z => ‖u z‖ ^ p.val) μ := by
    have h := huMem.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [PParabolic.Exponent.q_toReal] using h)
  have hgPowerInt : Integrable (fun z => ‖g z‖ ^ p.val) μ := by
    have h := hgMem.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [PParabolic.Exponent.q_toReal] using h)
  have hgradCost :
      (∫⁻ z in D.carrier ×ˢ Set.Ioo s t,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val) ≤ 1 := by
    exact (set_lintegral_mono_time n D b s t hbs
      (fun z => ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val)).trans
      ψ.property.2.2.2
  have hgradCostμ :
      ∫⁻ z, ENNReal.ofReal ‖g z‖ ^ p.val ∂μ ≤ 1 := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
            (z.1, z.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s t := by
            rw [hμEq]
      _ = ∫⁻ z in D.carrier ×ˢ Set.Ioo s t,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val := by
            symm
            exact set_lintegral_eq_spaceTimeMeasure D s t (fun z =>
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val)
      _ ≤ 1 := hgradCost
  have hgradRealEq := smooth_gradient_lintegral_eq_ofReal_integral
    p D s t ψ.val ψ.property.1 ψ.property.2.1
  have hgradRealLe : (∫ z, ‖g z‖ ^ p.val ∂μ) ≤ 1 := by
    have hnonneg : 0 ≤ ∫ z, ‖g z‖ ^ p.val ∂μ :=
      integral_nonneg fun z => by positivity
    have hgradRealEq' :
        (∫⁻ z, ENNReal.ofReal ‖g z‖ ^ p.val ∂μ) =
          ENNReal.ofReal (∫ z, ‖g z‖ ^ p.val ∂μ) := by
      rw [hμEq]
      simpa only [g] using hgradRealEq
    have h : ENNReal.ofReal (∫ z, ‖g z‖ ^ p.val ∂μ) ≤ 1 := by
      calc
        _ = ∫⁻ z, ENNReal.ofReal ‖g z‖ ^ p.val ∂μ := hgradRealEq'.symm
        _ ≤ 1 := hgradCostμ
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top h
    simpa only [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_one] using hreal
  have hsection (τ : PParabolic.FunctionSpaces.Evolution.Time s t) :
      (∫ x, ‖u (x, τ)‖ ^ p.val ∂μx) ≤
        A ^ p.val * ∫ x, ‖g (x, τ)‖ ^ p.val ∂μx := by
    simpa [u, g, A] using smooth_slice_poincare_integral
      hn p D R hR hDnorm ψ.val ψ.property.1 ψ.property.2.1 hψsup τ.val
  have htestPowerBound : (∫ z, ‖u z‖ ^ p.val ∂μ) ≤ A ^ p.val := by
    have hGtime := (hgPowerInt.integral_prod_right).const_mul (A ^ p.val)
    have htime := integral_mono huPowerInt.integral_prod_right hGtime hsection
    have hproductU :
        (∫ z, ‖u z‖ ^ p.val ∂μ) =
          ∫ τ, ∫ x, ‖u (x, τ)‖ ^ p.val ∂μx ∂ν :=
        integral_prod_symm _ huPowerInt
    have hproductG :
        (∫ z, ‖g z‖ ^ p.val ∂μ) =
          ∫ τ, ∫ x, ‖g (x, τ)‖ ^ p.val ∂μx ∂ν :=
        integral_prod_symm _ hgPowerInt
    calc
      _ = ∫ τ, ∫ x, ‖u (x, τ)‖ ^ p.val ∂μx ∂ν := hproductU
      _ ≤ ∫ τ, A ^ p.val * ∫ x, ‖g (x, τ)‖ ^ p.val ∂μx ∂ν := htime
      _ = A ^ p.val * ∫ z, ‖g z‖ ^ p.val ∂μ := by
        rw [integral_const_mul, ← hproductG]
      _ ≤ A ^ p.val := by
        calc
          A ^ p.val * ∫ z, ‖g z‖ ^ p.val ∂μ ≤ A ^ p.val * 1 :=
            mul_le_mul_of_nonneg_left hgradRealLe (by positivity)
          _ = A ^ p.val := by ring
  have htestPowerNonneg : 0 ≤ ∫ z, ‖u z‖ ^ p.val ∂μ :=
    integral_nonneg fun z => by positivity
  have htestRoot : (∫ z, ‖u z‖ ^ p.val ∂μ) ^ (1 / p.val) ≤ A := by
    have hpow := Real.rpow_le_rpow htestPowerNonneg htestPowerBound
      (one_div_nonneg.mpr p.pos.le)
    calc
      _ ≤ (A ^ p.val) ^ (1 / p.val) := hpow
      _ = A := by
        rw [← Real.rpow_mul hA, mul_comm p.val (1 / p.val),
          one_div_mul_cancel p.pos.ne', Real.rpow_one]
  have hDφPowerInt : Integrable (fun z => ‖dφ z‖ ^ p.dual.val) μ := by
    have h := hDφMem.norm_rpow
      (ENNReal.ofReal_pos.mpr p.dual.pos).ne' ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [PParabolic.Exponent.q_toReal] using h)
  have hDφPowerBound :
      (∫ z, ‖dφ z‖ ^ p.dual.val ∂μ) ≤ B ^ p.dual.val * μ.real Set.univ := by
    have hpoint (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t) :
        ‖dφ z‖ ^ p.dual.val ≤ B ^ p.dual.val :=
      Real.rpow_le_rpow (norm_nonneg _) (hDφBound z) (le_of_lt p.dual.pos)
    calc
      _ ≤ ∫ _z, B ^ p.dual.val ∂μ :=
        integral_mono hDφPowerInt (integrable_const _) hpoint
      _ = B ^ p.dual.val * μ.real Set.univ := by simp [integral_const, mul_comm]
  have hDφPowerNonneg : 0 ≤ ∫ z, ‖dφ z‖ ^ p.dual.val ∂μ :=
    integral_nonneg fun z => by positivity
  have hmassNonneg : 0 ≤ μ.real Set.univ := by positivity
  have hDφRoot :
      (∫ z, ‖dφ z‖ ^ p.dual.val ∂μ) ^ (1 / p.dual.val) ≤
        B * (μ.real Set.univ) ^ (1 / p.dual.val) := by
    have hpow := Real.rpow_le_rpow hDφPowerNonneg hDφPowerBound
      (one_div_nonneg.mpr p.dual.pos.le)
    calc
      _ ≤ (B ^ p.dual.val * μ.real Set.univ) ^ (1 / p.dual.val) := hpow
      _ = B * (μ.real Set.univ) ^ (1 / p.dual.val) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hB _) hmassNonneg,
          ← Real.rpow_mul hB, mul_comm p.dual.val (1 / p.dual.val),
          one_div_mul_cancel p.dual.pos.ne', Real.rpow_one]
  have hpq : p.conjugate.HolderConjugate p.val := p.real_holder_conjugate.symm
  have hDφMem' : MemLp dφ (ENNReal.ofReal p.conjugate) μ := by
    simpa only [PParabolic.Exponent.dual_q] using hDφMem
  have hHolder := integral_mul_norm_le_Lp_mul_Lq hpq hDφMem' huMem
  rw [← PParabolic.Exponent.dual_val] at hHolder
  let _ : p.dual.q.HolderConjugate p.q := p.holder_conjugate.symm
  have hpairInt : Integrable (fun z => dφ z * u z) μ := hDφMem.integrable_mul huMem
  have hpair :
      |∫ z, dφ z * u z ∂μ| ≤
        B * (μ.real Set.univ) ^ (1 / p.dual.val) * A := by
    calc
      _ ≤ ∫ z, |dφ z * u z| ∂μ := abs_integral_le_integral_abs
      _ = ∫ z, ‖dφ z‖ * ‖u z‖ ∂μ := by
        congr 1
        funext z
        simp only [Real.norm_eq_abs, abs_mul]
      _ ≤ (∫ z, ‖dφ z‖ ^ p.dual.val ∂μ) ^ (1 / p.dual.val) *
          (∫ z, ‖u z‖ ^ p.val ∂μ) ^ (1 / p.val) := hHolder
      _ ≤ B * (μ.real Set.univ) ^ (1 / p.dual.val) * A := by
        exact mul_le_mul hDφRoot htestRoot (by positivity) (by positivity)
  have hmass : μ.real Set.univ = VD * (t - s) := by
    calc
      μ.real Set.univ = μ.real (Set.univ ×ˢ Set.univ) := by
        congr 1
        ext z
        simp
      _ = μx.real Set.univ * ν.real Set.univ := by
        change (μx.prod ν).real (Set.univ ×ˢ Set.univ) = _
        exact MeasureTheory.measureReal_prod_prod Set.univ Set.univ
      _ = VD * (t - s) := by
        dsimp [VD, ν]
        change μx.real Set.univ *
            (PParabolic.FunctionSpaces.Evolution.timeMeasure s t Set.univ).toReal = _
        rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo]
        simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
  have hmassRoot : (μ.real Set.univ) ^ (1 / p.dual.val) =
      VD ^ (1 / p.dual.val) * (t - s) ^ (1 / p.dual.val) := by
    rw [hmass, Real.mul_rpow hVD (sub_nonneg.mpr hst)]
  have hmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s t =
        (volume.prod volume).restrict (D.carrier ×ˢ Set.Ioo s t) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  have hspaceTime :
      ∫ z in D.carrier ×ˢ Set.Ioo s t,
        -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ.val z =
      ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1, z.2.val) *
        ψ.val (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s t := by
    calc
      _ = ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ.val z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s t := by
            rw [hmeasure]
            rfl
      _ = _ := by
        symm
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
          (n := n) D.carrier s t (E := ℝ)
          (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ.val z)
  calc
    |∫ z in D.carrier ×ˢ Set.Ioo s t,
        -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ.val z| =
        |∫ z, dφ z * u z ∂μ| := by
          rw [hspaceTime, hμEq]
    _ ≤ B * (μ.real Set.univ) ^ (1 / p.dual.val) * A := hpair
    _ = C * (t - s) ^ (1 / p.dual.val) := by
      rw [hmassRoot]
      dsimp [C]
      ring
end PParabolic.GeneralReference

end
