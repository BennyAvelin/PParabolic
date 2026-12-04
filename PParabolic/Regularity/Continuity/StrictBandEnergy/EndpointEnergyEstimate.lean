/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PParabolic.Equation.Weak.JointTest
import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
import Mathlib.Tactic
namespace Wiener
end Wiener


public section

open Set MeasureTheory
open Filter
open scoped ENNReal NNReal Topology

namespace Wiener

private theorem dr64_claim1_scaled_test_properties {n : ℕ} (S : ℝ) (hS : 0 < S)
    (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsη : tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8})
    (hη01 : ∀ x, η x ∈ Icc 0 1)
    (hηone : ∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x = 1)
    (hηlip : LipschitzWith Lη η)
    (_hηderiv : ∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη : ℝ))
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hsθ : tsupport θ ⊆ Ioo (1/16 : ℝ) 2)
    (hθ01 : ∀ t, θ t ∈ Icc 0 1)
    (hθone : ∀ t ∈ Icc (1/8 : ℝ) 1, θ t = 1)
    (hθlip : LipschitzWith Lθ θ)
    (_hθderiv : ∀ t, |deriv θ t| ≤ (Lθ : ℝ)) :
    let θS : ℝ → ℝ := fun t => θ (S⁻¹ * t)
    let Z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η θS
    (∀ z, Z z ∈ Icc 0 1) ∧
    LipschitzWith (Lη + Lθ * ‖S⁻¹‖₊) Z ∧
    (∀ t, tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆
      closure {x : PParabolic.Space n | ∀ i, |x i| < 8}) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤ (n:ℝ)*(Lη:ℝ)) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ (Lθ:ℝ)/S) ∧
    (∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4},
      ∀ t ∈ Icc (S/8) S, Z (x,t)=1) ∧
    (∀ a, a < S/16 → ∀ x, Z (x,a)=0) := by
  dsimp only
  let θS : ℝ → ℝ := fun t => θ (S⁻¹ * t)
  let Z : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η θS
  have hscale : LipschitzWith ‖S⁻¹‖₊ (fun t : ℝ => S⁻¹ • t) :=
    lipschitzWith_smul (S⁻¹ : ℝ)
  have hθSlip : LipschitzWith (Lθ * ‖S⁻¹‖₊) θS := by
    dsimp [θS]
    simpa only [Function.comp_def, smul_eq_mul] using hθlip.comp hscale
  have hηJoint : LipschitzWith Lη (fun z : PParabolic.Space n × ℝ => η z.1) := by
    simpa only [Function.comp_def, mul_one] using hηlip.comp LipschitzWith.prod_fst
  have hθJoint : LipschitzWith (Lθ * ‖S⁻¹‖₊)
      (fun z : PParabolic.Space n × ℝ => θS z.2) := by
    simpa only [Function.comp_def, mul_one] using hθSlip.comp LipschitzWith.prod_snd
  have hη01Joint (z : PParabolic.Space n × ℝ) : 0 ≤ η z.1 ∧ η z.1 ≤ 1 := hη01 z.1
  have hθ01Joint (z : PParabolic.Space n × ℝ) : 0 ≤ θS z.2 ∧ θS z.2 ≤ 1 := by
    exact hθ01 (S⁻¹ * z.2)
  have hZlip : LipschitzWith (Lη + Lθ * ‖S⁻¹‖₊) Z := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_mul_unit_cutoffs
      hηJoint hθJoint hη01Joint hθ01Joint
  have hZ01 (z : PParabolic.Space n × ℝ) : Z z ∈ Icc 0 1 := by
    change η z.1 * θS z.2 ∈ Icc 0 1
    exact ⟨mul_nonneg (hη01 z.1).1 (hθ01Joint z).1,
      mul_le_one₀ (hη01 z.1).2 (hθ01Joint z).1 (hθ01Joint z).2⟩
  have hηC1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hθSC1 : ContDiff ℝ (⊤ : ℕ∞) θS := by
    convert hθ.comp (contDiff_id.const_smul S⁻¹) using 1
    ext t
    simp [θS, smul_eq_mul]
  have hθSC1' : ContDiff ℝ 1 θS := hθSC1.of_le (by simp)
  have hspgrad (x : PParabolic.Space n) :
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ (n:ℝ)*(Lη:ℝ) := by
    have hDf : ‖fderiv ℝ η x‖ ≤ (Lη:ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ hηlip
    have hcoord (i : Fin n) :
        |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη:ℝ) := by
      have hdir : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
      calc
        |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| =
            ‖fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ η x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ η x).le_opNorm _
        _ ≤ (Lη:ℝ) * 1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
        _ = (Lη:ℝ) := by ring
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ =
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := rfl
      _ ≤ ∑ i : Fin n, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| :=
        PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
      _ ≤ ∑ _i : Fin n, (Lη:ℝ) := Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (n:ℝ)*(Lη:ℝ) := by simp
  have hsp (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤ (n:ℝ)*(Lη:ℝ) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest hηC1 hθSC1' z]
    rw [norm_smul]
    have hθnonneg : 0 ≤ θS z.2 := (hθ01Joint z).1
    rw [Real.norm_eq_abs, abs_of_nonneg hθnonneg]
    calc
      θS z.2 * ‖PParabolic.FunctionSpaces.smoothSpatialGradient η z.1‖ ≤
          1*((n:ℝ)*(Lη:ℝ)) :=
        mul_le_mul (hθ01Joint z).2 (hspgrad z.1) (norm_nonneg _) (by positivity)
      _ = (n:ℝ)*(Lη:ℝ) := by ring
  have hderivS (t : ℝ) : |deriv θS t| ≤ (Lθ:ℝ)*‖S⁻¹‖₊ := by
    have hnorm : ‖deriv θS t‖ ≤ (Lθ * ‖S⁻¹‖₊ : ℝ) :=
      norm_deriv_le_of_lipschitz hθSlip
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm
  have htime (z : PParabolic.Space n × ℝ) :
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ (Lθ:ℝ)/S := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest hηC1 hθSC1' z]
    rw [abs_mul, abs_of_nonneg (hη01 z.1).1]
    have hnorm : (‖S⁻¹‖₊ : ℝ) = ‖S⁻¹‖ := by simp
    have hSInv : (‖S⁻¹‖₊ : ℝ) = 1/S := by
      rw [hnorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS)]
      simp only [one_div]
    calc
      η z.1 * |deriv θS z.2| ≤ 1*|deriv θS z.2| :=
        mul_le_mul_of_nonneg_right (hη01 z.1).2 (abs_nonneg _)
      _ = |deriv θS z.2| := by ring
      _ ≤ (Lθ:ℝ)*‖S⁻¹‖₊ := hderivS z.2
      _ = (Lθ:ℝ)/S := by rw [hSInv]; ring
  have hone (x : PParabolic.Space n) (hx : x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4})
      (t : ℝ) (ht : t ∈ Icc (S/8) S) : Z (x,t)=1 := by
    have harg : S⁻¹*t ∈ Icc (1/8:ℝ) 1 := by
      rw [inv_mul_eq_div]
      constructor
      · apply (le_div_iff₀ hS).2
        nlinarith [ht.1]
      · apply (div_le_iff₀ hS).2
        nlinarith [ht.2]
    change η x * θ (S⁻¹*t) = 1
    rw [hηone x hx, hθone (S⁻¹*t) harg]
    ring
  have hbottom (a : ℝ) (ha : a < S/16) (x : PParabolic.Space n) : Z (x,a)=0 := by
    have harg : S⁻¹*a < (1/16:ℝ) := by
      rw [inv_mul_eq_div]
      apply (div_lt_iff₀ hS).2
      nlinarith
    have hnot : S⁻¹*a ∉ tsupport θ := by
      intro hz
      rcases hsθ hz with ⟨hz',_⟩
      linarith
    have hθzero : θ (S⁻¹*a)=0 := by
      apply Function.notMem_support.mp
      intro hz
      exact hnot (subset_tsupport θ hz)
    change η x * θ (S⁻¹*a)=0
    rw [hθzero]
    ring
  have hsupport (t : ℝ) :
      tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < 8} := by
    change closure (Function.support (fun x : PParabolic.Space n => Z (x,t))) ⊆ _
    apply closure_minimal _ isClosed_closure
    intro x hx
    have hZne : Z (x,t) ≠ 0 := by
      simpa only [Function.mem_support] using hx
    have hηne : η x ≠ 0 := by
      apply left_ne_zero_of_mul
      simpa [Z, θS, PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest] using hZne
    exact subset_closure (hsη (subset_tsupport η (Function.mem_support.mpr hηne)))
  exact ⟨hZ01,hZlip,hsupport,hsp,htime,hone,hbottom⟩

private theorem dr64_claim1_rhs_pointwise {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) {k A B : ℝ} (hk : 0 < k)
    (Z : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (hZ : Z z ∈ Icc 0 1)
    (hsp : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤ A)
    (htime : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ B)
    (hw : 0 ≤ w z) :
    (max (k-w z) 0)^p.val * Z z^(p.val-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
      (max (k-w z) 0)^2 * Z z^(p.val-1) *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤
      k^p.val*A^p.val+k^2*B := by
  have hu0 : 0 ≤ max (k-w z) 0 := le_max_right _ _
  have huk : max (k-w z) 0 ≤ k := max_le (by linarith) hk.le
  have hpowu : (max (k-w z) 0)^p.val ≤ k^p.val :=
    Real.rpow_le_rpow hu0 huk p.pos.le
  have hpowg : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val ≤ A^p.val :=
    Real.rpow_le_rpow (norm_nonneg _) hsp p.pos.le
  have hfirst :
      (max (k-w z) 0)^p.val * Z z^(p.val-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val ≤ k^p.val*A^p.val := by
    rw [sub_self, Real.rpow_zero, mul_one]
    exact mul_le_mul hpowu hpowg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg hk.le _)
  have hpowZ : Z z^(p.val-1) ≤ 1 :=
    Real.rpow_le_one hZ.1 hZ.2 (sub_nonneg.mpr (by linarith [p.one_lt]))
  have hpowZ0 : 0 ≤ Z z^(p.val-1) := Real.rpow_nonneg hZ.1 _
  have huSq : (max (k-w z) 0)^2 ≤ k^2 := by nlinarith [hu0, huk, hk]
  have huSq0 : 0 ≤ (max (k-w z) 0)^2 := sq_nonneg _
  have hkSq0 : 0 ≤ k^2 := sq_nonneg _
  have hprod : (max (k-w z) 0)^2*Z z^(p.val-1) ≤ k^2 := by
    calc
      _ ≤ k^2*Z z^(p.val-1) := mul_le_mul_of_nonneg_right huSq hpowZ0
      _ ≤ k^2*1 := mul_le_mul_of_nonneg_left hpowZ hkSq0
      _ = k^2 := by ring
  have hsecond :
      (max (k-w z) 0)^2*Z z^(p.val-1)*
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ k^2*B := by
    calc
      _ ≤ k^2*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ ≤ k^2*B := mul_le_mul_of_nonneg_left htime hkSq0
  linarith

/-- The local energy estimate holds at every endpoint, with normalized
cutoffs fixed before the data and one scaled product cutoff and raw gradient
for every endpoint and level. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim1_all_endpoints_fixed {n : ℕ} (hn : 1 ≤ n) :
    ∃ (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x = 1) ∧
      LipschitzWith Lη η ∧
      (∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη:ℝ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (1/16:ℝ) 2 ∧
      (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc (1/8:ℝ) 1, θ t = 1) ∧
      LipschitzWith Lθ θ ∧ (∀ t, |deriv θ t| ≤ (Lθ:ℝ)) ∧
      ∀ (p : PParabolic.Exponent), 2 < p.val → ∃ (Cdr1 C : ℝ), 0 < Cdr1 ∧ 0 < C ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (L0 : ℝ), 0 < L0 →
      ∀ (S : ℝ), S = 8*(L0/(2:ℝ)^m)^(2-p.val) →
      let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
      let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
      let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
      let Z : PParabolic.Space n × ℝ → ℝ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))
      (∀ z, Z z ∈ Icc 0 1) ∧
      LipschitzWith (Lη + Lθ*‖S⁻¹‖₊) Z ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆ closure K8) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤ (n:ℝ)*(Lη:ℝ)) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ (Lθ:ℝ)/S) ∧
      (∀ x ∈ closure K4, ∀ t ∈ Icc (S/8) S, Z (x,t)=1) ∧
      (∀ a, a < S/16 → ∀ x, Z (x,a)=0) ∧
      (∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
        IsCompact (closure (K8 ×ˢ Ioo a S')) ∧
        closure (K8 ×ˢ Ioo a S') ⊆ K16 ×ˢ Ioo (0:ℝ) S) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U → K16 ×ˢ Ioo (0:ℝ) S ⊆ U →
      ∀ (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U w →
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 0 S, 0 ≤ w z) →
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.IsWeakSupersolutionWith p U w G ∧
          ∀ j ≤ m,
            (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
              PParabolic.FunctionSpaces.HasWeakGradientOn K4
                (fun x => max (L0/(2:ℝ)^j-w (x,t)) 0)
                (fun x i => if w (x,t)<L0/(2:ℝ)^j then -G (x,t) i else 0)) ∧
            (L0/(2:ℝ)^j)^(2-p.val) ≤ S ∧
            (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
              ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                ∂volume ≤ ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+
                  (L0/(2:ℝ)^j)^2)) ∧
            (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
              ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                ∂volume ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S)) ∧
            ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
              (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S',
                max (L0/(2:ℝ)^j-w z) 0 ≤ L0/(2:ℝ)^j) ∧
              (let D : Set (PParabolic.Space n) :=
                  {x | ∀ i, |x i - (0:PParabolic.Space n) i| < 16};
                essSup (fun t => ∫⁻ x in D,
                  ENNReal.ofReal (Z (x,t)^p.val *
                    (max (L0/(2:ℝ)^j-w (x,t)) 0)^2))
                    (volume.restrict (Ioo a S')) +
                ∫⁻ z, ENNReal.ofReal
                  (Z z^p.val *
                    ‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S' ≤
                ENNReal.ofReal Cdr1 *
                ∫⁻ z, ENNReal.ofReal
                  ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                   (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S') ∧
              (ENNReal.ofReal Cdr1 *
                (∫⁻ z, ENNReal.ofReal
                  ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                   (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S')) ≤
                ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+
                  (L0/(2:ℝ)^j)^2))) := by
  have hgeom := PParabolic.Regularity.Internal.dr64_step1_claim1_interior_geometry (n:=n) 1 (by norm_num)
  obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
      hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,_,_,_,_,_⟩ := hgeom
  refine ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,?_⟩
  intro p hp
  obtain ⟨Cterm,hCterm,hterm⟩ := PParabolic.Regularity.Internal.dr64_step1_claim1 hn p hp
  obtain ⟨Cdr1,hCdr1,hDR1⟩ := PParabolic.Regularity.Internal.dr64_dr1_application_q_eq_p hn p hp
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  have hK16compact : IsCompact (closure K16) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n:=n)
      (by norm_num : (0:ℝ)<16)).2
  have hK16bounded : Bornology.IsBounded K16 :=
    hK16compact.isBounded.subset subset_closure
  have hVtop : volume K16 ≠ ∞ := hK16bounded.measure_lt_top.ne
  let V : ℝ := (volume K16).toReal
  let A : ℝ := (n:ℝ)*(Lη:ℝ)
  let Ccut : ℝ := (V+1)*(A^p.val+(Lθ:ℝ)+1)
  let C : ℝ := Cterm+Cdr1*Ccut+Ccut+1
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAp : 0 ≤ A^p.val := Real.rpow_nonneg hA _
  have hCcut : 0 < Ccut := by
    dsimp [Ccut]
    have hV1 : 0 < V+1 := by linarith
    have hA1 : 0 < A^p.val+(Lθ:ℝ)+1 := by positivity
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCprod : 0 ≤ Cdr1*Ccut := mul_nonneg hCdr1.le hCcut.le
  have hCtermle : Cterm ≤ C := by
    dsimp [C]
    linarith [hCprod, hCcut.le]
  have hCdr1cut : Cdr1*Ccut ≤ C := by
    dsimp [C]
    nlinarith [hCterm, hCcut]
  refine ⟨Cdr1,C,hCdr1,hC,?_⟩
  intro m hm L0 hL0 S hS
  have hSpos : 0 < S := by rw [hS]; positivity
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
  let Z : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))
  have hZprops := Wiener.dr64_claim1_scaled_test_properties S hSpos η θ Lη Lθ
    hη hsη hη01 hηone hηlip hηderiv hθ hsθ hθ01 hθone hθlip hθderiv
  rcases hZprops with ⟨hZ01,hZlip,hZsupport,hZsp,hZtime,hZone,hZbottom⟩
  have hK8compact : IsCompact (closure K8) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n:=n)
      (by norm_num : (0:ℝ)<8)).2
  have hK8toK16 : closure K8 ⊆ K16 := by
    let C9 : Set (PParabolic.Space n) := ⋂ i : Fin n,
      (fun x : PParabolic.Space n => x i) ⁻¹' Icc (-9:ℝ) 9
    have hC9 : IsClosed C9 :=
      isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
    have hK8sub : K8 ⊆ C9 := by
      intro x hx
      dsimp only [C9]
      rw [mem_iInter]
      intro i
      change x i ∈ Icc (-9:ℝ) 9
      have hi := hx i
      rw [abs_lt] at hi
      exact ⟨by linarith,by linarith⟩
    have hc := closure_minimal hK8sub hC9
    intro x hx i
    have hi := (mem_iInter.mp (hc hx)) i
    change x i ∈ Icc (-9:ℝ) 9 at hi
    rcases hi with ⟨hiL,hiR⟩
    change |x i| < 16
    rw [abs_lt]
    exact ⟨by linarith,by linarith⟩
  have hEndpoints : ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
      IsCompact (closure (K8 ×ˢ Ioo a S')) ∧
      closure (K8 ×ˢ Ioo a S') ⊆ K16 ×ˢ Ioo (0:ℝ) S := by
    intro a S' ha ha16 hS' hS'lt
    have hab : a < S' := by linarith
    have hclosure : closure (K8 ×ˢ Ioo a S') = closure K8 ×ˢ Icc a S' := by
      rw [closure_prod_eq, closure_Ioo hab.ne]
    have hcompact : IsCompact (closure (K8 ×ˢ Ioo a S')) := by
      rw [hclosure]
      exact hK8compact.prod isCompact_Icc
    have htimeSub : Icc a S' ⊆ Ioo (0:ℝ) S := by
      intro t ht
      exact ⟨lt_of_lt_of_le ha ht.1,lt_of_le_of_lt ht.2 hS'lt⟩
    have hsubset : closure (K8 ×ˢ Ioo a S') ⊆ K16 ×ˢ Ioo (0:ℝ) S := by
      rw [hclosure]
      exact Set.prod_mono hK8toK16 htimeSub
    exact ⟨hcompact,hsubset⟩
  have htimeSmall : ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
      Ioo a S' ⊆ Ioo (0:ℝ) S := by
    intro a S' ha _ _ hS'lt t ht
    exact ⟨lt_trans ha ht.1,lt_trans ht.2 hS'lt⟩
  refine ⟨hZ01,hZlip,hZsupport,hZsp,hZtime,hZone,hZbottom,hEndpoints,?_⟩
  intro U hU hcontain w hw hnon
  rcases hterm m hm L0 hL0 S hS with
    ⟨ηb,θb,Lηb,Lθb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hbaseData⟩
  rcases hbaseData U hU hcontain w hw hnon with ⟨G,hRaw,henergy⟩
  refine ⟨G,hRaw,?_⟩
  intro j hj
  have hkj : 0 < L0/(2:ℝ)^j := by positivity
  have hkm : 0 < L0/(2:ℝ)^m := by positivity
  have hpowNat : (2:ℝ)^j ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hj
  have hkmkj : L0/(2:ℝ)^m ≤ L0/(2:ℝ)^j := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpowNat hL0.le]
  have hpow : (L0/(2:ℝ)^j)^(2-p.val) ≤ (L0/(2:ℝ)^m)^(2-p.val) :=
    Real.rpow_le_rpow_of_nonpos hkm hkmkj (by linarith)
  have hscale : (L0/(2:ℝ)^j)^(2-p.val) ≤ S := by
    rw [hS]
    have hnonpow : 0 ≤ (L0/(2:ℝ)^m)^(2-p.val) := by positivity
    nlinarith [hpow]
  have hbasej := henergy j hj
  have hcoarse :
      (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
        ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
          ∂volume) ≤ ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+
            (L0/(2:ℝ)^j)^2)) := by
    exact hbasej.2.1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCtermle
        (add_nonneg (mul_nonneg (Real.rpow_nonneg hkj.le _) hSpos.le)
          (sq_nonneg _))))
  have hfine :
      (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
        ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
          ∂volume) ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S) := by
    calc
      _ ≤ ENNReal.ofReal (Cterm*(L0/(2:ℝ)^j)^p.val*S) := hbasej.2.2
      _ ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCtermle (Real.rpow_nonneg hkj.le _))
          hSpos.le)
      _ = ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S) := by rfl
  refine ⟨hbasej.1,hscale,hcoarse,hfine,?_⟩
  intro a S' ha ha16 hS' hS'lt
  have htimeSub := htimeSmall a S' ha ha16 hS' hS'lt
  have hQ : K16 ×ˢ Ioo a S' ⊆ U := by
    intro z hz
    exact hcontain ⟨hz.1,htimeSub hz.2⟩
  have hQcenter :
      {x : PParabolic.Space n | ∀ i, |x i - (0:PParabolic.Space n) i| < 16} ×ˢ Ioo a S' ⊆ U := by
    simpa [K16] using hQ
  have hnonSmall : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S', 0 ≤ w z := by
    have hsmall : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S' =
        volume.restrict (K16 ×ˢ Ioo a S') := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rw [Measure.volume_eq_prod]
    have hfull : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 0 S =
        volume.restrict (K16 ×ˢ Ioo (0:ℝ) S) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rw [Measure.volume_eq_prod]
    rw [hsmall]
    rw [hfull] at hnon
    exact hnon.filter_mono (ae_mono
      (Measure.restrict_mono (Set.prod_mono (Subset.rfl) htimeSub) le_rfl))
  have hnonCenter :
      ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i - (0:PParabolic.Space n) i| < 16} a S', 0 ≤ w z := by
    simpa [K16] using hnonSmall
  have happly := hDR1 U hU w G hRaw (0:PParabolic.Space n) 16 a S'
    (L0/(2:ℝ)^j) (by norm_num) (by linarith) hkj hQcenter Z (Lη+Lθ*‖S⁻¹‖₊)
    hZlip hZ01 (fun t ht => (hZsupport t).trans (closure_mono
      (show {x : PParabolic.Space n | ∀ i, |x i| < 8} ⊆
          {x : PParabolic.Space n | ∀ i, |x i - (0:PParabolic.Space n) i| < 16} by
        intro x hx i
        have hi := hx i
        rw [abs_lt] at hi ⊢
        constructor
        · have h : (-16:ℝ) < x i := by linarith [hi.1]
          simpa only [Pi.zero_apply, sub_zero] using h
        · have h : x i < 16 := by linarith [hi.2]
          simpa only [Pi.zero_apply, sub_zero] using h)))
    (fun x => hZbottom a ha16 x) hnonCenter
  rcases happly with ⟨hfloor,_,_,hDRenergy⟩
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S'
  let RHS : PParabolic.Space n × ℝ → ℝ := fun z =>
    (max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
    (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|
  have hnonRHS : 0 ≤ (L0/(2:ℝ)^j)^p.val*A^p.val+
      (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S := by positivity
  have hRHSae : ∀ᵐ z ∂μ,
      0 ≤ RHS z ∧ RHS z ≤
        (L0/(2:ℝ)^j)^p.val*A^p.val+(L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S := by
    filter_upwards [hnonSmall] with z hwz
    refine ⟨?_,?_⟩
    · dsimp [RHS]
      have hu0 : 0 ≤ max (L0/(2:ℝ)^j-w z) 0 := le_max_right _ _
      have hZ0 : 0 ≤ Z z := (hZ01 z).1
      exact add_nonneg
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0 _) (Real.rpow_nonneg hZ0 _))
          (Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hZ0 _))
          (abs_nonneg _))
    · convert (Wiener.dr64_claim1_rhs_pointwise p hp
        (k := L0/(2:ℝ)^j) (A := A) (B := (Lθ:ℝ)/S)
        hkj Z w z (hZ01 z) (hZsp z) (hZtime z) hwz) using 1
      ring
  have hVeq : volume K16 = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hVtop).symm
  have hμbound : μ Set.univ ≤ ENNReal.ofReal (V*S) := by
    dsimp [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,← Set.univ_prod_univ,Measure.prod_prod,
      Measure.restrict_apply_univ,Measure.restrict_apply_univ,Real.volume_Ioo]
    calc
      volume K16*ENNReal.ofReal (S'-a) = ENNReal.ofReal (V*(S'-a)) := by
        rw [hVeq,← ENNReal.ofReal_mul hV]
      _ ≤ ENNReal.ofReal (V*S) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by linarith : S'-a ≤ S) hV)
  have hRHSint :
      (∫⁻ z, ENNReal.ofReal (RHS z) ∂μ) ≤
        ENNReal.ofReal (((L0/(2:ℝ)^j)^p.val*A^p.val+
          (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S)*(V*S)) := by
    calc
      _ ≤ ∫⁻ _ : PParabolic.Space n × ℝ,
          ENNReal.ofReal ((L0/(2:ℝ)^j)^p.val*A^p.val+
            (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S) ∂μ :=
        lintegral_mono_ae (hRHSae.mono fun _ hh => ENNReal.ofReal_le_ofReal hh.2)
      _ = ENNReal.ofReal ((L0/(2:ℝ)^j)^p.val*A^p.val+
            (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S) * μ Set.univ := by rw [lintegral_const]
      _ ≤ ENNReal.ofReal ((L0/(2:ℝ)^j)^p.val*A^p.val+
            (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S) * ENNReal.ofReal (V*S) := by
        exact mul_le_mul_of_nonneg_left hμbound (by positivity)
      _ = ENNReal.ofReal (((L0/(2:ℝ)^j)^p.val*A^p.val+
            (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S)*(V*S)) := by
        rw [← ENNReal.ofReal_mul hnonRHS]
  have hX : 0 ≤ (L0/(2:ℝ)^j)^p.val*S :=
    mul_nonneg (Real.rpow_nonneg hkj.le _) hSpos.le
  have hY : 0 ≤ (L0/(2:ℝ)^j)^2 := sq_nonneg _
  have hAp' : 0 ≤ A^p.val := hAp
  have hLθ : 0 ≤ (Lθ:ℝ) := by positivity
  have hV1 : 0 ≤ V+1 := by linarith [hV]
  have hCoeff :
      ((L0/(2:ℝ)^j)^p.val*A^p.val+
          (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S)*(V*S) ≤
        Ccut*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2) := by
    have halg :
        ((L0/(2:ℝ)^j)^p.val*A^p.val+
          (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S)*(V*S) =
        V*((L0/(2:ℝ)^j)^p.val*S*A^p.val+
          (L0/(2:ℝ)^j)^2*(Lθ:ℝ)) := by
      field_simp [ne_of_gt hSpos]
    rw [halg]
    have hinner :
        (L0/(2:ℝ)^j)^p.val*S*A^p.val+
          (L0/(2:ℝ)^j)^2*(Lθ:ℝ) ≤
        (A^p.val+(Lθ:ℝ)+1)*
          ((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2) := by
      nlinarith [mul_nonneg hX hLθ, mul_nonneg hY hAp',
        mul_nonneg hX (add_nonneg hAp' hLθ)]
    calc
      _ ≤ (V+1)*((L0/(2:ℝ)^j)^p.val*S*A^p.val+
          (L0/(2:ℝ)^j)^2*(Lθ:ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (V+1)*(A^p.val+(Lθ:ℝ)+1)*
          ((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2) :=
        by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hinner hV1
      _ = _ := by rfl
  have hRHSbound :
      ENNReal.ofReal Cdr1 * (∫⁻ z, ENNReal.ofReal (RHS z) ∂μ) ≤
        ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2)) := by
    calc
      _ ≤ ENNReal.ofReal Cdr1 * ENNReal.ofReal
          (((L0/(2:ℝ)^j)^p.val*A^p.val+
            (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S)*(V*S)) :=
        mul_le_mul_of_nonneg_left hRHSint (by positivity)
      _ = ENNReal.ofReal (Cdr1*((L0/(2:ℝ)^j)^p.val*A^p.val+
            (L0/(2:ℝ)^j)^2*(Lθ:ℝ)/S)*(V*S)) := by
        rw [← ENNReal.ofReal_mul hCdr1.le]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (Cdr1*Ccut*
          ((L0/(2:ℝ)^j)^p.val*S+(L0/(2:ℝ)^j)^2)) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hCoeff hCdr1.le
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hCdr1cut
          (add_nonneg hX hY)
  exact ⟨by simpa [K16] using hfloor,hDRenergy,hRHSbound⟩

theorem _root_.PParabolic.Regularity.Internal.dr64_step1_claim1_all_endpoints {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (Cdr1 C : ℝ) (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (Lη Lθ : ℝ≥0),
      0 < Cdr1 ∧ 0 < C ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 8} ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ closure {x : PParabolic.Space n | ∀ i, |x i| < 4}, η x = 1) ∧
      LipschitzWith Lη η ∧
      (∀ x i, |fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (Lη:ℝ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (1/16:ℝ) 2 ∧
      (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc (1/8:ℝ) 1, θ t = 1) ∧
      LipschitzWith Lθ θ ∧ (∀ t, |deriv θ t| ≤ (Lθ:ℝ)) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (L0 : ℝ), 0 < L0 →
      ∀ (S : ℝ), S = 8*(L0/(2:ℝ)^m)^(2-p.val) →
      let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
      let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
      let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
      let Z : PParabolic.Space n × ℝ → ℝ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest η (fun t => θ (S⁻¹*t))
      (∀ z, Z z ∈ Icc 0 1) ∧
      LipschitzWith (Lη + Lθ*‖S⁻¹‖₊) Z ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆ closure K8) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖ ≤ (n:ℝ)*(Lη:ℝ)) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z| ≤ (Lθ:ℝ)/S) ∧
      (∀ x ∈ closure K4, ∀ t ∈ Icc (S/8) S, Z (x,t)=1) ∧
      (∀ a, a < S/16 → ∀ x, Z (x,a)=0) ∧
      (∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
        IsCompact (closure (K8 ×ˢ Ioo a S')) ∧
        closure (K8 ×ˢ Ioo a S') ⊆ K16 ×ˢ Ioo (0:ℝ) S) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U → K16 ×ˢ Ioo (0:ℝ) S ⊆ U →
      ∀ (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U w →
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 0 S, 0 ≤ w z) →
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.IsWeakSupersolutionWith p U w G ∧
          ∀ j ≤ m,
            (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
              PParabolic.FunctionSpaces.HasWeakGradientOn K4
                (fun x => max (L0/(2:ℝ)^j-w (x,t)) 0)
                (fun x i => if w (x,t)<L0/(2:ℝ)^j then -G (x,t) i else 0)) ∧
            (L0/(2:ℝ)^j)^(2-p.val) ≤ S ∧
            (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
              ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                ∂volume ≤ ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+
                  (L0/(2:ℝ)^j)^2)) ∧
            (∫⁻ z in K4 ×ˢ Ioo (S/8) S,
              ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                ∂volume ≤ ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S)) ∧
            ∀ a S' : ℝ, 0 < a → a < S/16 → S/8 < S' → S' < S →
              (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S',
                max (L0/(2:ℝ)^j-w z) 0 ≤ L0/(2:ℝ)^j) ∧
              (let D : Set (PParabolic.Space n) :=
                  {x | ∀ i, |x i - (0:PParabolic.Space n) i| < 16};
                essSup (fun t => ∫⁻ x in D,
                  ENNReal.ofReal (Z (x,t)^p.val *
                    (max (L0/(2:ℝ)^j-w (x,t)) 0)^2))
                    (volume.restrict (Ioo a S')) +
                ∫⁻ z, ENNReal.ofReal
                  (Z z^p.val *
                    ‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S' ≤
                ENNReal.ofReal Cdr1 *
                ∫⁻ z, ENNReal.ofReal
                  ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                   (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a S') ∧
              (ENNReal.ofReal Cdr1 *
                (∫⁻ z, ENNReal.ofReal
                  ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
                   (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
                    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a S')) ≤
                ENNReal.ofReal (C*((L0/(2:ℝ)^j)^p.val*S+
                  (L0/(2:ℝ)^j)^2)))  := by
  obtain ⟨η,θ,Lη,Lθ,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hAll⟩ := PParabolic.Regularity.Internal.dr64_step1_claim1_all_endpoints_fixed hn
  obtain ⟨Cdr1,C,hCdr1,hC,hAll⟩ := hAll p hp
  exact ⟨Cdr1,C,η,θ,Lη,Lθ,hCdr1,hC,hη,hcη,hsη,hη01,hηone,hηlip,hηderiv,
    hθ,hcθ,hsθ,hθ01,hθone,hθlip,hθderiv,hAll⟩

end Wiener
