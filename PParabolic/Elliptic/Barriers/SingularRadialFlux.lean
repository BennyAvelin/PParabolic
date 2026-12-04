/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.Barriers.SingularRadialProfile
public import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Equation.ExplicitSolutions.BottomPowerCalculus
import PParabolic.Equation.Evolution.TruncationDissipativity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! The signed p-flux of the singular radial profile, its derivative, and its
pointwise divergence, including the centre. -/

@[expose] public section
noncomputable section

namespace PParabolic.Elliptic

/-- The coefficient in the
explicit p-flux of the fixed radial profile. -/
def singularRadialFluxCoefficient {n : ℕ} (p : PParabolic.Exponent) (A : ℝ) : ℝ :=
  (A * singularRadialDecayExponent n p * p.conjugate) ^ (p.val - 1)

private theorem radial_flux_coefficient_pos {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    0 < singularRadialFluxCoefficient (n := n) p A := by
  obtain ⟨_, _, _, _, _, hγ, _, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  unfold singularRadialFluxCoefficient
  apply Real.rpow_pos_of_pos
  exact mul_pos (mul_pos hA hγ) (by
    unfold PParabolic.Exponent.conjugate
    exact div_pos p.pos (sub_pos.mpr p.one_lt))

private theorem radial_flux_scalar {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A)
    (x : PParabolic.Space n) :
    let K := A * singularRadialDecayExponent n p *
      singularRadialBase p x ^ (-(singularRadialDecayExponent n p + 1))
    (K * p.conjugate) ^ (p.val - 1) =
      singularRadialFluxCoefficient (n := n) p A *
        singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) := by
  dsimp
  obtain ⟨_, _, _, _, _, hγ, hbase, _, _, hcancel, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hS : 0 < singularRadialBase p x := lt_of_lt_of_le zero_lt_one (hbase x)
  have hAγq : 0 < A * singularRadialDecayExponent n p * p.conjugate := by
    exact mul_pos (mul_pos hA hγ) (by
      unfold PParabolic.Exponent.conjugate
      exact div_pos p.pos (sub_pos.mpr p.one_lt))
  have hfactor :
      (A * singularRadialDecayExponent n p * singularRadialBase p x ^
        (-(singularRadialDecayExponent n p + 1))) * p.conjugate =
      (A * singularRadialDecayExponent n p * p.conjugate) * singularRadialBase p x ^
        (-(singularRadialDecayExponent n p + 1)) := by ring
  rw [hfactor, Real.mul_rpow hAγq.le (Real.rpow_nonneg hS.le _),
    ← Real.rpow_mul hS.le]
  have hexp :
      (-(singularRadialDecayExponent n p + 1)) * (p.val - 1) = -(n : ℝ) / p.conjugate := by
    calc
      _ = -((singularRadialDecayExponent n p + 1) * (p.val - 1)) := by ring
      _ = -((n : ℝ) / p.conjugate) := by rw [hcancel]
      _ = -(n : ℝ) / p.conjugate := by ring
  rw [hexp]
  rfl

/-- Away from the centre, the p-flux
of the actual spatial gradient is the fixed explicit radial vector field. -/
theorem singularRadialProfile_pFlux_of_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    0 < singularRadialFluxCoefficient (n := n) p A ∧
    ∀ x : PParabolic.Space n, x ≠ 0 →
      PParabolic.Equation.pFlux p
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (stationarySingularRadialProfile p A) (x, 0)) =
        (-singularRadialFluxCoefficient (n := n) p A *
          singularRadialBase p x ^ (-(n : ℝ) / p.conjugate)) •
            PParabolic.HilbertVec.ofVecL n x := by
  obtain ⟨_, _, _, _, _, hγ, hbase, _, _, hcancel, hstationary⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hq : 0 < p.conjugate := by
    unfold PParabolic.Exponent.conjugate
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hcoef := radial_flux_coefficient_pos hn p hp2 A hA
  refine ⟨hcoef, ?_⟩
  intro x hx
  let K := A * singularRadialDecayExponent n p *
    singularRadialBase p x ^ (-(singularRadialDecayExponent n p + 1))
  have hK : 0 ≤ K := le_of_lt (by
    dsimp [K]
    exact mul_pos (mul_pos hA hγ)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hbase x)) _))
  have hgradient := (singularRadialProfile_gradient_and_contDiff hn p hp2 A hA).2.2.2.2 (x, 0)
  have hnegative :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (stationarySingularRadialProfile p A) (x, 0) =
        -((K * p.conjugate *
          PParabolic.spatialLength x ^ (p.conjugate - 2)) •
            PParabolic.HilbertVec.ofVecL n x) := by
    rw [hgradient]
    rw [← neg_smul]
    congr 1
    dsimp [K]
    rw [show -singularRadialDecayExponent n p - 1 = -(singularRadialDecayExponent n p + 1) by ring]
    ring
  rw [hnegative, PParabolic.Equation.Internal.Evolution.pFlux_neg]
  have hradial :=
    PParabolic.Equation.Internal.Comparison.bottom_power_radial_flux p K hK
      (PParabolic.HilbertVec.ofVec x)
  have hradial' :
      PParabolic.Equation.pFlux p
          ((K * p.conjugate * PParabolic.spatialLength x ^
            (p.conjugate - 2)) • PParabolic.HilbertVec.ofVecL n x) =
        (K * p.conjugate) ^ (p.val - 1) • PParabolic.HilbertVec.ofVecL n x := by
    simpa only [PParabolic.Exponent.conjugate, PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply] using hradial
  rw [hradial', ← neg_smul, radial_flux_scalar hn p hp2 A hA x]
  rw [neg_mul]

/-- The p-flux of the fixed profile's spatial
gradient equals the same explicit radial field away from and at the centre. -/
theorem singularRadialProfile_pFlux_eq {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    0 < singularRadialFluxCoefficient (n := n) p A ∧
    ∀ x : PParabolic.Space n,
      PParabolic.Equation.pFlux p
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (stationarySingularRadialProfile p A) (x, 0)) =
        (-singularRadialFluxCoefficient (n := n) p A *
          singularRadialBase p x ^ (-(n : ℝ) / p.conjugate)) •
            PParabolic.HilbertVec.ofVecL n x := by
  obtain ⟨hc, haway⟩ := singularRadialProfile_pFlux_of_ne_zero hn p hp2 A hA
  refine ⟨hc, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    have hgrad :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (stationarySingularRadialProfile p A) ((0 : PParabolic.Space n), (0 : ℝ)) =
          (0 : PParabolic.HilbertVec n) := by
      rw [(singularRadialProfile_gradient_and_contDiff hn p hp2 A hA).2.2.2.2
        ((0 : PParabolic.Space n), (0 : ℝ))]
      simp
    rw [hgrad, PParabolic.Equation.Internal.pFlux_zero]
    simp
  · exact haway x hx

/-- The fixed radial flux field,
written on spatial coordinates with values in their Euclidean Hilbert carrier. -/
def singularRadialFlux {n : ℕ} (p : PParabolic.Exponent) (A : ℝ)
    (x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  (-singularRadialFluxCoefficient (n := n) p A) •
    (singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) •
      PParabolic.HilbertVec.ofVecL n x)

/-- The explicit derivative map of the fixed radial flux field. Its input and output carriers are related by
`HilbertVec.ofVecL`, the coordinate identity map. -/
def singularRadialFluxDerivative {n : ℕ} (p : PParabolic.Exponent)
    (A : ℝ) (x : PParabolic.Space n) :
    PParabolic.Space n →L[ℝ] PParabolic.HilbertVec n :=
  (-singularRadialFluxCoefficient (n := n) p A) •
    ((singularRadialBase p x ^ (-(n : ℝ) / p.conjugate)) •
        PParabolic.HilbertVec.ofVecL n +
      (((-(n : ℝ) / p.conjugate) *
            singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1)) •
          fderiv ℝ (singularRadialBase p) x).smulRight
        (PParabolic.HilbertVec.ofVecL n x))

private theorem hasFDerivAt_singularRadialFlux_power {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ)
    (hA : 0 < A) (x : PParabolic.Space n) :
    HasFDerivAt (fun y : PParabolic.Space n =>
      singularRadialBase p y ^ (-(n : ℝ) / p.conjugate))
      (((-(n : ℝ) / p.conjugate) *
            singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1)) •
        fderiv ℝ (singularRadialBase p) x) x := by
  have hbaseCont := (singularRadialProfile_gradient_and_contDiff hn p hp2 A hA).1
  have hbaseDer : HasFDerivAt (singularRadialBase p)
      (fderiv ℝ (singularRadialBase p) x) x :=
    (hbaseCont.differentiable (by norm_num) x).hasFDerivAt
  obtain ⟨_, _, _, _, _, _, hbase, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hbasePos : 0 < singularRadialBase p x :=
    lt_of_lt_of_le zero_lt_one (hbase x)
  exact hbaseDer.rpow_const (p := -(n : ℝ) / p.conjugate)
    (Or.inl (ne_of_gt hbasePos))

private theorem contDiff_singularRadialFlux {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ)
    (hA : 0 < A) :
    ContDiff ℝ 1 (singularRadialFlux (n := n) p A) := by
  have hbaseCont := (singularRadialProfile_gradient_and_contDiff hn p hp2 A hA).1
  obtain ⟨_, _, _, _, _, _, hbase, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hpower := hbaseCont.rpow_const_of_ne
    (p := -(n : ℝ) / p.conjugate) fun x =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (hbase x))
  have hlinear : ContDiff ℝ 1 (PParabolic.HilbertVec.ofVecL n) :=
    (PParabolic.HilbertVec.ofVecL n).contDiff
  change ContDiff ℝ 1 (fun x : PParabolic.Space n =>
    (-singularRadialFluxCoefficient (n := n) p A) •
      (singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) •
        PParabolic.HilbertVec.ofVecL n x))
  exact (hpower.smul hlinear).const_smul
    (-singularRadialFluxCoefficient (n := n) p A)

private theorem hasFDerivAt_singularRadialFlux {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ)
    (hA : 0 < A) (x : PParabolic.Space n) :
    HasFDerivAt (singularRadialFlux (n := n) p A)
      (singularRadialFluxDerivative p A x) x := by
  have hpow := hasFDerivAt_singularRadialFlux_power hn p hp2 A hA x
  have hlinear : HasFDerivAt (PParabolic.HilbertVec.ofVecL n)
      (PParabolic.HilbertVec.ofVecL n) x :=
    (PParabolic.HilbertVec.ofVecL n).hasFDerivAt
  have hsmul := hpow.smul hlinear
  have hscaled := hsmul.const_smul
    (-singularRadialFluxCoefficient (n := n) p A)
  change HasFDerivAt (fun y : PParabolic.Space n =>
    (-singularRadialFluxCoefficient (n := n) p A) •
      (singularRadialBase p y ^ (-(n : ℝ) / p.conjugate) •
        PParabolic.HilbertVec.ofVecL n y))
    (singularRadialFluxDerivative p A x) x
  exact hscaled

private theorem radial_flux_derivative_map_apply {n : ℕ}
    (p : PParabolic.Exponent) (A : ℝ) (x h : PParabolic.Space n) :
    singularRadialFluxDerivative p A x h =
      (-singularRadialFluxCoefficient (n := n) p A) •
        ((singularRadialBase p x ^ (-(n : ℝ) / p.conjugate)) •
            PParabolic.HilbertVec.ofVecL n h +
          ((-(n : ℝ) / p.conjugate *
                singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
                fderiv ℝ (singularRadialBase p) x h) •
            PParabolic.HilbertVec.ofVecL n x)) := by
  simp [singularRadialFluxDerivative, smul_eq_mul, mul_assoc]

private theorem radial_flux_derivative_map_zero {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ)
    (hA : 0 < A) :
    singularRadialFluxDerivative p A (0 : PParabolic.Space n) =
      (-singularRadialFluxCoefficient (n := n) p A) •
        PParabolic.HilbertVec.ofVecL n := by
  obtain ⟨_, _, _, _, hq, _, _, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hq0 : 0 < p.conjugate := lt_trans zero_lt_two hq
  have hbaseZero : singularRadialBase p (0 : PParabolic.Space n) = 1 := by
    simp [singularRadialBase, PParabolic.spatialLength,
      Real.zero_rpow (ne_of_gt hq0)]
  have hbaseDerZero : fderiv ℝ (singularRadialBase p)
      (0 : PParabolic.Space n) = 0 := by
    ext h
    rw [(singularRadialProfile_gradient_and_contDiff hn p hp2 A hA).2.1 0 h]
    simp [PParabolic.spatialLength]
  ext h
  simp [singularRadialFluxDerivative, hbaseZero, hbaseDerZero]

private theorem singularRadialFlux_eq_pFlux {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ)
    (hA : 0 < A) (x : PParabolic.Space n) :
    singularRadialFlux p A x =
      PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (stationarySingularRadialProfile p A) (x, 0)) := by
  simpa [singularRadialFlux, smul_smul, smul_eq_mul, neg_mul,
    neg_smul] using
    (singularRadialProfile_pFlux_eq hn p hp2 A hA).2 x |>.symm

/-- The same explicit flux field as
`singularRadialProfile_pFlux_eq`, with its C¹ regularity, pointwise derivative formula,
center derivative, and identification with the profile's actual p-flux. -/
theorem singularRadialFlux_fderiv_and_contDiff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    ContDiff ℝ 1 (singularRadialFlux (n := n) p A) ∧
    (∀ x : PParabolic.Space n,
      HasFDerivAt (singularRadialFlux p A)
        (singularRadialFluxDerivative p A x) x) ∧
    (∀ x h : PParabolic.Space n,
      singularRadialFluxDerivative p A x h =
        (-singularRadialFluxCoefficient (n := n) p A) •
          ((singularRadialBase p x ^ (-(n : ℝ) / p.conjugate)) •
              PParabolic.HilbertVec.ofVecL n h +
            ((-(n : ℝ) / p.conjugate *
                  singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
                  fderiv ℝ (singularRadialBase p) x h) •
              PParabolic.HilbertVec.ofVecL n x))) ∧
    singularRadialFluxDerivative p A (0 : PParabolic.Space n) =
      (-singularRadialFluxCoefficient (n := n) p A) •
        PParabolic.HilbertVec.ofVecL n ∧
    (∀ x : PParabolic.Space n,
      singularRadialFlux p A x =
        PParabolic.Equation.pFlux p
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (stationarySingularRadialProfile p A) (x, 0))) := by
  refine ⟨contDiff_singularRadialFlux hn p hp2 A hA, ?_, ?_,
    radial_flux_derivative_map_zero hn p hp2 A hA, ?_⟩
  · intro x
    exact hasFDerivAt_singularRadialFlux hn p hp2 A hA x
  · intro x h
    exact radial_flux_derivative_map_apply p A x h
  · intro x
    exact singularRadialFlux_eq_pFlux hn p hp2 A hA x

private theorem radial_divergence_center {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    singularRadialFluxDerivative p A 0 =
      (-singularRadialFluxCoefficient (n := n) p A) •
        PParabolic.HilbertVec.ofVecL n := by
  exact (singularRadialFlux_fderiv_and_contDiff hn p hp2 A hA).2.2.2.1

private theorem radial_base_zero {n : ℕ} (p : PParabolic.Exponent) :
    singularRadialBase (n := n) p (0 : PParabolic.Space n) = 1 := by
  have hq : 0 < p.conjugate := by
    unfold PParabolic.Exponent.conjugate
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  simp [singularRadialBase, PParabolic.spatialLength,
    Real.zero_rpow (ne_of_gt hq)]

private theorem radial_basis_pairing {n : ℕ} (x : PParabolic.Space n)
    (i : Fin n) : ∑ j, x j * PParabolic.FunctionSpaces.Internal.basisVec i j = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [PParabolic.FunctionSpaces.Internal.basisVec]
  · intro j hj hji
    simp [PParabolic.FunctionSpaces.Internal.basisVec, hji]
  · simp

private theorem radial_base_directional {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A)
    (x : PParabolic.Space n) (i : Fin n) :
    fderiv ℝ (singularRadialBase p) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) =
      p.conjugate * PParabolic.spatialLength x ^ (p.conjugate - 2) * x i := by
  rw [(singularRadialProfile_gradient_and_contDiff hn p hp2 A hA).2.1 x
    (PParabolic.FunctionSpaces.Internal.basisVec i)]
  rw [radial_basis_pairing]

private theorem radial_weighted_coordinate_sum {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (x : PParabolic.Space n) :
    (∑ i, fderiv ℝ (singularRadialBase p) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) * x i) =
      p.conjugate * PParabolic.spatialLength x ^ (p.conjugate - 2) *
        ∑ i, x i ^ 2 := by
  calc
    _ = ∑ i, (p.conjugate * PParabolic.spatialLength x ^
          (p.conjugate - 2) * x i) * x i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [radial_base_directional hn p hp2 A hA x i]
    _ = (p.conjugate * PParabolic.spatialLength x ^
          (p.conjugate - 2)) * ∑ i, x i ^ 2 := by
      calc
        _ = ∑ i, (p.conjugate * PParabolic.spatialLength x ^
              (p.conjugate - 2)) * x i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          ring_nf
        _ = _ := by rw [Finset.mul_sum]

private theorem radial_divergence_coordinate {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (x : PParabolic.Space n) (i : Fin n) :
    singularRadialFluxDerivative p A x
        (PParabolic.FunctionSpaces.Internal.basisVec i) i =
      -singularRadialFluxCoefficient (n := n) p A *
        (singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) +
          (-(n : ℝ) / p.conjugate *
            singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
            fderiv ℝ (singularRadialBase p) x
              (PParabolic.FunctionSpaces.Internal.basisVec i)) * x i) := by
  obtain ⟨_, _, hformula, _, _⟩ :=
    singularRadialFlux_fderiv_and_contDiff hn p hp2 A hA
  rw [hformula x (PParabolic.FunctionSpaces.Internal.basisVec i)]
  simp
  ring_nf

private theorem radial_divergence_formula {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A)
    (x : PParabolic.Space n) (hx : x ≠ 0) :
    (∑ i, singularRadialFluxDerivative p A x
        (PParabolic.FunctionSpaces.Internal.basisVec i) i) =
      -(n : ℝ) * singularRadialFluxCoefficient (n := n) p A *
        singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) := by
  obtain ⟨_, _, _, _, hq, _, hbase, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hrpos : 0 < PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply norm_pos_iff.mpr
    intro hvec
    have hxvec : x = 0 := by
      funext i
      have hi := congrArg (fun z : PParabolic.HilbertVec n => z i) hvec
      simpa [PParabolic.HilbertVec.ofVec] using hi
    apply hx
    exact hxvec
  have hrpow : PParabolic.spatialLength x ^ (p.conjugate - 2) *
      PParabolic.spatialLength x ^ (2 : ℝ) =
        PParabolic.spatialLength x ^ p.conjugate := by
    calc
      _ = PParabolic.spatialLength x ^ ((p.conjugate - 2) + 2) :=
        (Real.rpow_add hrpos _ _).symm
      _ = _ := by congr 1; ring_nf
  have hbaseEq : singularRadialBase p x =
      1 + PParabolic.spatialLength x ^ p.conjugate := rfl
  have hweighted :
      (∑ i, ((-(n : ℝ) / p.conjugate) *
          singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
          fderiv ℝ (singularRadialBase p) x
            (PParabolic.FunctionSpaces.Internal.basisVec i)) * x i) =
        (-(n : ℝ) / p.conjugate) *
          singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
          (p.conjugate * PParabolic.spatialLength x ^
            (p.conjugate - 2) * ∑ i, x i ^ 2) := by
    calc
      _ = ∑ i, ((-(n : ℝ) / p.conjugate) *
            singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1)) *
            (fderiv ℝ (singularRadialBase p) x
              (PParabolic.FunctionSpaces.Internal.basisVec i) * x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring_nf
      _ = ((-(n : ℝ) / p.conjugate) *
            singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1)) *
            ∑ i, fderiv ℝ (singularRadialBase p) x
              (PParabolic.FunctionSpaces.Internal.basisVec i) * x i := by
        rw [Finset.mul_sum]
      _ = _ := by
        rw [radial_weighted_coordinate_sum hn p hp2 A hA x]
  calc
    _ = -(singularRadialFluxCoefficient (n := n) p A) *
          ((n : ℝ) * singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) +
            (-(n : ℝ) / p.conjugate) *
              singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
              (p.conjugate * PParabolic.spatialLength x ^
                (p.conjugate - 2) * ∑ i, x i ^ 2)) := by
      simp_rw [radial_divergence_coordinate hn p hp2 A hA x]
      rw [← Finset.mul_sum]
      rw [Finset.sum_add_distrib]
      have hconst : (∑ _i : Fin n,
          singularRadialBase p x ^ (-(n : ℝ) / p.conjugate)) =
          (n : ℝ) * singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) := by
        simp
      rw [hconst, hweighted]
    _ = -(singularRadialFluxCoefficient (n := n) p A) *
          ((n : ℝ) * singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) +
            (-(n : ℝ)) *
              singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
              PParabolic.spatialLength x ^ p.conjugate) := by
      rw [← PParabolic.Analysis.spatialLength_sq x,
        ← Real.rpow_natCast (PParabolic.spatialLength x) 2]
      calc
        _ = -(singularRadialFluxCoefficient (n := n) p A) *
              ((n : ℝ) * singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) +
                (-(n : ℝ) / p.conjugate) *
                  singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
                  (p.conjugate * (PParabolic.spatialLength x ^
                    (p.conjugate - 2) * PParabolic.spatialLength x ^ (2 : ℝ)))) := by
          ring_nf
        _ = _ := by
          rw [hrpow]
          have hq0 : p.conjugate ≠ 0 := ne_of_gt (lt_trans zero_lt_two hq)
          field_simp [hq0]
    _ = -(n : ℝ) * singularRadialFluxCoefficient (n := n) p A *
          singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) := by
      have hSpos : 0 < singularRadialBase p x := lt_of_lt_of_le zero_lt_one (hbase x)
      have hbasePow : singularRadialBase p x ^ (-(n : ℝ) / p.conjugate) =
          singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
            singularRadialBase p x := by
        calc
          _ = singularRadialBase p x ^
                ((-(n : ℝ) / p.conjugate - 1) + 1) := by congr 1; ring_nf
          _ = singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) *
                singularRadialBase p x ^ (1 : ℝ) := Real.rpow_add hSpos _ _
          _ = _ := by rw [Real.rpow_one]
      rw [hbasePow, hbaseEq]
      ring_nf

private theorem radial_divergence_at_zero {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    (∑ i, singularRadialFluxDerivative p A (0 : PParabolic.Space n)
        (PParabolic.FunctionSpaces.Internal.basisVec i) i) =
      -(n : ℝ) * singularRadialFluxCoefficient (n := n) p A *
        singularRadialBase p (0 : PParabolic.Space n) ^
          (-(n : ℝ) / p.conjugate - 1) := by
  have hcenter := radial_divergence_center hn p hp2 A hA
  have hbase := radial_base_zero (n := n) p
  calc
    _ = ∑ i, (-singularRadialFluxCoefficient (n := n) p A) *
          PParabolic.FunctionSpaces.Internal.basisVec i i := by
      apply Finset.sum_congr rfl
      intro i hi
      change (singularRadialFluxDerivative p A
          (0 : PParabolic.Space n)
          (PParabolic.FunctionSpaces.Internal.basisVec i)) i = _
      rw [hcenter]
      change (-singularRadialFluxCoefficient (n := n) p A) *
          PParabolic.FunctionSpaces.Internal.basisVec i i = _
      rfl
    _ = -(n : ℝ) * singularRadialFluxCoefficient (n := n) p A := by
      simp [PParabolic.FunctionSpaces.Internal.basisVec]
    _ = -(n : ℝ) * singularRadialFluxCoefficient (n := n) p A *
          singularRadialBase p 0 ^ (-(n : ℝ) / p.conjugate - 1) := by
      rw [hbase]
      simp

/-- The coordinate divergence of the
fixed radial flux is `-n c S^(-n/q-1)` and is nonpositive everywhere. The
center derivative is explicitly `-c I`, with `S(0)=1`. -/
theorem singularRadialFlux_divergence_formula_and_nonpos {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    (∀ x : PParabolic.Space n,
      (∑ i, singularRadialFluxDerivative p A x
          (PParabolic.FunctionSpaces.Internal.basisVec i) i) =
          -(n : ℝ) * singularRadialFluxCoefficient (n := n) p A *
            singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) ∧
        (∑ i, singularRadialFluxDerivative p A x
          (PParabolic.FunctionSpaces.Internal.basisVec i) i) ≤ 0) ∧
      singularRadialFluxDerivative p A (0 : PParabolic.Space n) =
        (-singularRadialFluxCoefficient (n := n) p A) •
          PParabolic.HilbertVec.ofVecL n ∧
      singularRadialBase p (0 : PParabolic.Space n) = 1 := by
  obtain ⟨_, _, _, _, _, _, hbase, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hc := (singularRadialProfile_pFlux_eq hn p hp2 A hA).1
  refine ⟨?_, radial_divergence_center hn p hp2 A hA,
    radial_base_zero (n := n) p⟩
  intro x
  by_cases hx : x = 0
  · subst x
    refine ⟨radial_divergence_at_zero hn p hp2 A hA, ?_⟩
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
    rw [radial_divergence_at_zero hn p hp2 A hA,
      radial_base_zero (n := n) p]
    simp [Real.one_rpow]
    exact mul_nonneg hnpos.le hc.le
  · refine ⟨radial_divergence_formula hn p hp2 A hA x hx, ?_⟩
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
    have hSpos : 0 < singularRadialBase p x := lt_of_lt_of_le zero_lt_one (hbase x)
    have hpow : 0 < singularRadialBase p x ^
        (-(n : ℝ) / p.conjugate - 1) := Real.rpow_pos_of_pos hSpos _
    have hpos : 0 < (n : ℝ) * singularRadialFluxCoefficient (n := n) p A *
        singularRadialBase p x ^ (-(n : ℝ) / p.conjugate - 1) :=
      mul_pos (mul_pos hnpos hc) hpow
    rw [radial_divergence_formula hn p hp2 A hA x hx]
    simpa [neg_mul] using (neg_nonpos.mpr hpos.le)

end PParabolic.Elliptic

end
