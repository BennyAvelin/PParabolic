/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.NormPow

/-! Positive stationary singular radial profiles, their derivatives and decay. -/

@[expose] public section
noncomputable section

open Filter Topology

namespace PParabolic.Elliptic

/-- The decay exponent for the singular radial profile in dimension `n`. -/
def singularRadialDecayExponent (n : ℕ) (p : PParabolic.Exponent) : ℝ := ((n : ℝ) - p.val) / p.val

/-- The positive radial base on spatial coordinates. -/
def singularRadialBase {n : ℕ} (p : PParabolic.Exponent)
    (x : PParabolic.Space n) : ℝ :=
  1 + PParabolic.spatialLength x ^ p.conjugate

/-- The singular radial profile with amplitude `A`. -/
def singularRadialProfile {n : ℕ} (p : PParabolic.Exponent) (A : ℝ)
    (x : PParabolic.Space n) : ℝ :=
  A * singularRadialBase p x ^ (-(singularRadialDecayExponent n p))

/-- The same profile made stationary in time. -/
def stationarySingularRadialProfile {n : ℕ} (p : PParabolic.Exponent) (A : ℝ)
    : PParabolic.Space n × ℝ → ℝ :=
  singularRadialProfile p A ∘ Prod.fst

private theorem q_gt_two (p : PParabolic.Exponent) (hp2 : p.val < 2) :
    2 < p.conjugate := by
  unfold PParabolic.Exponent.conjugate
  have hden : 0 < p.val - 1 := by linarith [p.one_lt]
  apply (lt_div_iff₀ hden).2
  nlinarith

private theorem gamma_pos (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : p.val < 2) : 0 < singularRadialDecayExponent n p := by
  unfold singularRadialDecayExponent
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  apply div_pos
  · linarith
  · exact p.pos

private theorem radialBase_ge_one {n : ℕ} (p : PParabolic.Exponent)
    (x : PParabolic.Space n) : 1 ≤ singularRadialBase p x := by
  unfold singularRadialBase
  have hx : 0 ≤ PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  exact le_add_of_nonneg_right (Real.rpow_nonneg hx _)

private theorem radialProfile_pos {n : ℕ} (p : PParabolic.Exponent) (A : ℝ)
    (hA : 0 < A) (x : PParabolic.Space n) : 0 < singularRadialProfile p A x := by
  unfold singularRadialProfile
  apply mul_pos hA
  apply Real.rpow_pos_of_pos
  exact lt_of_lt_of_le zero_lt_one (radialBase_ge_one p x)

private theorem conjugate_sub_one_mul_sub_one (p : PParabolic.Exponent) :
    (p.conjugate - 1) * (p.val - 1) = 1 := by
  unfold PParabolic.Exponent.conjugate
  have hden : p.val - 1 ≠ 0 := ne_of_gt (by linarith [p.one_lt])
  field_simp
  ring

private theorem decay_exponent_add_one_mul (n : ℕ) (p : PParabolic.Exponent) :
    (singularRadialDecayExponent n p + 1) * (p.val - 1) = (n : ℝ) / p.conjugate := by
  unfold singularRadialDecayExponent PParabolic.Exponent.conjugate
  have hp0 : p.val ≠ 0 := ne_of_gt p.pos
  have hp1 : p.val - 1 ≠ 0 := ne_of_gt (by linarith [p.one_lt])
  have hq : p.val / (p.val - 1) ≠ 0 := div_ne_zero hp0 hp1
  field_simp [hp0, hp1, hq]
  ring

/-- Fixes the radial profile and proves positivity, exponent cancellations, and
the stationary spacetime formula. -/
theorem singularRadialProfile_properties {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    p.conjugate = p.val / (p.val - 1) ∧
    singularRadialDecayExponent n p = ((n : ℝ) - p.val) / p.val ∧
    (∀ x : PParabolic.Space n,
      singularRadialBase p x = 1 + PParabolic.spatialLength x ^ p.conjugate) ∧
    (∀ x : PParabolic.Space n,
      singularRadialProfile p A x =
        A * singularRadialBase p x ^ (-(singularRadialDecayExponent n p))) ∧
    2 < p.conjugate ∧
    0 < singularRadialDecayExponent n p ∧
    (∀ x : PParabolic.Space n, 1 ≤ singularRadialBase p x) ∧
    (∀ x : PParabolic.Space n, 0 < singularRadialProfile p A x) ∧
    (p.conjugate - 1) * (p.val - 1) = 1 ∧
    (singularRadialDecayExponent n p + 1) * (p.val - 1) = (n : ℝ) / p.conjugate ∧
    (∀ z : PParabolic.Space n × ℝ,
      stationarySingularRadialProfile p A z = singularRadialProfile p A z.1) := by
  refine ⟨rfl, rfl, ?_, ?_, q_gt_two p hp2, gamma_pos n hn p hp2,
    radialBase_ge_one p, ?_, conjugate_sub_one_mul_sub_one p,
    decay_exponent_add_one_mul n p, ?_⟩
  · intro x
    rfl
  · intro x
    rfl
  · intro x
    exact radialProfile_pos p A hA x
  · intro z
    rfl

/-- With the amplitude fixed by `r₀` and `a`, the singular radial profile is at
least `a` on the radius-`r₀` ball and has a uniform tail tending to zero.
-/
theorem eventually_singularRadialProfile_le {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (r₀ a : ℝ) (hr₀ : 0 < r₀) (ha : 0 < a) :
    let A := a * (1 + r₀ ^ p.conjugate) ^ singularRadialDecayExponent n p
    (∀ x : PParabolic.Space n,
      PParabolic.spatialLength x ≤ r₀ →
        singularRadialProfile p A x ≥ a) ∧
    (∀ δ : ℝ, 0 < δ → ∃ Rδ : ℝ, 0 < Rδ ∧
      ∀ x : PParabolic.Space n, Rδ ≤ PParabolic.spatialLength x →
        singularRadialProfile p A x ≤ δ / 2) := by
  let q : ℝ := p.conjugate
  let γ : ℝ := singularRadialDecayExponent n p
  let S₀ : ℝ := 1 + r₀ ^ q
  let A : ℝ := a * S₀ ^ γ
  let W : PParabolic.Space n → ℝ := singularRadialProfile p A
  change (∀ x : PParabolic.Space n,
      PParabolic.spatialLength x ≤ r₀ → W x ≥ a) ∧
    (∀ δ : ℝ, 0 < δ → ∃ Rδ : ℝ, 0 < Rδ ∧
      ∀ x : PParabolic.Space n, Rδ ≤ PParabolic.spatialLength x → W x ≤ δ / 2)
  have hS₀ : 0 < S₀ := by
    have hpw : 0 < r₀ ^ q := Real.rpow_pos_of_pos hr₀ q
    dsimp [S₀]
    linarith
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos ha (Real.rpow_pos_of_pos hS₀ γ)
  obtain ⟨_, _, _, _, hq₂, hγ, hSone, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hq : 0 < q := lt_trans zero_lt_two hq₂
  constructor
  · intro x hx
    have hlength : 0 ≤ PParabolic.spatialLength x := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hlengthPow : PParabolic.spatialLength x ^ q ≤ r₀ ^ q :=
      Real.rpow_le_rpow hlength hx hq.le
    have hSx : PParabolic.Elliptic.singularRadialBase p x ≤ S₀ := by
      change 1 + PParabolic.spatialLength x ^ q ≤ S₀
      dsimp [S₀]
      calc
        1 + PParabolic.spatialLength x ^ q =
            PParabolic.spatialLength x ^ q + 1 := by ring
        _ ≤ r₀ ^ q + 1 := add_le_add_left hlengthPow 1
        _ = 1 + r₀ ^ q := by ring
    have hSxpos : 0 < PParabolic.Elliptic.singularRadialBase p x :=
      lt_of_lt_of_le zero_lt_one (hSone x)
    have hdecreasing := Real.rpow_le_rpow_of_nonpos hSxpos hSx
      (neg_nonpos.mpr hγ.le)
    have hcancel : S₀ ^ γ * S₀ ^ (-γ) = 1 := by
      rw [Real.rpow_neg hS₀.le γ]
      exact mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hS₀ γ))
    have hscale : 1 ≤ S₀ ^ γ *
        (PParabolic.Elliptic.singularRadialBase p x) ^ (-γ) := by
      calc
        1 = S₀ ^ γ * S₀ ^ (-γ) := hcancel.symm
        _ ≤ S₀ ^ γ *
            (PParabolic.Elliptic.singularRadialBase p x) ^ (-γ) :=
          mul_le_mul_of_nonneg_left hdecreasing
            (Real.rpow_nonneg hS₀.le γ)
    change a ≤ A *
      (PParabolic.Elliptic.singularRadialBase p x) ^ (-γ)
    calc
      a = a * 1 := by ring
      _ ≤ a * (S₀ ^ γ *
          (PParabolic.Elliptic.singularRadialBase p x) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hscale ha.le
      _ = A *
          (PParabolic.Elliptic.singularRadialBase p x) ^ (-γ) := by
        dsimp [A]
        ring
  · intro δ hδ
    have hpow : Tendsto (fun ρ : ℝ => ρ ^ q) atTop atTop :=
      tendsto_rpow_atTop hq
    have hbase : Tendsto (fun ρ : ℝ => 1 + ρ ^ q) atTop atTop :=
      tendsto_atTop_add_const_left _ _ hpow
    have htail : Tendsto (fun ρ : ℝ => A * (1 + ρ ^ q) ^ (-γ)) atTop (𝓝 0) := by
      simpa using
        tendsto_const_nhds.mul
          ((tendsto_rpow_neg_atTop hγ).comp hbase)
    have hev : ∀ᶠ ρ : ℝ in atTop, A * (1 + ρ ^ q) ^ (-γ) < δ / 2 :=
      htail.eventually (Iio_mem_nhds (half_pos hδ))
    obtain ⟨R, hR⟩ := eventually_atTop.1 hev
    refine ⟨max R 1, by positivity, ?_⟩
    intro x hx
    have hRx : R ≤ PParabolic.spatialLength x :=
      le_trans (le_max_left R 1) hx
    have htailx := hR (PParabolic.spatialLength x) hRx
    change A * (1 + PParabolic.spatialLength x ^ q) ^ (-γ) < δ / 2 at htailx
    change A *
      (PParabolic.Elliptic.singularRadialBase p x) ^ (-γ) ≤ δ / 2
    exact htailx.le

private theorem radialBase_eq_norm {n : ℕ} (p : PParabolic.Exponent) :
    singularRadialBase p = fun x : PParabolic.Space n =>
      1 + ‖PParabolic.HilbertVec.ofVec x‖ ^ p.conjugate := by
  funext x
  rw [singularRadialBase, PParabolic.Analysis.spatialLength_eq_norm]

private theorem radialBase_hasFDerivAt {n : ℕ} (p : PParabolic.Exponent)
    (x : PParabolic.Space n) :
    HasFDerivAt (singularRadialBase p)
      ((p.conjugate * ‖PParabolic.HilbertVec.ofVec x‖ ^ (p.conjugate - 2)) •
        (innerSL ℝ (PParabolic.HilbertVec.ofVec x)).comp
          (PParabolic.HilbertVec.ofVecL n)) x := by
  have hq : 1 < p.conjugate := by
    unfold PParabolic.Exponent.conjugate
    apply (lt_div_iff₀ (sub_pos.mpr p.one_lt)).2
    linarith [p.one_lt]
  have hnorm := hasFDerivAt_norm_rpow (PParabolic.HilbertVec.ofVec x) hq
  have hcomp := hnorm.comp x (PParabolic.HilbertVec.ofVecL n).hasFDerivAt
  rw [radialBase_eq_norm]
  exact hcomp.const_add 1

private theorem radialBase_fderiv_apply {n : ℕ} (p : PParabolic.Exponent)
    (x h : PParabolic.Space n) :
    fderiv ℝ (singularRadialBase p) x h =
      p.conjugate * PParabolic.spatialLength x ^ (p.conjugate - 2) *
        ∑ i, x i * h i := by
  rw [(radialBase_hasFDerivAt p x).fderiv]
  change p.conjugate * ‖PParabolic.HilbertVec.ofVec x‖ ^ (p.conjugate - 2) *
      inner ℝ (PParabolic.HilbertVec.ofVec x)
        (PParabolic.HilbertVec.ofVec h) = _
  rw [PParabolic.Analysis.spatialLength_eq_norm,
    ← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
  rfl

private theorem radialProfile_hasFDerivAt {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A)
    (x : PParabolic.Space n) :
    HasFDerivAt (singularRadialProfile p A)
      (A • ((-singularRadialDecayExponent n p * singularRadialBase p x ^ (-singularRadialDecayExponent n p - 1)) •
        ((p.conjugate * ‖PParabolic.HilbertVec.ofVec x‖ ^ (p.conjugate - 2)) •
          (innerSL ℝ (PParabolic.HilbertVec.ofVec x)).comp
            (PParabolic.HilbertVec.ofVecL n)))) x := by
  obtain ⟨_, _, _, _, hq, hγ, hbase, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hbaseDer := radialBase_hasFDerivAt p x
  have hpow := hbaseDer.rpow_const (p := -singularRadialDecayExponent n p)
    (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (hbase x))))
  change HasFDerivAt (fun y : PParabolic.Space n =>
    A * singularRadialBase p y ^ (-singularRadialDecayExponent n p)) _ x
  exact hpow.const_mul A

private theorem radialProfile_fderiv_apply {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A)
    (x h : PParabolic.Space n) :
    fderiv ℝ (singularRadialProfile p A) x h =
      (-A * singularRadialDecayExponent n p * p.conjugate *
        singularRadialBase p x ^ (-singularRadialDecayExponent n p - 1) *
        PParabolic.spatialLength x ^ (p.conjugate - 2)) *
        ∑ i, x i * h i := by
  rw [(radialProfile_hasFDerivAt hn p hp2 A hA x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  change A * ((-singularRadialDecayExponent n p * singularRadialBase p x ^
      (-singularRadialDecayExponent n p - 1)) *
        ((p.conjugate * ‖PParabolic.HilbertVec.ofVec x‖ ^
          (p.conjugate - 2)) * inner ℝ (PParabolic.HilbertVec.ofVec x)
            (PParabolic.HilbertVec.ofVec h))) = _
  rw [PParabolic.Analysis.spatialLength_eq_norm,
    ← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
  simp only [PParabolic.Analysis.Internal.spatialPairing]
  ring

private theorem radialProfile_contDiff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    ContDiff ℝ 1 (singularRadialProfile (n := n) p A) := by
  obtain ⟨_, _, _, _, hq, hγ, hbase, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hvec : ContDiff ℝ 1 (fun x : PParabolic.Space n =>
      PParabolic.HilbertVec.ofVec x) := (PParabolic.HilbertVec.ofVecL n).contDiff
  have hnorm := hvec.norm_rpow (lt_trans one_lt_two hq)
  have hS : ContDiff ℝ 1 (singularRadialBase (n := n) p) := by
    rw [radialBase_eq_norm]
    exact contDiff_const.add hnorm
  have hpower := hS.rpow_const_of_ne (p := -singularRadialDecayExponent n p) (fun x =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hbase x)))
  change ContDiff ℝ 1 (fun x : PParabolic.Space n =>
    A * singularRadialBase p x ^ (-singularRadialDecayExponent n p))
  exact contDiff_const.mul hpower

private theorem stationaryProfile_spatialGradient {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (stationarySingularRadialProfile (n := n) p A) z =
      (-A * singularRadialDecayExponent n p * p.conjugate *
        singularRadialBase p z.1 ^ (-singularRadialDecayExponent n p - 1) *
        PParabolic.spatialLength z.1 ^ (p.conjugate - 2)) •
        PParabolic.HilbertVec.ofVecL n z.1 := by
  obtain ⟨_, _, _, _, hq, hγ, hbase, _, _, _, hstationary⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hprofileDer := radialProfile_hasFDerivAt hn p hp2 A hA z.1
  have hstationaryDer := hprofileDer.comp z hasFDerivAt_fst
  have hstationaryFun : stationarySingularRadialProfile (n := n) p A =
      singularRadialProfile (n := n) p A ∘ Prod.fst := by
    funext y
    exact hstationary y
  apply PiLp.ext
  intro i
  change fderiv ℝ (stationarySingularRadialProfile (n := n) p A) z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  rw [hstationaryFun, hstationaryDer.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hfst : ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
        PParabolic.FunctionSpaces.Internal.basisVec i := rfl
  rw [hfst]
  rw [← hprofileDer.fderiv]
  rw [radialProfile_fderiv_apply hn p hp2 A hA]
  simp only [PParabolic.HilbertVec.ofVecL_apply,
    PParabolic.FunctionSpaces.Internal.basisVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- The fixed radial profile is C¹, its base has the coordinate derivative at
every point, and its actual weak-test spatial gradient has the stated HilbertVec
formula, including at the centre. -/
theorem singularRadialProfile_gradient_and_contDiff {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    ContDiff ℝ 1 (singularRadialBase (n := n) p) ∧
    (∀ x h : PParabolic.Space n,
      fderiv ℝ (singularRadialBase p) x h =
        p.conjugate * PParabolic.spatialLength x ^ (p.conjugate - 2) *
          ∑ i, x i * h i) ∧
    ContDiff ℝ 1 (singularRadialProfile (n := n) p A) ∧
    ContDiff ℝ 1 (stationarySingularRadialProfile (n := n) p A) ∧
    (∀ z : PParabolic.Space n × ℝ,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (stationarySingularRadialProfile (n := n) p A) z =
        (-A * singularRadialDecayExponent n p * p.conjugate *
          singularRadialBase p z.1 ^ (-singularRadialDecayExponent n p - 1) *
          PParabolic.spatialLength z.1 ^ (p.conjugate - 2)) •
          PParabolic.HilbertVec.ofVecL n z.1) := by
  obtain ⟨_, _, _, _, hq, _, _, _, _, _, _⟩ :=
    singularRadialProfile_properties hn p hp2 A hA
  have hvec : ContDiff ℝ 1 (fun x : PParabolic.Space n =>
      PParabolic.HilbertVec.ofVec x) := (PParabolic.HilbertVec.ofVecL n).contDiff
  have hnorm := hvec.norm_rpow (lt_trans one_lt_two hq)
  have hS : ContDiff ℝ 1 (singularRadialBase (n := n) p) := by
    rw [radialBase_eq_norm]
    exact contDiff_const.add hnorm
  refine ⟨hS, ?_, radialProfile_contDiff hn p hp2 A hA, ?_, ?_⟩
  · intro x h
    exact radialBase_fderiv_apply p x h
  · have hW := radialProfile_contDiff hn p hp2 A hA
    simpa only [stationarySingularRadialProfile] using hW.comp contDiff_fst
  · intro z
    exact stationaryProfile_spatialGradient hn p hp2 A hA z

end PParabolic.Elliptic

end
