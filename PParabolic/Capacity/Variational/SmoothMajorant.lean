/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
public import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Analysis.SmoothApproximation.BoxKernelMass
import PParabolic.Analysis.SpatialLpMollification
import PParabolic.Capacity.Variational.FiniteMajorantInputs
import PParabolic.Capacity.Variational.SpatialMajorantSelection
import PParabolic.Capacity.Variational.TimeCostSelection
import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeSmoothing
import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
import PParabolic.FunctionSpaces.ParabolicSobolev.NonnegativeSmoothPath
import PParabolic.FunctionSpaces.ParabolicSobolev.SmoothDirichletSlices
import PParabolic.FunctionSpaces.ParabolicSobolev.SpatialMollificationPath
import PParabolic.FunctionSpaces.TimeDependent.DirichletPathOrder
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral

/-! Assemble a finite smooth majorant from the library's time and spatial selection results. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

private theorem assembly_box_pos
    {n : ℕ} (D : Set (PParabolic.Space n))
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (hsub : Set.Icc lo hi ⊆ D) :
    0 < PParabolic.FunctionSpaces.spatialMeasure D (Set.Icc lo hi) := by
  change 0 < (volume.restrict D) (Set.Icc lo hi)
  rw [Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc lo hi ∩ D = Set.Icc lo hi :=
    Set.inter_eq_left.mpr hsub
  rw [hinter, Real.volume_Icc_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi'
  exact (ENNReal.ofReal_ne_zero_iff).2 (sub_pos.mpr (hbox i))

private theorem assembly_interval_pos
    {b T s t : ℝ} (hst : s < t)
    (hsub : Set.Icc s t ⊆ Set.Ioo b T) :
    0 < PParabolic.FunctionSpaces.Evolution.timeMeasure b T
      {q | q.val ∈ Set.Icc s t} := by
  let J : Set (PParabolic.FunctionSpaces.Evolution.Time b T) :=
    {q | q.val ∈ Set.Icc s t}
  have hJmeas : MeasurableSet J :=
    measurableSet_preimage measurable_subtype_coe measurableSet_Icc
  have hJimage :
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) '' J =
        Set.Icc s t := by
    ext r
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hr
      exact ⟨⟨r, hsub hr⟩, hr, rfl⟩
  rw [show ({q | q.val ∈ Set.Icc s t} :
      Set (PParabolic.FunctionSpaces.Evolution.Time b T)) = J by rfl,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T J hJmeas,
    hJimage, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)

private theorem assembly_nonzero_of_nonempty
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T : ℝ}
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ j i, lo j i < hi j i) (htime : ∀ j, s j < t j)
    (K : Set (PParabolic.Space n × ℝ))
    (hK : K = ⋃ j : Fin m,
      Set.Icc (lo j) (hi j) ×ˢ Set.Icc (s j) (t j))
    (hKsub : K ⊆ D.carrier ×ˢ Set.Ioo b T)
    (u : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hmajor : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
          (x, q.val)) ≤ ((u q).scalarLp : PParabolic.Space n → ℝ) x)
    (hm : 0 < m) : u ≠ 0 := by
  classical
  let j : Fin m := ⟨0, by omega⟩
  let B : Set (PParabolic.Space n) := Set.Icc (lo j) (hi j)
  let J : Set ℝ := Set.Icc (s j) (t j)
  have hlo : lo j ∈ B := ⟨le_rfl, fun i => (hbox j i).le⟩
  have hsl : s j ∈ J := ⟨le_rfl, (htime j).le⟩
  have hKmem (x : PParabolic.Space n) (hx : x ∈ B)
      (τ : ℝ) (hτ : τ ∈ J) : (x, τ) ∈ K := by
    rw [hK]
    exact Set.mem_iUnion.mpr ⟨j, ⟨hx, hτ⟩⟩
  have hJsub : J ⊆ Set.Ioo b T := by
    intro τ hτ
    exact (hKsub (hKmem (lo j) hlo τ hτ)).2
  have hBsub : B ⊆ D.carrier := by
    intro x hx
    exact (hKsub (hKmem x hx (s j) hsl)).1
  have hBpos : 0 < PParabolic.FunctionSpaces.spatialMeasure D.carrier B :=
    assembly_box_pos D.carrier (lo j) (hi j) (hbox j) hBsub
  have hJpos : 0 < PParabolic.FunctionSpaces.Evolution.timeMeasure b T
      {q | q.val ∈ J} :=
    assembly_interval_pos (htime j) hJsub
  intro hu
  have hu_ae : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      u q = 0 := by
    have hzero : (u : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b T] 0 := by
      rw [hu]
      exact Lp.coeFn_zero _ _ _
    exact hzero
  have hgood_time : ∀ᵐ q ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict
      {q | q.val ∈ J},
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
          (x, q.val)) ≤ ((u q).scalarLp : PParabolic.Space n → ℝ) x) ∧ u q = 0 := by
    filter_upwards
      [Filter.Eventually.filter_mono
        (ae_mono Measure.restrict_le_self) hmajor,
        Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hu_ae]
      with q hq hqzero
    exact ⟨hq, hqzero⟩
  obtain ⟨q, hqJ, hqgood⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt hJpos) hgood_time
  have hscalarzero : (u q).scalarLp = 0 := congrArg
    PParabolic.FunctionSpaces.DirichletSpace.scalarLp hqgood.2
  have hscalar_ae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      ((u q).scalarLp : PParabolic.Space n → ℝ) x = 0 := by
    rw [hscalarzero]
    exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D.carrier)
  have hgood_space : ∀ᵐ x ∂(PParabolic.FunctionSpaces.spatialMeasure D.carrier).restrict B,
      (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
        (x, q.val)) ≤ ((u q).scalarLp : PParabolic.Space n → ℝ) x ∧
      ((u q).scalarLp : PParabolic.Space n → ℝ) x = 0 := by
    filter_upwards
      [Filter.Eventually.filter_mono
        (ae_mono Measure.restrict_le_self) hqgood.1,
        Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hscalar_ae]
      with x hx hz
    exact ⟨hx, hz⟩
  obtain ⟨x, hxB, hxgood⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt hBpos) hgood_space
  have hxK : (x, q.val) ∈ K := hKmem x hxB q.val hqJ
  have hInd : Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
      (x, q.val) = 1 := by simp [hxK]
  have : (1 : ℝ) ≤ 0 := by simpa [hInd, hxgood.2] using hxgood.1
  norm_num at this

private theorem assembly_input_energy_pos
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T : ℝ}
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ j i, lo j i < hi j i) (htime : ∀ j, s j < t j)
    (K : Set (PParabolic.Space n × ℝ))
    (hK : K = ⋃ j : Fin m,
      Set.Icc (lo j) (hi j) ×ˢ Set.Icc (s j) (t j))
    (hKsub : K ⊆ D.carrier ×ˢ Set.Ioo b T)
    (u : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hmajor : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
          (x, q.val)) ≤ ((u q).scalarLp : PParabolic.Space n → ℝ) x)
    (hm : 0 < m) : 0 < ‖u‖ ^ p.val + ‖L‖ ^ p.dual.val := by
  have hu : u ≠ 0 := assembly_nonzero_of_nonempty
    hn p D lo hi s t hbox htime K hK hKsub u hmajor hm
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hfirst : 0 < ‖u‖ ^ p.val := Real.rpow_pos_of_pos hnorm _
  have hsecond : 0 ≤ ‖L‖ ^ p.dual.val :=
    Real.rpow_nonneg (norm_nonneg L) _
  exact add_pos_of_pos_of_nonneg hfirst hsecond

private theorem assembly_scale_cost
    (p : PParabolic.Exponent) (A E G D : ℝ)
    (hA : 1 ≤ A) (hdual : p.dual.val ≤ p.val)
    (hD : 0 ≤ D) (hcost : G + D ≤ 2 * E) :
    A ^ p.val * G + A ^ p.dual.val * D ≤ 2 * A ^ p.val * E := by
  have hpow : A ^ p.dual.val ≤ A ^ p.val :=
    Real.rpow_le_rpow_of_exponent_le hA hdual
  have hAp : 0 ≤ A ^ p.val := Real.rpow_nonneg (by linarith) _
  calc
    A ^ p.val * G + A ^ p.dual.val * D ≤
        A ^ p.val * G + A ^ p.val * D := by
          exact add_le_add_right (mul_le_mul_of_nonneg_right hpow hD) _
    _ = A ^ p.val * (G + D) := by ring
    _ ≤ A ^ p.val * (2 * E) :=
      mul_le_mul_of_nonneg_left hcost hAp
    _ = 2 * A ^ p.val * E := by ring

private theorem assembly_norm_le_add
    {E : Type*} [NormedAddCommGroup E] (x y : E) (ε : ℝ)
    (h : ‖x - y‖ ≤ ε) : ‖x‖ ≤ ‖y‖ + ε := by
  have htriangle : ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
  rw [htriangle]
  calc
    ‖(x - y) + y‖ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ ε + ‖y‖ := add_le_add_left h (‖y‖)
    _ = ‖y‖ + ε := by ring

private theorem assembly_source_action_smul
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (b T c : ℝ) (q w : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hcq : HasCompactSupport q)
    (hw : ContDiff ℝ (∞ : ℕ∞ω) w) (hcw : HasCompactSupport w)
    (hscale : w = c • q) :
    PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
        b T w hw hcw = c •
      PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
        b T q hq hcq := by
  apply ContinuousLinearMap.ext
  intro U
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let V :=
    (PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp
      (n := n) (p := p) (D := D) (hb := hb) b T).symm.toContinuousLinearEquiv.toContinuousLinearMap
      ((PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap
        (hn := hn) (p := p) (ho := ho) (hb := hb)).compLpL p.q ν U)
  simp only [smul_apply, smul_eq_mul]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_apply
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
        b T w hw hcw U,
      PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_apply
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
        b T q hq hcq U]
  have hderiv (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w z =
        c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z := by
    change fderiv ℝ w z (0, 1) = c * fderiv ℝ q z (0, 1)
    rw [hscale, fderiv_const_smul (hq.differentiable (by simp) z)]
    rfl
  change (∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      w (z.1, z.2.val) * V z
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
    c * ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      q (z.1, z.2.val) * V z
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  calc
    _ = ∫ z, c * (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        q (z.1, z.2.val) * V z)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
          apply integral_congr_ae
          filter_upwards with z
          rw [hderiv (z.1, z.2.val)]
          ring
    _ = c * ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          q (z.1, z.2.val) * V z
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        integral_const_mul c _

private theorem assembly_testSpatialGradient_smul
    {n : ℕ} (c : ℝ) (q w : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hscale : w = c • q)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z =
      c • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q z := by
  rw [hscale]
  apply PiLp.ext
  intro i
  change fderiv ℝ (c • q) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  rw [fderiv_const_smul (hq.differentiable (by simp) z)]
  rfl


-- The exact target includes a dependent ENNReal supremum and a deeply nested
-- existential witness; this declaration needs a larger elaboration budget.
set_option maxHeartbeats 800000
/-- Given a Dirichlet path and its bounded weak time-derivative functional, construct a
nonnegative, compactly supported smooth majorant of one on a finite union of interior boxes
whose indicator is dominated by the path. The majorant satisfies the combined spatial-gradient
and source-action cost bound. Its source-action norm is given by the supremum over the indicated
smooth tests with gradient energy at most one. -/
theorem exists_smooth_majorant_with_action_and_gradient_bounds
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T : ℝ} (hbt : b < T)
    (m : ℕ) (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ j i, lo j i < hi j i)
    (htime : ∀ j, s j < t j)
    (K : Set (PParabolic.Space n × ℝ))
    (hK : K = ⋃ j : Fin m,
      Set.Icc (lo j) (hi j) ×ˢ Set.Icc (s j) (t j))
    (hKcompact : IsCompact K)
    (hKsub : K ⊆ D.carrier ×ˢ Set.Ioo b T)
    (u : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (L : StrongDual ℝ (Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hW : ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ),
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo b T →
      L (PParabolic.FunctionSpaces.DirichletSpace.continuousTimeTensorToLp
          φ hφ.continuous x).val =
        -(∫ q,
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            (PParabolic.old_energy_exponent_bridge hn hp2) (u q) x *
              deriv φ q.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hmajor : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
          (x, q.val)) ≤ ((u q).scalarLp : PParabolic.Space n → ℝ) x) :
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ∃ hw : ContDiff ℝ (∞ : ℕ∞ω) w,
      ∃ hc : HasCompactSupport w,
        tsupport w ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
        (∀ z, 0 ≤ w z) ∧ (∀ z ∈ K, 1 ≤ w z) ∧
        let A := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := D.carrier)
          (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          b T w hw hc
        (∫ z,
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
          ‖A‖ ^ p.dual.val ≤
        2 * (2 * 8 ^ n) ^ p.val * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) ∧
      ENNReal.ofReal ‖A‖ =
        ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ Set.Ioo b T ∧
          (∫⁻ z,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
                (z.1, z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T)
              ≤ 1},
        ENNReal.ofReal |∫ z,
          w (z.1, z.2.val) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              ψ.val (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T| := by
  classical
  by_cases hm : m = 0
  · exact PParabolic.GeneralReference.exists_majorant_of_zero_boxes
      hn p D hbt m lo hi s t K hK u L hm
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hEpos : 0 < ‖u‖ ^ p.val + ‖L‖ ^ p.dual.val :=
      assembly_input_energy_pos hn p D lo hi s t hbox htime K hK hKsub
        u L hmajor hmpos
    let hp : PParabolic.IsEnergyExponent n p :=
      (PParabolic.isEnergyExponent_iff n p).2
        (PParabolic.old_energy_exponent_bridge hn hp2)
    let X := PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1
    let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    have hnonneg := PParabolic.FunctionSpaces.Evolution.ae_nonneg_of_indicator_le
      hn p hp2 D.geometry.1 D.geometry.2.2.1 u K hmajor
    obtain ⟨d, ⟨hdL, hdnorm⟩, f, hfdef, hfc, hfderiv, hfcd, hfnonneg,
        hfvalueClass, r, hrJoint, hrRepresent, hrIntegrable, hFubini,
        hvalueLimit, hdualLimit⟩ :=
      PParabolic.FunctionSpaces.DirichletSpace.exists_nonneg_timeSmoothing_on_interval hn p hp2
        D.geometry.1 D.geometry.2.2.1 hbt u L hW hnonneg
    let cs : List ((PParabolic.Space n × PParabolic.Space n) × (ℝ × ℝ)) :=
      List.ofFn fun j : Fin m => ((lo j, hi j), (s j, t j))
    have hbox' : ∀ c ∈ cs, ∀ i, c.1.1 i < c.1.2 i := by
      intro c hc i
      simp only [cs, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩
      exact hbox j i
    have htime' : ∀ c ∈ cs, c.2.1 < c.2.2 := by
      intro c hc
      simp only [cs, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩
      exact htime j
    obtain ⟨ε₀, δ₀, hε₀, hδ₀, hmassList⟩ :=
      PParabolic.Analysis.Internal.SpatialLpMollification.exists_uniform_box_cylinder_kernel_mass_lower_bound
        hn cs hbox' htime'
    have hmass : ∀ ε δ : ℝ, (hε : 0 < ε) → ε < ε₀ → (hδ : 0 < δ) → δ < δ₀ →
        ∀ j : Fin m, ∀ x τ,
          x ∈ Set.Icc (lo j) (hi j) → τ ∈ Set.Icc (s j) (t j) →
          (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
            (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                ⟨ε, hε⟩ σ *
              (Set.Icc (s j) (t j)).indicator (fun _ : ℝ => (1 : ℝ)) (τ - σ)) *
            (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n
                ⟨δ, hδ⟩ y *
              (Set.Icc (lo j) (hi j)).indicator
                (fun _ : PParabolic.Space n => (1 : ℝ)) (x - y)) := by
      intro ε δ hε hεsmall hδ hδsmall j x τ hx hτ
      let c : (PParabolic.Space n × PParabolic.Space n) × (ℝ × ℝ) :=
        ((lo j, hi j), (s j, t j))
      have hc : c ∈ cs := by
        simp only [cs, List.mem_ofFn]
        exact ⟨j, by simp [c]⟩
      have h := hmassList ε δ hε hεsmall hδ hδsmall c hc x τ hx hτ
      simpa [c] using h
    obtain ⟨_, _, _, hchoose⟩ :=
      PParabolic.GeneralReference.exists_time_width_with_cost_bound
        hn p hp2 D hbt u L hEpos d hdL hdnorm f hfcd hvalueLimit hdualLimit
    obtain ⟨j, hjwidth, hjcost⟩ := hchoose ε₀ hε₀
    let ε : ℝ :=
      (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j).val
    have hε : 0 < ε :=
      (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j).property
    have hfloor := PParabolic.GeneralReference.time_smoothed_box_slice_floor
      hn p hp2 D hbt lo hi s t hbox htime K hKcompact hK hKsub u L hW hmajor
      f r hrJoint hfvalueClass hrRepresent hrIntegrable hFubini
    have hfloorJ : ∀ i τ,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          (Set.Icc (lo i) (hi i)).indicator
              (fun _ : PParabolic.Space n => (1 : ℝ)) x *
            (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                ⟨ε, hε⟩ σ *
              (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) ≤
            ((f j τ).scalarLp : PParabolic.Space n → ℝ) x := by
      intro i τ
      simpa [ε] using hfloor j i τ
    have hfselNonneg : ∀ τ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ ((f j τ).scalarLp : PParabolic.Space n → ℝ) x := by
      intro τ
      have hlegacy := (Lp.coeFn_nonneg _).2 (hfnonneg j τ)
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (f j τ),
        hlegacy] with x hrep hx
      rw [← hrep]
      exact hx
    let H : Set (PParabolic.Space n) := Prod.fst '' K
    have hHcompact : IsCompact H := hKcompact.image continuous_fst
    have hHD : H ⊆ D.carrier := by
      rintro x ⟨z, hz, rfl⟩
      exact (hKsub hz).1
    have hgeom : IsOpen D.carrier ∧ IsConnected D.carrier ∧
        Bornology.IsBounded D.carrier ∧ PParabolic.Analysis.HasLipschitzBoundary D.carrier :=
      D.geometry
    change IsOpen D.carrier ∧ IsConnected D.carrier ∧
        Bornology.IsBounded D.carrier ∧ PParabolic.Analysis.HasLipschitzBoundary D.carrier
      at hgeom
    have hD : IsOpen D.carrier := hgeom.1
    have hDb : Bornology.IsBounded D.carrier := hgeom.2.2.1
    obtain ⟨ρ, hρ, θ, hθsmooth, hθcompact, hθsupport, hθrange, hθone,
        hθnear, g, hgrelation, hgsmooth, hgcompact, hgnonneg, δ, hδ,
        hbuffer, radii, hradii, hradiiδ, Apath, hAcd, hAcompact,
        hQcd, ⟨J₀, hJ₀compact, hAsupport⟩, ⟨C, hCcompact, hCQ⟩,
        hQsupportD, hQnonneg, hAvalue, hAgradient, hAerror⟩ :=
      PParabolic.FunctionSpaces.DirichletSpace.exists_localized_path_with_spatial_mollification hn p hp2 hD hDb
        hHcompact hHD (f j) (hfcd j) (hfc j) (hfnonneg j)
    have hgscalarNonneg : ∀ τ,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ ((g τ).scalarLp : PParabolic.Space n → ℝ) x := by
      intro τ
      have hlegacy := (Lp.coeFn_nonneg _).2 (hgnonneg τ)
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (g τ),
        hlegacy] with x hrep hx
      rw [← hrep]
      exact hx
    let g' : ℝ → X := fun τ => deriv g τ
    have hgderiv : ∀ τ, HasDerivAt g (g' τ) τ := by
      intro τ
      exact (hgsmooth.differentiable (by simp) τ).hasDerivAt
    have hg'continuous : Continuous g' :=
      hgsmooth.continuous_deriv (by simp)
    obtain ⟨J₁, hJ₁compact, R, hR, Upath, Vpath, hU, hV, hUVerror⟩ :=
      PParabolic.FunctionSpaces.DirichletSpace.exists_nonneg_smooth_path_approximation
        hn p hp2 D g g' hgderiv hgcompact hg'continuous hgscalarNonneg
    let F : ℕ → Lp X p.q ν := fun k =>
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        (hfcd k).continuous p.q).toLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f k τ.val)
    let G : ℕ → Lp (StrongDual ℝ X) p.dual.q ν := fun k =>
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        ((PParabolic.FunctionSpaces.DirichletSpace.valueToDual hp).continuous.comp
          ((hfcd k).continuous_deriv (by simp))) p.dual.q).toLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
            PParabolic.FunctionSpaces.DirichletSpace.valueToDual hp
              (deriv (f k) τ.val))
    let costAt : ℝ → ℝ := fun η =>
      (‖F j‖ + η) ^ p.val + (‖G j‖ + η) ^ p.dual.val
    have hcostAtContinuous : Continuous costAt := by
      dsimp [costAt]
      exact (Real.continuous_rpow_const p.pos.le).comp
          (continuous_const.add continuous_id) |>.add
        ((Real.continuous_rpow_const p.dual.pos.le).comp
          (continuous_const.add continuous_id))
    have hcostAtZero : costAt 0 < 2 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) := by
      have hE : 0 < ‖u‖ ^ p.val + ‖L‖ ^ p.dual.val := hEpos
      have hhalf : 3 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) / 2 <
          2 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) := by linarith
      simpa [costAt, F, G] using lt_trans hjcost hhalf
    have hcostOpen : IsOpen (costAt ⁻¹' Set.Iio
        (2 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val))) :=
      isOpen_Iio.preimage hcostAtContinuous
    obtain ⟨η₀, hη₀, hηball⟩ :=
      Metric.mem_nhds_iff.mp (hcostOpen.mem_nhds hcostAtZero)
    let η : ℝ := η₀ / 2
    have hη : 0 < η := by positivity
    have hηcost : costAt η <
        2 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) := by
      apply hηball
      change |η - 0| < η₀
      rw [sub_zero, abs_of_pos hη]
      dsimp [η]
      linarith
    have hδ₀ : 0 < δ₀ := hδ₀
    let hmassForM7 : ∀ (δ' : ℝ), (hδ' : 0 < δ') → δ' < δ₀ →
        ∀ i x τ, x ∈ Set.Icc (lo i) (hi i) → τ ∈ Set.Icc (s i) (t i) →
          (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
            (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                ⟨ε, hε⟩ σ *
              (Set.Icc (s i) (t i)).indicator (fun _ : ℝ => (1 : ℝ)) (τ-σ)) *
            (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n
                ⟨δ', hδ'⟩ y *
              (Set.Icc (lo i) (hi i)).indicator
                (fun _ : PParabolic.Space n => (1 : ℝ)) (x-y)) := by
      intro δ' hδ' hδsmall i x τ hx hτ
      exact hmass ε δ' hε hjwidth hδ' hδsmall i x τ hx hτ
    let Q : ℕ → PParabolic.Space n → ℝ → ℝ := fun k x τ =>
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth (radii k)
        (D.carrier.indicator
          (((f j τ - g τ).scalarLp : PParabolic.Space n → ℝ))) x
    have hM7 := PParabolic.GeneralReference.exists_spatial_width_with_floor_and_cost_bounds
      hn p hp2 D hbt lo hi s t hbox htime K hK hKcompact hKsub ε hε
      (f j) (hfcd j) (hfc j) hfselNonneg hfloorJ
    have hM7' := hM7 ρ hρ θ hθsmooth hθcompact hθsupport hθrange hθone hθnear
      g hgrelation hgsmooth hgcompact hgnonneg δ hδ hbuffer radii hradii hradiiδ
      Apath hAcd hAcompact hQcd J₀ hJ₀compact hAsupport C hCcompact hCQ
      hQsupportD hQnonneg hAvalue hAgradient hAerror
      J₁ hJ₁compact R hR Upath Vpath hU hV hUVerror
      δ₀ hδ₀ hmassForM7 η hη
    obtain ⟨k, l, hradius, hdata⟩ := hM7'
    obtain ⟨hqcont, hqcompact, hqsupport, hqnonneg, hqfloor,
        hZcont, hHcont, hZrep, hden, hZmem, hHmem, hclose⟩ := hdata
    let Z : ℝ → X := fun τ => Apath k τ + Upath l τ
    let hpath : ℝ → StrongDual ℝ X := fun τ =>
      PParabolic.FunctionSpaces.DirichletSpace.valueToDual hp
        (deriv (Apath k) τ + Vpath l τ)
    let qpath : PParabolic.Space n × ℝ → ℝ := fun z =>
      Q k z.1 z.2 + R l z
    have hqRep : ∀ τ, (Z τ).scalarLp =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => qpath (x, τ)) := by
      simpa [Z, qpath, Q] using hZrep
    have hqDen : ∀ τ v, hpath τ v = ∫ x,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative qpath (x,τ) *
          ((v.scalarLp : PParabolic.Space n → ℝ) x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
      simpa [hpath, qpath, Q] using hden
    have hqSupport : tsupport qpath ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) := by
      simpa [qpath, Q] using hqsupport
    have hqSmooth : ContDiff ℝ (∞ : ℕ∞ω) qpath := by
      simpa [qpath, Q] using hqcont
    have hqCompact : HasCompactSupport qpath := by
      simpa [qpath, Q] using hqcompact
    have hZcontinuous : Continuous Z := by simpa [Z] using hZcont
    have hHcontinuous : Continuous hpath := by simpa [hpath] using hHcont
    have hHderivative : ∀ τ v, hpath τ v = ∫ x,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative qpath (x,τ) *
          ((v.scalarLp : PParabolic.Space n → ℝ) x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := hqDen
    let UI : Lp X p.q ν :=
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        hZcontinuous p.q).toLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => Z τ.val)
    let HI : Lp (StrongDual ℝ X) p.dual.q ν :=
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        hHcontinuous p.dual.q).toLp
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => hpath τ.val)
    have hZmemEq : hZmem =
        PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
          hZcontinuous p.q := Subsingleton.elim _ _
    have hHmemEq : hHmem =
        PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
          hHcontinuous p.dual.q := Subsingleton.elim _ _
    have hclose' : ‖UI - F j‖ + ‖HI - G j‖ < η := by
      simpa [UI, HI, F, G, Z, hpath, hZmemEq, hHmemEq] using hclose
    have hUIerr : ‖UI - F j‖ < η := by
      have hle : ‖UI - F j‖ ≤ ‖UI - F j‖ + ‖HI - G j‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      exact lt_of_le_of_lt hle hclose'
    have hHIerr : ‖HI - G j‖ < η := by
      have hle : ‖HI - G j‖ ≤ ‖UI - F j‖ + ‖HI - G j‖ :=
        le_add_of_nonneg_left (norm_nonneg _)
      exact lt_of_le_of_lt hle hclose'
    have hUnorm : ‖UI‖ ≤ ‖F j‖ + η := by
      exact assembly_norm_le_add UI (F j) η hUIerr.le
    have hHnorm : ‖HI‖ ≤ ‖G j‖ + η := by
      exact assembly_norm_le_add HI (G j) η hHIerr.le
    have hnormCost : ‖UI‖ ^ p.val + ‖HI‖ ^ p.dual.val <
        2 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) := by
      calc
        ‖UI‖ ^ p.val + ‖HI‖ ^ p.dual.val ≤
            (‖F j‖ + η) ^ p.val + (‖G j‖ + η) ^ p.dual.val := by
              exact add_le_add
                (Real.rpow_le_rpow (norm_nonneg UI) hUnorm p.pos.le)
                (Real.rpow_le_rpow (norm_nonneg HI) hHnorm p.dual.pos.le)
        _ = costAt η := by simp [costAt]
        _ < 2 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) := hηcost
    let A₀ := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := hD) (hb := hDb)
      b T qpath hqSmooth hqCompact
    have hM5 := PParabolic.FunctionSpaces.DirichletSpace.finite_smooth_source_action_eq_pairing_and_gradient_energy
      hn p hp2 D b T hbt qpath hqSmooth hqCompact hqSupport Z hZcontinuous hqRep
      hpath hHcontinuous hHderivative
    obtain ⟨_, _, hgradInt, _, henergyENN, _, hA₀norm, _⟩ := hM5
    let G₀ : ℝ := ∫ z,
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient qpath
        (z.1, z.2.val)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
    have hgradNonneg : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        D.carrier b T, 0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          qpath (z.1,z.2.val)‖ ^ p.val :=
      Filter.Eventually.of_forall fun z => by positivity
    have hGenergy : G₀ = ‖UI‖ ^ p.val := by
      have hENN : ENNReal.ofReal (‖UI‖ ^ p.val) = ENNReal.ofReal G₀ := by
        calc
          ENNReal.ofReal (‖UI‖ ^ p.val) = ENNReal.ofReal ‖UI‖ ^ p.val :=
            (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg UI) p.pos.le).symm
          _ = ∫⁻ z, ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient qpath
                  (z.1,z.2.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
                simpa [UI, Z, qpath] using henergyENN.symm
          _ = ENNReal.ofReal G₀ := by
            calc
              _ = ∫⁻ z, ENNReal.ofReal
                    (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient qpath
                      (z.1,z.2.val)‖ ^ p.val)
                    ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
                      apply lintegral_congr_ae
                      exact Filter.Eventually.of_forall fun z =>
                        ENNReal.ofReal_rpow_of_nonneg
                          (norm_nonneg _) p.pos.le
              _ = ENNReal.ofReal G₀ := by
                    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
                      hgradInt hgradNonneg]
      exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity)
        (integral_nonneg fun _ => by positivity)).mp hENN).symm
    have hA₀cost : G₀ + ‖A₀‖ ^ p.dual.val ≤
        ‖UI‖ ^ p.val + ‖HI‖ ^ p.dual.val := by
      rw [hGenergy]
      exact add_le_add_right
        (Real.rpow_le_rpow (norm_nonneg A₀) hA₀norm p.dual.pos.le) _
    have hbaseCost : G₀ + ‖A₀‖ ^ p.dual.val <
        2 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) :=
      lt_of_le_of_lt hA₀cost hnormCost
    let a : ℝ := 2 * (8 : ℝ) ^ n
    have ha : 0 < a := by positivity
    have haOne : 1 ≤ a := by
      dsimp [a]
      have hpow : 1 ≤ (8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    let w : PParabolic.Space n × ℝ → ℝ := fun z => a * qpath z
    have hscale : w = a • qpath := by
      funext z
      simp [w, smul_eq_mul]
    have hw : ContDiff ℝ (∞ : ℕ∞ω) w := by
      change ContDiff ℝ (∞ : ℕ∞ω) (fun z => a * qpath z)
      exact hqSmooth.const_smul a
    have hcw : HasCompactSupport w := by
      apply hqCompact.mono'
      intro z hz
      apply subset_tsupport qpath
      apply Function.mem_support.mpr
      change a • qpath z ≠ 0 at hz
      intro hzero
      apply hz
      rw [hzero, smul_zero]
    have hwsupport : tsupport w ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) := by
      have hts : tsupport w ⊆ tsupport qpath := by
        change tsupport (fun z => a * qpath z) ⊆ tsupport qpath
        exact tsupport_smul_subset_right (fun _ : PParabolic.Space n × ℝ => a)
          qpath
      exact hts.trans hqSupport
    have hscaleFloor :
        a * ((8 : ℝ) ^ (-(n : ℤ)) / 2) = 1 := by
      have hpow : (8 : ℝ) ^ (-(n : ℤ)) = ((8 : ℝ) ^ n)⁻¹ := by
        norm_num [zpow_neg, zpow_natCast, one_div]
      rw [hpow]
      dsimp [a]
      have hnonzero : (8 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) _).ne'
      field_simp
    have hwNonneg : ∀ z, 0 ≤ w z := by
      intro z
      exact mul_nonneg ha.le (hqnonneg z)
    have hwFloor : ∀ z ∈ K, 1 ≤ w z := by
      intro z hz
      have hmul := mul_le_mul_of_nonneg_left (hqfloor z hz) ha.le
      change 1 ≤ a * qpath z
      rw [← hscaleFloor]
      exact hmul
    have hA₀ := A₀
    let Aw := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := hD) (hb := hDb)
      b T w hw hcw
    have hAwScale : Aw = a • A₀ :=
      assembly_source_action_smul b T a qpath w
        hqSmooth hqCompact hw hcw hscale
    have hgradPoint (z : PParabolic.Space n × ℝ) :
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
          (z.1,z.2)‖ ^ p.val =
        a ^ p.val *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient qpath
            (z.1,z.2)‖ ^ p.val := by
      rw [assembly_testSpatialGradient_smul a qpath w hqSmooth hscale,
        norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact Real.mul_rpow ha.le (norm_nonneg _)
    have hgradScale :
        (∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
            (z.1,z.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) =
          a ^ p.val * G₀ := by
      calc
        _ = ∫ z, a ^ p.val *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient qpath
                (z.1,z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun z => hgradPoint (z.1, z.2.val)
        _ = a ^ p.val * G₀ := by rw [integral_const_mul]
    have hAwNorm : ‖Aw‖ = a * ‖A₀‖ := by
      rw [hAwScale, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hAwPower : ‖Aw‖ ^ p.dual.val =
        a ^ p.dual.val * ‖A₀‖ ^ p.dual.val := by
      rw [hAwNorm]
      exact Real.mul_rpow ha.le (norm_nonneg A₀)
    have hpow_nonneg : 0 ≤ ‖A₀‖ ^ p.dual.val :=
      Real.rpow_nonneg (norm_nonneg A₀) _
    have hdualVal : p.dual.val ≤ p.val := by
      rw [PParabolic.Exponent.dual_val, p.real_holder_conjugate.conjugate_eq]
      apply (div_le_iff₀ (sub_pos.mpr p.one_lt)).2
      nlinarith [mul_nonneg (by linarith : 0 ≤ p.val)
        (by linarith : 0 ≤ p.val - 2)]
    have htargetCost := assembly_scale_cost p
      a (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) G₀ (‖A₀‖ ^ p.dual.val)
      haOne hdualVal hpow_nonneg hbaseCost.le
    have hfinalCost :
        (∫ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w
          (z.1,z.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
          ‖Aw‖ ^ p.dual.val ≤
        2 * a ^ p.val * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) := by
      rw [hgradScale, hAwPower]
      exact htargetCost
    refine ⟨w, hw, hcw, hwsupport, hwNonneg, hwFloor, ?_, ?_⟩
    · simpa [Aw, a, PParabolic.Exponent.dual_val] using hfinalCost
    · exact PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_norm_eq_iSup_tests
        (n := n) (hn := hn) (p := p) (D := D.carrier)
        (ho := hD) (hb := hDb)
        b T hbt w hw hcw


end PParabolic.GeneralReference

end
