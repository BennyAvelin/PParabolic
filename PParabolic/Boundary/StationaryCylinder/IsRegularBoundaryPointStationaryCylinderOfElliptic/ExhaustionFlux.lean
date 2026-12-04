/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.ExhaustionSetup
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
public import PParabolic.Analysis.ConjugateExponent

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Abel
import PParabolic.Analysis.LpSections
import PParabolic.Existence.Rothe.Variational.EulerDual
import PParabolic.Existence.Rothe.Variational.EulerEnergy
import PParabolic.FunctionSpaces.Sobolev.WeakGradient

/-! Flux estimates and simultaneous affine stage lifts for the stationary cylinder proof. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

private theorem flux_norm_le_of_zero_test {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (u G : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (v : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hgrad : ∀ᵐ x ∂volume.restrict D,
      PParabolic.HilbertVec.ofVec (u.grad x) =
        PParabolic.HilbertVec.ofVec (G.grad x) +
          PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x))
    (heuler : (∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.HilbertVec.ofVec (u.grad x)))
        (PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x))) = 0) :
    eLpNorm (fun x => PParabolic.Equation.pFlux p
      (PParabolic.HilbertVec.ofVec (u.grad x))) p.dual.q
      (volume.restrict D) ≤
    eLpNorm (fun x => PParabolic.HilbertVec.ofVec (G.grad x)) p.q
      (volume.restrict D) ^ (p.val - 1) := by
  let F : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (u.grad x)
  let H : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (G.grad x)
  let V : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x)
  have hF : MemLp F p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  have hH : MemLp H p.q (volume.restrict D) :=
    MemLp.of_eval_piLp G.gradMemLp
  have hV : MemLp V p.q (volume.restrict D) :=
    MemLp.of_eval_piLp v.toW1pFunction.gradMemLp
  let Fp : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) := hF.toLp F
  let Hp : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) := hH.toLp H
  have hFF : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (F x)) (F x))
      (volume.restrict D) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hF hF
  have hFH : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (F x)) (H x))
      (volume.restrict D) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hF hH
  have hFV : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (F x)) (V x))
      (volume.restrict D) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hF hV
  have hsplit : (∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p (F x)) (F x)) =
      (∫ x in D,
        inner ℝ (PParabolic.Equation.pFlux p (F x)) (H x)) +
      (∫ x in D,
        inner ℝ (PParabolic.Equation.pFlux p (F x)) (V x)) := by
    rw [← integral_add hFH hFV]
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [show F x = H x + V x from hx, inner_add_right]
  have henergy : ‖Fp‖ ^ p.val =
      ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (F x)) (H x) := by
    have hnormEnergy : ‖Fp‖ ^ p.val = ∫ x in D, ‖F x‖ ^ p.val := by
      rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p Fp]
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
    calc
      ‖Fp‖ ^ p.val = ∫ x in D, ‖F x‖ ^ p.val := hnormEnergy
      _ =
          ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (F x)) (F x) := by
            apply integral_congr_ae
            filter_upwards with x
            exact (PParabolic.Existence.Internal.inner_pFlux_self p (F x)).symm
      _ = _ := by rw [hsplit, heuler]; simp
  have hholder := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p Fp Hp
  have hholderRaw : |∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p (F x)) (H x)| ≤
      ‖Fp‖ ^ (p.val - 1) * ‖Hp‖ := by
    have hintegral : (∫ x in D,
        inner ℝ (PParabolic.Equation.pFlux p (Fp x)) (Hp x)) =
        ∫ x in D,
          inner ℝ (PParabolic.Equation.pFlux p (F x)) (H x) := by
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp, hH.coeFn_toLp] with x hFx hHx
      rw [hFx, hHx]
    rw [← hintegral]
    exact hholder
  have hpow : ‖Fp‖ ^ p.val ≤ ‖Fp‖ ^ (p.val - 1) * ‖Hp‖ := by
    rw [← henergy, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg Fp) _)] at hholderRaw
    exact hholderRaw
  have hnorm : ‖Fp‖ ≤ ‖Hp‖ := by
    by_cases hzero : ‖Fp‖ = 0
    · simp [hzero, norm_nonneg Hp]
    · have hpos : 0 < ‖Fp‖ := lt_of_le_of_ne (norm_nonneg Fp) (Ne.symm hzero)
      have hpowpos : 0 < ‖Fp‖ ^ (p.val - 1) :=
        Real.rpow_pos_of_pos hpos _
      have hdiv := div_le_div_of_nonneg_right hpow (le_of_lt hpowpos)
      have hleft : ‖Fp‖ ^ p.val / ‖Fp‖ ^ (p.val - 1) = ‖Fp‖ := by
        rw [← Real.rpow_sub hpos]
        rw [show p.val - (p.val - 1) = 1 by ring, Real.rpow_one]
      have hright :
          (‖Fp‖ ^ (p.val - 1) * ‖Hp‖) / ‖Fp‖ ^ (p.val - 1) = ‖Hp‖ :=
        mul_div_cancel_left₀ ‖Hp‖ hpowpos.ne'
      rw [hleft, hright] at hdiv
      exact hdiv
  have hFnorm : eLpNorm F p.q (volume.restrict D) = ENNReal.ofReal ‖Fp‖ := by
    calc
      eLpNorm F p.q (volume.restrict D) =
          ENNReal.ofReal ((eLpNorm F p.q (volume.restrict D)).toReal) :=
            (ENNReal.ofReal_toReal hF.eLpNorm_ne_top).symm
      _ = ENNReal.ofReal ‖Fp‖ := by rw [Lp.norm_toLp F hF]
  have hHnorm : eLpNorm H p.q (volume.restrict D) = ENNReal.ofReal ‖Hp‖ := by
    calc
      eLpNorm H p.q (volume.restrict D) =
          ENNReal.ofReal ((eLpNorm H p.q (volume.restrict D)).toReal) :=
            (ENNReal.ofReal_toReal hH.eLpNorm_ne_top).symm
      _ = ENNReal.ofReal ‖Hp‖ := by rw [Lp.norm_toLp H hH]
  calc
    eLpNorm (fun x => PParabolic.Equation.pFlux p
        (PParabolic.HilbertVec.ofVec (u.grad x))) p.dual.q
        (volume.restrict D) = eLpNorm F p.q (volume.restrict D) ^ (p.val - 1) := by
          simpa only [F, PParabolic.Exponent.dual_q] using
            PParabolic.Existence.Internal.eLpNorm_pFlux
              (volume.restrict D) p F
    _ ≤ eLpNorm (fun x => PParabolic.HilbertVec.ofVec (G.grad x)) p.q
        (volume.restrict D) ^ (p.val - 1) := by
          rw [hFnorm, hHnorm,
            ]
          calc
            ENNReal.ofReal ‖Fp‖ ^ (p.val - 1) =
                ENNReal.ofReal (‖Fp‖ ^ (p.val - 1)) :=
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg Fp)
                (sub_nonneg.mpr p.one_lt.le)
            _ ≤ ENNReal.ofReal (‖Hp‖ ^ (p.val - 1)) :=
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
                (norm_nonneg Fp) hnorm (sub_nonneg.mpr p.one_lt.le))
            _ = ENNReal.ofReal ‖Hp‖ ^ (p.val - 1) :=
              (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg Hp)
                (sub_nonneg.mpr p.one_lt.le)).symm

private theorem flux_norm_le_of_affine_load {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (g : PParabolic.Space n → ℝ)
    (G u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hGvalue : ∀ x, G.toFun x = g x)
    (hu : _root_.PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g 0 u) :
    eLpNorm (fun x => PParabolic.Equation.pFlux p
      (PParabolic.HilbertVec.ofVec (u.grad x))) p.dual.q
      (volume.restrict D) ≤
    eLpNorm (fun x => PParabolic.HilbertVec.ofVec (G.grad x)) p.q
      (volume.restrict D) ^ (p.val - 1) := by
  obtain ⟨v, hv⟩ := hu.1
  have hvalue : u.toFun =ᵐ[volume.restrict D]
      (fun x => G.toFun x + v.toW1pFunction.toFun x) := by
    filter_upwards [hv] with x hx
    rw [hGvalue x]
    exact hx
  have hsumWeak : PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => G.toFun x + v.toW1pFunction.toFun x)
      (fun x i => G.grad x i + v.toW1pFunction.grad x i) :=
    PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p
      G.memLp v.toW1pFunction.memLp G.gradMemLp
      v.toW1pFunction.gradMemLp G.hasWeakGradient
      v.toW1pFunction.hasWeakGradient
  have huWeak : PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => G.toFun x + v.toW1pFunction.toFun x) u.grad :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      hvalue (fun _ => Filter.EventuallyEq.rfl) u.hasWeakGradient
  have hgradCoord : ∀ᵐ x ∂volume.restrict D,
      ∀ i : Fin n, u.grad x i = G.grad x i + v.toW1pFunction.grad x i :=
    ae_all_iff.mpr (fun i =>
      PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD
        u.gradMemLp (fun i =>
          (G.gradMemLp i).add (v.toW1pFunction.gradMemLp i))
        huWeak hsumWeak i)
  have hgrad : ∀ᵐ x ∂volume.restrict D,
      PParabolic.HilbertVec.ofVec (u.grad x) =
        PParabolic.HilbertVec.ofVec (G.grad x) +
          PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x) := by
    filter_upwards [hgradCoord] with x hx
    apply congrArg PParabolic.HilbertVec.ofVec
    funext i
    exact hx i
  apply flux_norm_le_of_zero_test p D u G v hgrad
  simpa using hu.2 v

/-- The fixed common datum
energy controls the physical flux norm of every zero-load affine reference
solution on `D`. -/
theorem squared_datum_reference_flux_norm_le {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (_hDb : Bornology.IsBounded D)
    (G : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hGvalue : G.toFun = _root_.PParabolic.Elliptic.squaredRadialDatum)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : _root_.PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D _root_.PParabolic.Elliptic.squaredRadialDatum 0 u) :
    eLpNorm (fun x => PParabolic.Equation.pFlux p
      (PParabolic.HilbertVec.ofVec (u.grad x))) p.dual.q
      (volume.restrict D) ≤
    eLpNorm (fun x => PParabolic.HilbertVec.ofVec (G.grad x)) p.q
      (volume.restrict D) ^ (p.val - 1) := by
  apply flux_norm_le_of_affine_load p D hD
    _root_.PParabolic.Elliptic.squaredRadialDatum G u (fun x => congrFun hGvalue x) hu



/-- On the fixed exhaustion,
the physical fluxes of all zero-load affine extensions and of every zero-load
reference solution are bounded by the common squared-datum energy. -/
theorem exhaustion_flux_norm_le {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (_hDb : Bornology.IsBounded D)
    (N : ℕ → ℕ)
    (lo hi : (m : ℕ) → Fin (N m) → PParabolic.Space n)
    (hclosure : ∀ m,
      closure (stageDomain N lo hi m) ⊆ D)
    (hopen : ∀ m, IsOpen (stageDomain N lo hi m))
    (b : (m : ℕ) → PParabolic.FunctionSpaces.W1pFunction
      (stageDomain N lo hi m) p.q)
    (hload : ∀ m, _root_.PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p
      (stageDomain N lo hi m) _root_.PParabolic.Elliptic.squaredRadialDatum 0 (b m))
    (G : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hGvalue : G.toFun = _root_.PParabolic.Elliptic.squaredRadialDatum)
    (hGphysical : ∀ x,
      PParabolic.HilbertVec.ofVec (G.grad x) =
        (2 : ℝ) • PParabolic.HilbertVec.ofVec x)
    (z : (m : ℕ) → PParabolic.FunctionSpaces.W10pFunction D p.q)
    (B : (m : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hzGradStage : ∀ m, ∀ i : Fin n,
      (fun x => (z m).toW1pFunction.grad x i) =ᵐ[
        volume.restrict (stageDomain N lo hi m)]
        (fun x => (b m).grad x i - G.grad x i))
    (hzOutside : ∀ m, ∀ᵐ x ∂volume.restrict D,
      x ∉ stageDomain N lo hi m →
        ∀ i : Fin n, (z m).toW1pFunction.grad x i = 0)
    (hBgradInside : ∀ m, ∀ᵐ x ∂volume.restrict D,
      x ∈ stageDomain N lo hi m →
        PParabolic.HilbertVec.ofVec ((B m).grad x) =
          PParabolic.HilbertVec.ofVec ((b m).grad x))
    (hBgradOutside : ∀ m, ∀ᵐ x ∂volume.restrict D,
      x ∉ stageDomain N lo hi m →
        PParabolic.HilbertVec.ofVec ((B m).grad x) =
          (2 : ℝ) • PParabolic.HilbertVec.ofVec x) :
    (∀ m, eLpNorm (fun x => PParabolic.Equation.pFlux p
      (PParabolic.HilbertVec.ofVec ((B m).grad x))) p.dual.q
      (volume.restrict D) ≤
        eLpNorm (fun x : PParabolic.Space n =>
          (2 : ℝ) • PParabolic.HilbertVec.ofVec x) p.q
          (volume.restrict D) ^ (p.val - 1)) ∧
    (∀ u : PParabolic.FunctionSpaces.W1pFunction D p.q,
      _root_.PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D _root_.PParabolic.Elliptic.squaredRadialDatum 0 u →
      eLpNorm (fun x => PParabolic.Equation.pFlux p
        (PParabolic.HilbertVec.ofVec (u.grad x))) p.dual.q
        (volume.restrict D) ≤
          eLpNorm (fun x : PParabolic.Space n =>
            (2 : ℝ) • PParabolic.HilbertVec.ofVec x) p.q
            (volume.restrict D) ^ (p.val - 1)) := by
  have hGenergy : eLpNorm (fun x =>
      PParabolic.HilbertVec.ofVec (G.grad x)) p.q (volume.restrict D) =
      eLpNorm (fun x : PParabolic.Space n =>
        (2 : ℝ) • PParabolic.HilbertVec.ofVec x) p.q
          (volume.restrict D) := by
    apply eLpNorm_congr_ae
    exact ae_of_all _ hGphysical
  constructor
  · intro m
    let U := stageDomain N lo hi m
    have hUsub : U ⊆ D := subset_trans subset_closure (hclosure m)
    let Gm : PParabolic.FunctionSpaces.W1pFunction U p.q := {
      toFun := G.toFun
      grad := G.grad
      memLp := G.memLp.mono_measure
        (Measure.restrict_mono hUsub le_rfl)
      gradMemLp := fun i => (G.gradMemLp i).mono_measure
        (Measure.restrict_mono hUsub le_rfl)
      hasWeakGradient :=
        PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono
          hUsub G.hasWeakGradient }
    obtain ⟨w, hw⟩ := (hload m).1
    have hvalue : (b m).toFun =ᵐ[volume.restrict U]
        (fun x => Gm.toFun x + w.toW1pFunction.toFun x) := by
      filter_upwards [hw] with x hx
      rw [hGvalue]
      exact hx
    have htraceGrad := _root_.PParabolic.FunctionSpaces.Internal.weak_gradient_eq_add_of_ae_eq_add p U (hopen m)
      (b m) Gm w hvalue
    have hzGradCoordU : ∀ᵐ x ∂volume.restrict U,
        ∀ i : Fin n, (z m).toW1pFunction.grad x i =
          (b m).grad x i - G.grad x i :=
      ae_all_iff.mpr (fun i => hzGradStage m i)
    have hzGradVol : ∀ᵐ x ∂volume,
        x ∈ U → ∀ i : Fin n,
          (z m).toW1pFunction.grad x i = (b m).grad x i - G.grad x i :=
      (ae_restrict_iff' (hopen m).measurableSet).mp hzGradCoordU
    have hzGradD : ∀ᵐ x ∂volume.restrict D,
        x ∈ U → ∀ i : Fin n,
          (z m).toW1pFunction.grad x i = (b m).grad x i - G.grad x i :=
      ae_mono Measure.restrict_le_self hzGradVol
    have htraceGradVol : ∀ᵐ x ∂volume,
        x ∈ U →
          PParabolic.HilbertVec.ofVec ((b m).grad x) =
            PParabolic.HilbertVec.ofVec (G.grad x) +
              PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) :=
      (ae_restrict_iff' (hopen m).measurableSet).mp htraceGrad
    have htraceGradD : ∀ᵐ x ∂volume.restrict D,
        x ∈ U →
          PParabolic.HilbertVec.ofVec ((b m).grad x) =
            PParabolic.HilbertVec.ofVec (G.grad x) +
              PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) :=
      ae_mono Measure.restrict_le_self htraceGradVol
    have hzEqW : ∀ᵐ x ∂volume.restrict D, x ∈ U →
        PParabolic.HilbertVec.ofVec ((z m).toW1pFunction.grad x) =
          PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) := by
      filter_upwards [hzGradD, htraceGradD] with x hzx htx hx
      have hzsub : PParabolic.HilbertVec.ofVec
          ((z m).toW1pFunction.grad x) =
          PParabolic.HilbertVec.ofVec (fun i => (b m).grad x i - G.grad x i) := by
        apply congrArg PParabolic.HilbertVec.ofVec
        funext i
        exact hzx hx i
      calc
        PParabolic.HilbertVec.ofVec ((z m).toW1pFunction.grad x) =
            PParabolic.HilbertVec.ofVec (fun i => (b m).grad x i - G.grad x i) := hzsub
        _ = PParabolic.HilbertVec.ofVec ((b m).grad x) -
            PParabolic.HilbertVec.ofVec (G.grad x) := by
              apply PiLp.ext
              intro i
              simp [PParabolic.HilbertVec.ofVec]
        _ = PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) := by
              rw [htx hx]
              abel
    have hzeroVec : ∀ᵐ x ∂volume.restrict D,
        x ∉ U → PParabolic.HilbertVec.ofVec
          ((z m).toW1pFunction.grad x) = 0 := by
      filter_upwards [hzOutside m] with x hx hxm
      apply congrArg PParabolic.HilbertVec.ofVec
      funext i
      exact hx hxm i
    have hBgrad : ∀ᵐ x ∂volume.restrict D,
        PParabolic.HilbertVec.ofVec ((B m).grad x) =
          PParabolic.HilbertVec.ofVec (G.grad x) +
            PParabolic.HilbertVec.ofVec ((z m).toW1pFunction.grad x) := by
      filter_upwards [hBgradInside m, hBgradOutside m, hzEqW, hzeroVec,
        htraceGradD] with x hBin hBout hzEq hz0 htr
      by_cases hx : x ∈ U
      · rw [hBin hx, hzEq hx]
        exact htr hx
      · rw [hBout hx, hz0 hx]
        simpa using (hGphysical x).symm
    have hEulerStage : (∫ x in U,
        inner ℝ (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec ((b m).grad x)))
          (PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x))) = 0 := by
      simpa using (hload m).2 w
    have hEulerFull : (∫ x in D,
        inner ℝ (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec ((B m).grad x)))
          (PParabolic.HilbertVec.ofVec ((z m).toW1pFunction.grad x))) = 0 := by
      let f : PParabolic.Space n → ℝ := fun x =>
        inner ℝ (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec ((b m).grad x)))
          (PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x))
      have hEq : (fun x =>
          inner ℝ (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec ((B m).grad x)))
            (PParabolic.HilbertVec.ofVec ((z m).toW1pFunction.grad x))) =ᵐ[
              volume.restrict D] U.indicator f := by
        filter_upwards [hBgradInside m, hBgradOutside m, hzEqW, hzeroVec]
          with x hBin hBout hzEq hz0
        by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx, hBin hx, hzEq hx]
        · rw [Set.indicator_of_notMem hx, hBout hx, hz0 hx]
          simp
      calc
        _ = ∫ x in D, U.indicator f x := integral_congr_ae hEq
        _ = ∫ x in D ∩ U, f x := setIntegral_indicator (hopen m).measurableSet
        _ = ∫ x in U, f x := by rw [Set.inter_eq_right.mpr hUsub]
        _ = 0 := hEulerStage
    have hFluxB := flux_norm_le_of_zero_test p D (B m) G (z m)
      hBgrad hEulerFull
    rw [hGenergy] at hFluxB
    exact hFluxB
  · intro u hu
    have hFluxU := squared_datum_reference_flux_norm_le p D hD _hDb G hGvalue u hu
    rw [hGenergy] at hFluxU
    exact hFluxU


/-- Extend the fixed
zero-trace corrections of the harmonic exhaustion stages to `D`, add the
fixed squared datum, and retain the value, gradient, and affine-trace
identities needed by the later energy and test arguments. -/
theorem exists_extended_affine_stages {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (N : ℕ → ℕ)
    (lo hi : (m : ℕ) → Fin (N m) → PParabolic.Space n)
    (hclosure : ∀ m,
      closure (stageDomain N lo hi m) ⊆ D)
    (hopen : ∀ m, IsOpen (stageDomain N lo hi m))
    (b : (m : ℕ) → PParabolic.FunctionSpaces.W1pFunction
      (stageDomain N lo hi m) p.q)
    (h : (m : ℕ) → PParabolic.Space n → ℝ)
    (hExt : (m : ℕ) → PParabolic.Space n → ℝ)
    (htrace : ∀ m,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p
        (stageDomain N lo hi m)
        (_root_.PParabolic.Elliptic.squaredRadialDatum (n := n)) (b m))
    (hrep : ∀ m,
      h m =ᵐ[volume.restrict (stageDomain N lo hi m)] (b m).toFun)
    (hExtIn : ∀ m x, x ∈ stageDomain N lo hi m → hExt m x = h m x)
    (hExtOut : ∀ m x, x ∉ stageDomain N lo hi m →
      hExt m x = _root_.PParabolic.Elliptic.squaredRadialDatum x) :
    ∃ G : PParabolic.FunctionSpaces.W1pFunction D p.q,
    ∃ z : (m : ℕ) → PParabolic.FunctionSpaces.W10pFunction D p.q,
    ∃ B : (m : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q,
      G.toFun = _root_.PParabolic.Elliptic.squaredRadialDatum ∧
      (∀ x, PParabolic.HilbertVec.ofVec (G.grad x) =
        (2 : ℝ) • PParabolic.HilbertVec.ofVec x) ∧
      (∀ m, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D
        (_root_.PParabolic.Elliptic.squaredRadialDatum (n := n)) (B m)) ∧
      (∀ m,
        (z m).toW1pFunction.toFun =ᵐ[
          volume.restrict (stageDomain N lo hi m)]
          (fun x => (b m).toFun x - _root_.PParabolic.Elliptic.squaredRadialDatum x)) ∧
      (∀ m, ∀ i : Fin n,
        (fun x => (z m).toW1pFunction.grad x i) =ᵐ[
          volume.restrict (stageDomain N lo hi m)]
          (fun x => (b m).grad x i - G.grad x i)) ∧
      (∀ m, ∀ᵐ x ∂volume.restrict D,
        x ∉ stageDomain N lo hi m →
          (z m).toW1pFunction.toFun x = 0 ∧
          ∀ i : Fin n, (z m).toW1pFunction.grad x i = 0) ∧
      (∀ m, (B m).toFun =ᵐ[volume.restrict D] hExt m) ∧
      (∀ m, ∀ᵐ x ∂volume.restrict D,
        x ∈ stageDomain N lo hi m →
          PParabolic.HilbertVec.ofVec ((B m).grad x) =
            PParabolic.HilbertVec.ofVec ((b m).grad x)) ∧
      (∀ m, ∀ᵐ x ∂volume.restrict D,
        x ∉ stageDomain N lo hi m →
          PParabolic.HilbertVec.ofVec ((B m).grad x) =
            (2 : ℝ) • PParabolic.HilbertVec.ofVec x) := by
  classical
  obtain ⟨G, hGvalue, hGphysical⟩ :=
    (_root_.PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.2.2.2 p D hD hDb
  have hexists : ∀ m,
      ∃ w : PParabolic.FunctionSpaces.W10pFunction
          (stageDomain N lo hi m) p.q,
        (b m).toFun =ᵐ[
          volume.restrict (stageDomain N lo hi m)]
          (fun x => _root_.PParabolic.Elliptic.squaredRadialDatum x + w.toW1pFunction.toFun x) :=
    htrace
  choose w hw using hexists
  let z : (m : ℕ) → PParabolic.FunctionSpaces.W10pFunction D p.q :=
    fun m => PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness
      (hoU := hopen m)
      (subset_trans subset_closure (hclosure m)) (w m)
  let B : (m : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q :=
    fun m =>
      { toFun := fun x => G.toFun x + (z m).toW1pFunction.toFun x
        grad := fun x i => G.grad x i + (z m).toW1pFunction.grad x i
        memLp := G.memLp.add (z m).toW1pFunction.memLp
        gradMemLp := fun i => (G.gradMemLp i).add
          ((z m).toW1pFunction.gradMemLp i)
        hasWeakGradient :=
          PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp
            (by assumption) p G.memLp (z m).toW1pFunction.memLp
            G.gradMemLp ((z m).toW1pFunction.gradMemLp)
            G.hasWeakGradient ((z m).toW1pFunction.hasWeakGradient) }
  have hstageSubset (m : ℕ) : stageDomain N lo hi m ⊆ D :=
    subset_trans subset_closure (hclosure m)
  have hstageAddWeak (m : ℕ) :
      PParabolic.FunctionSpaces.HasWeakGradientOn
        (stageDomain N lo hi m)
        (fun x => G.toFun x + (w m).toW1pFunction.toFun x)
        (fun x i => G.grad x i + (w m).toW1pFunction.grad x i) := by
    exact PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp
      (hopen m) p
      (G.memLp.mono_measure
        (Measure.restrict_mono (hstageSubset m) le_rfl))
      (w m).toW1pFunction.memLp
      (fun i => (G.gradMemLp i).mono_measure
        (Measure.restrict_mono (hstageSubset m) le_rfl))
      (w m).toW1pFunction.gradMemLp
      (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono
        (hstageSubset m) G.hasWeakGradient)
      (w m).toW1pFunction.hasWeakGradient
  have hbValueStage (m : ℕ) :
      (b m).toFun =ᵐ[volume.restrict (stageDomain N lo hi m)]
        (fun x => G.toFun x + (w m).toW1pFunction.toFun x) := by
    filter_upwards [hw m] with x hx
    simpa only [hGvalue] using hx
  have hbWeakStage (m : ℕ) :
      PParabolic.FunctionSpaces.HasWeakGradientOn
        (stageDomain N lo hi m)
        (fun x => G.toFun x + (w m).toW1pFunction.toFun x)
        ((b m).grad) :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      (hbValueStage m) (fun _ => Filter.EventuallyEq.rfl)
      (b m).hasWeakGradient
  have hbGradStage (m : ℕ) (i : Fin n) :
      (fun x => (b m).grad x i) =ᵐ[
        volume.restrict (stageDomain N lo hi m)]
        (fun x => G.grad x i + (w m).toW1pFunction.grad x i) :=
    PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p
      (hopen m) ((b m).gradMemLp)
      (fun i => (G.gradMemLp i).mono_measure
        (Measure.restrict_mono (hstageSubset m) le_rfl) |>.add
          ((w m).toW1pFunction.gradMemLp i))
      (hbWeakStage m) (hstageAddWeak m) i
  have hbGradStageAll (m : ℕ) : ∀ᵐ x ∂volume.restrict
      (stageDomain N lo hi m),
        ∀ i : Fin n,
          (b m).grad x i = G.grad x i + (w m).toW1pFunction.grad x i :=
    ae_all_iff.mpr (fun i => hbGradStage m i)
  have hinnerValueVolume (m : ℕ) : ∀ᵐ x ∂volume,
      x ∈ stageDomain N lo hi m →
        h m x = _root_.PParabolic.Elliptic.squaredRadialDatum x + (w m).toW1pFunction.toFun x :=
    (ae_restrict_iff' (hopen m).measurableSet).mp ((hrep m).trans (hw m))
  have hinnerValueD (m : ℕ) : ∀ᵐ x ∂volume.restrict D,
      x ∈ stageDomain N lo hi m →
        h m x = _root_.PParabolic.Elliptic.squaredRadialDatum x + (w m).toW1pFunction.toFun x :=
    ae_mono Measure.restrict_le_self (hinnerValueVolume m)
  have hBtrace (m : ℕ) :
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D
        (_root_.PParabolic.Elliptic.squaredRadialDatum (n := n)) (B m) := by
    refine ⟨z m, ?_⟩
    filter_upwards with x
    simp [B, hGvalue]
  have hvalueB (m : ℕ) :
      (B m).toFun =ᵐ[volume.restrict D] hExt m := by
    filter_upwards [hinnerValueD m] with x hx
    by_cases hxm : x ∈ stageDomain N lo hi m
    · calc
        (B m).toFun x = _root_.PParabolic.Elliptic.squaredRadialDatum x +
            (w m).toW1pFunction.toFun x := by
              simp [B, z, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness,
                hGvalue, hxm]
        _ = h m x := (hx hxm).symm
        _ = hExt m x := (hExtIn m x hxm).symm
    · calc
        (B m).toFun x = _root_.PParabolic.Elliptic.squaredRadialDatum x := by
          simp [B, z, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness,
            hGvalue, hxm]
        _ = hExt m x := (hExtOut m x hxm).symm
  have hzValueStage (m : ℕ) :
      (z m).toW1pFunction.toFun =ᵐ[
        volume.restrict (stageDomain N lo hi m)]
        (fun x => (b m).toFun x - _root_.PParabolic.Elliptic.squaredRadialDatum x) := by
    filter_upwards [ae_restrict_mem (hopen m).measurableSet, hw m] with x hxmem hx
    calc
      (z m).toW1pFunction.toFun x =
          _root_.PParabolic.Elliptic.squaredRadialDatum x + (w m).toW1pFunction.toFun x -
            _root_.PParabolic.Elliptic.squaredRadialDatum x := by
              simp [z, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness,
                hxmem]
      _ = (b m).toFun x - _root_.PParabolic.Elliptic.squaredRadialDatum x := by rw [← hx]
  have hzGradStage (m : ℕ) (i : Fin n) :
      (fun x => (z m).toW1pFunction.grad x i) =ᵐ[
        volume.restrict (stageDomain N lo hi m)]
        (fun x => (b m).grad x i - G.grad x i) := by
    filter_upwards [ae_restrict_mem (hopen m).measurableSet, hbGradStage m i]
      with x hxmem hx
    have hz : (w m).toW1pFunction.grad x i =
        (b m).grad x i - G.grad x i := by
      calc
        (w m).toW1pFunction.grad x i =
            G.grad x i + (w m).toW1pFunction.grad x i - G.grad x i := by ring
        _ = (b m).grad x i - G.grad x i := by rw [← hx]
    simpa [z, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness,
      hxmem]
      using hz
  have hzOutside (m : ℕ) : ∀ᵐ x ∂volume.restrict D,
      x ∉ stageDomain N lo hi m →
        (z m).toW1pFunction.toFun x = 0 ∧
        ∀ i : Fin n, (z m).toW1pFunction.grad x i = 0 := by
    filter_upwards with x
    intro hx
    constructor
    · simp [z, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness, hx]
    · intro i
      simp [z, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness, hx]
  have hBgradInside (m : ℕ) : ∀ᵐ x ∂volume.restrict D,
      x ∈ stageDomain N lo hi m →
        PParabolic.HilbertVec.ofVec ((B m).grad x) =
          PParabolic.HilbertVec.ofVec ((b m).grad x) := by
    have hcoordsVol : ∀ᵐ x ∂volume,
        x ∈ stageDomain N lo hi m →
          ∀ i : Fin n,
            (b m).grad x i = G.grad x i + (w m).toW1pFunction.grad x i :=
      (ae_restrict_iff' (hopen m).measurableSet).mp (hbGradStageAll m)
    have hcoordsD : ∀ᵐ x ∂volume.restrict D,
        x ∈ stageDomain N lo hi m →
          ∀ i : Fin n,
            (b m).grad x i = G.grad x i + (w m).toW1pFunction.grad x i :=
      ae_mono (Measure.restrict_le_self (μ := volume) (s := D)) hcoordsVol
    filter_upwards [hcoordsD] with x hx hxm
    apply congrArg PParabolic.HilbertVec.ofVec
    funext i
    change G.grad x i + (z m).toW1pFunction.grad x i = (b m).grad x i
    change G.grad x i +
      (stageDomain N lo hi m).indicator
        (fun y => (w m).toW1pFunction.grad y i) x = (b m).grad x i
    rw [Set.indicator_of_mem hxm]
    exact (hx hxm i).symm
  have hBgradOutside (m : ℕ) : ∀ᵐ x ∂volume.restrict D,
      x ∉ stageDomain N lo hi m →
        PParabolic.HilbertVec.ofVec ((B m).grad x) =
          (2 : ℝ) • PParabolic.HilbertVec.ofVec x := by
    filter_upwards with x
    intro hxm
    calc
      PParabolic.HilbertVec.ofVec ((B m).grad x) =
          PParabolic.HilbertVec.ofVec (G.grad x) := by
            apply congrArg PParabolic.HilbertVec.ofVec
            funext i
            change G.grad x i + (z m).toW1pFunction.grad x i = G.grad x i
            change G.grad x i +
              (stageDomain N lo hi m).indicator
                (fun y => (w m).toW1pFunction.grad y i) x = G.grad x i
            simp [hxm]
      _ = (2 : ℝ) • PParabolic.HilbertVec.ofVec x := hGphysical x
  exact ⟨G, z, B, hGvalue, hGphysical, hBtrace, hzValueStage,
    hzGradStage, hzOutside, hvalueB, hBgradInside, hBgradOutside⟩


/-- For the fixed
approximation, harmonic stages, and affine stage extension, choose the actual
matched zero-trace tests and their zero extensions. The latter's weak gradient
is the gradient of the fixed affine extension minus a representative of
the same lifted approximation. -/
theorem exists_matched_stage_euler_tests {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (N : ℕ → ℕ)
    (lo hi : (m : ℕ) → Fin (N m) → PParabolic.Space n)
    (hclosure : ∀ m,
      closure (stageDomain N lo hi m) ⊆ D)
    (hopen : ∀ m, IsOpen (stageDomain N lo hi m))
    (g : PParabolic.Space n → ℝ)
    (b : (m : ℕ) → PParabolic.FunctionSpaces.W1pFunction
      (stageDomain N lo hi m) p.q)
    (htrace : ∀ m,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p
        (stageDomain N lo hi m) g (b m))
    (h : (m : ℕ) → PParabolic.Space n → ℝ)
    (hExt : (m : ℕ) → PParabolic.Space n → ℝ)
    (hrep : ∀ m,
      h m =ᵐ[volume.restrict (stageDomain N lo hi m)] (b m).toFun)
    (hExtIn : ∀ m x, x ∈ stageDomain N lo hi m → hExt m x = h m x)
    (hExtOut : ∀ m x, x ∉ stageDomain N lo hi m → hExt m x = g x)
    (G : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hGvalue : G.toFun = g)
    (B : (m : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hBvalue : ∀ m,
      (B m).toFun =ᵐ[volume.restrict D] hExt m)
    (φ : ℕ → PParabolic.Space n → ℝ) (m : ℕ → ℕ)
    (v : ℕ → PParabolic.Space n → ℝ)
    (hφsmooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (φ l))
    (hφcompact : ∀ l, HasCompactSupport (φ l))
    (hφsupport : ∀ l,
      tsupport (φ l) ⊆
        ⋃ j, PParabolic.Analysis.Comparison.spatialBox
          (lo (m l) j) (hi (m l) j))
    (hv : ∀ l x, v l x = g x + φ l x) :
    ∃ q : (l : ℕ) → PParabolic.FunctionSpaces.W10pFunction
        (stageDomain N lo hi (m l)) p.q,
    ∃ Q : (l : ℕ) → PParabolic.FunctionSpaces.W10pFunction D p.q,
    ∃ V : (l : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q,
      (∀ l,
        (q l).toW1pFunction.toFun =ᵐ[
          volume.restrict (stageDomain N lo hi (m l))]
          (fun x => (b (m l)).toFun x - g x - φ l x)) ∧
      (∀ l, Q l = PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness
        (hoU := hopen (m l))
        (hUD := subset_trans subset_closure (hclosure (m l))) (q l)) ∧
      (∀ l x, (V l).toFun x = v l x) ∧
      (∀ l,
        (Q l).toW1pFunction.toFun =ᵐ[volume.restrict D]
          (fun x => (B (m l)).toFun x - (V l).toFun x)) ∧
      (∀ l i,
        (fun x => (Q l).toW1pFunction.grad x i) =ᵐ[volume.restrict D]
          (fun x => (B (m l)).grad x i - (V l).grad x i)) := by
  classical
  let stage : ℕ → Set (PParabolic.Space n) := stageDomain N lo hi
  have hstageSubset (k : ℕ) : stage k ⊆ D :=
    subset_trans subset_closure (hclosure k)
  have hstageBounded (k : ℕ) : Bornology.IsBounded (stage k) :=
    hDb.subset (hstageSubset k)
  have hsuppStage (l : ℕ) : tsupport (φ l) ⊆ stage (m l) := by
    simpa [stage, stageDomain] using hφsupport l
  have htestExists (l : ℕ) :
      ∃ q : PParabolic.FunctionSpaces.W10pFunction (stage (m l)) p.q,
        q.toW1pFunction.toFun =ᵐ[volume.restrict (stage (m l))]
          (fun x => (b (m l)).toFun x - g x - φ l x) := by
    obtain ⟨w, hw⟩ := htrace (m l)
    obtain ⟨T, hTvalue, _hTgrad⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp
        p (hopen (m l)) (hstageBounded (m l)) (b (m l))
        (fun _ : ℝ => 1) contDiff_const 0 (by intro t; simp)
        (φ l) (hφsmooth l) (hφcompact l) (hsuppStage l)
    obtain ⟨q, hq, _hqgrad⟩ :=
      PParabolic.FunctionSpaces.Internal.exists_w10p_sub
        (hopen (m l)) p w T
    refine ⟨q, ?_⟩
    filter_upwards [hw] with x hx
    have hT : T.toW1pFunction.toFun x = φ l x := by
      have hxT := congrFun hTvalue x
      simpa using hxT
    have hq' : q.toW1pFunction.toFun x =
        w.toW1pFunction.toFun x - φ l x := by
      rw [congrFun hq x]
      change w.toW1pFunction.toFun x - T.toW1pFunction.toFun x = _
      rw [hT]
    rw [hq']
    calc
      w.toW1pFunction.toFun x - φ l x =
          (g x + w.toW1pFunction.toFun x) - g x - φ l x := by ring
      _ = (b (m l)).toFun x - g x - φ l x := by rw [← hx]
  choose q hq using htestExists
  let Q : (l : ℕ) → PParabolic.FunctionSpaces.W10pFunction D p.q :=
    fun l => PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness
      (hoU := hopen (m l)) (hUD := hstageSubset (m l)) (q l)
  have houterExists (l : ℕ) :
      ∃ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
        T.toW1pFunction.toFun = φ l := by
    obtain ⟨T, hTvalue, _hTgrad⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp
        p hD hDb G (fun _ : ℝ => 1) contDiff_const 0 (by intro t; simp)
        (φ l) (hφsmooth l) (hφcompact l)
        ((hsuppStage l).trans (hstageSubset (m l)))
    refine ⟨T, ?_⟩
    funext x
    have hxT := congrFun hTvalue x
    simpa using hxT
  choose T hTvalue using houterExists
  let V : (l : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q := fun l =>
    { toFun := fun x => G.toFun x + (T l).toW1pFunction.toFun x
      grad := fun x i => G.grad x i + (T l).toW1pFunction.grad x i
      memLp := G.memLp.add (T l).toW1pFunction.memLp
      gradMemLp := fun i => (G.gradMemLp i).add
        ((T l).toW1pFunction.gradMemLp i)
      hasWeakGradient :=
        PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p
          G.memLp (T l).toW1pFunction.memLp G.gradMemLp
          (T l).toW1pFunction.gradMemLp G.hasWeakGradient
          (T l).toW1pFunction.hasWeakGradient }
  have hVvalue (l : ℕ) (x : PParabolic.Space n) : (V l).toFun x = v l x := by
    simp [V, hGvalue, hTvalue, hv]
  let C : (l : ℕ) → PParabolic.FunctionSpaces.W1pFunction D p.q := fun l =>
    { toFun := fun x => (B (m l)).toFun x - (V l).toFun x
      grad := fun x i => (B (m l)).grad x i - (V l).grad x i
      memLp := (B (m l)).memLp.sub (V l).memLp
      gradMemLp := fun i => (B (m l)).gradMemLp i |>.sub ((V l).gradMemLp i)
      hasWeakGradient := by
        have hneg := PParabolic.FunctionSpaces.Internal.weakGradient_smul
          (-1 : ℝ) ((V l).hasWeakGradient)
        have hneg' : PParabolic.FunctionSpaces.HasWeakGradientOn D
            (fun x => -(V l).toFun x) (fun x i => -(V l).grad x i) := by
          simpa using hneg
        have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp
          hD p (B (m l)).memLp ((V l).memLp.neg)
          (B (m l)).gradMemLp (fun i => ((V l).gradMemLp i).neg)
          (B (m l)).hasWeakGradient hneg'
        simpa [sub_eq_add_neg] using hsum }
  have hBstage (k : ℕ) :
      (B k).toFun =ᵐ[volume.restrict (stage k)] (b k).toFun := by
    have hBrestrict := ae_mono
      (Measure.restrict_mono (hstageSubset k) le_rfl) (hBvalue k)
    filter_upwards [hBrestrict, hrep k,
      ae_restrict_mem (hopen k).measurableSet] with x hBx hxrep hxmem
    rw [hExtIn k x hxmem, hxrep] at hBx
    exact hBx
  have hBstageOnD (k : ℕ) : ∀ᵐ x ∂volume.restrict D,
      x ∈ stage k → (B k).toFun x = (b k).toFun x := by
    have hBstageVol : ∀ᵐ x ∂volume,
        x ∈ stage k → (B k).toFun x = (b k).toFun x :=
      (ae_restrict_iff' (hopen k).measurableSet).mp (hBstage k)
    exact ae_mono Measure.restrict_le_self hBstageVol
  have hqOnD (l : ℕ) : ∀ᵐ x ∂volume.restrict D,
      x ∈ stage (m l) →
        (q l).toW1pFunction.toFun x =
          (b (m l)).toFun x - g x - φ l x := by
    have hqVol : ∀ᵐ x ∂volume,
        x ∈ stage (m l) →
          (q l).toW1pFunction.toFun x =
            (b (m l)).toFun x - g x - φ l x :=
      (ae_restrict_iff' (hopen (m l)).measurableSet).mp (hq l)
    exact ae_mono Measure.restrict_le_self hqVol
  have hQvalue (l : ℕ) :
      (Q l).toW1pFunction.toFun =ᵐ[volume.restrict D] (C l).toFun := by
    have hBzero : (B (m l)).toFun =ᵐ[volume.restrict D] hExt (m l) :=
      hBvalue (m l)
    have hφzero (x : PParabolic.Space n)
        (hx : x ∉ stage (m l)) : φ l x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hx (hsuppStage l hs))
    filter_upwards [hBzero, hBstageOnD (m l), hqOnD l] with x hBx hBstage hxq
    by_cases hx : x ∈ stage (m l)
    · have hQ : (Q l).toW1pFunction.toFun x = (q l).toW1pFunction.toFun x := by
        change (stage (m l)).indicator (q l).toW1pFunction.toFun x = _
        rw [Set.indicator_of_mem hx]
      have hB : (B (m l)).toFun x = (b (m l)).toFun x := hBstage hx
      have hq' := hxq hx
      have hV : (V l).toFun x = g x + φ l x := by
        rw [hVvalue]
        exact hv l x
      calc
        (Q l).toW1pFunction.toFun x = (q l).toW1pFunction.toFun x := hQ
        _ = (b (m l)).toFun x - g x - φ l x := hq'
        _ = (B (m l)).toFun x - (V l).toFun x := by rw [hB, hV]; ring
    · have hQ : (Q l).toW1pFunction.toFun x = 0 := by
        change (stage (m l)).indicator (q l).toW1pFunction.toFun x = _
        rw [Set.indicator_of_notMem hx]
      have hExt : hExt (m l) x = g x := hExtOut (m l) x hx
      have hB : (B (m l)).toFun x = g x := by rw [hBx, hExt]
      have hV : (V l).toFun x = g x := by
        rw [hVvalue, hv]
        simp [hφzero x hx]
      calc
        (Q l).toW1pFunction.toFun x = 0 := hQ
        _ = (B (m l)).toFun x - (V l).toFun x := by rw [hB, hV]; ring
  have hQgrad (l : ℕ) (i : Fin n) :
      (fun x => (Q l).toW1pFunction.grad x i) =ᵐ[volume.restrict D]
        fun x => (C l).grad x i :=
    let hCweak : PParabolic.FunctionSpaces.HasWeakGradientOn D
        (Q l).toW1pFunction.toFun (C l).grad :=
      PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
        (hQvalue l).symm (fun _ => Filter.EventuallyEq.rfl)
        (C l).hasWeakGradient
    PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD
      (fun i => (Q l).toW1pFunction.gradMemLp i)
      (fun i => (C l).gradMemLp i)
      (Q l).toW1pFunction.hasWeakGradient hCweak i
  refine ⟨q, Q, V, ?_, ?_, ?_, ?_, ?_⟩
  · exact hq
  · intro l
    rfl
  · exact hVvalue
  · exact hQvalue
  · intro l i
    exact hQgrad l i


end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
