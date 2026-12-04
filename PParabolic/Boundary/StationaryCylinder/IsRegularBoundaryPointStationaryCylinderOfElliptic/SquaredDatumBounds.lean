/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
public import PParabolic.Equation.Weak.OpenDomain

import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import PParabolic.Elliptic.Dirichlet.AffineSolutions
import PParabolic.Elliptic.Comparison.AffineLoadBounds
import PParabolic.Elliptic.Dirichlet.StationaryLift
import PParabolic.Elliptic.Comparison.AffineTruncation
import PParabolic.Elliptic.Explicit.SquaredRadialFlux
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Squared datum bounds, bounded affine loads, and their unit-strip representative for the stationary-cylinder proof. -/

public section

noncomputable section

open Set MeasureTheory
open Filter
open PParabolic
open scoped ContDiff

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

open PParabolic.Internal.TierE

set_option linter.style.haveILetI false in
private def constantW1p {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) (c : ℝ) :
    PParabolic.FunctionSpaces.W1pFunction D p.q where
  toFun := fun _ => c
  grad := fun _ => 0
  memLp := by
    letI : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    exact memLp_const c
  gradMemLp := fun _ => MemLp.zero
  hasWeakGradient :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D c

private theorem datum_bounds_constant_trace {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) (c : ℝ) :
    PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D
      (fun _ => c) (constantW1p p hDb c) := by
  obtain ⟨z, hz, _⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_w10p_zero D p
  refine ⟨z, Eventually.of_forall ?_⟩
  intro x
  simp [constantW1p, hz]

private theorem datum_bounds_constant_flux {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) (c : ℝ)
    (φ : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∫ x in D,
      inner ℝ
        (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec
            ((constantW1p p hDb c).grad x)))
        (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) = 0 := by
  simp [constantW1p,
    PParabolic.Equation.Internal.pFlux_zero]

/-- A nonnegative
constant load places the squared datum below its affine solution a.e.; at zero
load, every pair of constant bounds for the datum on `D` also bounds the
solution a.e. -/
theorem squared_datum_solution_ae_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum f b) :
    (0 ≤ f → ∀ᵐ x ∂volume.restrict D,
      PParabolic.Elliptic.squaredRadialDatum x ≤ b.toFun x) ∧
    (f = 0 → ∀ lower upper : ℝ,
      (∀ x ∈ D, lower ≤ PParabolic.Elliptic.squaredRadialDatum x) →
      (∀ x ∈ D, PParabolic.Elliptic.squaredRadialDatum x ≤ upper) →
      (∀ᵐ x ∂volume.restrict D, lower ≤ b.toFun x) ∧
      (∀ᵐ x ∂volume.restrict D, b.toFun x ≤ upper)) := by
  let g : Space n → ℝ := PParabolic.Elliptic.squaredRadialDatum
  obtain ⟨gW, hgW, hgradW⟩ :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.2.2.2 p D hD hDb
  have hgSmooth : ContDiff ℝ ∞ g := by
    simpa only [g] using (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.2.1
  have hgTrace :
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g gW := by
    obtain ⟨z, hz, _⟩ :=
      PParabolic.FunctionSpaces.Internal.exists_w10p_zero D p
    refine ⟨z, Eventually.of_forall ?_⟩
    intro x
    simp [g, hgW, hz]
  constructor
  · intro hf
    have hflux : ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ φ.toW1pFunction.toFun x) →
        (∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (gW.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) ≤
        (∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) := by
      intro φ hφ
      have hφ' :
          0 ≤ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            φ.toW1pFunction.toFun := by
        change 0 ≤ᵐ[volume.restrict D] φ.toW1pFunction.toFun
        exact hφ
      have hsub :=
        (PParabolic.Elliptic.squared_radial_datum_weak_subsolution hn p hp hD hDb).2 φ hφ'
      have hfluxDatum (x : Space n) :
          PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (gW.grad x)) =
            PParabolic.Elliptic.squaredRadialFlux p x := by
        rw [hgradW x]
        rfl
      have hφIntegral : 0 ≤ ∫ x in D, φ.toW1pFunction.toFun x :=
        integral_nonneg_of_ae hφ
      calc
        (∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (gW.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) ≤ 0 := by
              simpa only [hfluxDatum] using hsub
        _ ≤ f * ∫ x in D, φ.toW1pFunction.toFun x :=
          mul_nonneg hf hφIntegral
        _ = ∫ x in D,
            inner ℝ
              (PParabolic.Equation.pFlux p
                (PParabolic.HilbertVec.ofVec (b.grad x)))
              (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) :=
          (hb.2 φ).symm
    have horder : ∀ᵐ x ∂volume.restrict D, g x ≤ g x :=
      Eventually.of_forall fun _ => le_rfl
    have hcmp := PParabolic.Elliptic.Internal.Comparison.ae_le_of_ordered_affine_trace_of_flux_le hn p hp hD hDb g g hgSmooth hgSmooth
      gW b hgTrace hb.1 horder hflux
    filter_upwards [hcmp] with x hx
    simpa [g, hgW] using hx
  · intro hfzero lower upper hlower hupper
    have hLowerOrder : ∀ᵐ x ∂volume.restrict D, (fun _ => lower) x ≤ g x := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      exact hlower x hx
    have hUpperOrder : ∀ᵐ x ∂volume.restrict D, g x ≤ (fun _ => upper) x := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      exact hupper x hx
    have hloadZero (φ : PParabolic.FunctionSpaces.W10pFunction D p.q) :
        (∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) = 0 := by
      simpa only [hfzero, zero_mul] using hb.2 φ
    have hfluxLower :
        ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (∀ᵐ x ∂volume.restrict D,
            0 ≤ φ.toW1pFunction.toFun x) →
          (∫ x in D,
            inner ℝ
              (PParabolic.Equation.pFlux p
                (PParabolic.HilbertVec.ofVec
                  ((constantW1p p hDb lower).grad x)))
              (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) ≤
          (∫ x in D,
            inner ℝ
              (PParabolic.Equation.pFlux p
                (PParabolic.HilbertVec.ofVec (b.grad x)))
              (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) := by
      intro φ _hφ
      calc
        (∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec
                ((constantW1p p hDb lower).grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) = 0 :=
          datum_bounds_constant_flux p hDb lower φ
        _ ≤ _ := by rw [hloadZero φ]
    have hfluxUpper :
        ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (∀ᵐ x ∂volume.restrict D,
            0 ≤ φ.toW1pFunction.toFun x) →
          (∫ x in D,
            inner ℝ
              (PParabolic.Equation.pFlux p
                (PParabolic.HilbertVec.ofVec (b.grad x)))
              (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) ≤
          (∫ x in D,
            inner ℝ
              (PParabolic.Equation.pFlux p
                (PParabolic.HilbertVec.ofVec
                  ((constantW1p p hDb upper).grad x)))
              (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) := by
      intro φ _hφ
      calc
        (∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (b.grad x)))
              (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) = 0 :=
          hloadZero φ
        _ ≤ _ := by rw [datum_bounds_constant_flux p hDb upper φ]
    have hcmpLower := PParabolic.Elliptic.Internal.Comparison.ae_le_of_ordered_affine_trace_of_flux_le hn p hp hD hDb
      (fun _ => lower) g contDiff_const hgSmooth
      (constantW1p p hDb lower) b
      (datum_bounds_constant_trace p hDb lower) hb.1
      hLowerOrder hfluxLower
    have hcmpUpper := PParabolic.Elliptic.Internal.Comparison.ae_le_of_ordered_affine_trace_of_flux_le hn p hp hD hDb
      g (fun _ => upper) hgSmooth contDiff_const
      b (constantW1p p hDb upper)
      hb.1 (datum_bounds_constant_trace p hDb upper)
      hUpperOrder hfluxUpper
    constructor
    · filter_upwards [hcmpLower] with x hx
      exact hx
    · filter_upwards [hcmpUpper] with x hx
      exact hx

set_option autoImplicit false

/-- Every affine
solution with squared datum on a bounded open domain is essentially bounded.
The bound is the dimension times the squared coordinate radius plus the
two-sided excess from one zero-load solution with the same datum. -/
theorem ae_bounded_of_squared_datum {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : ℝ) (b : FunctionSpaces.W1pFunction D p.q)
    (hb : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum f b) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M := by
  obtain ⟨R, hR⟩ := hDb.exists_norm_le
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hnorm : ∀ x ∈ D, ‖x‖ ≤ R₀ := by
    intro x hx
    exact (hR x hx).trans (le_max_left R 0)
  have hdatum_nonneg : ∀ x : Space n, 0 ≤ PParabolic.Elliptic.squaredRadialDatum x :=
    (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.1
  have hdatum_upper : ∀ x ∈ D,
      PParabolic.Elliptic.squaredRadialDatum x ≤ (n : ℝ) * R₀ ^ 2 := by
    intro x hx
    calc
      PParabolic.Elliptic.squaredRadialDatum x = ∑ i, x i ^ 2 := (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).1 x
      _ ≤ ∑ i : Fin n, R₀ ^ 2 := Finset.sum_le_sum fun i _ => by
        have hi : ‖x i‖ ≤ R₀ :=
          (norm_le_pi_norm x i).trans (hnorm x hx)
        have hi' : |x i| ≤ R₀ := by simpa only [Real.norm_eq_abs] using hi
        calc
          x i ^ 2 = |x i| ^ 2 := by rw [sq_abs]
          _ ≤ R₀ ^ 2 := by
            nlinarith [sq_nonneg (R₀ - |x i|), abs_nonneg (x i)]
      _ = (n : ℝ) * R₀ ^ 2 := by simp
  have hgSmooth : ContDiff ℝ ∞ (PParabolic.Elliptic.squaredRadialDatum (n := n)) := by
    simpa only using (PParabolic.Elliptic.squared_radial_datum_spec (n := n)).2.2.2.1
  obtain ⟨h, hh⟩ := PParabolic.Elliptic.Internal.Comparison.exists_has_affine_constant_load hn p hp hpn hD hDb
    PParabolic.Elliptic.squaredRadialDatum hgSmooth 0
  have hbounds := squared_datum_solution_ae_bounds hn p hp hD hDb 0 h hh
  obtain ⟨hLower, hUpper⟩ := hbounds.2 (by norm_num) 0 ((n : ℝ) * R₀ ^ 2)
    (fun x _ => hdatum_nonneg x) hdatum_upper
  obtain ⟨C, hC, _hOrdered, hEqualTrace⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_affine_load_difference_le hn p hp hpn
  have hexcess := hEqualTrace hD hDb PParabolic.Elliptic.squaredRadialDatum hgSmooth f 0 b h hb hh
  let E : ℝ := C * |f| ^ (1 / (p.val - 1)) *
    (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1)))
  have hexcess' :
      (∀ᵐ x ∂volume.restrict D, b.toFun x - h.toFun x ≤ E) ∧
      (∀ᵐ x ∂volume.restrict D, h.toFun x - b.toFun x ≤ E) := by
    simpa [E] using hexcess
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  let M : ℝ := (n : ℝ) * R₀ ^ 2 + E
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, ?_⟩
  filter_upwards [hLower, hUpper, hexcess'.1, hexcess'.2] with x hxLower hxUpper hxExcess hxReverse
  apply abs_le.mpr
  constructor <;> dsimp [M] <;> linarith

/-- The bounded affine load has one
continuous p-parabolic representative on the fixed unit time strip. -/
theorem exists_continuous_unit_strip_lift_of_squared_datum {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hload : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum f b) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      U =ᵐ[volume.restrict (D ×ˢ Ioo (0 : ℝ) 1)]
        (fun z => b.toFun z.1 - f * z.2) ∧
      PParabolic.IsPParabolic p (D ×ˢ Ioo (0 : ℝ) 1) U := by
  let S : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (0 : ℝ) 1
  have hSopen : IsOpen S := hD.prod isOpen_Ioo
  obtain ⟨M, hM, hb⟩ :=
    ae_bounded_of_squared_datum hn p hp hpn hD hDb f b hload
  have hbprod : ∀ᵐ z ∂(volume.restrict D).prod
      (volume.restrict (Ioo (0 : ℝ) 1)), |b.toFun z.1| ≤ M :=
    (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict D)
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).ae hb
  have hbstrip : ∀ᵐ z ∂volume.restrict S,
      |b.toFun z.1 - f * z.2| ≤ M + |f| := by
    rw [show S = D ×ˢ Ioo (0 : ℝ) 1 by rfl,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    filter_upwards [hbprod,
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Ioo)] with z hz hztime
    have htime : |z.2| ≤ (1 : ℝ) := by
      rw [abs_of_pos hztime.1]
      exact le_of_lt hztime.2
    have hmul : |f| * |z.2| ≤ |f| := by
      calc
        |f| * |z.2| ≤ |f| * 1 :=
          mul_le_mul_of_nonneg_left htime (abs_nonneg f)
        _ = |f| := mul_one _
    calc
      |b.toFun z.1 - f * z.2| =
          |b.toFun z.1 + -(f * z.2)| := by rw [sub_eq_add_neg]
      _ ≤ |b.toFun z.1| + |-(f * z.2)| := abs_add_le _ _
      _ = |b.toFun z.1| + |f * z.2| := by rw [abs_neg]
      _ = |b.toFun z.1| + |f| * |z.2| := by rw [abs_mul]
      _ ≤ M + |f| := add_le_add hz hmul
  obtain ⟨G, _henergy, hweak, _htransport⟩ :=
    PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad.is_weak_solution_sub_time p D hD hDb PParabolic.Elliptic.squaredRadialDatum f b hload 0 1 zero_lt_one
  obtain ⟨U, hUeq, hUpara⟩ :=
    ((PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity
      hn p (Or.inr hp)).1 S hSopen
      (fun z => b.toFun z.1 - f * z.2) hweak (M + |f|)
      (add_nonneg hM (abs_nonneg f)) hbstrip)
  exact ⟨U, hUeq, hUpara⟩

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
