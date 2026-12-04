/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.IntrinsicScaling
import PParabolic.Capacity.Capacity.ReductionRieszSupport
import PParabolic.Equation.Scaling.Integrals
public import PParabolic.Equation.Weak.OpenDomain
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

/-! Intrinsic affine scaling for weak equations, Riesz measures, and compact
obstacle potentials. -/
public section
noncomputable section
open Set MeasureTheory Wiener
open scoped ENNReal
namespace Wiener.Capacity

private theorem map_affine_open_source {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (r s b : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s)
      (volume.restrict
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s ⁻¹' U)) =
      ENNReal.ofReal ((r ^ n * s)⁻¹) • volume.restrict U := by
  have hglobal := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict
    (0 : PParabolic.Space n) b hr hs univ univ
  simp only [preimage_univ, Measure.restrict_univ] at hglobal
  change Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s)
      volume = _ at hglobal
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) b hr hs).restrict_map
    volume U
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hm
  rw [← hm, hglobal, Measure.restrict_smul, ← Measure.volume_eq_prod]

private theorem integral_affine_open_source {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (r s b : ℝ) (hr : 0 < r) (hs : 0 < s) (f : PParabolic.Space n × ℝ → ℝ) :
    (∫ y in U, f y) =
      (r ^ n * s) *
        ∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s ⁻¹' U,
          f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s y) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) b hr hs
  have hi := e.measurableEmbedding.integral_map
    (μ := volume.restrict
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s ⁻¹' U)) f
  simp only [e, PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hi
  rw [map_affine_open_source U r s b hr hs, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (mul_pos (pow_pos hr n) hs)).le] at hi
  simp only [smul_eq_mul] at hi
  rw [← hi]
  field_simp [hr.ne', hs.ne']

theorem _root_.PParabolic.Capacity.Internal.Capacity.intrinsic_scaling_test_integrals_source {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    let V := T ⁻¹' U
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      (∫ y in U,
        -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y) =
        q * r ^ n *
          (∫ y in V,
            -(q⁻¹ * u (T y)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) ∧
      (∫ y in U,
        inner ℝ (PParabolic.Equation.pFlux p (G y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
        q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s *
          (∫ y in V,
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
              (0 : PParabolic.Space n) b r s q G y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) ∧
      (∫ y in U,
        inner ℝ (PParabolic.Equation.pFlux p (G y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
        q * r ^ n *
          (∫ y in V,
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
              (0 : PParabolic.Space n) b r s q G y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  have hscale : s * q ^ (p.val - 2) / r ^ p.val = 1 := by
    have he : q ^ (2 - p.val) * q ^ (p.val - 2) = 1 := by
      rw [← Real.rpow_add hq]
      have hexp : (2 - p.val) + (p.val - 2) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    dsimp only [s]
    rw [mul_right_comm, he, one_mul, div_self (Real.rpow_pos_of_pos hr _).ne']
  have hrSum : r ^ ((n : ℝ) - p.val) * r ^ p.val = r ^ (n : ℝ) := by
    calc
      _ = r ^ (((n : ℝ) - p.val) + p.val) :=
        (Real.rpow_add hr ((n : ℝ) - p.val) p.val).symm
      _ = _ := by congr 1; ring
  have hfluxCoeff : (q / r) ^ (p.val - 1) * r⁻¹ = q / s := by
    have hqpow : q ^ (p.val - 1) = q * q ^ (p.val - 2) := by
      rw [show p.val - 1 = 1 + (p.val - 2) by ring, Real.rpow_add hq,
        Real.rpow_one]
    have hrpow : r ^ p.val = r ^ (p.val - 1) * r := by
      calc
        r ^ p.val = r ^ ((p.val - 1) + 1) := by congr 1; ring
        _ = r ^ (p.val - 1) * r := by rw [Real.rpow_add hr, Real.rpow_one]
    have hsEq : s * q ^ (p.val - 2) = r ^ p.val :=
      (div_eq_one_iff_eq (Real.rpow_pos_of_pos hr p.val).ne').1 hscale
    have hq2pos : 0 < q ^ (p.val - 2) := Real.rpow_pos_of_pos hq _
    have hr1pos : 0 < r ^ (p.val - 1) := Real.rpow_pos_of_pos hr _
    rw [Real.div_rpow hq.le hr.le]
    calc
      (q ^ (p.val - 1) / r ^ (p.val - 1)) * r⁻¹ =
          q ^ (p.val - 1) / (r ^ (p.val - 1) * r) := by
            field_simp [hr1pos.ne', hr.ne']
      _ = (q * q ^ (p.val - 2)) / r ^ p.val := by rw [hqpow, ← hrpow]
      _ = q / s := by
            rw [← hsEq]
            field_simp [hs.ne', hq2pos.ne']
  have hfluxFactor :
      q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s = q * r ^ n := by
    have hqpow : q ^ (p.val - 1) = q * q ^ (p.val - 2) := by
      rw [show p.val - 1 = 1 + (p.val - 2) by ring, Real.rpow_add hq,
        Real.rpow_one]
    have hsEq : s * q ^ (p.val - 2) = r ^ p.val :=
      (div_eq_one_iff_eq (Real.rpow_pos_of_pos hr p.val).ne').1 hscale
    calc
      q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s =
          q * r ^ ((n : ℝ) - p.val) * (s * q ^ (p.val - 2)) := by
            rw [hqpow]
            ring
      _ = q * r ^ ((n : ℝ) - p.val) * r ^ p.val := by rw [hsEq]
      _ = q * r ^ (n : ℝ) := by rw [mul_assoc, hrSum]
      _ = q * r ^ n := by rw [Real.rpow_natCast]
  intro φ
  have hcoord (z : PParabolic.Space n × ℝ) :
      (r⁻¹ • ((T z).1 - (0 : PParabolic.Space n)), ((T z).2 - b) / s) = z := by
    exact PParabolic.Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply (0 : PParabolic.Space n) b hr hs z
  have htimePoint (z : PParabolic.Space n × ℝ) :
      -u (T z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) (T z) =
        (q / s) * (-(q⁻¹ * u (T z)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest
      (0 : PParabolic.Space n) b r s φ.property.1 (T z), hcoord z]
    field_simp [hq.ne', hs.ne']
  have hGscale (z : PParabolic.Space n × ℝ) :
      (q / r) • PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) b r s q G z =
        G (T z) := by
    change (q / r) • ((r / q) • G (T z)) = G (T z)
    rw [smul_smul]
    have hscalar : (q / r) * (r / q) = 1 := by field_simp [hq.ne', hr.ne']
    rw [hscalar, one_smul]
  have hfluxPoint (z : PParabolic.Space n × ℝ) :
      inner ℝ (PParabolic.Equation.pFlux p (G (T z)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) (T z)) =
        (q / s) * inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) b r s q G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) := by
    have hA : PParabolic.Equation.pFlux p (G (T z)) =
        (q / r) ^ (p.val - 1) •
          PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) b r s q G z) := by
      rw [← hGscale z]
      exact PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p (div_pos hq hr) _
    have hgrad := PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest
      (0 : PParabolic.Space n) b r s φ.property.1 (T z)
    rw [hcoord z] at hgrad
    rw [hA, hgrad, real_inner_smul_left, real_inner_smul_right]
    calc
      _ = ((q / r) ^ (p.val - 1) * r⁻¹) *
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
            (0 : PParabolic.Space n) b r s q G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) := by ring
      _ = (q / s) *
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
            (0 : PParabolic.Space n) b r s q G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) := by rw [hfluxCoeff]
  have htimeChange :
      (∫ y in U,
        -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y) =
        q * r ^ n *
          (∫ y in V,
            -(q⁻¹ * u (T y)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) := by
    have hchange := Wiener.Capacity.integral_affine_open_source U r s b hr hs
      (fun y => -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)
    have hcomp :
        (∫ y in V,
          -u (T y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) (T y)) =
          (q / s) * (∫ y in V,
            -(q⁻¹ * u (T y)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) := by
      calc
        _ = ∫ y in V, (q / s) *
            (-(q⁻¹ * u (T y)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) := by
              apply integral_congr_ae
              filter_upwards [] with y
              exact htimePoint y
        _ = _ := by rw [integral_const_mul]
    calc
      _ = (r ^ n * s) *
          ∫ y in V,
            -u (T y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) (T y) := hchange
      _ = _ := by rw [hcomp]; field_simp [hs.ne']
  have hfluxChange :
      (∫ y in U,
        inner ℝ (PParabolic.Equation.pFlux p (G y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
        q * r ^ n *
          (∫ y in V,
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
              (0 : PParabolic.Space n) b r s q G y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) := by
    have hchange := Wiener.Capacity.integral_affine_open_source U r s b hr hs
      (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y))
    have hcomp :
        (∫ y in V,
          inner ℝ (PParabolic.Equation.pFlux p (G (T y)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) (T y))) =
          (q / s) * (∫ y in V,
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
              (0 : PParabolic.Space n) b r s q G y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) := by
      calc
        _ = ∫ y in V, (q / s) *
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
              (0 : PParabolic.Space n) b r s q G y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) := by
              apply integral_congr_ae
              filter_upwards [] with y
              exact hfluxPoint y
        _ = _ := by rw [integral_const_mul]
    calc
      _ = (r ^ n * s) *
          ∫ y in V,
            inner ℝ (PParabolic.Equation.pFlux p (G (T y)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) (T y)) := hchange
      _ = _ := by rw [hcomp]; field_simp [hs.ne']
  refine ⟨htimeChange, ?_, hfluxChange⟩
  calc
    (∫ y in U,
      inner ℝ (PParabolic.Equation.pFlux p (G y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
        q * r ^ n *
          (∫ y in V,
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
              (0 : PParabolic.Space n) b r s q G y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) := hfluxChange
    _ = q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s *
          (∫ y in V,
            inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
              (0 : PParabolic.Space n) b r s q G y))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) := by rw [← hfluxFactor]

/-- The source-data composition of intrinsic scaling: the original weak
supersolution supplies both Riesz measures, while the compact obstacle data
pin the transformed capacitary potential and its height. -/
theorem _root_.PParabolic.Capacity.Internal.Legacy.Capacity.intrinsic_scaling_lemma_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (d : PParabolic.CapacityDatum n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    let V := T ⁻¹' U
    let v := fun z => q⁻¹ * u (T z)
    ∃ μu : Measure U,
      IsLocallyFiniteMeasure μu ∧ Measure.Regular μu ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
            ∫ y : U, φ.val y.val ∂μu) ∧
        (∀ ν : Measure U,
          (IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
            ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
              (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ)
                  (volume.restrict U) ∧
                (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ y) =
                  ∫ y : U, φ.val y.val ∂ν)) → ν = μu) ∧
        PParabolic.IsWeakSupersolution p V v ∧
        (PParabolic.IsWeakSolution p U u →
          PParabolic.IsWeakSolution p V v) ∧
        ∃ μv : Measure V,
          IsLocallyFiniteMeasure μv ∧ Measure.Regular μv ∧
          ∃ Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v Gv ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ)
                (volume.restrict V) ∧
              (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) =
                ∫ y : V, φ.val y.val ∂μv) ∧
            (∀ ν : Measure V,
              (IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
                ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                  PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v H ∧
                  (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
                    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ)
                      (volume.restrict V) ∧
                    (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ y) =
                      ∫ y : V, φ.val y.val ∂ν)) → ν = μv) ∧
            (∀ F : Set (PParabolic.Space n × ℝ), MeasurableSet F → F ⊆ V →
              μv (Subtype.val ⁻¹' F) =
                ENNReal.ofReal ((q * r ^ n)⁻¹) *
                  μu (Subtype.val ⁻¹' (T '' F))) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
              (∫ y in U,
                -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                  (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y) =
                q * r ^ n *
                  (∫ y in V,
                    -(q⁻¹ * u (T y)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) ∧
              (∫ y in U,
                inner ℝ (PParabolic.Equation.pFlux p (G y))
                  (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                    (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
                q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s *
                  (∫ y in V,
                    inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
                      (0 : PParabolic.Space n) b r s q G y))
                      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) ∧
              (∫ y in U,
                inner ℝ (PParabolic.Equation.pFlux p (G y))
                  (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                    (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
                q * r ^ n *
                  (∫ y in V,
                    inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
                      (0 : PParabolic.Space n) b r s q G y))
                      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))) ∧
        ∃ d' : PParabolic.CapacityDatum n,
          d'.radius = d.radius / r ∧
          d'.bottom = (d.bottom - b) / s ∧
          d'.top = (d.top - b) / s ∧
          d'.height = d.height / q ∧
          d'.compactSet = T ⁻¹' d.compactSet ∧
          T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' ∧
          T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' ∧
          (∀ z ∈ PParabolic.Capacity.continuation d',
            PParabolic.balayage p d'.radius d'.bottom
              (PParabolic.Capacity.obstacle d') z =
              ((q⁻¹ : ℝ) : EReal) *
                PParabolic.balayage p d.radius d.bottom
                  (PParabolic.Capacity.obstacle d) (T z)) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  let v := fun z => q⁻¹ * u (T z)
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
  have hT (z : PParabolic.Space n × ℝ) : T z = e z := by simp [T, e]
  have hV : IsOpen V := hU.preimage e.continuous
  obtain ⟨μu, hμu, hμuUnique⟩ :=
    PParabolic.existsUnique_rieszMeasure p U hU u hu
  rcases hμu with ⟨hμuloc, hμureg, G, hG, hμurep⟩
  have hμurep' (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂μu := (hμurep φ).2
  have hscaled := @PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure n p
    U hU u hu G hG μu hμuloc hμurep' q r b hq hr
  dsimp only at hscaled
  rcases hscaled with ⟨hv, hsol, μv0, hμv0loc,
    ⟨Gv, hGv, hμv0rep⟩, hmass0⟩
  obtain ⟨μv, hμv, hμvUnique⟩ :=
    PParabolic.existsUnique_rieszMeasure p V hV v hv
  rcases hμv with ⟨hμvloc, hμvreg, Gc, hGc, hμvrep⟩
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let : SigmaCompactSpace V := inferInstance
  let : IsLocallyFiniteMeasure μv0 := hμv0loc
  have hμv0reg : Measure.Regular μv0 :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μv0
  have hμvEq : μv0 = μv := by
    apply hμvUnique μv0
    refine ⟨hμv0loc, hμv0reg, Gc, hGc, ?_⟩
    intro φ
    refine ⟨(hμvrep φ).1, ?_⟩
    calc
      (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gc φ y) =
          ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y :=
        PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p V hV v hv.1
          Gc Gv hGc hGv φ
      _ = ∫ y : V, φ.val y.val ∂μv0 := hμv0rep φ
  have hmass (F : Set (PParabolic.Space n × ℝ)) (hF : MeasurableSet F) (hFV : F ⊆ V) :
      μv (Subtype.val ⁻¹' F) =
        ENNReal.ofReal ((q * r ^ n)⁻¹) * μu (Subtype.val ⁻¹' (T '' F)) := by
    rw [← hμvEq]
    exact hmass0 F hF hFV
  have hpotFull :=
    PParabolic.Capacity.Internal.Comparison.intrinsic_capacitary_potential_mass_transport_source hn p hp d q r b hq hr
  dsimp only at hpotFull
  rcases hpotFull with ⟨d', hrad, hbottom, htop, hheight, hset, hcylinder,
    hcontinuation, hpot, _⟩
  refine ⟨μu, hμuloc, hμureg, G, hG, hμurep, hμuUnique, hv, hsol,
    μv, hμvloc, hμvreg, Gc, hGc, hμvrep, hμvUnique, hmass, ?_,
    d', hrad, hbottom, htop, hheight, hset, hcylinder, hcontinuation, hpot⟩
  exact PParabolic.Capacity.Internal.Capacity.intrinsic_scaling_test_integrals_source p U u G q r b hq hr

end Wiener.Capacity
