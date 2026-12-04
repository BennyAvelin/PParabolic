/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Series.DyadicRadius
public import PParabolic.Elliptic.Capacity.ComplementBall
public import PParabolic.Elliptic.Capacity.SmoothTestEnergy
public import PParabolic.Elliptic.WienerDensity
public import PParabolic.GeneralReference.EllipticCapacity
import PParabolic.GeneralReference.Capacity.EllipticCapacityLtTop
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Real

/-! Uniform bounds and a capacity formula for stationary elliptic Wiener density. -/

@[expose] public section



set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace PParabolic.Elliptic

/-- (manuscript, `sec:g-rough-sec`). On the fixed dyadic sequence, the
elliptic Wiener density is the normalized homogeneous capacity of `H_D(R_k)`;
it is nonnegative and the capacity is finite for every index, including zero. -/
theorem wiener_density_eq_capacity_and_nonneg {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) :
    ∀ k : ℕ,
      PParabolic.Elliptic.wienerDensity p hp D hD k =
          ((PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ
              (PParabolic.Elliptic.closedComplementBall D (PParabolic.Analysis.dyadicRadius k))
              (PParabolic.Elliptic.closed_complement_ball_properties D hD (PParabolic.Analysis.dyadicRadius k)
                ((PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k)).1
              (subset_univ (PParabolic.Elliptic.closedComplementBall D (PParabolic.Analysis.dyadicRadius k)))).toReal /
            PParabolic.Analysis.dyadicRadius k ^ ((n : ℝ) - p.val)) ^
              (1 / (p.val - 1)) ∧
        0 ≤ PParabolic.Elliptic.wienerDensity p hp D hD k ∧
        PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ
          (PParabolic.Elliptic.closedComplementBall D (PParabolic.Analysis.dyadicRadius k))
          (PParabolic.Elliptic.closed_complement_ball_properties D hD (PParabolic.Analysis.dyadicRadius k)
            ((PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k)).1
          (subset_univ (PParabolic.Elliptic.closedComplementBall D (PParabolic.Analysis.dyadicRadius k))) < ⊤ := by
  intro k
  let R : ℝ := PParabolic.Analysis.dyadicRadius k
  let H : Set (PParabolic.Space n) := PParabolic.Elliptic.closedComplementBall D R
  have hR : 0 < R := (PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k
  have hH : IsCompact H := (PParabolic.Elliptic.closed_complement_ball_properties D hD R hR).1
  have hHG : H ⊆ Set.univ := subset_univ H
  let cap : ℝ≥0∞ :=
    PParabolic.GeneralReference.ellipticCapacity p hp univ isOpen_univ H hH hHG
  have hcap_finite : cap < ⊤ := by
    dsimp [cap]
    exact PParabolic.GeneralReference.ellipticCapacity_lt_top p hp univ
      isOpen_univ H hH hHG
  have hformula : PParabolic.Elliptic.wienerDensity p hp D hD k =
      (cap.toReal / R ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) := by
    dsimp [cap, H, R, PParabolic.Elliptic.closedComplementBall, PParabolic.Analysis.dyadicRadius]
    rfl
  have hnonneg : 0 ≤ (cap.toReal / R ^ ((n : ℝ) - p.val)) ^
      (1 / (p.val - 1)) := by
    apply Real.rpow_nonneg
    exact div_nonneg ENNReal.toReal_nonneg
      (Real.rpow_pos_of_pos hR _).le
  refine ⟨?_, ?_, ?_⟩
  · simpa only [R, H, cap] using hformula
  · rw [hformula]
    exact hnonneg
  · simpa only [R, H, cap] using hcap_finite

open MeasureTheory
open scoped ContDiff

/-- (manuscript, `sec:g-rough-sec`): The single uniform bound defined by the
energy of the fixed unit cutoff. -/
def wienerDensityCutoffBound (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  max 1 (PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n) ^ (1 / (p.val - 1)))

private theorem density_bound_at {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (_hpN : p.val < n)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (k : ℕ) :
    PParabolic.Elliptic.wienerDensity p hp D hD k ≤ wienerDensityCutoffBound n p := by
  let R : ℝ := PParabolic.Analysis.dyadicRadius k
  let H : Set (PParabolic.Space n) := PParabolic.Elliptic.closedComplementBall D R
  let χR : PParabolic.Space n → ℝ := PParabolic.Analysis.Internal.scaledBallCutoff (n := n) R
  have hR : 0 < R := by
    dsimp [R]
    exact (PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k
  let cap : ℝ≥0∞ :=
    PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ H
      (PParabolic.Elliptic.closed_complement_ball_properties D hD R hR).1
      (subset_univ H)
  have hRpow : 0 < R ^ ((n : ℝ) - p.val) := Real.rpow_pos_of_pos hR _
  have hball : H ⊆ {x | PParabolic.spatialLength x ≤ R} := by
    exact (PParabolic.Elliptic.closed_complement_ball_properties D hD R hR).2.1
  obtain ⟨_, _, hcutoff⟩ := PParabolic.Analysis.Internal.scaled_ball_cutoff_spec (n := n)
  rcases hcutoff R hR with ⟨hsmooth, hcompact, _, _, hone, _, _⟩
  have hunit := PParabolic.Analysis.Internal.unit_ball_cutoff_spec n
  have henergy := PParabolic.GeneralReference.smooth_spatial_energy_lt_top_and_of_real_eq p (PParabolic.Analysis.Internal.unitBallCutoff n)
    hunit.1 hunit.2.1
  have hcap_test : cap ≤ PParabolic.GeneralReference.smoothSpatialEnergyENNReal p χR := by
    have htest : cap ≤ ∫⁻ x in (Set.univ : Set (PParabolic.Space n)),
        ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient χR x‖ ^ p.val
        ∂volume := by
      change
        (⨅ φ : {f : PParabolic.Space n → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ (Set.univ : Set (PParabolic.Space n)) ∧
          ∀ x ∈ H, 1 ≤ f x},
        ∫⁻ x in (Set.univ : Set (PParabolic.Space n)),
          ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ.val x‖ ^ p.val
          ∂volume) ≤ _
      exact iInf_le _
        (⟨χR, hsmooth, hcompact, subset_univ _, fun x hx => by
          dsimp [χR]
          rw [hone x (hball hx)]⟩ : {f : PParabolic.Space n → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ (Set.univ : Set (PParabolic.Space n)) ∧
            ∀ x ∈ H, 1 ≤ f x})
    simpa only [PParabolic.GeneralReference.smoothSpatialEnergyENNReal, Measure.restrict_univ] using htest
  have hcap_le : cap ≤ ENNReal.ofReal
      (R ^ ((n : ℝ) - p.val) * PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n)) := by
    calc
      cap ≤ PParabolic.GeneralReference.smoothSpatialEnergyENNReal p χR := hcap_test
      _ = ENNReal.ofReal (R ^ ((n : ℝ) - p.val)) *
          PParabolic.GeneralReference.smoothSpatialEnergyENNReal p (PParabolic.Analysis.Internal.unitBallCutoff n) := by
            exact (PParabolic.GeneralReference.scaled_cutoff_energy_eq p hR).1
      _ = ENNReal.ofReal
          (R ^ ((n : ℝ) - p.val) * PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n)) := by
            rw [← henergy.2.2,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  have hcap_real : cap.toReal ≤
      R ^ ((n : ℝ) - p.val) * PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n) := by
    calc
      cap.toReal ≤ (ENNReal.ofReal
          (R ^ ((n : ℝ) - p.val) * PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap_le
      _ = R ^ ((n : ℝ) - p.val) * PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n) :=
        ENNReal.toReal_ofReal (mul_nonneg hRpow.le henergy.2.1)
  have hratio : cap.toReal / R ^ ((n : ℝ) - p.val) ≤
      PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n) :=
    (div_le_iff₀ hRpow).2 (hcap_real.trans_eq (mul_comm _ _))
  have hexp : 0 < 1 / (p.val - 1) := by
    apply one_div_pos.mpr
    linarith
  have hpow : (cap.toReal / R ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) ≤
      PParabolic.GeneralReference.smoothSpatialEnergy p (PParabolic.Analysis.Internal.unitBallCutoff n) ^ (1 / (p.val - 1)) := by
    apply Real.rpow_le_rpow
    · exact div_nonneg ENNReal.toReal_nonneg hRpow.le
    · exact hratio
    · exact hexp.le
  have hformula := (wiener_density_eq_capacity_and_nonneg p hp D hD k).1
  have hformula' : PParabolic.Elliptic.wienerDensity p hp D hD k =
      (cap.toReal / R ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) := by
    simpa only [R, H, cap] using hformula
  rw [hformula']
  exact hpow.trans (le_max_right 1 _)

/-- One positive bound works for every open set and every index; see
(manuscript, `sec:g-rough-sec`). -/
theorem wiener_density_le_cutoff_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpN : p.val < n) :
    0 < wienerDensityCutoffBound n p ∧
      ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (k : ℕ),
        0 ≤ PParabolic.Elliptic.wienerDensity p hp D hD k ∧
          PParabolic.Elliptic.wienerDensity p hp D hD k ≤ wienerDensityCutoffBound n p := by
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro D hD k
  refine ⟨(wiener_density_eq_capacity_and_nonneg p hp D hD k).2.1,
    density_bound_at hn p hp hpN D hD k⟩

end PParabolic.Elliptic

end



