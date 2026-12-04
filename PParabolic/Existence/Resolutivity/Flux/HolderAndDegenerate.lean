/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FluxStructure
public import PParabolic.Equation.Weak.Testing.MixedResidual
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.Equation.Operator.SharpCoercivity
public import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PParabolic.Existence.Resolutivity.Flux.Segment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
namespace Wiener.Resolutivity

private theorem norm_mul_abs_sub_clamp_le_norm_segment {n : ℕ}
    (y d : PParabolic.HilbertVec n) (hd : d ≠ 0) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let a := -inner ℝ y d / ‖d‖ ^ (2 : ℕ)
    ‖d‖ * |t - min 1 (max 0 a)| ≤ ‖y + t • d‖ := by
  dsimp only
  let a : ℝ := -inner ℝ y d / ‖d‖ ^ (2 : ℕ)
  let c : ℝ := min 1 (max 0 a)
  change ‖d‖ * |t - c| ≤ ‖y + t • d‖
  have ht' : 0 ≤ t ∧ t ≤ 1 := Set.mem_Icc.mp ht
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact le_min (by norm_num) (le_max_left 0 a)
  have hc1 : c ≤ 1 := by
    dsimp [c]
    exact min_le_left _ _
  have hdist : |t - c| ≤ |t - a| := by
    by_cases haNeg : a < 0
    · have hca : c = 0 := by
        dsimp [c]
        simp [max_eq_left (le_of_lt haNeg)]
      have hat : a ≤ t := (le_of_lt haNeg).trans ht'.1
      rw [hca]
      change |t - 0| ≤ |t - a|
      rw [sub_zero, abs_of_nonneg ht'.1, abs_of_nonneg (sub_nonneg.mpr hat)]
      linarith
    · by_cases haGt : 1 < a
      · have hca : c = 1 := by
          dsimp [c]
          rw [max_eq_right (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt haGt))]
          exact min_eq_left (le_of_lt haGt)
        have hta : t ≤ a := ht'.2.trans (le_of_lt haGt)
        rw [hca, abs_of_nonpos (sub_nonpos.mpr ht'.2),
          abs_of_nonpos (sub_nonpos.mpr hta)]
        linarith
      · have ha0 : 0 ≤ a := le_of_not_gt haNeg
        have ha1 : a ≤ 1 := le_of_not_gt haGt
        have hca : c = a := by
          dsimp [c]
          rw [max_eq_right ha0, min_eq_right ha1]
        rw [hca]
  have hdot : inner ℝ (y + t • d) d = ‖d‖ ^ 2 * (t - a) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [a]
    have hd2 : ‖d‖ ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    field_simp [hd2]
    ring
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hproj : ‖d‖ * |t - a| ≤ ‖y + t • d‖ := by
    apply le_of_mul_le_mul_right ?_ hdpos
    calc
      (‖d‖ * |t - a|) * ‖d‖ = |inner ℝ (y + t • d) d| := by
        rw [hdot, abs_mul, abs_of_nonneg (sq_nonneg ‖d‖)]
        ring
      _ ≤ ‖y + t • d‖ * ‖d‖ := abs_real_inner_le_norm _ _
  calc
    ‖d‖ * |t - c| ≤ ‖d‖ * |t - a| :=
      mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
    _ ≤ ‖y + t • d‖ := hproj

private theorem integral_abs_sub_rpow_unit (r : ℝ) (hr : 0 ≤ r)
    (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t : ℝ in 0..1, |t - a| ^ r) =
      (a ^ (r + 1) + (1 - a) ^ (r + 1)) / (r + 1) := by
  have ha0 : 0 ≤ a := (Set.mem_Icc.mp ha).1
  have ha1 : a ≤ 1 := (Set.mem_Icc.mp ha).2
  have hfcont : Continuous (fun t : ℝ => |t - a| ^ r) := by
    apply (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
    intro t
    exact Or.inr hr
  have hleft : (∫ t : ℝ in 0..a, |t - a| ^ r) = a ^ (r + 1) / (r + 1) := by
    calc
      (∫ t : ℝ in 0..a, |t - a| ^ r) = ∫ t : ℝ in 0..a, (a - t) ^ r := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) a := by
          simpa only [Set.uIcc_of_le ha0] using ht
        change |t - a| ^ r = (a - t) ^ r
        rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)]
        congr 1
        ring
      _ = ∫ t : ℝ in 0..a, t ^ r := by
        rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ r) a]
        simp only [sub_self, sub_zero]
      _ = (a ^ (r + 1) - (0 : ℝ) ^ (r + 1)) / (r + 1) :=
        integral_rpow (a := 0) (b := a) (r := r) (Or.inl (by linarith))
      _ = a ^ (r + 1) / (r + 1) := by
        rw [Real.zero_rpow (ne_of_gt (by linarith : 0 < r + 1))]
        ring
  have hright : (∫ t : ℝ in a..1, |t - a| ^ r) = (1 - a) ^ (r + 1) / (r + 1) := by
    calc
      (∫ t : ℝ in a..1, |t - a| ^ r) = ∫ t : ℝ in a..1, (t - a) ^ r := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc a 1 := by
          simpa only [Set.uIcc_of_le ha1] using ht
        change |t - a| ^ r = (t - a) ^ r
        rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]
      _ = ∫ t : ℝ in 0..1 - a, t ^ r := by
        rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ r) a]
        simp only [sub_self]
      _ = ((1 - a) ^ (r + 1) - (0 : ℝ) ^ (r + 1)) / (r + 1) :=
        integral_rpow (a := 0) (b := 1 - a) (r := r) (Or.inl (by linarith))
      _ = (1 - a) ^ (r + 1) / (r + 1) := by
        rw [Real.zero_rpow (ne_of_gt (by linarith : 0 < r + 1))]
        ring
  have hsplit : (∫ t : ℝ in 0..1, |t - a| ^ r) =
      (∫ t : ℝ in 0..a, |t - a| ^ r) + (∫ t : ℝ in a..1, |t - a| ^ r) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hfcont.intervalIntegrable 0 a) (hfcont.intervalIntegrable a 1)).symm
  rw [hsplit, hleft, hright]
  ring

/-- A dimension-independent coercivity bound for the `p`-flux when `p ≥ 2`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    : 0 < (2 : ℝ) ^ (2 - p.val) / (p.val - 1) ∧
      ∀ (n : ℕ) (x y : PParabolic.HilbertVec n),
        ((2 : ℝ) ^ (2 - p.val) / (p.val - 1)) * ‖x - y‖ ^ p.val ≤
          inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
  refine ⟨div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr p.one_lt), ?_⟩
  intro n x y
  by_cases hp2 : p.val = 2
  · have hf : PParabolic.Equation.pFlux (n := n) p = fun z => z :=
      funext (PParabolic.Existence.Internal.Replacement.pFlux_eq_of_val_two p hp2)
    rw [hf, hp2]
    norm_num [real_inner_self_eq_norm_sq]
  · have hpgt : 2 < p.val := lt_of_le_of_ne hp (Ne.symm hp2)
    by_cases hxy : x = y
    · subst y
      simp [Real.zero_rpow (ne_of_gt (lt_trans (by norm_num) p.one_lt))]
    · let d : PParabolic.HilbertVec n := x - y
      let r : ℝ := p.val - 2
      let α : ℝ := min 1 (max 0 (-inner ℝ y d / ‖d‖ ^ (2 : ℕ)))
      have hd : d ≠ 0 := by
        dsimp [d]
        exact sub_ne_zero.mpr hxy
      have hr : 0 < r := by dsimp [r]; linarith
      have hrel : r + 2 = p.val := by dsimp [r]; ring
      have hrel1 : r + 1 = p.val - 1 := by dsimp [r]; ring
      have hrel2 : -r = 2 - p.val := by dsimp [r]; ring
      have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · dsimp [α]
          exact le_min (by norm_num) (le_max_left 0 _)
        · dsimp [α]
          exact min_le_left _ _
      have hproj (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
          ‖d‖ * |t - α| ≤ ‖y + t • d‖ := by
        simpa [α] using norm_mul_abs_sub_clamp_le_norm_segment y d hd t ht
      have hconv := convexOn_rpow (p := r + 1) (by linarith : 1 ≤ r + 1)
      have hmid : (1 / 2 : ℝ) ^ (r + 1) ≤
          (α ^ (r + 1) + (1 - α) ^ (r + 1)) / 2 := by
        calc
          (1 / 2 : ℝ) ^ (r + 1) =
              ((1 / 2 : ℝ) * α + (1 / 2) * (1 - α)) ^ (r + 1) := by
            congr 1
            ring
          _ ≤ (1 / 2 : ℝ) * α ^ (r + 1) + (1 / 2) * (1 - α) ^ (r + 1) :=
            hconv.2 hα.1 (sub_nonneg.mpr hα.2) (by norm_num) (by norm_num) (by norm_num)
          _ = (α ^ (r + 1) + (1 - α) ^ (r + 1)) / 2 := by ring
      have hpowid : (2 : ℝ) * (1 / 2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (-r) := by
        calc
          (2 : ℝ) * (1 / 2 : ℝ) ^ (r + 1) =
              (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (-1 : ℝ)) ^ (r + 1) := by
            rw [Real.rpow_one]
            congr 1
            norm_num [Real.rpow_neg]
          _ = (2 : ℝ) ^ (1 + (-1) * (r + 1)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-1) (r + 1)]
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 ((-1) * (r + 1))]
          _ = (2 : ℝ) ^ (-r) := by
            congr 1
            ring
      have hsum : (2 : ℝ) ^ (-r) ≤ α ^ (r + 1) + (1 - α) ^ (r + 1) := by
        calc
          (2 : ℝ) ^ (-r) = 2 * (1 / 2 : ℝ) ^ (r + 1) := hpowid.symm
          _ ≤ 2 * ((α ^ (r + 1) + (1 - α) ^ (r + 1)) / 2) :=
            mul_le_mul_of_nonneg_left hmid (by norm_num)
          _ = _ := by ring
      have hden : 0 < r + 1 := by linarith
      have hmoment : (2 : ℝ) ^ (-r) / (r + 1) ≤
          ∫ t : ℝ in 0..1, |t - α| ^ r := by
        rw [integral_abs_sub_rpow_unit r hr.le α hα]
        exact (div_le_div_iff_of_pos_right hden).2 hsum
      have hseg := PParabolic.Existence.Internal.Resolutivity.pFlux_segment p hp y d
      rcases hseg with ⟨hweight, _, _, _, hKnonneg, _, hpair, hnorm⟩
      have hweightProj (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
          (‖d‖ * |t - α|) ^ r ≤ ‖y + t • d‖ ^ r := by
        have hpnt := Real.rpow_le_rpow (mul_nonneg (norm_nonneg d) (abs_nonneg _))
          (hproj t ht) hr.le
        simpa only [Real.mul_rpow (norm_nonneg d) (abs_nonneg _)] using hpnt
      have hprojcont : Continuous (fun t : ℝ => (‖d‖ * |t - α|) ^ r) := by
        apply (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).rpow_const
        intro t
        exact Or.inr hr.le
      have hprojint : IntervalIntegrable (fun t : ℝ => (‖d‖ * |t - α|) ^ r) MeasureTheory.volume 0 1 :=
        hprojcont.intervalIntegrable 0 1
      have hweightint : IntervalIntegrable (fun t : ℝ => ‖y + t • d‖ ^ r) MeasureTheory.volume 0 1 :=
        hweight.intervalIntegrable 0 1
      have hprojIntegral :
          (∫ t : ℝ in 0..1, (‖d‖ * |t - α|) ^ r) ≤
            ∫ t : ℝ in 0..1, ‖y + t • d‖ ^ r :=
        intervalIntegral.integral_mono_on (by norm_num) hprojint hweightint hweightProj
      have hfactorIntegral :
          (∫ t : ℝ in 0..1, (‖d‖ * |t - α|) ^ r) =
            ‖d‖ ^ r * (∫ t : ℝ in 0..1, |t - α| ^ r) := by
        calc
          (∫ t : ℝ in 0..1, (‖d‖ * |t - α|) ^ r) =
              ∫ t : ℝ in 0..1, ‖d‖ ^ r * |t - α| ^ r := by
            apply intervalIntegral.integral_congr
            intro t ht
            exact Real.mul_rpow (norm_nonneg d) (abs_nonneg _)
          _ = ‖d‖ ^ r * (∫ t : ℝ in 0..1, |t - α| ^ r) := by
            rw [← intervalIntegral.integral_const_mul]
      have hmomentScaled : ‖d‖ ^ r * ((2 : ℝ) ^ (-r) / (r + 1)) ≤
          ∫ t : ℝ in 0..1, ‖y + t • d‖ ^ r := by
        calc
          ‖d‖ ^ r * ((2 : ℝ) ^ (-r) / (r + 1)) ≤
              ∫ t : ℝ in 0..1, (‖d‖ * |t - α|) ^ r := by
            rw [hfactorIntegral]
            exact mul_le_mul_of_nonneg_left hmoment (Real.rpow_nonneg (norm_nonneg d) r)
          _ ≤ _ := hprojIntegral
      have hkernelIntegral : 0 ≤
          ∫ t : ℝ in 0..1,
            inner ℝ (PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d (y + t • d)) d := by
        apply intervalIntegral.integral_nonneg (by norm_num)
        intro t ht
        simpa only [PParabolic.Existence.Internal.Resolutivity.fluxSegmentK] using hKnonneg t
      have hpairX : inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) d =
          ‖d‖ ^ 2 * (∫ t : ℝ in 0..1, ‖y + t • d‖ ^ r) +
            (p.val - 2) * (∫ t : ℝ in 0..1,
              inner ℝ (PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d (y + t • d)) d) := by
        have hend : y + d = x := by dsimp [d]; abel
        simpa only [hend, r] using hpair
      have hpairLower :
          ‖d‖ ^ 2 * (‖d‖ ^ r * ((2 : ℝ) ^ (-r) / (r + 1))) ≤
            inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) d := by
        rw [hpairX]
        have hscalar : ‖d‖ ^ 2 * (‖d‖ ^ r * ((2 : ℝ) ^ (-r) / (r + 1))) ≤
            ‖d‖ ^ 2 * (∫ t : ℝ in 0..1, ‖y + t • d‖ ^ r) :=
          mul_le_mul_of_nonneg_left hmomentScaled (sq_nonneg ‖d‖)
        have hrem : 0 ≤ (p.val - 2) *
            (∫ t : ℝ in 0..1,
              inner ℝ (PParabolic.Existence.Internal.Resolutivity.fluxSegmentK p d (y + t • d)) d) :=
          mul_nonneg (sub_nonneg.mpr hp) hkernelIntegral
        exact le_trans hscalar (le_add_of_nonneg_right hrem)
      have hcoeffEq :
          ((2 : ℝ) ^ (2 - p.val) / (p.val - 1)) * ‖x - y‖ ^ p.val =
            ‖d‖ ^ 2 * (‖d‖ ^ r * ((2 : ℝ) ^ (-r) / (r + 1))) := by
        rw [show (2 : ℝ) - p.val = -r by dsimp [r]; ring,
          show p.val - 1 = r + 1 by dsimp [r]; ring,
          show ‖x - y‖ = ‖d‖ by rfl,
          show p.val = r + 2 by dsimp [r]; ring]
        rw [Real.rpow_add' (norm_nonneg d) (by linarith : r + 2 ≠ 0)]
        ring_nf
        exact congrArg
          (fun z : ℝ => (2 : ℝ) ^ (-r) * (1 + r)⁻¹ * ‖d‖ ^ r * z)
          (Real.rpow_natCast ‖d‖ 2)
      calc
        ((2 : ℝ) ^ (2 - p.val) / (p.val - 1)) * ‖x - y‖ ^ p.val =
            ‖d‖ ^ 2 * (‖d‖ ^ r * ((2 : ℝ) ^ (-r) / (r + 1))) := hcoeffEq
        _ ≤ inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) d := hpairLower
        _ = inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
          simp only [d]


private theorem pFlux_growth_max_ordered {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 ≤ p.val) (x y : PParabolic.HilbertVec n) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤
      (p.val - 1) * ‖x‖ ^ (p.val - 2) * ‖x - y‖ := by
  have hr : 0 ≤ p.val - 2 := sub_nonneg.mpr hp
  by_cases hy : y = 0
  · subst y
    rw [PParabolic.Equation.Internal.pFlux_zero, sub_zero, sub_zero, PParabolic.Equation.Internal.norm_pFlux]
    have he : ‖x‖ ^ (p.val - 1) = ‖x‖ ^ (p.val - 2) * ‖x‖ := by
      calc
        _ = ‖x‖ ^ ((p.val - 2) + 1) := by congr 1; ring
        _ = _ := by
          rw [Real.rpow_add' (norm_nonneg x) (by linarith only [hp]), Real.rpow_one]
    rw [he]
    have hC : 1 ≤ p.val - 1 := by linarith only [hp]
    calc
      _ ≤ (p.val - 1) * (‖x‖ ^ (p.val - 2) * ‖x‖) :=
        le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) hC
      _ = _ := (mul_assoc _ _ _).symm
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hpowers : ‖y‖ ^ (p.val - 2) ≤ ‖x‖ ^ (p.val - 2) :=
    Real.rpow_le_rpow (norm_nonneg _) hxy hr
  have hR : ‖x‖ ^ (p.val - 2) ≤ ‖x‖ ^ (p.val - 2) :=
    le_refl _
  have hscalar := PParabolic.Existence.Internal.Replacement.smaller_mul_rpow_sub_le hy0 hxy hr
  have hscalar' : (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) * ‖y‖ ≤
      (p.val - 2) * ‖x‖ ^ (p.val - 2) * ‖x - y‖ := by
    calc
      _ = ‖y‖ * (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) := mul_comm _ _
      _ ≤ (p.val - 2) * ‖x‖ ^ (p.val - 2) * (‖x‖ - ‖y‖) := hscalar
      _ ≤ (p.val - 2) * ‖x‖ ^ (p.val - 2) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (norm_sub_norm_le x y)
          (mul_nonneg hr (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR hr) (norm_nonneg _)
  have hsplit : PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y =
      ‖x‖ ^ (p.val - 2) • (x - y) +
        (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) • y := by
    simp only [PParabolic.Equation.pFlux, smul_sub, sub_smul]
    abel
  calc
    _ = ‖‖x‖ ^ (p.val - 2) • (x - y) +
        (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) • y‖ := congrArg norm hsplit
    _ ≤ ‖‖x‖ ^ (p.val - 2) • (x - y)‖ +
        ‖(‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) • y‖ := norm_add_le _ _
    _ = ‖x‖ ^ (p.val - 2) * ‖x - y‖ +
        (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (sub_nonneg.mpr hpowers)]
    _ ≤ ‖x‖ ^ (p.val - 2) * ‖x - y‖ +
        (p.val - 2) * ‖x‖ ^ (p.val - 2) * ‖x - y‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hR (norm_nonneg _)) hscalar'
    _ = _ := by ring


private theorem pFlux_growth_bounded {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (x y : PParabolic.HilbertVec n) (R : ℝ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤ (p.val - 1) * R ^ (p.val - 2) * ‖x - y‖ := by
  have hr : 0 ≤ p.val - 2 := sub_nonneg.mpr hp
  have hseg := PParabolic.Existence.Internal.Resolutivity.pFlux_segment p hp y (x - y)
  rcases hseg with ⟨hweight, _, _, _, _, _, _, hnorm⟩
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖y + t • (x - y)‖ ≤ R := by
    have ht' : 0 ≤ t ∧ t ≤ 1 := Set.mem_Icc.mp ht
    calc
      ‖y + t • (x - y)‖ = ‖(1 - t) • y + t • x‖ := by
        congr 1
        module
      _ ≤ ‖(1 - t) • y‖ + ‖t • x‖ := norm_add_le _ _
      _ = (1 - t) * ‖y‖ + t * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht'.2), abs_of_nonneg ht'.1]
      _ ≤ (1 - t) * R + t * R := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht'.2))
          (mul_le_mul_of_nonneg_left hx ht'.1)
      _ = R := by ring
  have hweightBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖y + t • (x - y)‖ ^ (p.val - 2) ≤ R ^ (p.val - 2) := by
    exact Real.rpow_le_rpow (norm_nonneg _) (hbound t ht) hr
  have hweightInt : IntervalIntegrable (fun t : ℝ => ‖y + t • (x - y)‖ ^ (p.val - 2)) MeasureTheory.volume 0 1 :=
    hweight.intervalIntegrable 0 1
  have hconstInt : IntervalIntegrable (fun _ : ℝ => R ^ (p.val - 2)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint : (∫ t : ℝ in 0..1, ‖y + t • (x - y)‖ ^ (p.val - 2)) ≤ R ^ (p.val - 2) := by
    calc
      (∫ t : ℝ in 0..1, ‖y + t • (x - y)‖ ^ (p.val - 2)) ≤
          ∫ t : ℝ in 0..1, R ^ (p.val - 2) :=
        intervalIntegral.integral_mono_on (by norm_num) hweightInt hconstInt hweightBound
      _ = R ^ (p.val - 2) := by simp
  have hendpoint : y + (x - y) = x := by abel
  have hnormX : ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤
      (p.val - 1) * ‖x - y‖ *
        (∫ t : ℝ in 0..1, ‖y + t • (x - y)‖ ^ (p.val - 2)) := by
    simpa only [hendpoint] using hnorm
  calc
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤
        (p.val - 1) * ‖x - y‖ *
          (∫ t : ℝ in 0..1, ‖y + t • (x - y)‖ ^ (p.val - 2)) := hnormX
    _ ≤ (p.val - 1) * ‖x - y‖ * R ^ (p.val - 2) :=
      mul_le_mul_of_nonneg_left hint
        (mul_nonneg (sub_nonneg.mpr (by linarith only [hp])) (norm_nonneg _))
    _ = (p.val - 1) * R ^ (p.val - 2) * ‖x - y‖ := by ring


/-- Growth of the shifted `p`-flux with the stated constant. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.pFlux_shifted_growth {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (a ξ : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p (a + ξ) - PParabolic.Equation.pFlux p a‖ ≤
      (p.val - 1) * ‖ξ‖ * (‖a‖ + ‖ξ‖) ^ (p.val - 2) := by
  have h := Wiener.Resolutivity.pFlux_growth_bounded p hp (a + ξ) a (‖a‖ + ‖ξ‖)
    (norm_add_le _ _) (le_add_of_nonneg_right (norm_nonneg ξ))
  simpa only [add_sub_cancel_left, mul_comm, mul_left_comm, mul_assoc] using h

/-- The `p`-flux difference caused by changing the background has the stated bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.pFlux_background_difference {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (a b ξ : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p (a + ξ) + PParabolic.Equation.pFlux p a‖ ≤
      (2 * (p.val - 1)) * ‖b - a‖ * (‖a‖ + ‖b‖ + ‖ξ‖) ^ (p.val - 2) := by
  let R := ‖a‖ + ‖b‖ + ‖ξ‖
  have ha : ‖a‖ ≤ R := by dsimp [R]; have := norm_nonneg b; have := norm_nonneg ξ; linarith
  have hb : ‖b‖ ≤ R := by dsimp [R]; have := norm_nonneg a; have := norm_nonneg ξ; linarith
  have hax : ‖a + ξ‖ ≤ R := (norm_add_le _ _).trans (by dsimp [R]; have := norm_nonneg b; linarith)
  have hbx : ‖b + ξ‖ ≤ R := (norm_add_le _ _).trans (by dsimp [R]; have := norm_nonneg a; linarith)
  have h1 := Wiener.Resolutivity.pFlux_growth_bounded p hp (b + ξ) (a + ξ) R hbx hax
  have h2 := Wiener.Resolutivity.pFlux_growth_bounded p hp b a R hb ha
  have he : b + ξ - (a + ξ) = b - a := by abel
  rw [he] at h1
  calc
    _ = ‖(PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p (a + ξ)) - (PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p a)‖ := by congr 1; abel
    _ ≤ ‖PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p (a + ξ)‖ + ‖PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p a‖ := norm_sub_le _ _
    _ ≤ _ := by dsimp [R] at *; nlinarith only [h1, h2]

/-- The difference of two shifted `p`-flux increments has the stated bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.pFlux_increment_difference {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (a b ξ : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b - PParabolic.Equation.pFlux p (a + ξ) + PParabolic.Equation.pFlux p a‖ ≤
      (2 * (p.val - 1)) * ‖ξ‖ * (‖a‖ + ‖b‖ + ‖ξ‖) ^ (p.val - 2) := by
  let R := ‖a‖ + ‖b‖ + ‖ξ‖
  have ha : ‖a‖ ≤ R := by dsimp [R]; have := norm_nonneg b; have := norm_nonneg ξ; linarith
  have hb : ‖b‖ ≤ R := by dsimp [R]; have := norm_nonneg a; have := norm_nonneg ξ; linarith
  have hax : ‖a + ξ‖ ≤ R := (norm_add_le _ _).trans (by dsimp [R]; have := norm_nonneg b; linarith)
  have hbx : ‖b + ξ‖ ≤ R := (norm_add_le _ _).trans (by dsimp [R]; have := norm_nonneg a; linarith)
  have h1 := Wiener.Resolutivity.pFlux_growth_bounded p hp (b + ξ) b R hbx hb
  have h2 := Wiener.Resolutivity.pFlux_growth_bounded p hp (a + ξ) a R hax ha
  simp only [add_sub_cancel_left] at h1 h2
  calc
    _ = ‖(PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b) - (PParabolic.Equation.pFlux p (a + ξ) - PParabolic.Equation.pFlux p a)‖ := by congr 1; abel
    _ ≤ ‖PParabolic.Equation.pFlux p (b + ξ) - PParabolic.Equation.pFlux p b‖ + ‖PParabolic.Equation.pFlux p (a + ξ) - PParabolic.Equation.pFlux p a‖ := norm_sub_le _ _
    _ ≤ _ := by dsimp [R] at *; nlinarith only [h1, h2]

end Wiener.Resolutivity
