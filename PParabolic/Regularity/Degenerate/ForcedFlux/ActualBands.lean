/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.LevelBand
public import PParabolic.Regularity.Degenerate.ForcedFlux.BandPowers
public import PParabolic.Regularity.Degenerate.ForcedFlux.BandIntegrability
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
/-- Literal level-set measure preservation under the actual-time inclusion. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_level_measure_eq {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (k : ℝ) :
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).real {y | k < w y} =
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).real {y | k < w (y.1,y.2.val)} := by
  rw [measureReal_def,← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).map_apply]
  rfl
/-- Actual band Holder consumes the source distributions with the exact low
and high powers. This analytic step keeps the SAME original gradient. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.actual_forced_level_bands {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (PParabolic.Space n)} (hbD : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv)
    (M H k : ℝ) (hM : 0 < M) (hH : 0 < H) (hk : 0 < k)
    (he : (∫ y, if A y-V y ≤ 2*k then ‖Gu y-Gv y‖^p.val else 0
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ (2:ℝ)^(p.val-2)*(2*k)*M)
    (hlow : (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).real {y | k < A y-V y} ≤ (T-b)*M/k)
    (hhigh : (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).real {y | k < A y-V y} ≤
      H*M^(1+p.val/(n:ℝ))*k^(-(p.val-1+p.val/(n:ℝ)))) :
    Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1))
      ((PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).restrict {y | k < A y-V y ∧ A y-V y ≤ 2*k}) ∧
    (∫ y in {y | k < A y-V y ∧ A y-V y ≤ 2*k}, ‖Gu y-Gv y‖^(p.val-1)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
      (2*(2:ℝ)^(p.val-2))^((p.val-1)/p.val)*M*(T-b)^(1/p.val)*k^((p.val-2)/p.val) ∧
    (∫ y in {y | k < A y-V y ∧ A y-V y ≤ 2*k}, ‖Gu y-Gv y‖^(p.val-1)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
      ((2*(2:ℝ)^(p.val-2))^((p.val-1)/p.val)*H^(1/p.val))*M^(1+1/(n:ℝ))*k^(-1/(n:ℝ)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  have hg := hu.gradient_memLp.sub hv.gradient_memLp
  have hi : Integrable (fun y => ‖Gu y-Gv y‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    simpa only [p.q_toReal,Pi.sub_apply] using hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hw := hu.value_memLp.aestronglyMeasurable.sub hv.value_memLp.aestronglyMeasurable
  have hE : 0 < (2:ℝ)^(p.val-2) := Real.rpow_pos_of_pos (by norm_num) _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  obtain ⟨hfi,hlo⟩ := PParabolic.Regularity.Internal.Necessity.level_band_flux_bound (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) p
    (fun y => A y-V y) hw (fun y => Gu y-Gv y) hi k _ _ he hlow
  have hhi := (PParabolic.Regularity.Internal.Necessity.level_band_flux_bound (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) p
    (fun y => A y-V y) hw (fun y => Gu y-Gv y) hi k _ _ he hhigh).2
  rw [PParabolic.Regularity.Internal.Necessity.forced_band_low_powers p.val _ (T-b) M k hp hE (sub_pos.mpr hbt) hM hk] at hlo
  rw [PParabolic.Regularity.Internal.Necessity.forced_band_high_powers (n:ℝ) p.val _ H M k hn0 hp hE hH hM hk] at hhi
  exact ⟨hfi,hlo,hhi⟩
end Wiener.Necessity
