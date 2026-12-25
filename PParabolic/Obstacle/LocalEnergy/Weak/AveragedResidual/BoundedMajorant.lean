/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn


/-! The bounded-majorant reduction for the weak temporal energy inequality.
The ceiling is the original obstacle ceiling. It adds no premise to the
source comparison class and preserves the full raw energy class. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak

/-- Assuming `hv` has global cylinder energy, upper truncation preserves that
energy, including the strict-sublevel gradient. This complements the local
Raw rule. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.min_const
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) (a : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun z => min (v z) a)
      (fun z => if v z < a then G z else 0) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hm : AEStronglyMeasurable (fun z => min (v z) a) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (LipschitzWith.id.min_const a).continuous.comp_aestronglyMeasurable hv.value_memLp.aestronglyMeasurable
  have hvp : MemLp (fun z => min (v z) a) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    apply ((hv.value_memLp.norm).add (memLp_const |a|)).mono' hm
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    rcases le_total (v z) a with hz | hz
    · rw [min_eq_left hz]
      exact le_add_of_nonneg_right (abs_nonneg a)
    · rw [min_eq_right hz]
      exact le_add_of_nonneg_left (norm_nonneg (v z))
  have hs : NullMeasurableSet {z | v z < a} (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    nullMeasurableSet_lt hv.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hgp : MemLp (fun z => if v z < a then G z else 0) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    apply hv.gradient_memLp.norm.mono' (hv.gradient_memLp.aestronglyMeasurable.indicator₀ hs)
    filter_upwards [] with z
    change ‖if v z < a then G z else 0‖ ≤ ‖G z‖
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (G z)
  refine ⟨hvp,hgp,?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hv.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hv.gradient_memLp,hv.weakGradient] with t hvt hgt hwt
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => v (x,t)
      grad := fun x i => G (x,t) i
      memLp := hvt
      gradMemLp := fun i => hgt.eval_piLp i
      hasWeakGradient := hwt }
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.Equation.Internal.LocalEnergy.Weak.min_const_weakGradient p D hD hb w a)) EventuallyEq.rfl)
  intro i
  filter_upwards [] with x
  split_ifs <;> rfl

end Wiener.LocalEnergy.Weak
namespace Wiener.Evolution.Penalty

/-- The upper truncation remains in exactly the original comparison
class and has the exact source ceiling, on the same cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.weakMajorant_bounded_majorant
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (b T a : ℝ) (ha : 0 ≤ a)
    (ψ v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G)
    (hψa : ∀ z, ψ z ≤ a)
    (hvb : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T),
      0 ≤ v z ∧ ψ z ≤ v z) :
    PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T)
      (fun z => min (v z) a) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun z => min (v z) a)
      (fun z => if v z < a then G z else 0) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T),
      0 ≤ min (v z) a ∧ min (v z) a ≤ a ∧ ψ z ≤ min (v z) a) := by
  obtain ⟨H,hH⟩ := PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw hv
  refine ⟨(PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hH.min_const (hD.prod isOpen_Ioo) a))),
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.min_const (hv := hE) hD hb a),?_⟩
  filter_upwards [hvb] with z hz
  exact ⟨le_min hz.1 ha,min_le_right _ _,le_min hz.2 (hψa z)⟩

/-- The cap is invisible to the literal positive difference below the ceiling. -/
private theorem positivePart_sub_min_ceiling (u v a : ℝ) (hu : u ≤ a) :
    max (u-min v a) 0 = max (u-v) 0 := by
  rcases le_total v a with hv | hv
  · rw [min_eq_left hv]
  · rw [min_eq_right hv,max_eq_right (sub_nonpos.mpr hu),
      max_eq_right (sub_nonpos.mpr (hu.trans hv))]

/-- On the positive difference, the capped gradient is exactly the original
one; at the ceiling the positive test vanishes, so no level-set exception is needed. -/
private theorem positiveDifference_gradient_min_ceiling
    {n : ℕ} (u v a : ℝ) (G H : PParabolic.HilbertVec n) (hu : u ≤ a) :
    (if 0 < u-min v a then G-(if v < a then H else 0) else 0) =
      (if 0 < u-v then G-H else 0) := by
  by_cases hv : v < a
  · rw [min_eq_left hv.le,if_pos hv]
  · have hav : a ≤ v := le_of_not_gt hv
    rw [min_eq_right hav,if_neg hv,if_neg (not_lt_of_ge (sub_nonpos.mpr hu)),
      if_neg (not_lt_of_ge (sub_nonpos.mpr (hu.trans hav)))]

/-- The complete physical dissipation density is preserved by the cap. -/
private theorem positiveDifference_flux_min_ceiling
    {n : ℕ} (p : PParabolic.Exponent) (u v a : ℝ) (G H : PParabolic.HilbertVec n) (hu : u ≤ a) :
    inner ℝ (PParabolic.Equation.pFlux p G-PParabolic.Equation.pFlux p (if v < a then H else 0))
      (if 0 < u-min v a then G-(if v < a then H else 0) else 0) =
    inner ℝ (PParabolic.Equation.pFlux p G-PParabolic.Equation.pFlux p H) (if 0 < u-v then G-H else 0) := by
  by_cases hv : v < a
  · rw [min_eq_left hv.le,if_pos hv]
  · have hav : a ≤ v := le_of_not_gt hv
    rw [min_eq_right hav,if_neg hv,if_neg (not_lt_of_ge (sub_nonpos.mpr hu)),
      if_neg (not_lt_of_ge (sub_nonpos.mpr (hu.trans hav))),inner_zero_right,inner_zero_right]

/-- The actual source penalty solution has the original obstacle ceiling at
all closed times, at the full source exponent range. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_source_interval
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T a : ℝ) (hbt : b < T)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a := by
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) N a ha ψ hψ hbψ
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl,ha⟩
  apply hu.interval_invariant hp hbt hg hi
  · exact Eventually.of_forall fun y => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  · apply Eventually.of_forall
    intro y
    change (N : ℝ)*max (ψ (y.1,y.2.val)-max a 0) 0 ≤ 0
    rw [max_eq_left ha,max_eq_right (sub_nonpos.mpr (hbψ _).2),mul_zero]


/-- Closed-time source interval bounds hold for the same supplied physical
representative on the completed raw cylinder. -/
private theorem penalty_solution_source_interval_joint
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T a : ℝ) (hbt : b < T)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, w (x,t.val) = u t x) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ w z ∧ w z ≤ a := by
  have he : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := Measure.prod_restrict D (Ioo b T)
  have hm : AEStronglyMeasurable w
      (Measure.map (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := b) (T := T)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,he]
    exact hw
  have ht := (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp hm
  have hr := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices hb u a ht
    (Eventually.of_forall fun t : PParabolic.FunctionSpaces.Evolution.Time b T => hrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (Eventually.of_forall fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_source_interval hn p D ho hb hp b T a hbt ha ψ hψ hbψ N u hu (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  rw [← he]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hr

/-- All bounded-majorant and original positive-difference data are produced
from the original penalty solution and comparison class, on the same domain. -/
private theorem penalty_bounded_majorant_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T a : ℝ) (hbt : b < T)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (w v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, w (x,t.val) = u t x)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hvb : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z ∧ ψ z ≤ v z) :
    let vb := fun z => min (v z) a
    let Gb := fun z => if v z < a then Gv z else 0
    PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) vb ∧
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T vb Gb ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T),
      0 ≤ w z ∧ w z ≤ a ∧ 0 ≤ vb z ∧ vb z ≤ a ∧ ψ z ≤ vb z ∧
      max (w z-vb z) 0 = max (w z-v z) 0 ∧
      inner ℝ (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gb z))
        (if 0 < w z-vb z then Gu z-Gb z else 0) =
      inner ℝ (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z))
        (if 0 < w z-v z then Gu z-Gv z else 0)) := by
  dsimp only
  obtain ⟨hbs,hbe,hbr⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.weakMajorant_bounded_majorant p ho hb b T a ha ψ v Gv
    hv hE (fun z => (hbψ z).2) hvb
  have hwr := penalty_solution_source_interval_joint hn p D ho hb hp b T a hbt
    ha ψ hψ hbψ N u hu w hw hrep
  refine ⟨hbs,hbe,?_⟩
  filter_upwards [hwr,hbr] with z hz hbz
  exact ⟨hz.1,hz.2,hbz.1,hbz.2.1,hbz.2.2,
    positivePart_sub_min_ceiling (w z) (v z) a hz.2,
    positiveDifference_flux_min_ceiling p (w z) (v z) a (Gu z) (Gv z) hz.2⟩

end Wiener.Evolution.Penalty
