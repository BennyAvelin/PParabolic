/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HPath
end Wiener.Evolution.HPath
namespace Wiener.Evolution.IsEvolutionSolution
end Wiener.Evolution.IsEvolutionSolution


/-! Original-class interval comparison ingredients.
The spatial tests are constructed internally, and the order adapters keep
both closed endpoints and completed-measurable joint representatives.
The full temporal positive-part identity is not imported or assumed here;
there is no claim of complete evolution interval invariance yet.
-/

public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
  {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}

/-- A zero spatial measure makes every closed-time interval assertion vacuous,
including negative ceilings and arbitrary original H classes. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.HPath.interval_of_measure_eq_zero (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (a : ℝ)
    (hD : PParabolic.FunctionSpaces.spatialMeasure D = 0) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a := by
  intro t
  have hbot : ae (PParabolic.FunctionSpaces.spatialMeasure D) = ⊥ := by rw [hD, ae_zero]
  change {x | 0 ≤ u t x ∧ u t x ≤ a} ∈ ae (PParabolic.FunctionSpaces.spatialMeasure D)
  rw [hbot]
  exact Filter.mem_bot

/-- Source interval order on almost every interior slice extends to both
closed endpoints by H continuity. The ceiling remains an arbitrary real. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.HPath.interval_of_ae (hbt : b < T) (hb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (a : ℝ)
    (horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ u.interior t x ∧ u.interior t x ≤ a) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let ceiling : PParabolic.FunctionSpaces.ValueLp D := Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) a
  have hceiling : (ceiling : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => a) :=
    Lp.coeFn_const 2 (PParabolic.FunctionSpaces.spatialMeasure D) a
  have hlo : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ u.interior t x := by
    filter_upwards [horder] with t ht
    filter_upwards [ht, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
    simpa only [hz] using hx.1
  have hhi : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u.interior t x ≤ ceiling x := by
    filter_upwards [horder] with t ht
    filter_upwards [ht, hceiling] with x hx hc
    simpa only [hc] using hx.2
  have hloClosed := PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hbt
    (fun _ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => (0 : PParabolic.FunctionSpaces.ValueLp D)) u continuous_const u.continuous hlo
  have hhiClosed := PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hbt
    u (fun _ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => ceiling) u.continuous continuous_const hhi
  intro t
  filter_upwards [hloClosed t, hhiClosed t, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D), hceiling]
    with x hl hh hz hc
  change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
  exact ⟨hz ▸ hl, hc ▸ hh⟩

/-- For any jointly AE strongly measurable representative of the original H
path, slice order implies product-AE order. A measurable modification and
Fubini justify the reverse product passage for the completed predicate. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices (hb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (a : ℝ) {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ))
    (horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ u.interior t x ∧ u.interior t x ≤ a) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ U y ∧ U y ≤ a := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let V := hU.mk U
  have hUV : U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] V := hU.ae_eq_mk
  have hsections := ae_ae_of_ae_prod
    ((measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hUV)
  have hV : Measurable (fun y : PParabolic.FunctionSpaces.Evolution.Time b T × PParabolic.Space n => V (y.2, y.1)) :=
    hU.stronglyMeasurable_mk.measurable.comp measurable_swap
  have hpred : MeasurableSet {y : PParabolic.FunctionSpaces.Evolution.Time b T × PParabolic.Space n |
      0 ≤ V (y.2, y.1) ∧ V (y.2, y.1) ≤ a} :=
    (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ V (x, t) ∧ V (x, t) ≤ a := by
    filter_upwards [hsections, hshare, horder] with t ht hs ho
    filter_upwards [ht, hs, ho] with x hx hsx hox
    change U (x, t) = V (x, t) at hx
    rw [← hx, hsx]
    exact hox
  have hp := (ae_prod_iff_ae_ae hpred).mpr htime
  have hs := (measurePreserving_swap (μ := PParabolic.FunctionSpaces.spatialMeasure D) (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).quasiMeasurePreserving.ae hp
  filter_upwards [hUV, hs] with y hy hiy
  rw [hy]
  exact hiy

/-- A source interval bound on the actual cylinder forces a nonnegative
ceiling unless the spatial measure is zero. Positive time length is used
explicitly, so a negative ceiling is retained on null spatial domains. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.nonneg_bound_or_spatialMeasure_eq_zero_of_spaceTime
    (hbt : b < T) (hb : Bornology.IsBounded D)
    {ψ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {a : ℝ}
    (hψ : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ ψ y ∧ ψ y ≤ a) :
    0 ≤ a ∨ PParabolic.FunctionSpaces.spatialMeasure D = 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  rcases PParabolic.Equation.Internal.Evolution.nonneg_bound_or_measure_eq_zero hψ with ha | hz
  · exact Or.inl ha
  · right
    have ht : PParabolic.FunctionSpaces.Evolution.timeMeasure b T univ ≠ 0 := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hbt)
    have hp : PParabolic.FunctionSpaces.spatialMeasure D univ * PParabolic.FunctionSpaces.Evolution.timeMeasure b T univ = 0 := by
      rw [← Measure.prod_prod, univ_prod_univ]
      change PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T univ = 0
      rw [hz]
      rfl
    exact measure_univ_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right ht)

/-- Unpack an original solution and construct both Bochner tests and their
dissipative pairings. The nonnegative threshold is internal: arbitrary source
initial interval data either justify it or force zero spatial measure.
This is a spatial testing stage, not the missing temporal comparison. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.exists_interval_tests
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 g u)
    {a : ℝ} (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a)
    (hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ g y.1 y.2 0)
    (hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, g y.1 y.2 a ≤ 0) :
    PParabolic.FunctionSpaces.spatialMeasure D = 0 ∨
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      ∃ threshold : PParabolic.FunctionSpaces.ValueLp D,
      ∃ upper lower : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d ∧
        MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (threshold : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => a) ∧
        MemLp upper p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp lower p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        Integrable (fun t => d t (upper t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        Integrable (fun t => (-d t) (lower t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (upper t)) hp) = Lp.posPart (u.interior t - threshold) ∧
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (lower t)) hp) = Lp.posPart (-u.interior t) ∧
          d t (upper t) ≤ 0 ∧ (-d t) (lower t) ≤ 0 := by
  rcases PParabolic.Equation.Internal.Evolution.nonneg_bound_or_measure_eq_zero hi with ha | hzero
  · right
    obtain ⟨_, z, d, hw⟩ := h
    obtain ⟨threshold, upper, hc, hu, hui, hufull⟩ :=
      hw.exists_upper_truncation_dissipative hp hg ha hga
    obtain ⟨lower, hl, hli, hlfull⟩ := hw.exists_lower_truncation_dissipative hp hg hg0
    refine ⟨d, threshold, upper, lower, hw.2.2.2.1, hw.2.1, hc, hu, hl, hui, hli, ?_⟩
    filter_upwards [hufull, hlfull] with t hut hlt
    exact ⟨hut.1, hlt.1, hut.2.2.2.2.2.2, hlt.2⟩
  · exact Or.inl hzero

end Wiener.Evolution
