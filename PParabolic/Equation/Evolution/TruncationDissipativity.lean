/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
public import PParabolic.Equation.Evolution.MonotonicityPairings
public import PParabolic.Equation.Evolution.ClippedReactionSigns
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HasDistributionalTimeDerivative
end Wiener.Evolution.HasDistributionalTimeDerivative
namespace Wiener.Evolution.IsEvolutionSolution
end Wiener.Evolution.IsEvolutionSolution
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness


/-! Spatial positive-part testing in the original evolution class.
truncations and dissipative pairings, without a temporal chain assumption.
No closed-time interval invariance is asserted in this module.
-/

public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
  {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}

/-- Antitonicity controls the complete upper tail on the same spatial set.
There is no scalar-dependent exceptional set.
-/
private theorem reaction_mul_positivePart_nonpos {f : ℝ → ℝ} (hf : Antitone f)
    {a : ℝ} (ha : f a ≤ 0) (s : ℝ) : f s * max (s - a) 0 ≤ 0 := by
  by_cases hs : s ≤ a
  · rw [max_eq_right (sub_nonpos.mpr hs), mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg ((hf (le_of_not_ge hs)).trans ha)
      (le_max_right _ _)

/-- The physical flux paired with the strict-superlevel gradient is exactly
its nonnegative norm power, including zero vectors and every source p>1.
-/
private theorem pFlux_inner_levelGradient (p : PParabolic.Exponent) (a s : ℝ) (v : PParabolic.HilbertVec n) :
    inner ℝ (PParabolic.Equation.pFlux p v) (if a < s then v else 0) =
      if a < s then ‖v‖ ^ p.val else 0 := by
  split_ifs
  · rw [real_inner_comm, PParabolic.Equation.Internal.inner_self_pFlux]
  · exact inner_zero_right _

/-- Construct the actual original-V positive part before testing the PDE.
The source equation is used on its single all-V time set. Spatial reaction
and flux integrability and time integrability of the genuine dual pairing
are conclusions. Only the positive part, never the shifted V precursor,
is required to have zero trace.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.exists_upper_truncation_dissipative
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d)
    {a : ℝ} (ha : 0 ≤ a)
    (hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, g y.1 y.2 a ≤ 0) :
    ∃ threshold : PParabolic.FunctionSpaces.ValueLp D, ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (threshold : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => a) ∧
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart (u.interior t - threshold) ∧
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient a ((z t).scalarLp : PParabolic.Space n → ℝ)
            ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) ∧
        Integrable (fun x => if a < u.interior t x then
          ‖(z t).gradientLp x‖ ^ p.val else 0) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        Integrable (fun x => g x t (u.interior t x) *
          max (u.interior t x - a) 0) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          (∫ x, if a < u.interior t x then ‖(z t).gradientLp x‖ ^ p.val else 0
            ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
        d t (w t) +
          (∫ x, if a < u.interior t x then ‖(z t).gradientLp x‖ ^ p.val else 0
            ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          (∫ x, g x t (u.interior t x) * max (u.interior t x - a) 0
            ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
        d t (w t) ≤ 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨threshold, w, hc, hw, hfull⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp z h.1 ha
  refine ⟨threshold, w, hc, hw, PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p h.2.1 hw, ?_⟩
  have hgat : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, g x t a ≤ 0 :=
    Measure.ae_ae_of_ae_prod
      ((measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hga)
  filter_upwards [h.2.2.1, h.2.2.2.2, (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_scalar_conditions (hg := hg) hb),
    (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg) u z h.1), hgat] with t hshare heq hscalar hr hsign
  have hvH : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart (u.interior t - threshold) := by
    rw [← hshare]
    exact ((hfull t).2.2.2 hp).1
  have hv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.interior t x - a) 0) := by
    filter_upwards [(hfull t).1, (w t).toValueLp_ae hp, (z t).toValueLp_ae hp]
      with x hwx hwxH hzxH
    rw [hwxH, hwx, ← hzxH, hshare]
  have hflux : (fun x => inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) ((w t).gradientLp x))
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => if a < u.interior t x then
        ‖(z t).gradientLp x‖ ^ p.val else 0) := by
    filter_upwards [(hfull t).2.1, (z t).toValueLp_ae hp] with x hx hzx
    rw [hx]
    change inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x))
      (if a < (z t).scalarLp x then (z t).gradientLp x else 0) = _
    rw [← hzx, hshare, Wiener.Evolution.pFlux_inner_levelGradient]
  have hfint := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z t).gradientLp)
    (Lp.memLp (w t).gradientLp)
  have hrint := hr.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
  have hre : (fun x => g x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x))
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g x t (u.interior t x) * max (u.interior t x - a) 0) := by
    filter_upwards [hv] with x hx
    rw [hx]
  have hfi := integral_congr_ae hflux
  have hei := heq (w t)
  rw [hfi, integral_congr_ae hre] at hei
  refine ⟨hvH, (hfull t).2.1, hfint.congr hflux, hrint.congr hre, hfi, hei, ?_⟩
  have hfn : 0 ≤ ∫ x, if a < u.interior t x then ‖(z t).gradientLp x‖ ^ p.val else 0
      ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_nonneg fun x => by
    split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  have hrn : (∫ x, g x t (u.interior t x) * max (u.interior t x - a) 0
      ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hscalar, hsign] with x hx hs
    exact Wiener.Evolution.reaction_mul_positivePart_nonpos hx.2.2 hs _
  linarith only [hei, hfn, hrn]

/-- Negating both the scalar argument and the reaction preserves the original
Caratheodory, real-M bound and global nonincrease conditions.
-/
private theorem IsBoundedNonincreasingReaction.neg_comp_neg
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M (fun x t s => -g x t (-s)) := by
  refine ⟨⟨fun s => measurable_neg.comp_nullMeasurable (hg.1.1 (-s)), ?_⟩, ?_⟩
  · filter_upwards [hg.1.2] with y hy
    exact (hy.comp continuous_neg).neg
  · filter_upwards [hg.2] with y hy
    refine ⟨fun s => ?_, ?_⟩
    · simpa only [abs_neg] using hy.1 (-s)
    · intro r s hrs
      exact neg_le_neg (hy.2 (neg_le_neg hrs))

/-- Oddness holds for the literal physical p-flux also when 1<p<2.
-/
theorem _root_.PParabolic.Equation.Internal.Evolution.pFlux_neg (p : PParabolic.Exponent) (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by
  simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]

/-- The original all-V distributional predicate is preserved by negation.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.neg
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (-u) (fun t => -d t) := by
  intro v φ hφ hc hs
  have he := congrArg Neg.neg (h v φ hφ hc hs)
  change (∫ t, inner ℝ (-u.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
    deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = -(∫ t, -(d t v) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  simpa only [inner_neg_left, neg_mul, integral_neg, neg_neg] using he

/-- Negation gives an actual witness in the original solution class; all
Bochner memberships, quotient representatives, the weak derivative and
the PDE on one all-V AE time set are proved internally.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.neg
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun x t s => -g x t (-s))
      (-u) (fun t => -z t) (fun t => -d t) := by
  refine ⟨h.1.neg, h.2.1.neg, ?_, h.2.2.2.1.neg hp, ?_⟩
  · filter_upwards [h.2.2.1] with t ht
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (-z t)) hp) = -u.interior t
    rw [show (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (-z t)) hp) = -(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) from
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear hp).map_neg (z t), ht]
  · filter_upwards [h.2.2.2.2] with t ht
    intro v
    have hf : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((-z t).gradientLp x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [← integral_neg]
      apply integral_congr_ae
      have hg : ((-z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => -(z t).gradientLp x) := by
        rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_neg]
        exact Lp.coeFn_neg _
      filter_upwards [hg] with x hx
      rw [hx, PParabolic.Equation.Internal.Evolution.pFlux_neg, inner_neg_left]
    have hr : (∫ x, -g x t (-((-u).interior t x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, g x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [← integral_neg]
      apply integral_congr_ae
      have hu : ((-u).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => -u.interior t x) := Lp.coeFn_neg _
      filter_upwards [hu] with x hx
      rw [hx, neg_neg, neg_mul]
    change -(d t v) + _ = _
    rw [hf, hr]
    linarith only [ht v]

/-- Source initial data and the original solution witness negate together.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.neg
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 g u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt (-u0) (fun x t s => -g x t (-s)) (-u) := by
  obtain ⟨hi, z, d, hw⟩ := h
  refine ⟨?_, fun t => -z t, fun t => -d t, hw.neg hp⟩
  change -(u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = -u0
  rw [hi]

/-- Actual lower test produced from the original witness by negating it.
The endpoint assumption is the source sign at zero, with the original real M.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.exists_lower_truncation_dissipative
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d)
    (hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ g y.1 y.2 0) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t => (-d t) (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart (-u.interior t) ∧ (-d t) (w t) ≤ 0 := by
  have hgn : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, -g y.1 y.2 (-0) ≤ 0 := by
    filter_upwards [hg0] with y hy
    simpa only [neg_zero, neg_nonpos] using hy
  obtain ⟨threshold, w, hc, hw, hi, hfull⟩ :=
    (h.neg hp).exists_upper_truncation_dissipative hp (Wiener.Evolution.IsBoundedNonincreasingReaction.neg_comp_neg (hg := hg)) le_rfl hgn
  have hc0 : threshold = 0 := Lp.ext (hc.trans (Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)).symm)
  refine ⟨w, hw, hi, ?_⟩
  filter_upwards [hfull] with t ht
  refine ⟨?_, ht.2.2.2.2.2.2⟩
  have he := ht.1
  change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart (-u.interior t - threshold) at he
  simpa only [hc0, sub_zero] using he

/-- Both truncated physical densities are time integrable, derived from
actual joint representatives of the original profiles. The scalar threshold
is any real number; no sign, spatial cap or measurable-section assumption
is needed for this integrability statement.
-/
private theorem IsEvolutionWitness.integrable_upper_truncation_densities
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) (a : ℝ) :
    Integrable (fun t => ∫ x, if a < u.interior t x then
      ‖(z t).gradientLp x‖ ^ p.val else 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => ∫ x, g x t (u.interior t x) *
      max (u.interior t x - a) 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  obtain ⟨U, G, hrep, hU, hG⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives u z h.1
  have hgrad : Integrable (fun y => ‖G y‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hset : NullMeasurableSet {y | a < U y} (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    nullMeasurableSet_lt aemeasurable_const hrep.1.aemeasurable
  have htrunc : Integrable (fun y => if a < U y then ‖G y‖ ^ p.val else 0)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply hgrad.mono'
    · exact (hgrad.aestronglyMeasurable.indicator₀ hset).congr
        (Eventually.of_forall fun y => by rfl)
    · exact Eventually.of_forall fun y => by
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        · simpa only [norm_zero] using Real.rpow_nonneg (norm_nonneg (G y)) p.val
  have hpos : MemLp (fun y => max (U y - a) 0) 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hU.sub (memLp_const a)).pos_part
  have hreact : Integrable (fun y => g y.1 y.2 (U y) * max (U y - a) 0)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp (hg := hg) hb hrep.1 2)).integrable_mul hpos
  constructor
  · apply htrunc.integral_prod_right.congr
    filter_upwards [hrep.2.2] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1, ht.2] with x hv hgx
    rw [hv, hgx]
  · apply hreact.integral_prod_right.congr
    filter_upwards [hrep.2.2] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1] with x hv
    rw [hv]

end Wiener.Evolution
