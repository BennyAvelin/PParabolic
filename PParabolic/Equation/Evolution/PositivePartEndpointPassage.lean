/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.PositivePartTestAdapter
public import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.Equation.Evolution.MonotonicityPairings
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HasCompactSmoothDifferenceInequality
end Wiener.Evolution.HasCompactSmoothDifferenceInequality


/-! Closed temporal intervals and the exact physical dissipation, independently
of the positive-part temporal chain rule. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Evolution

private theorem integral_order_extend_closed {b T : ℝ} (hbt : b < T)
    {f g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (h : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, b < s.val → s.val < t.val → t.val < T →
      (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  rcases lt_or_eq_of_le hst with hst' | he
  · let ε := fun j : ℕ => (t.val-s.val)/4 * (1/((j : ℝ)+1))
    have hε (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
    have hεle (j : ℕ) : ε j ≤ (t.val-s.val)/4 := by
      have hi : 1/((j : ℝ)+1) ≤ 1 :=
        (div_le_one (by positivity : 0 < (j : ℝ)+1)).mpr
          (le_add_of_nonneg_left (Nat.cast_nonneg j))
      exact mul_le_of_le_one_right (by positivity) hi
    have hgap (j : ℕ) : 2*ε j < t.val-s.val := by
      have h₁ := hεle j
      linarith only [h₁,hst']
    let a (j : ℕ) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨s.val+ε j, by
      have h₁ := hε j; have h₂ := hgap j
      constructor <;> linarith only [s.property.1,t.property.2,h₁,h₂]⟩
    let c (j : ℕ) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨t.val-ε j, by
      have h₁ := hε j; have h₂ := hgap j
      constructor <;> linarith only [s.property.1,t.property.2,h₁,h₂]⟩
    have hlim : Tendsto ε atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((t.val-s.val)/4)
    have ha : Tendsto a atTop (𝓝 s) := by
      apply tendsto_subtype_rng.mpr
      simpa only [a,add_zero] using tendsto_const_nhds.add hlim
    have hc : Tendsto c atTop (𝓝 t) := by
      apply tendsto_subtype_rng.mpr
      simpa only [c,sub_zero] using tendsto_const_nhds.sub hlim
    have hineq (j : ℕ) :
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt f (c j)-PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt f (a j) ≤
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt g (c j)-PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt g (a j) := by
      have hab : (a j).val < (c j).val := by
        change s.val+ε j < t.val-ε j
        linarith only [hgap j]
      rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hf _ _ hab.le, PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hg _ _ hab.le]
      apply h (a j) (c j) _ hab _
      · change b < s.val+ε j
        linarith only [s.property.1,hε j]
      · change t.val-ε j < T
        linarith only [t.property.2,hε j]
    have hle := le_of_tendsto_of_tendsto
      (((PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hf).tendsto t |>.comp hc).sub
        ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hf).tendsto s |>.comp ha))
      (((PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hg).tendsto t |>.comp hc).sub
        ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hg).tendsto s |>.comp ha))
      (Eventually.of_forall hineq)
    rwa [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hf s t hst, PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hg s t hst] at hle
  · have hsame : s = t := Subtype.ext he
    subst t
    rw [← PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hf s s le_rfl,
      ← PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hg s s le_rfl,sub_self,sub_self]

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The original weak inequality restricted to any closed pair of times. -/
private theorem HasCompactSmoothDifferenceInequality.closed_interval
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hineq : PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v ut vt F)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w τ).scalarLp x)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    (∫ τ, (ut τ-vt τ) (w τ) + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u τ).val.snd-PParabolic.Equation.Internal.pFluxLp p (v τ).val.snd) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      ∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨hi,hf⟩ := PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable hn p ho hb b T
    u v hu hv ut vt F hut hvt hF w hw
  exact integral_order_extend_closed hbt hi hf
    (hineq.interior_interval hl hbt hu hv hut hvt hF hw hpos) s t hst

/-- The physical indicator dissipation from the source, on the original
full Sobolev classes. -/
@[expose] def _root_.PParabolic.Equation.Internal.Evolution.positivePartDissipation (u v : PParabolic.Sobolev p ho) (x : PParabolic.Space n) : ℝ :=
  if 0 < u.val.fst x-v.val.fst x then
    inner ℝ (PParabolic.Equation.pFlux p (u.val.snd x)-PParabolic.Equation.pFlux p (v.val.snd x)) (u.val.snd x-v.val.snd x)
  else 0

theorem _root_.PParabolic.Equation.Internal.Evolution.positivePartDissipation_nonneg (u v : PParabolic.Sobolev p ho) (x : PParabolic.Space n) :
    0 ≤ PParabolic.Equation.Internal.Evolution.positivePartDissipation u v x := by
  unfold PParabolic.Equation.Internal.Evolution.positivePartDissipation
  split_ifs
  · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
  · exact le_rfl

/-- The physical spatial integral is a genuine integral on every Sobolev
slice, before any temporal integration or energy argument. -/
private theorem integrable_positivePartDissipation (u v : PParabolic.Sobolev p ho) :
    Integrable (PParabolic.Equation.Internal.Evolution.positivePartDissipation u v) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hgrad := (Lp.memLp u.val.snd).sub (Lp.memLp v.val.snd)
  have hi := (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp u.val.snd) hgrad).sub
    (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp v.val.snd) hgrad)
  let A : Set (PParabolic.Space n) := {x | 0 < u.val.fst x-v.val.fst x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((Lp.stronglyMeasurable u.val.fst).measurable.sub (Lp.stronglyMeasurable v.val.fst).measurable)
  apply (hi.indicator hA).congr
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    have hx' : 0 < u.val.fst x-v.val.fst x := hx
    rw [PParabolic.Equation.Internal.Evolution.positivePartDissipation,if_pos hx']
    simp only [inner_sub_left,Pi.sub_apply]
  · rw [indicator_of_notMem hx]
    have hx' : ¬ 0 < u.val.fst x-v.val.fst x := hx
    rw [PParabolic.Equation.Internal.Evolution.positivePartDissipation,if_neg hx']

/-- The positive-part value determines its full strict-mask gradient. Only
the positive part has zero trace; the difference need not have zero trace. -/
private theorem gradient_positive_part_of_scalar (u v : PParabolic.Sobolev p ho)
    (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hvalue : w.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (u.val.fst x-v.val.fst x) 0) :
    w.gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => if 0 < u.val.fst x-v.val.fst x then u.val.snd x-v.val.snd x else 0 := by
  let ws := PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w
  have he : ws = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u-v) := by
    apply PParabolic.Sobolev.value_injective p ho
    apply Lp.ext
    filter_upwards [hvalue, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (u-v),
      Lp.coeFn_sub u.val.fst v.val.fst] with x hx hp hs
    change w.scalarLp x = _
    rw [hp]
    change w.scalarLp x = max ((u.val.fst-v.val.fst) x) 0
    rw [hs,Pi.sub_apply]
    exact hx
  have hwg : w.gradientLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u-v)).val.snd := by
    exact congrArg (fun z : PParabolic.Sobolev p ho => z.val.snd) he
  rw [hwg]
  filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (u-v),
    Lp.coeFn_sub u.val.fst v.val.fst, Lp.coeFn_sub u.val.snd v.val.snd] with x hg hv hgrad
  change (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u-v)).val.snd x =
    (if 0 < (u.val.fst-v.val.fst) x then (u.val.snd-v.val.snd) x else 0) at hg
  simpa only [hv,hgrad,Pi.sub_apply] using hg

theorem _root_.PParabolic.Equation.Internal.Evolution.flux_difference_apply_positive_part (u v : PParabolic.Sobolev p ho)
    (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hvalue : w.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (u.val.fst x-v.val.fst x) 0) :
    PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (PParabolic.Equation.Internal.pFluxLp p u.val.snd-PParabolic.Equation.Internal.pFluxLp p v.val.snd) w =
      ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation u v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [Wiener.Evolution.gradient_positive_part_of_scalar u v w hvalue,
    Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u.val.snd) (PParabolic.Equation.Internal.pFluxLp p v.val.snd),
    PParabolic.Equation.Internal.coeFn_pFluxLp p u.val.snd, PParabolic.Equation.Internal.coeFn_pFluxLp p v.val.snd] with x hg hs hu hv
  rw [hs,Pi.sub_apply,hu,hv,hg]
  unfold PParabolic.Equation.Internal.Evolution.positivePartDissipation
  split_ifs <;> simp only [inner_zero_right]

/-- The original flux dual is exactly the physical spatial integral. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.flux_difference_apply_gradient (u v : PParabolic.Sobolev p ho)
    (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (PParabolic.Equation.Internal.pFluxLp p u.val.snd-PParabolic.Equation.Internal.pFluxLp p v.val.snd) w =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.val.snd x)-PParabolic.Equation.pFlux p (v.val.snd x)) (w.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u.val.snd) (PParabolic.Equation.Internal.pFluxLp p v.val.snd),
    PParabolic.Equation.Internal.coeFn_pFluxLp p u.val.snd,PParabolic.Equation.Internal.coeFn_pFluxLp p v.val.snd] with x hs hu hv
  rw [hs,Pi.sub_apply,hu,hv]

/-- Genuine L1 memberships and the physical dissipation inequality at every
closed pair, all obtained from the original compact smooth joint tests. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality.physical_interval
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hineq : PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v ut vt F)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvalue : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (w τ).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max ((u τ).val.fst x-(v τ).val.fst x) 0) :
    Integrable (fun τ => (ut τ-vt τ) (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun τ => ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun τ => F τ (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      (∫ τ, (ut τ-vt τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
        (∫ τ, ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ ∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let _ := p.holder_conjugate
  have hd : Integrable (fun τ => (ut τ-vt τ) (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 (hut.sub hvt) hw)
  obtain ⟨hi,hf⟩ := PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable hn p ho hb b T
    u v hu hv ut vt F hut hvt hF w hw
  have heq : (fun τ => PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u τ).val.snd-PParabolic.Equation.Internal.pFluxLp p (v τ).val.snd) (w τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun τ => ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) :=
    hvalue.mono fun τ ht => PParabolic.Equation.Internal.Evolution.flux_difference_apply_positive_part (u τ) (v τ) (w τ) ht
  have hflux : Integrable (fun τ => PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u τ).val.snd-PParabolic.Equation.Internal.pFluxLp p (v τ).val.snd) (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact (hi.sub hd).congr (Eventually.of_forall fun τ => add_sub_cancel_left _ _)
  have hphys := hflux.congr heq
  refine ⟨hd,hphys,hf,fun s t hst => ?_⟩
  have hpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w τ).scalarLp x := by
    filter_upwards [hvalue] with τ ht
    exact ht.mono fun x hx => hx.symm ▸ le_max_right _ _
  have h := (Wiener.Evolution.HasCompactSmoothDifferenceInequality.closed_interval (hineq := hineq) hl hbt hu hv hut hvt hF hw hpos s t hst)
  have hds : Integrable (fun τ => (ut τ-vt τ) (w τ)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hd.integrableOn
  have hfs : Integrable (fun τ => PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u τ).val.snd-PParabolic.Equation.Internal.pFluxLp p (v τ).val.snd) (w τ)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
    hflux.integrableOn
  have heqs : (fun τ => PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u τ).val.snd-PParabolic.Equation.Internal.pFluxLp p (v τ).val.snd) (w τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t]
      (fun τ => ∫ x, PParabolic.Equation.Internal.Evolution.positivePartDissipation (u τ) (v τ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) :=
    heq.filter_mono (ae_mono Measure.restrict_le_self)
  rw [integral_add hds hfs,integral_congr_ae heqs] at h
  exact h

end Wiener.Evolution
end
