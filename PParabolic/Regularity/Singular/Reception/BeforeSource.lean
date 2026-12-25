/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Original zero initial data and a source that starts later force the actual
closed path and physical gradient to vanish before activation.  -/

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Reception.Singular
open Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b c T : ℝ}

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.evolution_path_zero_before_forcing
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbc : b < c) (hcT : c < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (hbc.trans hcT) 0
      (fun x t _ => f (x,t)) u)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y.2.val < c → f y = 0) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ c → u t = 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hft : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      t.val < c → f (x,t) = 0 :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hf)
  obtain ⟨z,d,hw⟩ := hu.2
  have hwr := hw.restrictHorizon hcT.le
  have hf0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x,PParabolic.Existence.Evolution.horizonTimeInclusion hcT.le t) = 0 := by
    have ht := MeasureTheory.QuasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion (b := b) hcT.le) hft
    filter_upwards [ht] with t ht
    exact ht.mono fun _ hx => hx t.property.2
  have hw0 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0)
      (u.restrictHorizon hcT.le) (fun t => z (PParabolic.Existence.Evolution.horizonTimeInclusion hcT.le t))
      (fun t => d (PParabolic.Existence.Evolution.horizonTimeInclusion hcT.le t)) := by
    refine ⟨hwr.1,hwr.2.1,hwr.2.2.1,hwr.2.2.2.1,?_⟩
    filter_upwards [hwr.2.2.2.2,hf0] with t he ht
    intro v
    have hv := he v
    have hz : (∫ x, f (x,PParabolic.Existence.Evolution.horizonTimeInclusion hcT.le t) *
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ht] with x hx
      simp only [hx,zero_mul,Pi.zero_apply]
    simpa only [zero_mul,integral_zero] using hv.trans hz
  have hu0 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbc 0 (fun _ _ _ => 0)
      (u.restrictHorizon hcT.le) := ⟨hu.1,_,_,hw0⟩
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    rw [hx]
    exact ⟨le_rfl,le_rfl⟩
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b c 0 (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ => ⟨fun _ => abs_zero.le,antitone_const⟩⟩
  have hb0 := hu0.interval_invariant hp hbc hg hi
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have hzero (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b c) : u.restrictHorizon hcT.le s = 0 := by
    apply Lp.ext
    filter_upwards [hb0 s,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rw [hz]
    exact le_antisymm hx.2 hx.1
  intro t ht
  exact hzero ⟨t.val,t.property.1,ht⟩

private theorem evolution_profile_zero_before_forcing
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbc : b < c) (hcT : c < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun x t _ => f (x,t)) u z d)
    (hi : u (PParabolic.FunctionSpaces.Evolution.initialTime (hbc.trans hcT)) = 0)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y.2.val < c → f y = 0) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val < c → z t = 0 := by
  have hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (hbc.trans hcT) 0
      (fun x t _ => f (x,t)) u := ⟨hi,z,d,hw⟩
  have hz := PParabolic.Regularity.Internal.Reception.Singular.evolution_path_zero_before_forcing hp hbc hcT hu hf
  filter_upwards [hw.2.2.1] with t ht htc
  apply PParabolic.FunctionSpaces.DirichletSpace.toValueLp_injective hp
  rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_zero,ht]
  exact hz (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) htc.le


theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.joint_gradient_zero_before_forcing
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbc : b < c) (hcT : c < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun x t _ => f (x,t)) u z d)
    (hi : u (PParabolic.FunctionSpaces.Evolution.initialTime (hbc.trans hcT)) = 0)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y.2.val < c → f y = 0)
    {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hG : AEStronglyMeasurable G (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).gradientLp) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y.2.val < c → G y = 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hz := Wiener.Reception.Singular.evolution_profile_zero_before_forcing hp hbc hcT hw hi hf
  let H := hG.mk G
  have hGH : G =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] H := hG.ae_eq_mk
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      G (x,t) = H (x,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hGH)
  have hm : Measurable (fun y : PParabolic.FunctionSpaces.Evolution.Time b T × PParabolic.Space n => H (y.2,y.1)) :=
    hG.stronglyMeasurable_mk.measurable.comp measurable_swap
  have hpSet : MeasurableSet {y : PParabolic.FunctionSpaces.Evolution.Time b T × PParabolic.Space n |
      y.1.val < c → H (y.2,y.1) = 0} :=
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const).imp
      (measurableSet_eq_fun hm measurable_const)
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      t.val < c → H (x,t) = 0 := by
    filter_upwards [hsections,hshare,hz] with t ht hs hzt
    filter_upwards [ht,hs,Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)]
      with x hx hsx hzero
    intro htc
    rw [← hx,hsx,hzt htc,PParabolic.FunctionSpaces.DirichletSpace.gradientLp_zero]
    exact hzero
  have hprod := (Measure.ae_prod_iff_ae_ae hpSet).mpr htime
  have hswap := (Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.spatialMeasure D)
    (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).quasiMeasurePreserving.ae hprod
  filter_upwards [hGH,hswap] with y hy hzy htc
  exact hy.trans (hzy htc)

end Wiener.Reception.Singular
