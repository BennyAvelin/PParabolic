/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Energy.Terminal
public import PParabolic.Regularity.Upper.Energy.Dirichlet
public import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Terminal smoothing used by mass, with bounds from original interval invariance. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular
open Upper.Energy
open Evolution

set_option linter.unusedVariables false in
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_terminal_smoothing_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D)
      (hb : Bornology.IsBounded D)
      (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (x0 : PParabolic.Space n) (b R T a : ℝ)
      (u0 : PParabolic.FunctionSpaces.ValueLp D) (P : PParabolic.FunctionSpaces.Evolution.HPath D b (b+T)),
      ∀ (hR : 0 < R) (hT : 0 < T),
      PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ⊆ D →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (lt_add_of_pos_right b hT) u0
        (fun _ _ _ => 0) P →
      ∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (theta*R)),
        P (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hT)) x ≤
          C*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
            (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
            (T/R^p.val)^(1/(2-p.val))) := by
  obtain ⟨C,hC,hsmooth⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_terminal_smoothing_constant n hn p hpLow hpHigh
    theta htheta0 htheta1
  refine ⟨C,hC,?_⟩
  intro D ho hb hp x0 b R T a u0 P hR hT hball hi hsol
  have hbt : b < b+T := lt_add_of_pos_right b hT
  obtain ⟨z,d,hw⟩ := hsol.2
  obtain ⟨u,g,hraw,hshare⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_evolutionWitness hn p ho hb hp hbt P z d hw
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b (b+T) 0 (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ => ⟨fun _ => abs_zero.le, antitone_const⟩⟩
  have hbounds := hsol.interval_invariant hp hbt hg hi
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have hmap : MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := b+T))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b (b+T)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b (b+T)) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b (b+T)).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b (b+T)⟩
  have hU : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b+T) => u (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b (b+T)) :=
    hraw.value_aestronglyMeasurable.comp_measurePreserving hmap
  have hrange := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices hb P a hU
    (hshare.mono (fun _ ht => ht.1)) (Eventually.of_forall fun t => hbounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hrangeRaw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b (b+T), 0 ≤ u y ∧ u y ≤ a :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := D) (b := b) (T := b+T)
      (P := fun y => 0 ≤ u y ∧ u y ≤ a)).mp hrange
  have hMraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b (b+T), |u y| ≤ |a| :=
    hrangeRaw.mono (fun _ ht => (abs_of_nonneg ht.1).trans_le
      (ht.2.trans (le_abs_self a)))
  have htrace := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.initial_L1_trace_of_HPath hb hbt P u (hshare.mono (fun _ ht => ht.1))
  rw [hsol.1] at htrace
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu0 : Integrable (u0 : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp u0).integrable (by norm_num)
  have hmu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hball (Subset.refl (Ioo b (b+T)))
  apply hsmooth D x0 b R T u g |a| u0 P hR hT hball
    ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := hraw) hball le_rfl le_rfl)) (abs_nonneg a) (ae_mono hmu hMraw)
    (ae_mono hmu (hrangeRaw.mono (fun _ ht => ht.1)))
    (hu0.mono_measure (Measure.restrict_mono hball le_rfl))
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_restrict hball htrace)
  filter_upwards [hshare] with t ht
  exact ae_mono (Measure.restrict_mono hball le_rfl) ht.1

end Wiener.LocalEnergy.Singular
