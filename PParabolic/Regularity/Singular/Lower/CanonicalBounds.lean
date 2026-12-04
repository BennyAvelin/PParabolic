/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.RawOrder
public import PParabolic.Equation.Evolution.Equation
import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Actual bounded source data keep the literal canonical lower limit finite. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- An AE constant lower bound survives the literal full essential lower limit. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (V : PParabolic.Space n × ℝ → ℝ) (z : D) (c : ℝ)
    (hV : ∀ᵐ y ∂volume.restrict D, c ≤ V y) :
    (c : EReal) ≤ PParabolic.essLiminf D V z :=
  PParabolic.Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds D V z c univ Filter.univ_mem (ae_restrict_of_ae hV)

/-- On the actual open domain every neighborhood has positive source measure,
so a bounded raw source has a finite upper canonical bound everywhere. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae {n : ℕ} (D : Set (PParabolic.Space n × ℝ)) (hD : IsOpen D)
    (V : PParabolic.Space n × ℝ → ℝ) (z : D) (M : ℝ)
    (hV : ∀ᵐ y ∂volume.restrict D, V y ≤ M) :
    PParabolic.essLiminf D V z ≤ (M : EReal) := by
  refine iSup_le fun s => iSup_le fun hs => ?_
  have hn : (volume.restrict D).restrict s ≠ 0 := by
    apply mt Measure.restrict_eq_zero.mp
    rw [Measure.restrict_apply' hD.measurableSet]
    exact (Measure.measure_pos_of_mem_nhds (volume : Measure (PParabolic.Space n × ℝ))
      (inter_mem hs (hD.mem_nhds z.property))).ne'
  have hmono : essInf (fun y => (V y : EReal)) ((volume.restrict D).restrict s) ≤
      essInf (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ((volume.restrict D).restrict s) :=
    essInf_mono_ae ((ae_restrict_of_ae hV).mono
    fun _ hy => EReal.coe_le_coe_iff.mpr hy)
  exact hmono.trans_eq (essInf_const (M : EReal) hn)

/-- Original bounded nonnegative initial data bound the genuine canonical
representative at every interior point. No regularity or representative bound
is supplied as a source PDE hypothesis. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_interval_of_evolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T M : ℝ) (hbt : b < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp D) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ M)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 (fun _ _ _ => 0) P)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hVP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (z : PParabolic.spaceTimeCylinder D b T) :
    (0 : EReal) ≤ PParabolic.essLiminf (PParabolic.spaceTimeCylinder D b T) V z ∧
      PParabolic.essLiminf (PParabolic.spaceTimeCylinder D b T) V z ≤ (M : EReal) := by
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  have hclosed := hP.interval_invariant hp hbt hzero hi
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t) ∧ V (x,t) ≤ M := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hVP] with t ht
    filter_upwards [ht,hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hbnd
    exact hx.symm ▸ hbnd
  have hlow : (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] V :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections aestronglyMeasurable_const hV
      (hsec.mono fun _ ht => ht.mono fun _ hx => hx.1)
  have hupp : V ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] (fun _ => M) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections hV aestronglyMeasurable_const
      (hsec.mono fun _ ht => ht.mono fun _ hx => hx.2)
  rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict] at hlow hupp
  exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae _ V z 0 hlow,
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae _ (ho.prod isOpen_Ioo) V z M hupp⟩

end Wiener.LocalEnergy.Singular.Lower
