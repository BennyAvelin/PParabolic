/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Equation.Scaling.Measure
import PParabolic.Analysis.ConjugateExponent
import Mathlib.Analysis.Calculus.Deriv.Shift
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.TimeTranslation
end Wiener.Reception.TimeTranslation


@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Reception.TimeTranslation
open Wiener.Evolution
variable {H a : ℝ}

/-- Original elapsed time corresponding to a translated physical time. -/
def _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime (a : ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time a (a+H)) : PParabolic.FunctionSpaces.Evolution.Time 0 H :=
  ⟨t.val-a, sub_pos.mpr t.property.1, (sub_lt_iff_lt_add).mpr (by simpa only [add_comm H a] using t.property.2)⟩

/-- Physical time corresponding to an original elapsed time. -/
def _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (a : ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time 0 H) : PParabolic.FunctionSpaces.Evolution.Time a (a+H) :=
  ⟨a+t.val, lt_add_of_pos_right a t.property.1, (add_lt_add_iff_left a).mpr t.property.2⟩

def _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime (a : ℝ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H)) : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H :=
  ⟨t.val-a, sub_nonneg.mpr t.property.1, (sub_le_iff_le_add).mpr (by simpa only [add_comm H a] using t.property.2)⟩

def _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (a : ℝ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H) : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H) :=
  ⟨a+t.val, le_add_of_nonneg_right t.property.1, (add_le_add_iff_left a).mpr t.property.2⟩

theorem _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime (a : ℝ) : Continuous (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime (H := H) a) :=
  (continuous_subtype_val.sub continuous_const).subtype_mk _
theorem _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime (a : ℝ) : Continuous (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a) :=
  (continuous_const.add continuous_subtype_val).subtype_mk _
theorem _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftClosedTime (a : ℝ) : Continuous (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime (H := H) a) :=
  (continuous_subtype_val.sub continuous_const).subtype_mk _

/-- The actual L2 path evaluated at elapsed time t-a, including both endpoints. -/
def _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath {n : ℕ} {D : Set (PParabolic.Space n)} (a : ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 H) : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H) :=
  ⟨fun t => u (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime a t), u.continuous.comp (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftClosedTime a)⟩

private theorem shiftPath_apply {n : ℕ} {D : Set (PParabolic.Space n)} (a : ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 H)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H)) : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath a u t = u (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime a t) := rfl

private theorem shiftPath_shiftClosedTime {n : ℕ} {D : Set (PParabolic.Space n)} (a : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 H) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H) :
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath a u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t) = u t := by
  change u _ = u _
  congr 1
  apply Subtype.ext
  exact add_sub_cancel_left a t.val

private theorem shiftPath_initial {n : ℕ} {D : Set (PParabolic.Space n)} (a : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 H) (hH : 0 < H) :
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath a u (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) = u (PParabolic.FunctionSpaces.Evolution.initialTime hH) := by
  change u _ = u _
  congr 1
  apply Subtype.ext
  exact sub_self a

private theorem shiftPath_terminal {n : ℕ} {D : Set (PParabolic.Space n)} (a : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 H) (hH : 0 < H) :
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath a u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH)) = u (PParabolic.FunctionSpaces.Evolution.terminalTime hH) := by
  change u _ = u _
  congr 1
  apply Subtype.ext
  exact add_sub_cancel_left a H

theorem _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime (a : ℝ) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H).map (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a) = PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).map_injective
  rw [Measure.map_map measurable_subtype_coe (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable]
  change (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H).map ((a + ·) ∘ Subtype.val) = _
  rw [← Measure.map_map (measurable_const_add a) measurable_subtype_coe]
  simp only [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
  have hpre : (fun x : ℝ => a+x) ⁻¹' Ioo a (a+H) = Ioo 0 H := by
    ext x
    simp only [mem_preimage, mem_Ioo, lt_add_iff_pos_right, add_lt_add_iff_left]
  have hm := PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict a (by norm_num : (0:ℝ)<1) (Ioo a (a+H))
  change Measure.map (fun x : ℝ => a+1*x) (volume.restrict ((fun x : ℝ => a+1*x) ⁻¹' Ioo a (a+H))) = _ at hm
  simpa only [one_mul, inv_one, ENNReal.ofReal_one, one_smul, hpre] using hm

private theorem map_unshiftTime (a : ℝ) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)).map (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a) = PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H := by
  rw [← PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a, Measure.map_map (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime a).measurable (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable]
  have hid : PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a ∘ PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a = id := by
    funext t
    apply Subtype.ext
    exact add_sub_cancel_left a t.val
  rw [hid, Measure.map_id]

theorem _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.measurePreserving_unshiftTime (a : ℝ) :
    MeasurePreserving (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime (H := H) a) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) :=
  ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime a).measurable, Wiener.Reception.TimeTranslation.map_unshiftTime a⟩

theorem _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime {X : Type*} [NormedAddCommGroup X] (a : ℝ)
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 H → X} {q : ℝ≥0∞} (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)) :
    MemLp (fun t => f (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
  apply MemLp.comp_of_map _ (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime a).measurable.aemeasurable
  rw [Wiener.Reception.TimeTranslation.map_unshiftTime]
  exact hf

theorem _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.integral_unshiftTime (a : ℝ) {f : PParabolic.FunctionSpaces.Evolution.Time 0 H → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)) :
    (∫ t, f (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) = ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H := by
  have hm : AEStronglyMeasurable f ((PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)).map (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a)) := by
    rw [Wiener.Reception.TimeTranslation.map_unshiftTime]
    exact hf.aestronglyMeasurable
  rw [← integral_map (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime a).measurable.aemeasurable hm, Wiener.Reception.TimeTranslation.map_unshiftTime]

private theorem integrable_test_mul {f : PParabolic.FunctionSpaces.Evolution.Time 0 H → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le,t.property.2.le⟩)

private theorem shift_distributional_derivative
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val}
    {u : PParabolic.FunctionSpaces.Evolution.HPath D 0 H} {d : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) (a : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath a u)
      (fun t => d (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) := by
  intro v φ hφ hc hs
  let ψ : ℝ → ℝ := fun s => φ (a+s)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_const.add contDiff_id)
  have heq : ψ = φ ∘ Homeomorph.addLeft a := rfl
  have hcψ : HasCompactSupport ψ := by
    rw [heq]
    exact hc.comp_homeomorph _
  have hsψ : tsupport ψ ⊆ Ioo 0 H := by
    rw [heq, tsupport_comp_eq_preimage]
    intro s hs'
    have h := hs hs'
    exact ⟨(lt_add_iff_pos_right a).mp h.1,(add_lt_add_iff_left a).mp h.2⟩
  have hder (s : ℝ) : deriv ψ s = deriv φ (a+s) := deriv_comp_const_add φ a s
  have hl : Integrable (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 H => inner ℝ (u.interior s)
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv ψ s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((u.continuous.inner continuous_const).mul
        ((hψ.continuous_deriv (by norm_num)).comp continuous_subtype_val))
  have hr : Integrable (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 H => d s v * ψ s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) :=
    integrable_test_mul ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd) hψ.continuous
  have hl' := PParabolic.Equation.Internal.Reception.TimeTranslation.integral_unshiftTime a hl
  have hr' := PParabolic.Equation.Internal.Reception.TimeTranslation.integral_unshiftTime a hr
  have hv (t : PParabolic.FunctionSpaces.Evolution.Time a (a+H)) : a + (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t).val = t.val := add_sub_cancel a t.val
  simp_rw [hder, hv] at hl'
  have hψval (t : PParabolic.FunctionSpaces.Evolution.Time a (a+H)) : ψ (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t).val = φ t.val := congrArg φ (hv t)
  simp_rw [hψval] at hr'
  have hw := hweak v ψ hψ hcψ hsψ
  simp_rw [hder] at hw
  exact hl'.trans (hw.trans (congrArg Neg.neg hr'.symm))

/-- Translate the genuine scalar/Sobolev profile, physical gradient, dual
 derivative and original reaction, with no additional translated PDE premise. -/
private theorem shift_witness
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time 0 H → ℝ → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D 0 H}
    {z : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) (a : ℝ) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp
      (fun x t s => g x (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) s) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath a u)
      (fun t => z (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) (fun t => d (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) := by
  have hq := (PParabolic.Equation.Internal.Reception.TimeTranslation.measurePreserving_unshiftTime (H := H) a).quasiMeasurePreserving
  exact ⟨PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a hw.1,PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a hw.2.1,
    hq.ae hw.2.2.1,
    shift_distributional_derivative (hw.2.1.integrable p.dual.q_one_lt.le) hw.2.2.2.1 a,
    hq.ae hw.2.2.2.2⟩

/-- Assuming `hu` is a solution on the original interval, translation preserves the initial
datum `u0` and gives a solution on the shifted interval. -/
theorem _root_.PParabolic.Equation.Internal.Reception.TimeTranslation.shift_solution
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val}
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time 0 H → ℝ → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D 0 H}
    (hH : 0 < H) (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hH u0 g u) (a : ℝ) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (lt_add_of_pos_right a hH) u0
      (fun x t s => g x (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) s) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath a u) := by
  refine ⟨(Wiener.Reception.TimeTranslation.shiftPath_initial a u hH).trans hu.1,?_⟩
  obtain ⟨z,d,hw⟩ := hu.2
  exact ⟨_,_,Wiener.Reception.TimeTranslation.shift_witness hw a⟩

end Wiener.Reception.TimeTranslation
