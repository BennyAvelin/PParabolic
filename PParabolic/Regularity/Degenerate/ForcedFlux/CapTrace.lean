/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.TruncatedTime
public import PParabolic.Regularity.Degenerate.ForcedFlux.DifferenceSections
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution
/-- The ACTUAL raw capped difference has genuine zero-trace spatial slices
with its literal clipped physical gradient. The cap/test witnesses are
constructed from the original full-energy profiles and common lateral data. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_capped_difference_zero_trace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
 (k : ℝ) (hk : 0 ≤ k)
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hsV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gv (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ q : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => min (A (x,t)-V (x,t)) k) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q.toFun ∧
      (fun x => if A (x,t)-V (x,t) ≤ k then Gu (x,t)-Gv (x,t) else 0) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (q.grad x) := by
  obtain ⟨threshold,a,z,_,_,_,hJ,hzv,hzg,_,_⟩ := PParabolic.Regularity.Internal.Necessity.exists_difference_truncated_time_identity hn p ho hb hp hbt hu hv hl k hk
  have hs := PParabolic.Regularity.Internal.Necessity.ae_raw_difference_class_sections hn p ho hb hp hu hv a hJ A V Gu Gv hsA hsV
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hs] with t ht
  obtain ⟨q,hqv,hqg⟩ := (z t).toClass.property
  refine ⟨q,?_,?_⟩
  · change ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q.toFun at hqv
    filter_upwards [ht.1,hzv t,hqv] with x hx hz hq
    exact (congrArg (fun r : ℝ => min r k) hx).symm.trans (hz.symm.trans hq)
  · change ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.HilbertVec.ofVec (q.grad x)) at hqg
    filter_upwards [ht.1,ht.2,hzg t,hqg] with x hx hg hz hq
    rw [← hq,hz]
    have hlevel : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient k ((a t).scalarLp : PParabolic.Space n → ℝ) ((a t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x =
        if k < (a t).scalarLp x then (a t).gradientLp x else 0 := Set.indicator_apply _ _ _
    rw [hlevel,← hx,← hg]
    by_cases h : k < (a t).scalarLp x
    · rw [if_pos h,if_neg (not_le.mpr h),sub_self]
    · rw [if_neg h,if_pos (le_of_not_gt h),sub_zero]
end Wiener.Necessity
