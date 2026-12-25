/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.AverageSliceRepresentatives
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Zero-trace Banach profiles retain their literal spatial slices under
backward averaging, with no sign condition on the scalar profile. -/
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Wiener.Evolution
open Wiener.LocalEnergy.Weak.AveragedResidual

namespace Wiener.LocalEnergy.Weak.Testing

theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.zeroTrace_lift_dirichlet_profile
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (H : PParabolic.Space n × ℝ → ℝ) (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t.val)) ∧
      ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => K (x,t.val))) :
    ∃ Z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho,
      MemLp Z p.q volume ∧
      ∀ᵐ t ∂volume,
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (x,t)) ∧
        ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (Set.univ ×ˢ Ioo b T).indicator K (x,t)) := by
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let Z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho := fun t =>
    if ht : t ∈ Ioo b T then E (z ⟨t,ht⟩) else 0
  have hZtime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Z t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Z t.val) = fun t => E (z t) := by
      funext t
      change (if h : (t : ℝ) ∈ Ioo b T then E (z ⟨(t : ℝ),h⟩) else 0) = E (z t)
      rw [dif_pos t.property]
    rw [heq]
    exact E.toContinuousLinearMap.comp_memLp' hz
  have hZrestrict : MemLp Z p.q (volume.restrict (Ioo b T)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).mp hZtime
  have hind : (Ioo b T).indicator Z = Z := by
    funext t
    by_cases ht : t ∈ Ioo b T
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      change 0 = (if h : t ∈ Ioo b T then E (z ⟨t,h⟩) else 0)
      rw [dif_neg ht]
  have hZ : MemLp Z p.q volume := by
    rw [← hind]
    exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hZrestrict
  have hZsecVol : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)) ∧
      ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => K (x,t)) := by
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    filter_upwards [hzsec] with t ht
    have hE : Z t.val = E (z t) := by
      change (if h : (t : ℝ) ∈ Ioo b T then E (z ⟨t,h⟩) else 0) = E (z t)
      rw [dif_pos t.property]
    rw [hE]
    simpa only [E,PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_apply,
      PParabolic.FunctionSpaces.DirichletSpace.toClass,PParabolic.FunctionSpaces.DirichletSpace.scalarLp,PParabolic.FunctionSpaces.DirichletSpace.gradientLp] using ht
  have hZsec : ∀ᵐ t ∂volume,
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (x,t)) ∧
      ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (Set.univ ×ˢ Ioo b T).indicator K (x,t)) := by
    have hfull := (ae_restrict_iff' measurableSet_Ioo).mp hZsecVol
    filter_upwards [hfull] with t ht
    by_cases hti : t ∈ Ioo b T
    · simpa [Z,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hti] using ht hti
    · have hZ0 : Z t = 0 := by
        change (if h : t ∈ Ioo b T then E (z ⟨t,h⟩) else 0) = 0
        rw [dif_neg hti]
      rw [hZ0]
      constructor
      · filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
        change ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x =
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (x,t)
        have hpoint : ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x = 0 := by
          simpa using hx
        rw [hpoint]
        simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, hti]
      · filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
        change ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
          PParabolic.Space n → PParabolic.HilbertVec n) x = (Set.univ ×ˢ Ioo b T).indicator K (x,t)
        have hpoint : ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
            PParabolic.Space n → PParabolic.HilbertVec n) x = 0 := by
          simpa using hx
        rw [hpoint]
        have hnot : (x,t) ∉ univ ×ˢ Ioo b T := fun hy => hti hy.2
        rw [Set.indicator_of_notMem hnot]
  exact ⟨Z,hZ,hZsec⟩

theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.zeroTrace_backward_average_slices_raw
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (H : PParabolic.Space n × ℝ → ℝ) (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : MemLp H p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume))
    (hK : MemLp K p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume))
    (Z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho)
    (hZ : MemLp Z p.q volume)
    (hZsec : ∀ᵐ t ∂volume,
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)) ∧
      ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => K (x,t)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp W p.q volume ∧
      ∀ t,
        ((W t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => H (x,s)) t) ∧
        ((W t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.HilbertVec.ofVec fun i =>
            PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (x,s) i) t) := by
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let W0 : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => E.symm (Z t)
  let W : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W0 t
  have hW0 : MemLp W0 p.q volume := E.symm.toContinuousLinearMap.comp_memLp' hZ
  have hWsec : ∀ᵐ t ∂volume,
      ((W0 t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)) ∧
      ((W0 t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => K (x,t)) := by
    filter_upwards [hZsec] with t ht
    simpa only [W0,E,PParabolic.FunctionSpaces.DirichletSpace.scalarLp,PParabolic.FunctionSpaces.DirichletSpace.gradientLp,
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.fromClass,PParabolic.FunctionSpaces.DirichletSpace.toClass_fromClass] using ht
  have hS : MemLp (fun t => (W0 t).scalarLp) p.q volume :=
    (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap
      (hn := hn) (p := p) (ho := ho) (hb := hb)).comp_memLp' hW0
  have hG : MemLp (fun t => (W0 t).gradientLp) p.q volume :=
    (PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap
      (hn := hn) (p := p) (ho := ho) (hb := hb)).comp_memLp' hW0
  have hWavg : MemLp W p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_backwardTimeAverage p hW0 hδ
  refine ⟨W,hWavg,?_⟩
  intro t
  constructor
  · have hmap := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hW0
      (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap
        (hn := hn) (p := p) (ho := ho) (hb := hb)) δ t
    have hmap' : (W t).scalarLp =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => (W0 s).scalarLp) t := by
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap_apply] using hmap
    have hrep := Lp.ext_iff.mp hmap'
    have hsections := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_Lp_sections_sigmaFinite p hH hS
      (hWsec.mono fun _ hs => hs.1) δ t
    filter_upwards [hrep,hsections] with x hx hs
    calc
      (W t).scalarLp x =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => (W0 s).scalarLp) t x := hx
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => H (x,s)) t := hs
  · have hmap := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hW0
      (PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap
        (hn := hn) (p := p) (ho := ho) (hb := hb)) δ t
    have hmap' : (W t).gradientLp =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => (W0 s).gradientLp) t := by
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap_apply] using hmap
    have hcoord (i : Fin n) : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
        ((W t).gradientLp y).ofLp i =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (y,s) i) t := by
      let P : PParabolic.HilbertVec n →L[ℝ] ℝ :=
        PiLp.proj (p := 2) (β := fun _ : Fin n => ℝ) i
      let L : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
          Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := P.compLpL p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      have hLi : MemLp (fun s => L ((W0 s).gradientLp)) p.q volume :=
        hG.continuousLinearMap_comp L
      have hLsections : ∀ᵐ s ∂volume,
          (L ((W0 s).gradientLp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun y => K (y,s) i := by
        filter_upwards [hWsec] with s hs
        filter_upwards [P.coeFn_compLpL ((W0 s).gradientLp),hs.2] with y hy hg
        calc
          L ((W0 s).gradientLp) y = ((W0 s).gradientLp y).ofLp i := by
            simpa only [P,PiLp.proj_apply] using hy
          _ = K (y,s) i := congrArg (fun v : PParabolic.HilbertVec n => v.ofLp i) hg
      have hsections := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_Lp_sections_sigmaFinite p
        (hK.eval_piLp i) hLi hLsections δ t
      have hmapL := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hG L δ t
      have hmapCoord : L ((W t).gradientLp) =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => L ((W0 s).gradientLp)) t :=
        (congrArg L hmap').trans hmapL
      have hcoordRep := P.coeFn_compLpL ((W t).gradientLp)
      have hcoordAvg := Lp.ext_iff.mp hmapCoord
      filter_upwards [hcoordRep,hcoordAvg,hsections] with y hy hr hs
      have hchain := hy.symm.trans (hr.trans hs)
      simpa only [P,PiLp.proj_apply] using hchain
    have hall : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
        ((W t).gradientLp y).ofLp i =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (y,s) i) t :=
      Filter.eventually_all.mpr hcoord
    filter_upwards [hall] with y hy
    apply PiLp.ext
    intro i
    simpa only [PParabolic.HilbertVec.ofVec,PiLp.toLp_apply] using hy i

end Wiener.LocalEnergy.Weak.Testing
end
