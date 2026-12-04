/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.SobolevAverageSlices
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.PositiveDifferencePath
public import PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
public import PParabolic.Equation.Weak.Basic.Profiles
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! The source and majorant profiles retain zero-trace slices after the fixed
backward average is formed and before the cap is applied. -/
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual
open Wiener.LocalEnergy.Weak.Renormalized
open LocalEnergy.Weak

private theorem vectorIndicator_memLp
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    MemLp ((Set.univ ×ˢ Ioo b T).indicator G) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) := by
  apply MemLp.of_eval_piLp
  intro i
  have hGi := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => G y i) (hG.eval_piLp i)
  have hEq : (fun y => ((Set.univ ×ˢ Ioo b T).indicator G y).ofLp i) =ᵐ[
      (PParabolic.FunctionSpaces.spatialMeasure D).prod volume]
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => G y i) := by
    filter_upwards [] with y
    by_cases hy : y ∈ Set.univ ×ˢ Ioo b T
    · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hy]
    · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hy]
  exact hGi.ae_eq hEq.symm

private theorem backward_average_indicator_coord_eq_source
    {n : ℕ} {b T h t : ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (x : PParabolic.Space n) (i : Fin n) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun s => ((Set.univ ×ˢ Ioo b T).indicator G (x,s)).ofLp i) t =
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => G y i) (x,s)) t := by
  apply congrArg (fun f : ℝ → ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)
  funext s
  by_cases hs : s ∈ Ioo b T
  · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hs]
  · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hs]

theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_backward_average_difference_positive_path
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU) (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (zU : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hzU : MemLp zU p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zU t).scalarLp ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zU t).gradientLp)
    (zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (_hzV : MemLp zV p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zV t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => V (x,t.val)) ∧
      ((zV t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => GV (x,t.val)))
    (hVnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (zV t).val.fst x)
    {h : ℝ} (hh : 0 < h) :
    let Q : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => U z) (y.1,t)) y.2 -
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => V z) (y.1,t)) y.2
    let GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      (PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GU z i) (y.1,t)) y.2)) -
      (PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GV z i) (y.1,t)) y.2))
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ ∧
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (Q (x,t.val)) 0) ∧
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < Q (x,t.val) then GQ (x,t.val) else 0) := by
  dsimp only
  let Ubar : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U (y.1,t)) y.2
  let Vbar : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2
  let GUbar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GU z i) (y.1,t)) y.2
  let GVbar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GV z i) (y.1,t)) y.2
  let Q : PParabolic.Space n × ℝ → ℝ := Ubar-Vbar
  let GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := GUbar-GVbar
  have hUbar : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Ubar GUbar := by
    have h := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backward_average_hasEnergyOn (ho := ho) hb hU hh (d := b) (e := T)
    exact h
  have hVbar : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Vbar GVbar := by
    have h := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backward_average_hasEnergyOn (ho := ho) hb hV hh (d := b) (e := T)
    exact h
  have hQ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ := by
    change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => Ubar y - Vbar y)
      (fun y => GUbar y - GVbar y)
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hUbar) ho hb hVbar)
  have hUrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (zU t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t.val)) ∧
      (zU t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => GU (x,t.val)) := by
    filter_upwards [hUrep] with t ht
    exact ⟨ht.1.symm,ht.2.symm⟩
  have hUext : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp U hU.value_memLp
  let GUext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := (Set.univ ×ˢ Ioo b T).indicator GU
  have hGUext : MemLp GUext p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) :=
    Wiener.LocalEnergy.Weak.Testing.vectorIndicator_memLp hU.gradient_memLp
  obtain ⟨ZU,hZU,hZUsec⟩ := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.zeroTrace_lift_dirichlet_profile zU hzU U GU hUrep'
  have hZUsec' : ∀ᵐ t ∂volume,
      ((ZU t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U (x,t)) ∧
      ((ZU t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => GUext (x,t)) := by
    simpa only [GUext] using hZUsec
  obtain ⟨W_U,hW_U,hWUsec⟩ := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.zeroTrace_backward_average_slices_raw
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U) GUext hUext hGUext ZU hZU hZUsec' hh
  obtain ⟨ZV,FV,hZV,hFV,hZVsec,hZVout⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_zeroExtended_energy_flux_profiles ho hb hV
  have hVext : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV.value_memLp
  let GVext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := (Set.univ ×ˢ Ioo b T).indicator GV
  have hGVext : MemLp GVext p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) :=
    Wiener.LocalEnergy.Weak.Testing.vectorIndicator_memLp hV.gradient_memLp
  have hZVsecFull : ∀ᵐ t ∂volume,
      ((ZV t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (x,t)) ∧
      ((ZV t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => GVext (x,t)) := by
    have hfull := (ae_restrict_iff' measurableSet_Ioo).mp hZVsec
    filter_upwards [hfull] with t ht
    by_cases hti : t ∈ Ioo b T
    · obtain ⟨hvalue,hgrad,_⟩ := ht hti
      constructor
      · simpa [PParabolic.FunctionSpaces.spatialMeasure,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hti] using hvalue
      · have hgrad' : ((ZV t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => GV (x,t)) := by simpa only [PParabolic.FunctionSpaces.spatialMeasure] using hgrad
        filter_upwards [hgrad'] with x hx
        simpa [GVext,hti] using hx
    · obtain ⟨hZ0,_⟩ := hZVout t hti
      rw [hZ0]
      constructor
      · filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
        have hpoint : ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x = 0 := by
          simpa using hx
        change ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x =
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (x,t)
        rw [hpoint]
        simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hti]
      · filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
        have hpoint : ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
            PParabolic.Space n → PParabolic.HilbertVec n) x = 0 := by
          simpa using hx
        change ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
            PParabolic.Space n → PParabolic.HilbertVec n) x = GVext (x,t)
        rw [hpoint]
        simp [GVext,hti]
  have hVrawNonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t.val) := by
    filter_upwards [hVrep,hVnonneg] with t hrep hpos
    filter_upwards [hrep.1,hpos] with x hx hp
    rw [← hx]
    exact hp
  have hVrawNonnegRestr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hVrawNonneg
  have hVprofileNonnegRestr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ZV t).val.fst x := by
    filter_upwards [hZVsec,hVrawNonnegRestr] with t hs hv
    filter_upwards [hs.1,hv] with x hx hp
    rw [hx]
    exact hp
  have hVprofileNonneg : ∀ᵐ t ∂volume,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ZV t).val.fst x := by
    have hfull := (ae_restrict_iff' measurableSet_Ioo).mp hVprofileNonnegRestr
    filter_upwards [hfull] with t ht
    by_cases hti : t ∈ Ioo b T
    · exact ht hti
    · obtain ⟨hZ0,_⟩ := hZVout t hti
      rw [hZ0]
      have hprof : (WithLp.fst (0 : PParabolic.Sobolev p ho).val) =
          (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := rfl
      rw [hprof]
      filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      have hpoint : ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x = 0 := by
        simpa using hx
      rw [hpoint]
  obtain ⟨hW_V,hWVsec⟩ := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.sobolev_backward_average_slices_raw
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V) GVext hVext hGVext ZV hZV hZVsecFull hh
  let zUbar : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => W_U t.val
  let zVbar : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h ZV t.val
  have hUbarRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => Ubar (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zUbar t).scalarLp ∧
      (fun x => GUbar (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zUbar t).gradientLp := by
    filter_upwards [] with t
    constructor
    · exact (hWUsec t.val).1.symm
    · have hgrad : ∀ x, GUbar (x,t.val) =
          PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
            (fun s => (GUext (x,s)).ofLp i) t.val := by
        intro x
        apply PiLp.ext
        intro i
        exact (Wiener.LocalEnergy.Weak.Testing.backward_average_indicator_coord_eq_source
          (b := b) (T := T) (h := h) (t := t.val) (G := GU) x i).symm
      filter_upwards [hWUsec t.val |>.2] with x hx
      calc
        GUbar (x,t.val) =
            PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
              (fun s => (GUext (x,s)).ofLp i) t.val := hgrad x
        _ = (zUbar t).gradientLp x := hx.symm
  have hVbarRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zVbar t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Vbar (x,t.val)) ∧
      ((zVbar t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => GVbar (x,t.val)) := by
    filter_upwards [] with t
    constructor
    · exact (hWVsec t.val).1
    · have hgrad : ∀ x, GVbar (x,t.val) =
          PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
            (fun s => (GVext (x,s)).ofLp i) t.val := by
        intro x
        apply PiLp.ext
        intro i
        exact (Wiener.LocalEnergy.Weak.Testing.backward_average_indicator_coord_eq_source
          (b := b) (T := T) (h := h) (t := t.val) (G := GV) x i).symm
      filter_upwards [(hWVsec t.val).2] with x hx
      calc
        (zVbar t).val.snd x =
            PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
              (fun s => (GVext (x,s)).ofLp i) t.val := hx
        _ = GVbar (x,t.val) := (hgrad x).symm
  have hVbarNonneg' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (zVbar t).val.fst x := by
    filter_upwards [] with t
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.sobolev_backwardTimeAverage_nonneg
      hZV hVprofileNonneg hh t.val
  obtain ⟨z,hz⟩ := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_original_difference_positive_path
    hUbar hVbar zUbar zVbar hUbarRep hVbarRep hVbarNonneg'
  exact ⟨hQ,⟨z,hz⟩⟩

end Wiener.LocalEnergy.Weak.Testing
end
