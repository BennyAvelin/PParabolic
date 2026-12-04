/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.DirichletAverageSlices
public import PParabolic.Equation.Weak.AveragedResidual.BackwardFlux
public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.Equation.Weak.Renormalized.ShiftedTests
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Sobolev-valued backward averages retain their literal scalar and physical
gradient sections. -/
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.Testing
open Wiener.LocalEnergy.Weak.AveragedResidual
open Wiener.LocalEnergy.Weak.Renormalized

theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.sobolev_backward_average_slices_raw
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}
    (H : PParabolic.Space n × ℝ → ℝ) (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : MemLp H p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume))
    (hK : MemLp K p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume))
    (Z : ℝ → PParabolic.Sobolev p ho) (hZ : MemLp Z p.q volume)
    (hZsec : ∀ᵐ t ∂volume,
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)) ∧
      ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => K (x,t)))
    {δ : ℝ} (hδ : 0 < δ) :
    MemLp (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ Z t) p.q volume ∧
      ∀ t,
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => H (x,s)) t) ∧
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.HilbertVec.ofVec fun i =>
            PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (x,s) i) t) := by
  let W : ℝ → PParabolic.Sobolev p ho := fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ Z t
  have hW : MemLp W p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_backwardTimeAverage p hZ hδ
  refine ⟨?_,?_⟩
  · simpa only [W] using hW
  intro t
  constructor
  · let L : PParabolic.Sobolev p ho →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.Internal.sobolevGraph p ho).subtypeL
    have hLapply (X : PParabolic.Sobolev p ho) : L X = X.val.fst := rfl
    have hL : MemLp (fun s => L (Z s)) p.q volume := L.comp_memLp' hZ
    have hLs : ∀ᵐ s ∂volume,
        (L (Z s) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => H (x,s) := by
      filter_upwards [hZsec] with s hs
      rw [hLapply]
      exact hs.1
    have hsections := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_Lp_sections_sigmaFinite p hH hL hLs δ t
    have hmap := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hZ L δ t
    have hmap' : L (W t) = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => L (Z s)) t := by
      simpa only [W] using hmap
    have hrep := Lp.ext_iff.mp hmap'
    filter_upwards [hrep,hsections] with x hx hs
    rw [hLapply] at hx
    calc
      (W t).val.fst x = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => L (Z s)) t x := by
        exact hx
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => H (x,s)) t := hs
  · have hcoord (i : Fin n) : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
        ((W t).val.snd y).ofLp i =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (y,s) i) t := by
      let S : PParabolic.Sobolev p ho →L[ℝ]
          Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
        PParabolic.Sobolev.gradientContinuousLinearMap (p := p) (ho := ho)
      let P : PParabolic.HilbertVec n →L[ℝ] ℝ :=
        PiLp.proj (p := 2) (β := fun _ : Fin n => ℝ) i
      let PL : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
          Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := P.compLpL p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      let L : PParabolic.Sobolev p ho →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := PL.comp S
      have hLapply (X : PParabolic.Sobolev p ho) : L X = PL (X.val.snd) := by
        simp [L,PL,S,PParabolic.Sobolev.gradientContinuousLinearMap_apply]
      have hS : MemLp (fun s => S (Z s)) p.q volume := S.comp_memLp' hZ
      have hL : MemLp (fun s => L (Z s)) p.q volume := hS.continuousLinearMap_comp PL
      have hLs : ∀ᵐ s ∂volume,
          (L (Z s) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun y => K (y,s) i := by
        filter_upwards [hZsec] with s hs
        filter_upwards [P.coeFn_compLpL ((Z s).val.snd),hs.2] with y hy hg
        calc
          L (Z s) y = PL ((Z s).val.snd) y := by rw [hLapply]
          _ = ((Z s).val.snd y).ofLp i := hy
          _ = K (y,s) i := congrArg (fun v : PParabolic.HilbertVec n => v.ofLp i) hg
      have hsections := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_Lp_sections_sigmaFinite p
        (hK.eval_piLp i) hL hLs δ t
      have hmapS := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hZ S δ t
      have hmapL := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hS PL δ t
      have hmap : L (W t) = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => L (Z s)) t := by
        calc
          L (W t) = PL (S (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ Z t)) := by rfl
          _ = PL (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => S (Z s)) t) :=
            congrArg PL hmapS
          _ = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => L (Z s)) t := by
            simpa only [L,ContinuousLinearMap.comp_apply] using hmapL
      have hrep := Lp.ext_iff.mp hmap
      have hcoordRep := P.coeFn_compLpL ((W t).val.snd)
      filter_upwards [hcoordRep,hrep,hsections] with y hy hr hs
      have hchain := hy.symm.trans (hr.trans hs)
      simpa only [P,PiLp.proj_apply] using hchain
    have hall : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
        ((W t).val.snd y).ofLp i =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (y,s) i) t :=
      Filter.eventually_all.mpr hcoord
    filter_upwards [hall] with y hy
    apply PiLp.ext
    intro i
    simpa only [PParabolic.HilbertVec.ofVec,PiLp.toLp_apply] using hy i

theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backward_average_hasEnergyOn
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}
    {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {h d e : ℝ} (hh : 0 < h) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D d e
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2)
      (fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i)
          (y.1,t)) y.2) := by
  let Vavg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h b T V
  let Gavg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h b T G
  let Vshift := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (-h)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D (d-h) (e-h) Vavg)
  let Gshift := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (-h)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D (d-h) (e-h) Gavg)
  have hAvg : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D (d-h) (e-h) Vavg Gavg :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh (d-h) (e-h)
  have hShift : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D d e Vshift Gshift :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.shifted_hasEnergyOn ho hAvg (-h) d e
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d e = volume.restrict (PParabolic.spaceTimeCylinder D d e) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hVeq : Vshift =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d e]
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2) := by
    rw [hmeasure]
    filter_upwards [ae_restrict_mem (ho.measurableSet.prod measurableSet_Ioo)] with y hy
    change y.1 ∈ D ∧ y.2 ∈ Ioo d e at hy
    rcases hy with ⟨hyD,hyT⟩
    have htime : y.2-h ∈ Ioo (d-h) (e-h) := by
      constructor <;> linarith [hyT.1,hyT.2]
    change (PParabolic.spaceTimeCylinder D (d-h) (e-h)).indicator Vavg (y.1,y.2-h) = _
    rw [Set.indicator_of_mem (show (y.1,y.2-h) ∈ PParabolic.spaceTimeCylinder D (d-h) (e-h) from
      ⟨hyD,htime⟩)]
    have hback : PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2 =
        PParabolic.Analysis.Internal.movingTimeAverage h
          (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) (y.2-h) := by
      have h := PParabolic.Equation.Internal.LocalEnergy.Weak.backward_average_eq_forward_shift
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) hh (y.2-h)
      convert h using 1
      ring_nf
    simpa only [Vavg,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue] using hback.symm
  have hGeq : Gshift =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d e]
      (fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i)
          (y.1,t)) y.2) := by
    rw [hmeasure]
    filter_upwards [ae_restrict_mem (ho.measurableSet.prod measurableSet_Ioo)] with y hy
    change y.1 ∈ D ∧ y.2 ∈ Ioo d e at hy
    rcases hy with ⟨hyD,hyT⟩
    have htime : y.2-h ∈ Ioo (d-h) (e-h) := by
      constructor <;> linarith [hyT.1,hyT.2]
    apply PiLp.ext
    intro i
    change ((PParabolic.spaceTimeCylinder D (d-h) (e-h)).indicator Gavg (y.1,y.2-h)).ofLp i = _
    rw [Set.indicator_of_mem (show (y.1,y.2-h) ∈ PParabolic.spaceTimeCylinder D (d-h) (e-h) from
      ⟨hyD,htime⟩)]
    have hback : PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i)
          (y.1,t)) y.2 =
        PParabolic.Analysis.Internal.movingTimeAverage h
          (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i)
            (y.1,t)) (y.2-h) := by
      have h := PParabolic.Equation.Internal.LocalEnergy.Weak.backward_average_eq_forward_shift
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i)
          (y.1,t)) hh (y.2-h)
      convert h using 1
      ring_nf
    simpa only [Gavg,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient,PParabolic.HilbertVec.ofVec,PiLp.toLp_apply]
      using hback.symm
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hShift) hVeq hGeq)

end Wiener.LocalEnergy.Weak.Testing
end
