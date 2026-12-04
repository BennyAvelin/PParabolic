/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.AverageSliceRepresentatives
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Zero-trace Dirichlet slices for auxiliary backward averages. -/
public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Wiener.LocalEnergy.Weak.Testing

/-- A whole-line zero-trace profile retains its literal scalar and physical
gradient representatives under backward Bochner averaging. -/
theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.zeroTrace_backward_average_slices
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
    (hH0 : ∀ᵐ z ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod volume), 0 ≤ H z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp W p.q volume ∧
      ∀ᵐ t ∂volume,
        ((W t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => H (x,s)) t) 0) ∧
        ((W t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.HilbertVec.ofVec fun i =>
            PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (x,s) i) t) := by
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let W : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => E.symm (Z t)
  have hW : MemLp W p.q volume := E.symm.toContinuousLinearMap.comp_memLp' hZ
  have hWsec : ∀ᵐ t ∂volume,
      ((W t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)) ∧
      ((W t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => K (x,t)) := by
    filter_upwards [hZsec] with t ht
    simpa only [W,E,PParabolic.FunctionSpaces.DirichletSpace.scalarLp,PParabolic.FunctionSpaces.DirichletSpace.gradientLp,
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.fromClass,PParabolic.FunctionSpaces.DirichletSpace.toClass_fromClass] using ht
  have hS : MemLp (fun t => (W t).scalarLp) p.q volume :=
    (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap
      (hn := hn) (p := p) (ho := ho) (hb := hb)).comp_memLp' hW
  have hG : MemLp (fun t => (W t).gradientLp) p.q volume :=
    (PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap
      (hn := hn) (p := p) (ho := ho) (hb := hb)).comp_memLp' hW
  have hHsections : ∀ᵐ t ∂volume, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ H (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hH0)
  have hS0 : ∀ᵐ t ∂volume, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ ((W t).scalarLp : PParabolic.Space n → ℝ) x := by
    filter_upwards [hWsec,hHsections] with t ht ht0
    filter_upwards [ht.1,ht0] with x hx hx0
    rw [hx]
    exact hx0
  have havgS := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_nonneg p hS0 hδ
  refine ⟨fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W t, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_backwardTimeAverage p hW hδ, ?_⟩
  filter_upwards [hWsec] with t ht
  constructor
  · have hmap := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hW
      (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap
        (hn := hn) (p := p) (ho := ho) (hb := hb)) δ t
    have hmap' : (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W t).scalarLp =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => (W s).scalarLp) t := by
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap_apply] using hmap
    have hrep := Lp.ext_iff.mp hmap'
    have hsections := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_Lp_sections_sigmaFinite p hH hS
      (hWsec.mono fun _ hs => hs.1) δ t
    have hnonneg := havgS t
    filter_upwards [hrep,hsections,hnonneg] with x hx hs hx0
    have hx0' : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => H (x,s)) t := by
      rw [← hs]
      exact hx0
    calc
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W t).scalarLp x =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => (W s).scalarLp) t x := hx
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => H (x,s)) t := hs
      _ = max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => H (x,s)) t) 0 :=
        (max_eq_left hx0').symm
  · have hmap := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hW
      (PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap
        (hn := hn) (p := p) (ho := ho) (hb := hb)) δ t
    have hmap' : (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W t).gradientLp =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => (W s).gradientLp) t := by
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap_apply] using hmap
    have hcoord (i : Fin n) : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W t).gradientLp y).ofLp i =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (y,s) i) t := by
      let P : PParabolic.HilbertVec n →L[ℝ] ℝ :=
        PiLp.proj (p := 2) (β := fun _ : Fin n => ℝ) i
      let L : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
          Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := P.compLpL p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      have hLi : MemLp (fun s => L ((W s).gradientLp)) p.q volume :=
        hG.continuousLinearMap_comp L
      have hLsections : ∀ᵐ s ∂volume,
          (L ((W s).gradientLp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun y => K (y,s) i := by
        filter_upwards [hWsec] with s hs
        filter_upwards [P.coeFn_compLpL ((W s).gradientLp),hs.2] with y hy hg
        calc
          L ((W s).gradientLp) y = ((W s).gradientLp y).ofLp i := by
            simpa only [P,PiLp.proj_apply] using hy
          _ = K (y,s) i := congrArg (fun v : PParabolic.HilbertVec n => v.ofLp i) hg
      have hsections := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_Lp_sections_sigmaFinite p
        (hK.eval_piLp i) hLi hLsections δ t
      have hmapL := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hG L δ t
      have hmapCoord : L ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W t).gradientLp) =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => L ((W s).gradientLp)) t := by
        exact (congrArg L hmap').trans hmapL
      have hcoordRep := P.coeFn_compLpL ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W t).gradientLp)
      have hcoordAvg := Lp.ext_iff.mp hmapCoord
      filter_upwards [hcoordRep,hcoordAvg,hsections] with y hy hr hs
      have hchain := hy.symm.trans (hr.trans hs)
      simpa only [P,PiLp.proj_apply] using hchain
    have hall : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ W t).gradientLp y).ofLp i =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => K (y,s) i) t :=
      Filter.eventually_all.mpr hcoord
    filter_upwards [hall] with y hy
    apply PiLp.ext
    intro i
    simpa only [PParabolic.HilbertVec.ofVec,PiLp.toLp_apply] using hy i

end Wiener.LocalEnergy.Weak.Testing
end
