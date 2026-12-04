/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.ZeroTraceSlices
public import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! The source cap inherits genuine zero-trace slices before auxiliary time
averaging. -/
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.Testing
open LocalEnergy.Weak LocalEnergy.Weak.AveragedResidual

/-- Cap a zero-trace positive-difference path, retain the actual capped
spatial gradient, and produce the slices required by the auxiliary test. -/
theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_capped_difference_auxiliary_backward_slices
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {Q : PParabolic.Space n × ℝ → ℝ} {GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hQ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (Q (x,t.val)) 0) ∧
      ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Q (x,t.val) then GQ (x,t.val) else 0))
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    ∃ W : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp W p.q volume ∧
      ∀ᵐ t ∂volume,
        ((W t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
            (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
              (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)) (x,s)) t) 0) ∧
        ((W t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
            (fun s => ((Set.univ ×ˢ Ioo b T).indicator
              (fun y => if 0 < Q y ∧ Q y < k then GQ y else 0) (x,s)) i) t) := by
  let H : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
  let K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0 < Q y ∧ Q y < k then GQ y else 0
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -Q y
  let GN : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -GQ y
  have hN : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T N GN := by
    simpa only [N,GN] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hQ))
  have hcond (y : PParabolic.Space n × ℝ) :
      (0-k < N y ∧ N y < 0) ↔ 0 < Q y ∧ Q y < k := by
    constructor
    · rintro ⟨h1,h2⟩
      dsimp only [N] at h1 h2
      constructor <;> linarith
    · rintro ⟨h1,h2⟩
      constructor <;> dsimp only [N] <;> linarith
  have hHE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T H K := by
    have hcap := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hN) ho hb 0 k hk)
    simpa [H,K,N,GN,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,hcond,and_comm] using hcap
  have hzeroK := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hQ) ho hb k)
  have htraceTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => H (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.toW1pFunction.toFun ∧
        (fun x i => K (x,t.val) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x i => v.toW1pFunction.grad x i := by
    have hzeroT : ∀ᵐ t ∂volume.restrict (Ioo b T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, Q (x,t) = k → GQ (x,t) = 0 := by
      exact Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo b T))
          (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hzeroK)
    have hzeroTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, Q (x,t.val) = k → GQ (x,t.val) = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hzeroT
    filter_upwards [hzsec,hzeroTime] with t ht htk
    obtain ⟨u,huval,hugrad⟩ := (z t).toClass.property
    obtain ⟨v,hvval,hvgrad⟩ := PParabolic.Existence.Internal.exists_w10p_cappedPositivePart ho p u hk.le
    have huQ : u.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => max (Q (x,t)) 0) :=
      huval.symm.trans ht.1
    refine ⟨v,?_,?_⟩
    · filter_upwards [huQ] with x hx
      calc
        H (x,t) = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (max (Q (x,t)) 0) := by
          change min k (max (Q (x,t)) 0) =
            min k (max (max (Q (x,t)) 0) 0)
          rw [max_eq_left (le_max_right (Q (x,t)) 0)]
        _ = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (u.toW1pFunction.toFun x) := by rw [← hx]
        _ = v.toW1pFunction.toFun x := (congrFun hvval x).symm
    · filter_upwards [ht.2,hugrad,huQ,htk] with x hzg hzg' hx hxk
      funext i
      change K (x,t) i = v.toW1pFunction.grad x i
      have hvg := congrFun (congrFun hvgrad x) i
      change (if 0 < Q (x,t) ∧ Q (x,t) < k then GQ (x,t) else 0) i =
        v.toW1pFunction.grad x i
      rw [hvg]
      have hgrad :
          u.toW1pFunction.grad x i =
            (if 0 < Q (x,t) then GQ (x,t) else 0) i := by
        have h1 := hzg'
        have h2 := hzg
        change (z t).gradientLp x = PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x) at h1
        rw [h1] at h2
        have hcoord := congrArg (fun a : PParabolic.HilbertVec n => a i) h2.symm
        exact hcoord.symm
      by_cases hq : 0 < Q (x,t)
      · by_cases hqk : Q (x,t) < k
        · have hval : u.toW1pFunction.toFun x = Q (x,t) := by
            calc
              u.toW1pFunction.toFun x = max (Q (x,t)) 0 := hx
              _ = Q (x,t) := max_eq_left hq.le
          have hmask : 0 < u.toW1pFunction.toFun x ∧
              u.toW1pFunction.toFun x ≤ k := by
            rw [hval]
            exact ⟨hq,hqk.le⟩
          rw [if_pos ⟨hq,hqk⟩,if_pos hmask]
          simpa [hq] using hgrad.symm
        · by_cases heq : Q (x,t) = k
          · have hG0 := hxk heq
            have hval : u.toW1pFunction.toFun x = k := by
              calc
                u.toW1pFunction.toFun x = max (Q (x,t)) 0 := hx
                _ = Q (x,t) := max_eq_left hq.le
                _ = k := heq
            have hmask : 0 < u.toW1pFunction.toFun x ∧
                u.toW1pFunction.toFun x ≤ k := by rw [hval]; exact ⟨hk,le_rfl⟩
            have hnot : ¬(0 < Q (x,t) ∧ Q (x,t) < k) := by
              rintro ⟨_,h⟩
              rw [heq] at h
              exact (lt_irrefl _ h)
            rw [if_neg hnot,if_pos hmask]
            simpa [hq,hG0] using hgrad.symm
          · have hgt : k < Q (x,t) :=
              lt_of_le_of_ne (le_of_not_gt hqk) (Ne.symm heq)
            have hval : u.toW1pFunction.toFun x = Q (x,t) := by
              calc
                u.toW1pFunction.toFun x = max (Q (x,t)) 0 := hx
                _ = Q (x,t) := max_eq_left hq.le
            have hmask : ¬ (0 < u.toW1pFunction.toFun x ∧
                u.toW1pFunction.toFun x ≤ k) := by
              rw [hval]
              exact fun hh => (not_le_of_gt hgt) hh.2
            have hnot : ¬(0 < Q (x,t) ∧ Q (x,t) < k) := by
              rintro ⟨_,h⟩
              exact (not_lt_of_ge hgt.le) h
            rw [if_neg hnot,if_neg hmask]
            simp
      · have hqle : Q (x,t) ≤ 0 := le_of_not_gt hq
        have hval : u.toW1pFunction.toFun x = 0 := by
          calc
            u.toW1pFunction.toFun x = max (Q (x,t)) 0 := hx
            _ = 0 := max_eq_right hqle
        have hmask : ¬ (0 < u.toW1pFunction.toFun x ∧
            u.toW1pFunction.toFun x ≤ k) := by
          rw [hval]
          simp
        have hnot : ¬(0 < Q (x,t) ∧ Q (x,t) < k) := by
          intro h
          exact hq h.1
        rw [if_neg hnot,if_neg hmask]
        simp
  have htrace : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => H (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.toW1pFunction.toFun ∧
        (fun x i => K (x,t) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x i => v.toW1pFunction.grad x i :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp htraceTime
  obtain ⟨Z,hZ,hZout,hZsec⟩ :=
    PParabolic.Existence.Internal.exists_global_raw_zeroTrace_profile p D ho b T H K
      hHE.value_memLp hHE.gradient_memLp htrace
  let Hext : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H
  let Kext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    (Set.univ ×ˢ Ioo b T).indicator K
  have hHext : MemLp Hext p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp H hHE.value_memLp
  have hKext : MemLp Kext p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) := by
    apply MemLp.of_eval_piLp
    intro i
    have hKi := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => K y i)
      (hHE.gradient_memLp.eval_piLp i)
    have hKiEq : (fun y => Kext y i) =ᵐ[((PParabolic.FunctionSpaces.spatialMeasure D).prod volume)]
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => K y i) := by
      filter_upwards [] with y
      by_cases hy : y ∈ univ ×ˢ Ioo b T
      · simp [Kext,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hy]
      · simp [Kext,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hy]
    exact hKi.ae_eq hKiEq.symm
  have hZsec' : ∀ᵐ t ∂volume,
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => Hext (x,t)) ∧
      ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Kext (x,t)) := by
    filter_upwards [hZsec] with t ht
    exact ⟨ht.1,ht.2⟩
  have hH0 : ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure D).prod volume), 0 ≤ Hext y := by
    filter_upwards [] with y
    by_cases hy : y.2 ∈ Ioo b T
    · have hmem : y ∈ univ ×ˢ Ioo b T := ⟨mem_univ _,hy⟩
      change 0 ≤ (Set.univ ×ˢ Ioo b T).indicator H y
      rw [Set.indicator_of_mem hmem]
      exact le_min hk.le (le_max_right _ _)
    · have hmem : y ∉ univ ×ˢ Ioo b T := fun h => hy h.2
      change 0 ≤ (Set.univ ×ˢ Ioo b T).indicator H y
      rw [Set.indicator_of_notMem hmem]
  obtain ⟨W,hW,hWsec⟩ := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.zeroTrace_backward_average_slices
    Hext Kext hHext hKext Z hZ hZsec' hH0 hδ
  refine ⟨W,hW,?_⟩
  simpa only [Hext,Kext,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,H,K] using hWsec

end Wiener.LocalEnergy.Weak.Testing
end
