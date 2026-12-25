/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.AuxiliaryZeroTraceSlices
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.TestApproximation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Genuine capped-gradient slices give the mixed-test approximation
theorem. -/
public section
noncomputable section
open MeasureTheory Set
open Filter
open scoped ENNReal Topology
open Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.Testing
open LocalEnergy.Weak LocalEnergy.Weak.AveragedResidual

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.exists_smooth_capped_difference_backward_test
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T a c : ℝ}
    (hba : b < a) (hac : a < c) (hcT : c < T)
    {Q : PParabolic.Space n × ℝ → ℝ} {GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hQ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (Q (x,t.val)) 0) ∧
      ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Q (x,t.val) then GQ (x,t.val) else 0))
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hsη : tsupport η ⊆ Icc a c) :
    let Hsrc : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
    let Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      if 0 < Q y ∧ Q y < k then GQ y else 0
    let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun v => Gsrc v i) (y.1,s)) y.2
    let W := fun y : PParabolic.Space n × ℝ => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc (y.1,s)) y.2) 0
    let f := fun y : PParabolic.Space n × ℝ => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
    let g := fun y : PParabolic.Space n × ℝ => η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
    let q := fun y : PParabolic.Space n × ℝ => deriv (fun t => f (y.1,t)) y.2
    ∃ (a' c' : ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ), b < a' ∧ a' < c' ∧ c' < T ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
        tsupport (v j) ⊆ D ×ˢ Icc a' c' ∧ ∀ y, |v j y| ≤ k) ∧
      Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun j => eLpNorm
        (fun y => fderiv ℝ (v j) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)-g y i) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (fun y => fderiv ℝ (v j) y (0,1)-q y) 1
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ j y, 0 ≤ v j y) := by
  let Hsrc : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Q y)
  let Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0 < Q y ∧ Q y < k then GQ y else 0
  let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
      (fun v => Gsrc v i) (y.1,s)) y.2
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
  have hHE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Hsrc Gsrc := by
    have hcap := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hN) ho hb 0 k hk)
    simpa [Hsrc,Gsrc,N,GN,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,hcond,and_comm] using hcap
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let μfull := μ.prod (volume : Measure ℝ)
  let μcyl := volume.restrict (D ×ˢ Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hmeasure : μcyl = μ.prod (volume.restrict (Ioo b T)) := by
    dsimp only [μcyl,μ]
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  have hle : μcyl ≤ μfull := by
    rw [hmeasure]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hV : AEStronglyMeasurable Hsrc (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    hHE.value_memLp.aestronglyMeasurable
  have hVB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖Hsrc y‖ ≤ k := by
    filter_upwards [] with y
    have hpos : 0 ≤ min k (max (Q y) 0) := le_min hk.le (le_max_right _ _)
    change ‖min k (max (Q y) 0)‖ ≤ k
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    exact min_le_left _ _
  have hHavg : MemLp Havg p.q μfull := by
    apply MemLp.of_eval_piLp
    intro i
    have hKi : MemLp (fun y => Gsrc y i) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      hHE.gradient_memLp.eval_piLp i
    have hKext := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => Gsrc y i) hKi
    simpa only [Havg,PParabolic.HilbertVec.ofVec,PiLp.toLp_apply,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μ p hKext hδ)
  have hHavgCyl : MemLp Havg p.q μcyl := hHavg.mono_measure hle
  obtain ⟨w,hw,hsec0⟩ := PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_capped_difference_auxiliary_backward_slices
    hQ z hzsec hk hδ
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
          (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc (x,s)) t) 0) ∧
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Havg (x,t)) := by
    filter_upwards [hsec0.filter_mono (ae_mono Measure.restrict_le_self)] with t ht
    have hgradEq (x : PParabolic.Space n) :
        PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
          (fun s => ((Set.univ ×ˢ Ioo b T).indicator
            (fun y => if 0 < Q y ∧ Q y < k then GQ y else 0) (x,s)).ofLp i) t) =
          Havg (x,t) := by
      apply PiLp.ext
      intro i
      change PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
          (fun s => ((Set.univ ×ˢ Ioo b T).indicator
            (fun y => if 0 < Q y ∧ Q y < k then GQ y else 0) (x,s)).ofLp i) t =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
          (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun v => Gsrc v i) (x,s)) t
      congr 1
      funext s
      by_cases hs : (x,s) ∈ Set.univ ×ˢ Ioo b T
      · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,Gsrc,hs]
      · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,Gsrc,hs]
    exact ⟨ht.1, ht.2.trans (Eventually.of_forall hgradEq)⟩
  simpa only [Hsrc,Havg] using
    (PParabolic.Regularity.Internal.Evolution.Penalty.exists_smooth_capped_backward_test
      (n := n) (hn := hn) p ho hb b T a c hba hac hcT Hsrc hV k hk.le hVB
      hδ w Havg hHavgCyl hsec η hη hcη hη01 hsη k hk.le)

end Wiener.LocalEnergy.Weak.Testing
end
