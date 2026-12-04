/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.AuxiliaryTestApproximation
public import PParabolic.Equation.Weak.Basic.Restriction
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Shift the zero-trace slice construction to any strictly later source
interval. The later starting time is what makes its smooth tests admissible
for a fixed-width backward residual. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.Testing
open LocalEnergy.Weak LocalEnergy.Weak.AveragedResidual

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.exists_smooth_capped_difference_backward_test_shifted
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b b' T a c : ℝ}
    (hbb' : b < b') (hb'a : b' < a) (hac : a < c) (hcT : c < T)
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
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b' T
        (fun v => Gsrc v i) (y.1,s)) y.2
    let W := fun y : PParabolic.Space n × ℝ => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b' T Hsrc (y.1,s)) y.2) 0
    let f := fun y : PParabolic.Space n × ℝ => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
    let g := fun y : PParabolic.Space n × ℝ => η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
    let q := fun y : PParabolic.Space n × ℝ => deriv (fun t => f (y.1,t)) y.2
    ∃ (a' c' : ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ), b' < a' ∧ a' < c' ∧ c' < T ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
        tsupport (v j) ⊆ D ×ˢ Icc a' c' ∧ ∀ y, |v j y| ≤ k) ∧
      Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.q
        (volume.restrict (D ×ˢ Ioo b' T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun j => eLpNorm
        (fun y => fderiv ℝ (v j) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)-g y i) p.q
        (volume.restrict (D ×ˢ Ioo b' T))) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (fun y => fderiv ℝ (v j) y (0,1)-q y) 1
        (volume.restrict (D ×ˢ Ioo b' T))) atTop (𝓝 0) ∧
      (∀ j y, 0 ≤ v j y) := by
  let ht : Ioo b' T ⊆ Ioo b T := fun _ hy => ⟨hbb'.trans hy.1,hy.2⟩
  have hQ' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b' T Q GQ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hQ) (by intro x hx; exact hx) ht)
  let z' : PParabolic.FunctionSpaces.Evolution.Time b' T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    z ⟨t.val,⟨hbb'.trans t.property.1,t.property.2⟩⟩
  let zextB : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    if ht : t ∈ Ioo b T then z ⟨t,ht⟩ else 0
  let zext : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    if ht : t ∈ Ioo b' T then z ⟨t,⟨hbb'.trans ht.1,ht.2⟩⟩ else 0
  have hzsecB : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((zextB t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (Q (x,t)) 0) ∧
      ((zextB t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Q (x,t) then GQ (x,t) else 0) := by
    have hsub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((zextB t.val).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (Q (x,t.val)) 0) ∧
        ((zextB t.val).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < Q (x,t.val) then GQ (x,t.val) else 0) := by
      filter_upwards [hzsec] with t hts
      have heq : zextB t.val = z t := by
        dsimp [zextB]
        rw [dif_pos t.property]
      rw [heq]
      exact hts
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsub
  have hzsecReal : ∀ᵐ t ∂volume.restrict (Ioo b' T),
      ((zext t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (Q (x,t)) 0) ∧
      ((zext t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Q (x,t) then GQ (x,t) else 0) := by
    have hs := ae_mono (Measure.restrict_mono ht le_rfl) hzsecB
    filter_upwards [hs, ae_restrict_mem measurableSet_Ioo] with t hts hti
    have htiB : t ∈ Ioo b T := ⟨hbb'.trans hti.1,hti.2⟩
    have hz : zext t = zextB t := by
      dsimp [zext, zextB]
      rw [dif_pos hti, dif_pos htiB]
    simpa [hz] using hts
  have hzsec' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b' T,
      ((z' t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (Q (x,t.val)) 0) ∧
      ((z' t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Q (x,t.val) then GQ (x,t.val) else 0) := by
    have hsub := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (P := fun t : ℝ =>
        ((zext t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (Q (x,t)) 0) ∧
        ((zext t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < Q (x,t) then GQ (x,t) else 0))).mpr hzsecReal
    filter_upwards [hsub] with t htsec
    have hzt : zext t.val = z' t := by
      dsimp [zext, z']
      rw [dif_pos t.property]
    simpa [hzt] using htsec
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.exists_smooth_capped_difference_backward_test
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      (b := b') (T := T) (a := a) (c := c) hb'a hac hcT hQ' z' hzsec'
      hk hδ η hη hcη hη01 hsη

end Wiener.LocalEnergy.Weak.Testing
