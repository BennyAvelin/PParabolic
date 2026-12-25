/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.WidthLimits
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.AuxiliaryFixedWidthResidual
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalFixedWidthResidual
import PParabolic.Analysis.LpSections
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak.AveragedResidual
open Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Weak.Testing

private theorem ae_sourceTimeExtension_section
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ} {p : PParabolic.Exponent}
    (hD : Bornology.IsBounded D) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    ∀ᵐ x ∂(volume.restrict D),
      MemLp (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f (x,t)) p.q volume := by
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo b T)
  let μfull : Measure (PParabolic.Space n × ℝ) := μx.prod μt
  have hμx : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have hμt : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μx := hμx
  let : IsFiniteMeasure μt := hμt
  have hfprod : MemLp f p.q μfull := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, μfull, μx, μt] using hf
  have hswap : MeasurePreserving Prod.swap (μt.prod μx) μfull :=
    MeasureTheory.Measure.measurePreserving_swap
      (μ := μt) (ν := μx)
  have hfswap : MemLp (fun y : ℝ × PParabolic.Space n => f (y.2,y.1)) p.q (μt.prod μx) := by
    simpa only [Function.comp_def, Prod.swap] using
      (hfprod.comp_measurePreserving hswap)
  have hsec : ∀ᵐ x ∂μx, MemLp (fun t : ℝ => f (x,t)) p.q μt := by
    simpa only [Function.comp_def, Prod.swap] using
      (PParabolic.Analysis.Internal.ae_memLp_sections p hfswap)
  filter_upwards [hsec] with x hx
  have heq : (fun t : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f (x,t)) =
      (Ioo b T).indicator (fun t => f (x,t)) := by
    funext t
    change (univ ×ˢ Ioo b T).indicator f (x,t) = _
    simp [Set.indicator_apply]
  rw [heq, MeasureTheory.memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  exact hx

/-- Assuming the weak supersolution `hv`, slice identities `hzvs` and
`hshare`, and full-energy majorants `hve` and `hU`, the two-width residual
distribution inequality holds. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.weakMajorant_capped_time_distribution
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hu0 : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G)
    (hv0 : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z)
    (zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (hzv : MemLp zv p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzvs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => v (x,t.val)) ∧
      ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val)))
    (k : ℝ) (hk : 0 < k)
    (U : PParabolic.Space n × ℝ → ℝ) (GU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) :
    let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zv t) (-zu t)
    let E := fun t => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((w t).scalarLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
    let A := fun t => ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
      (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x ≤ k then
        (w t).gradientLp x else 0) ∂PParabolic.FunctionSpaces.spatialMeasure D
    let L := fun t => ∫ x, g x t (u.interior t x)*
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k ((w t).scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
    Integrable E (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable A (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable L (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ t, A t*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        (∫ t, E t*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)+
          ∫ t, L t*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  obtain ⟨R,hRval,hRmem,_hback⟩ :=
    hu.backward_difference_residual_of_joint_energy hp hbt hg U GU hU hshare v G hv hve
  have hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zu t).scalarLp ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zu t).gradientLp := by
    filter_upwards [hshare,hu.2.2.1] with t hs ht
    refine ⟨?_,hs.2⟩
    calc
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) := hs.1
      _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zu t) : PParabolic.Space n → ℝ) :=
        Eventually.of_forall fun x => congrFun (congrArg
          (fun z : PParabolic.FunctionSpaces.ValueLp D => (z : PParabolic.Space n → ℝ)) ht.symm) x
      _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).scalarLp : PParabolic.Space n → ℝ) :=
        PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (zu t)
  have hfinite :
      let Q := fun y => U y-v y
      let F := fun y => PParabolic.Equation.pFlux p (GU y)-PParabolic.Equation.pFlux p (G y)
      let GQ := fun y => GU y-G y
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      ∃ εδ : ℝ, 0 < εδ ∧ ∀ δ : ℝ, 0 < δ → δ < εδ →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q
      let F0 := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => F y i)
      let R0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
      let B := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => Q0 (y.1,t)) y.2
      let GB := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GQ z i) (y.1,t)) y.2
      let H := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)
      let GH := fun y => if 0 < B y ∧ B y < k then GB y else 0
      let C := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
      let GC := fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GH z i) (y.1,t)) y.2
      let f := fun y => θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (C y)
      let Gtest := fun y => θ y.2 •
        (if 0 < max (C y) 0 ∧ max (C y) 0 ≤ k then GC y else 0)
      Integrable (fun y => h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y) μ ∧
      (∀ i, Integrable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*Gtest y i) μ) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y) μ ∧
      (∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*f y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*Gtest y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*f y ∂μ) ≤ 0 := by
    dsimp only
    intro θ hθ hcθ hsθ hθ01
    let mid : ℝ := b+(T-b)/2
    let K : Set ℝ := tsupport θ ∪ {mid}
    have hmidb : b < mid := by dsimp [mid]; linarith
    have hmidT : mid < T := by dsimp [mid]; linarith
    have hKcompact : IsCompact K := by
      dsimp only [K]
      exact hcθ.union isCompact_singleton
    have hmidK : mid ∈ K := by dsimp [K]; simp
    obtain ⟨x0,hmin⟩ := hKcompact.exists_isLeast ⟨mid,hmidK⟩
    obtain ⟨x1,hmax⟩ := hKcompact.exists_isGreatest ⟨mid,hmidK⟩
    have hx0 : x0 ∈ K := hmin.1
    have hx1 : x1 ∈ K := hmax.1
    have hbx0 : b < x0 := by
      rcases hx0 with hx0 | hx0
      · exact (hsθ hx0).1
      · have : x0 = mid := by simpa using hx0
        rw [this]
        exact hmidb
    have hx1T : x1 < T := by
      rcases hx1 with hx1 | hx1
      · exact (hsθ hx1).2
      · have : x1 = mid := by simpa using hx1
        rw [this]
        exact hmidT
    have hx0x1 : x0 ≤ x1 := hmin.2 hx1
    let a : ℝ := (b+x0)/2
    let c : ℝ := (x1+T)/2
    have hba : b < a := by dsimp [a]; linarith
    have hac : a < c := by dsimp [a,c]; linarith
    have hcT : c < T := by dsimp [c]; linarith
    have hsη : tsupport θ ⊆ Icc a c := by
      intro t ht
      have hx0t : x0 ≤ t := hmin.2 (Or.inl ht)
      have htx1 : t ≤ x1 := hmax.2 (Or.inl ht)
      constructor <;> dsimp [a,c] <;> linarith
    let ε : ℝ := (a-b)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    refine ⟨ε,hε,?_⟩
    intro h hh hsmall
    have houter : b+2*h < a := by dsimp [ε] at hsmall; linarith
    let εδ : ℝ := a-(b+2*h)
    have hεδ : 0 < εδ := by dsimp [εδ]; linarith
    refine ⟨εδ,hεδ,?_⟩
    intro δ hδ hsmallδ
    have haux : δ < a-(b+2*h) := by dsimp [εδ] at hsmallδ; exact hsmallδ
    have hUsec := Wiener.LocalEnergy.Weak.AveragedResidual.ae_sourceTimeExtension_section (p := p) hb U hU.value_memLp
    have hVsec := Wiener.LocalEnergy.Weak.AveragedResidual.ae_sourceTimeExtension_section (p := p) hb v hve.value_memLp
    have hGUsec (i : Fin n) := Wiener.LocalEnergy.Weak.AveragedResidual.ae_sourceTimeExtension_section (p := p) hb
      (fun y => GU y i) (hU.gradient_memLp.eval_piLp i)
    have hGVsec (i : Fin n) := Wiener.LocalEnergy.Weak.AveragedResidual.ae_sourceTimeExtension_section (p := p) hb
      (fun y => G y i) (hve.gradient_memLp.eval_piLp i)
    have hGUall : ∀ᵐ x ∂(volume.restrict D), ∀ i : Fin n,
        MemLp (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => GU y i) (x,t)) p.q volume :=
      ae_all_iff.mpr hGUsec
    have hGVall : ∀ᵐ x ∂(volume.restrict D), ∀ i : Fin n,
        MemLp (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => G y i) (x,t)) p.q volume :=
      ae_all_iff.mpr hGVsec
    let good : PParabolic.Space n → Prop := fun x =>
      MemLp (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U (x,t)) p.q volume ∧
      MemLp (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T v (x,t)) p.q volume ∧
      (∀ i : Fin n, MemLp
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => GU y i) (x,t)) p.q volume) ∧
      (∀ i : Fin n, MemLp
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => G y i) (x,t)) p.q volume)
    have hgood : ∀ᵐ x ∂(volume.restrict D), good x := by
      filter_upwards [hUsec,hVsec,hGUall,hGVall] with x hxU hxV hxGU hxGV
      exact ⟨hxU,hxV,hxGU,hxGV⟩
    let bad : Set (PParabolic.Space n) := {x | ¬ good x}
    have hbad : (volume.restrict D) bad = 0 := by
      simpa only [bad] using (ae_iff.mp hgood)
    obtain ⟨N,hbadN,hNm,hN0⟩ := exists_measurable_superset_of_null hbad
    have hnotN : ∀ᵐ x ∂(volume.restrict D), x ∉ N := by
      apply ae_iff.mpr
      simpa using hN0
    let μfull : Measure (PParabolic.Space n × ℝ) := (volume.restrict D).prod volume
    have hnotNprod : ∀ᵐ y ∂μfull, y.1 ∉ N := by
      apply (Measure.ae_prod_iff_ae_ae (hNm.compl.preimage measurable_fst)).2
      filter_upwards [hnotN] with x hx
      exact Eventually.of_forall fun _ => hx
    let Qbar : PParabolic.Space n × ℝ → ℝ := fun y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U (y.1,t)) y.2-
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T v (y.1,t)) y.2
    let GQbar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GU z i) (y.1,t)) y.2)-
      PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => G z i) (y.1,t)) y.2)
    let Hsrc : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
    let Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      if 0 < Qbar y ∧ Qbar y < k then GQbar y else 0
    let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun z => Gsrc z i) (y.1,s)) y.2
    let W : PParabolic.Space n × ℝ → ℝ := fun y => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc (y.1,s)) y.2) 0
    let fQ : PParabolic.Space n × ℝ → ℝ := fun y => θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
    let GQtest : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      θ y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
    let Q0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => U y-v y)
    let F0 : Fin n → PParabolic.Space n × ℝ → ℝ := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
      (fun y => PParabolic.Equation.pFlux p (GU y) i-PParabolic.Equation.pFlux p (G y) i)
    let R0 : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R
    let B : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => Q0 (y.1,t)) y.2
    let GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => GU y-G y
    let GB : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun z => GQ z i) (y.1,t)) y.2
    let H : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B y)
    let GH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      if 0 < B y ∧ B y < k then GB y else 0
    let C : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (y.1,t)) y.2
    let GC : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun z => GH z i) (y.1,t)) y.2
    let fB : PParabolic.Space n × ℝ → ℝ := fun y => θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (C y)
    let GBtest : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      θ y.2 • (if 0 < max (C y) 0 ∧ max (C y) 0 ≤ k then GC y else 0)
    have hBpoint (x : PParabolic.Space n) (hx : good x) (t : ℝ) : B (x,t)=Qbar (x,t) := by
      have hsub : (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => U y-v y) (x,s)) =
          (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U (x,s)-PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T v (x,s)) := by
        funext s
        by_cases hs : s ∈ Ioo b T <;>
          simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hs]
      dsimp only [B,Qbar,Q0]
      rw [hsub]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_sub p hx.1 hx.2.1 h t
    have hGBpoint (x : PParabolic.Space n) (hx : good x) (t : ℝ) : GB (x,t)=GQbar (x,t) := by
      apply PiLp.ext
      intro i
      have hsub : (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
          (fun y => (GU y-G y) i) (x,s)) =
          (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => GU y i) (x,s)-
            PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => G y i) (x,s)) := by
        funext s
        by_cases hs : s ∈ Ioo b T <;>
          simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hs,PiLp.sub_apply]
      simp only [PiLp.sub_apply] at hsub
      dsimp only [GB,GQ,GQbar]
      simp only [PiLp.sub_apply]
      rw [hsub]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_sub p (hx.2.2.1 i) (hx.2.2.2 i) h t
    have htestPoint (x : PParabolic.Space n) (hx : good x) (t : ℝ) :
        fB (x,t)=fQ (x,t) ∧ GBtest (x,t)=GQtest (x,t) := by
      have hH (s : ℝ) : H (x,s)=Hsrc (x,s) := by
        simp [H,Hsrc,hBpoint x hx s]
      have hGH (s : ℝ) : GH (x,s)=Gsrc (x,s) := by
        simp [GH,Gsrc,hBpoint x hx s,hGBpoint x hx s]
      have hCavg : PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
          (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (x,s)) t =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
            (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc (x,s)) t := by
        congr 1
        funext s
        by_cases hs : s ∈ Ioo b T
        · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hs,hH s]
        · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hs]
      have hCmax : max (C (x,t)) 0 = W (x,t) := by
        dsimp only [C,W]
        rw [hCavg]
      have hcap : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (C (x,t)) =
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W (x,t)) := by
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,hCmax]
        have hw : 0 ≤ W (x,t) := by dsimp [W]; exact le_max_right _ _
        rw [max_eq_left hw]
      have hGC : GC (x,t)=Havg (x,t) := by
        apply PiLp.ext
        intro i
        dsimp only [GC,Havg]
        congr 1
        funext s
        by_cases hs : s ∈ Ioo b T
        · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hs,hGH s]
        · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hs]
      constructor
      · change θ t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (C (x,t)) =
          θ t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W (x,t))
        exact congrArg (fun r : ℝ => θ t*r) hcap
      · change θ t • (if 0 < max (C (x,t)) 0 ∧ max (C (x,t)) 0 ≤ k
            then GC (x,t) else 0) =
          θ t • (if 0 < W (x,t) ∧ W (x,t) ≤ k then Havg (x,t) else 0)
        rw [hCmax,hGC]
    have htestAE : ∀ᵐ y ∂μfull, fB y=fQ y ∧ GBtest y=GQtest y := by
      filter_upwards [hnotNprod] with y hy
      have hgoody : good y.1 := by
        by_contra hbadx
        exact hy (hbadN hbadx)
      exact htestPoint y.1 hgoody y.2
    obtain ⟨R',hRval',_hRmem',hfixed⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.original_data_shifted_auxiliary_fixed_width_residual
        (p := p) (D := D) (ho := ho) (hb := hb) (b := b) (T := T)
        (M := M) (a := a) (c := c)
        hp hbt hg hu hU zu hu.1 hUrep hshare hv hve zv hzv hzvs hv0
        (h := h) (k := k) (δ := δ) hh hk hδ houter haux hac hcT
        θ hθ hcθ hθ01 hsη
    have hRext (y : PParabolic.Space n × ℝ) :
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R' y=PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R y := by
      by_cases hy : y ∈ univ ×ˢ Ioo b T
      · have ht : y.2 ∈ Ioo b T := by simpa using hy.2
        let t : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨y.2,ht⟩
        have hval : R' y = R y := by
          change R' (y.1,y.2) = R (y.1,y.2)
          calc
            R' (y.1,y.2) = g y.1 t (U (y.1,y.2)) := hRval' y.1 t
            _ = R (y.1,y.2) := (hRval y.1 t).symm
        simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, Set.indicator_of_mem hy] using hval
      · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,hy]
    have hRavg (y : PParabolic.Space n × ℝ) :
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R' (y.1,t)) y.2 =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2 := by
      congr 1
      funext t
      exact hRext (y.1,t)
    have hfixed1 : Integrable
        (fun y => h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fQ y) μfull := hfixed.1
    have hfixed2 : ∀ i, Integrable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*GQtest y i)
        μfull := hfixed.2.1
    have hfixed3 : Integrable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R' (y.1,t)) y.2*fQ y)
        μfull := hfixed.2.2.1
    have hfixed4 : (∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fQ y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*GQtest y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R' (y.1,t)) y.2*fQ y ∂μfull) ≤ 0 :=
      hfixed.2.2.2
    refine ⟨?_,?_,?_,?_⟩
    · change Integrable (fun y => h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fB y) μfull
      exact hfixed1.congr (htestAE.mono fun y hy => by
        change h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fQ y =
          h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fB y
        exact congrArg (fun z : ℝ => h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*z) hy.1.symm)
    · intro i
      change Integrable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*GBtest y i) μfull
      exact hfixed2 i |>.congr (htestAE.mono fun y hy => by
        change PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*(GQtest y).ofLp i =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*(GBtest y).ofLp i
        exact congrArg (fun z : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
          (fun t => F0 i (y.1,t)) y.2*z)
          (congrArg (fun z : PParabolic.HilbertVec n => z i) hy.2.symm))
    · change Integrable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*fB y) μfull
      exact hfixed3.congr (htestAE.mono fun y hy => by
        change PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R' (y.1,t)) y.2*fQ y =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*fB y
        calc
          _ = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*fQ y := by
            rw [hRavg y]
          _ = _ := congrArg (fun z : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
            (fun t => R0 (y.1,t)) y.2*z) hy.1.symm)
    · change (∫ y, h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fB y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F0 i (y.1,t)) y.2*GBtest y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*fB y ∂μfull) ≤ 0
      apply le_of_eq_of_le (integral_congr_ae ?_) hfixed4
      filter_upwards [htestAE] with y hy
      rw [hy.1,hRavg y]
      apply congrArg (fun z : ℝ =>
        h⁻¹*(Q0 y-Q0 (y.1,y.2-h))*fQ y+z-
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R0 (y.1,t)) y.2*fQ y)
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun z : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => F0 i (y.1,t)) y.2*z)
        (congrArg (fun z : PParabolic.HilbertVec n => z i) hy.2)
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.weakMajorant_capped_time_distribution_of_fixed_width_residual
    hn p D ho hb hp b T hbt M g hg u hu0 zu du hu v G hv hve hv0 zv hzv hzvs
    k hk U GU R hU hshare hRval hRmem hfinite

end Wiener.LocalEnergy.Weak.AveragedResidual
