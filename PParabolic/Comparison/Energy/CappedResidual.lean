/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.ShiftedTestApproximation
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.FullProductApproximation
import PParabolic.Equation.Weak.AveragedResidual.FixedWidthResidual
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.WidthLimits
import PParabolic.Equation.Weak.Testing.CappedComparison
import Mathlib.Tactic

/-! Capped residual estimates obtained from backward time averages.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Comparison.Energy
open PParabolic
open PParabolic.Equation.Internal.LocalEnergy.Weak
open PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual
open PParabolic.Equation.Internal.LocalEnergy.Weak.Testing

/-- (manuscript, `s:source-restriction`): The signed fixed-width residual passes to the
actual capped backward test. The sliced positive part remains one Dirichlet-space
path.
-/
private theorem compare_raw_cap_auxiliary_fixed_width_port
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T h k δ a c : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (Qbar : PParabolic.Space n × ℝ → ℝ)
    (Gbar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hQbar : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Qbar Gbar)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (Qbar (x,t.val)) 0) ∧
      ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Qbar (x,t.val) then Gbar (x,t.val) else 0))
    (Q : PParabolic.Space n × ℝ → ℝ)
    (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (hback : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D (b+h) T),
      (∀ y, 0 ≤ φ.val y) →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let A := fun y : PParabolic.Space n × ℝ =>
        h⁻¹ * (Q y-Q (y.1,y.2-h)) * φ.val y +
          (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
            (fun t => F i (y.1,t)) y.2 *
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
            (fun t => R (y.1,t)) y.2 * φ.val y
      Integrable A μ ∧ (∫ y, A y ∂μ) ≤ 0)
    (hh : 0 < h) (hk : 0 < k) (hδ : 0 < δ)
    (houter : b+2*h < a) (haux : δ < a-(b+2*h))
    (hac : a < c) (hcT : c < T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1)
    (hsη : tsupport η ⊆ Icc a c) :
    let Hsrc : PParabolic.Space n × ℝ → ℝ := fun y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
    let Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      if 0 < Qbar y ∧ Qbar y < k then Gbar y else 0
    let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      PParabolic.HilbertVec.ofVec fun i =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
          (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
            (b+2*h) T (fun v => Gsrc v i) (y.1,s)) y.2
    let W : PParabolic.Space n × ℝ → ℝ := fun y => max
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
          (b+2*h) T Hsrc (y.1,s)) y.2) 0
    let f : PParabolic.Space n × ℝ → ℝ := fun y =>
      η y.2 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    Integrable (fun y => h⁻¹ * (Q y-Q (y.1,y.2-h)) * f y) μ ∧
      (∀ i, Integrable (fun y =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
          (fun t => F i (y.1,t)) y.2 * G y i) μ) ∧
      Integrable (fun y =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
          (fun t => R (y.1,t)) y.2 * f y) μ ∧
      (∫ y, h⁻¹ * (Q y-Q (y.1,y.2-h)) * f y +
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
          (fun t => F i (y.1,t)) y.2 * G y i) -
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
          (fun t => R (y.1,t)) y.2 * f y ∂μ) ≤ 0 := by
  classical
  let b' := b+2*h
  let Hsrc : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
  let Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0 < Qbar y ∧ Qbar y < k then Gbar y else 0
  let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
          b' T (fun v => Gsrc v i) (y.1,s)) y.2
  let W : PParabolic.Space n × ℝ → ℝ := fun y => max
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
        b' T Hsrc (y.1,s)) y.2) 0
  let f : PParabolic.Space n × ℝ → ℝ := fun y =>
    η y.2 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
  let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict D).prod volume
  have hbb' : b < b' := by dsimp [b']; linarith
  have hbb'a : b' < a := by dsimp [b']; exact houter
  have hN : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      (fun y => -Qbar y) (fun y => -Gbar y) :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hQbar)
  have hcond (y : PParabolic.Space n × ℝ) :
      (0-k < -Qbar y ∧ -Qbar y < 0) ↔ 0 < Qbar y ∧ Qbar y < k := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> dsimp at * <;> linarith
  have hHE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Hsrc Gsrc := by
    have hcap := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower
      (h := hN) ho hb 0 k hk
    simpa [Hsrc,Gsrc,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,hcond,and_comm] using hcap
  have hHEshift : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b' T Hsrc Gsrc :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hHE)
      (by intro x hx; exact hx) (by intro t ht; exact ⟨by linarith [ht.1,hbb'],ht.2⟩)
  have hηzero (t : ℝ) (ht : t ∉ Icc a c) : η t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => ht (hsη hs))
  have hHsrcExt : MemLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
        b' T Hsrc) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
      Hsrc hHEshift.value_memLp
  have hHavgMem : MemLp Havg p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    have hKi := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
      (fun y => Gsrc y i) (hHEshift.gradient_memLp.eval_piLp i)
    have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage
      (volume.restrict D) p hKi hδ
    simpa only [Havg,PParabolic.HilbertVec.ofVec,PiLp.toLp_apply,μ] using hAvg
  have hWsource : MemLp (fun y : PParabolic.Space n × ℝ =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
        (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
          b' T Hsrc (y.1,s)) y.2) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage
      (volume.restrict D) p hHsrcExt hδ
  have hWmeas : AEStronglyMeasurable W μ :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hWsource.aestronglyMeasurable
  have hηjoint : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => η y.2) μ :=
    (hη.continuous.comp continuous_snd).aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable f μ := by
    have hcap : AEStronglyMeasurable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)) μ := by
      have hcont : Continuous (fun x : ℝ =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k x) := by
        change Continuous (fun x : ℝ => min k (max x 0))
        exact continuous_const.min (continuous_id.max continuous_const)
      exact hcont.comp_aestronglyMeasurable hWmeas
    exact hηjoint.mul hcap
  have hfbound : ∀ y, |f y| ≤ k := by
    intro y
    dsimp only [f]
    rw [abs_mul,abs_of_nonneg (hη01 y.2).1]
    have hcap0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y) :=
      le_min hk.le (le_max_right _ _)
    have hcapK : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y) ≤ k := min_le_left _ _
    rw [abs_of_nonneg hcap0]
    calc
      η y.2 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y) ≤
          1 * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y) :=
        mul_le_mul_of_nonneg_right (hη01 y.2).2 hcap0
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y) := one_mul _
      _ ≤ k := hcapK
  let Msk : Set (PParabolic.Space n × ℝ) := {y | 0 < W y ∧ W y ≤ k}
  have hMsk : NullMeasurableSet Msk μ := by
    change NullMeasurableSet ({y | (0 : ℝ) < W y} ∩ {y | W y ≤ k}) μ
    exact (nullMeasurableSet_lt aemeasurable_const hWmeas.aemeasurable).inter
      (nullMeasurableSet_le hWmeas.aemeasurable aemeasurable_const)
  have hηtop : MemLp (fun y : PParabolic.Space n × ℝ => η y.2) ∞ μ := by
    apply memLp_top_of_bound hηjoint 1
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (hη01 y.2).1]
    exact (hη01 y.2).2
  have hGmem : MemLp G p.q μ := by
    have hIndAes : AEStronglyMeasurable (Msk.indicator Havg) μ :=
      hHavgMem.aestronglyMeasurable.indicator₀ hMsk
    have hInd : MemLp (Msk.indicator Havg) p.q μ := by
      apply hHavgMem.norm.mono' hIndAes
      filter_upwards [] with y
      by_cases hy : y ∈ Msk <;> simp [hy]
    have hsmul : MemLp (fun y => η y.2 • Msk.indicator Havg y) p.q μ :=
      hηtop.smul hInd
    have heq : G =ᵐ[μ] fun y => η y.2 • Msk.indicator Havg y := by
      filter_upwards [] with y
      by_cases hy : 0 < W y ∧ W y ≤ k
      · simp [G,Msk,hy]
      · simp [G,Msk,hy]
    exact hsmul.ae_eq heq.symm
  have hfzero : ∀ y, y ∉ (Set.univ ×ˢ Ioo b' T) → f y = 0 := by
    intro y hy
    have ht : y.2 ∉ Icc a c := by
      intro hs
      exact hy ⟨mem_univ _,⟨by dsimp [b'] at hbb'a; linarith [hs.1],by linarith [hs.2]⟩⟩
    simp [f,hηzero y.2 ht]
  have hGzero : ∀ i y, y ∉ (Set.univ ×ˢ Ioo b' T) → G y i = 0 := by
    intro i y hy
    have ht : y.2 ∉ Icc a c := by
      intro hs
      exact hy ⟨mem_univ _,⟨by dsimp [b'] at hbb'a; linarith [hs.1],by linarith [hs.2]⟩⟩
    simp [G,hηzero y.2 ht]
  obtain ⟨a',c',v,hb'a',ha'c',hc'T,hv,hvt,hvg,_hvtTime,hvnonneg⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.exists_smooth_capped_difference_backward_test_shifted
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      (b := b) (b' := b') (T := T) (a := a) (c := c)
      hbb' houter hac hcT hQbar z hzsec hk hδ η hη hcη hη01 hsη
  have hfull := PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.bounded_smooth_zeroTrace_approximation_full_product
    p hb (b' := b') (T := T) (a' := a') (c' := c') hb'a' hc'T
    hfmeas hfbound hGmem hfzero hGzero v
    (fun j => ⟨(hv j).1,(hv j).2.1,(hv j).2.2.1⟩)
    (fun j y => ⟨hvnonneg j y,(hv j).2.2.2 y⟩) hvt hvg
  rcases hfull with ⟨hfmem,hfdual,hGmemFull,hvalMem,hvtFull,hvdualFull,hgradFull⟩
  have hvmem (j : ℕ) : MemLp (v j) p.q μ := (hvalMem j).1
  have hvdual (j : ℕ) : MemLp (v j) p.dual.q μ := (hvalMem j).2.1
  have hgradmem (j : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q μ := (hvalMem j).2.2
  have htest : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
      tsupport (v j) ⊆ PParabolic.spaceTimeCylinder D (b+h) T ∧ ∀ y, 0 ≤ v j y := by
    intro j
    refine ⟨(hv j).1,(hv j).2.1,?_,hvnonneg j⟩
    intro y hy
    change y ∈ D ×ˢ Ioo (b+h) T
    obtain ⟨hyD, hytime⟩ := (hv j).2.2.1 hy
    obtain ⟨ha'y, yc'⟩ := hytime
    refine ⟨hyD,⟨?_,?_⟩⟩
    · have hbh : b+h < b' := by dsimp [b']; linarith
      exact (lt_trans hbh hb'a').trans_le ha'y
    · exact yc'.trans_lt hc'T
  have hfixed := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_residual_passes_to_bounded_capped_test
    p Q F R hQ hF hR hh (hback) f G hfmem hfdual hGmemFull v htest
    hvmem hvdual hvtFull hvdualFull hgradmem hgradFull
  simpa only [μ,b',Hsrc,Gsrc,Havg,W,f,G] using hfixed


/-- Remove the auxiliary width while retaining the raw backward test and all its
integrability premises.
-/
theorem capped_test_residual_nonpos_of_backward_residual
    {n : ℕ} {hn : 2 ≤ n} (p : Exponent)
    {D : Set (Space n)} {b T h k a c : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (Qbar : Space n × ℝ → ℝ) (Gbar : Space n × ℝ → HilbertVec n)
    (hQbar : Equation.LocalEnergy.Weak.HasEnergyOn p D b T Qbar Gbar)
    (z : FunctionSpaces.Evolution.Time b T → FunctionSpaces.DirichletSpace hn p ho hb)
    (hzsec : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).scalarLp : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
        (fun x => max (Qbar (x,t.val)) 0) ∧
      ((z t).gradientLp : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < Qbar (x,t.val) then Gbar (x,t.val) else 0))
    (Q : Space n × ℝ → ℝ) (F : Fin n → Space n × ℝ → ℝ)
    (R : Space n × ℝ → ℝ)
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (hback : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D (b+h) T),
      (∀ y, 0 ≤ φ.val y) →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let A := fun y : Space n × ℝ =>
        h⁻¹*(Q y-Q (y.1,y.2-h))*φ.val y +
          (∑ i, backwardTimeAverage h (fun t => F i (y.1,t)) y.2 *
            Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          backwardTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y
      Integrable A μ ∧ (∫ y, A y ∂μ) ≤ 0)
    (hh : 0 < h) (hk : 0 < k) (houter : b+2*h < a)
    (hac : a < c) (hcT : c < T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hsη : tsupport η ⊆ Icc a c) :
    let H := fun y => cappedPositivePart k (Qbar y)
    let GH := fun y => if 0 < Qbar y ∧ Qbar y < k then Gbar y else 0
    let A := fun y : Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))
    let Fh := fun y : Space n × ℝ => HilbertVec.ofVec fun i =>
      backwardTimeAverage h (fun t => F i (y.1,t)) y.2
    let Rh := fun y : Space n × ℝ => backwardTimeAverage h (fun t => R (y.1,t)) y.2
    (∫ y, A y*(η y.2*H y)+inner ℝ (Fh y) (η y.2 • GH y)-
      Rh y*(η y.2*H y) ∂Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
  dsimp only
  let b' := b+2*h
  let H := fun y => cappedPositivePart k (Qbar y)
  let GH := fun y => if 0 < Qbar y ∧ Qbar y < k then Gbar y else 0
  have hN : Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      (fun y => -Qbar y) (fun y => -Gbar y) :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hQbar)
  have hcond (y : Space n × ℝ) :
      (0-k < -Qbar y ∧ -Qbar y < 0) ↔ 0 < Qbar y ∧ Qbar y < k := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> dsimp at * <;> linarith
  have hHE : Equation.LocalEnergy.Weak.HasEnergyOn p D b T H GH := by
    have hcap := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower
      (h := hN) ho hb 0 k hk
    simpa [H, GH, Equation.Internal.LocalEnergy.Weak.cappedPositivePart,
      hcond, and_comm] using hcap
  have hHE' : Equation.LocalEnergy.Weak.HasEnergyOn p D b' T H GH :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hHE)
      subset_rfl (fun t ht => ⟨by dsimp [b'] at ht; linarith [ht.1],ht.2⟩)
  have hsη' : tsupport η ⊆ Ioo b' T := fun t ht =>
    ⟨lt_of_lt_of_le houter (hsη ht).1,lt_of_le_of_lt (hsη ht).2 hcT⟩
  let A := fun y : Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))
  let Fh := fun i (y : Space n × ℝ) => backwardTimeAverage h (fun t => F i (y.1,t)) y.2
  let Rh := fun y : Space n × ℝ => backwardTimeAverage h (fun t => R (y.1,t)) y.2
  have hA : MemLp A p.q ((volume.restrict D).prod volume) :=
    (hQ.sub (hQ.comp_measurePreserving
      (spatialTimeTranslate_measurePreserving (volume.restrict D) (-h)))).const_smul h⁻¹
  have hFh (i : Fin n) : MemLp (Fh i) p.dual.q ((volume.restrict D).prod volume) :=
    memLp_spatial_backwardTimeAverage (volume.restrict D) p.dual (hF i) hh
  have hRh : MemLp Rh p.dual.q ((volume.restrict D).prod volume) :=
    memLp_spatial_backwardTimeAverage (volume.restrict D) p.dual hR hh
  have hlim := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.auxiliary_residual_limit
    ho hb hHE' hk (fun y => ⟨le_min hk.le (le_max_right _ _),min_le_left _ _⟩)
    η hη.continuous hη01 hsη' A Fh Rh hA hFh hRh (a-b') (sub_pos.mpr houter) ?_
  · let integrand := fun y : Space n × ℝ =>
      A y*(η y.2*H y)+inner ℝ (HilbertVec.ofVec (fun i => Fh i y)) (η y.2 • GH y)-
        Rh y*(η y.2*H y)
    have hz {s t : ℝ} (hs : tsupport η ⊆ Ioo s t) (y : Space n × ℝ)
        (hy : y.2 ∉ Ioo s t) : integrand y = 0 := by
      have h0 : η y.2 = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hy (hs hmem))
      simp [integrand,h0]
    have hsη0 : tsupport η ⊆ Ioo b T := fun t ht =>
      ⟨by have := (hsη' ht).1; dsimp [b'] at this; linarith, (hsη' ht).2⟩
    change (∫ y, integrand y ∂Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0
    change (∫ y, integrand y ∂Equation.LocalEnergy.Weak.cylinderMeasure D b' T) ≤ 0 at hlim
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.integral_cylinder_eq_full_of_time_support
      integrand (hz hsη0)]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.integral_cylinder_eq_full_of_time_support
      integrand (hz hsη')] at hlim
    exact hlim
  · intro δ hδ hδsmall
    have hfixed := compare_raw_cap_auxiliary_fixed_width_port
      p ho hb Qbar Gbar hQbar z hzsec Q F R hQ hF hR hback hh hk hδ houter
      hδsmall hac hcT η hη hcη hη01 hsη
    have hcapmax (r : ℝ) : cappedPositivePart k (max r 0) = cappedPositivePart k r := by
      simp only [cappedPositivePart,max_assoc,max_self]
    simpa only [H,GH,A,Fh,Rh,b',hcapmax] using hfixed


/-- Under the hypotheses, the backward residual inequality on nonnegative smooth tests
implies the signed capped distribution for the supplied positive-part path.
-/
theorem signedCapDistribution_of_backward_residual :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {D : Set (Space n)}
      (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T k : ℝ},
      b < T → 0 < k →
      ∀ (Q : Space n × ℝ → ℝ) (GQ F : Space n × ℝ → HilbertVec n)
        (R : Space n × ℝ → ℝ),
      Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ →
      MemLp F p.dual.q (Equation.LocalEnergy.Weak.cylinderMeasure D b T) →
      MemLp R p.dual.q (Equation.LocalEnergy.Weak.cylinderMeasure D b T) →
      ∀ z : FunctionSpaces.Evolution.Time b T →
        FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).scalarLp : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
          (fun x => max (Q (x, t.val)) 0) ∧
        ((z t).gradientLp : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < Q (x, t.val) then GQ (x, t.val) else 0)) →
      (∀ h : ℝ, 0 < h →
        ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D (b + h) T),
          (∀ y, 0 ≤ φ.val y) →
          let μfull := (volume.restrict D).prod (volume : Measure ℝ)
          let A := fun y : Space n × ℝ =>
            h⁻¹ * (sourceTimeExtension b T Q y -
              sourceTimeExtension b T Q (y.1, y.2 - h)) * φ.val y +
            (∑ i, Testing.backwardTimeAverage h
              (fun t => sourceTimeExtension b T (fun y => F y i) (y.1, t)) y.2 *
              Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
            Testing.backwardTimeAverage h
              (fun t => sourceTimeExtension b T R (y.1, t)) y.2 * φ.val y
          Integrable A μfull ∧ (∫ y, A y ∂μfull) ≤ 0) →
      let μ := Equation.LocalEnergy.Weak.cylinderMeasure D b T
      let C := fun y => cappedPositivePart k (Q y)
      let GC := fun y => if 0 < Q y ∧ Q y < k then GQ y else 0
      Integrable (fun y => cappedPositiveEnergy k (Q y)) μ ∧
      Integrable (fun y => inner ℝ (F y) (GC y)) μ ∧
      Integrable (fun y => R y * C y) μ ∧
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
        tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
        (∫ y, inner ℝ (F y) (θ y.2 • GC y) ∂μ) ≤
          (∫ y, cappedPositiveEnergy k (Q y) * deriv θ y.2 ∂μ) +
            ∫ y, R y * (θ y.2 * C y) ∂μ := by
  intro n hn p D ho hb b T k hbt hk Q GQ F R hE hF hR z hzsec hback
  let μx := volume.restrict D
  let μ := Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull := μx.prod (volume : Measure ℝ)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hμ : μ ≤ μfull := Measure.prod_mono le_rfl Measure.restrict_le_self
  let C := fun y => cappedPositivePart k (Q y)
  let GC := fun y => if 0 < Q y ∧ Q y < k then GQ y else 0
  let E := fun y => cappedPositiveEnergy k (Q y)
  have hCE : Equation.LocalEnergy.Weak.HasEnergyOn p D b T C GC :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.capped_positive_hasEnergy ho hb hE hk
  have hEi : Integrable E μ := by
    have hm := memLp_cappedPositiveEnergy hE.value_memLp.neg 0 k hk.le
    have hm' : MemLp E p.q μ := by simpa only [E,Pi.neg_apply,zero_sub,neg_neg] using hm
    exact hm'.integrable p.q_one_lt.le
  refine ⟨hEi,PParabolic.Analysis.Internal.integrable_dual_inner p hF hCE.gradient_memLp,
    hR.integrable_mul hCE.value_memLp,?_⟩
  intro θ hθ hcθ hsθ hθ01
  by_cases hempty : tsupport θ = ∅
  · have hzero : θ = fun _ => 0 := by
      funext t
      exact image_eq_zero_of_notMem_tsupport (by rw [hempty]; simp)
    simp only [hzero,zero_smul,inner_zero_right,zero_mul,mul_zero,deriv_const,
      integral_zero,add_zero,le_refl]
  obtain ⟨lo,hlo,hmin⟩ := hcθ.isCompact.exists_isMinOn
    (nonempty_iff_ne_empty.mpr hempty) continuous_id.continuousOn
  obtain ⟨hi,hhi,hmax⟩ := hcθ.isCompact.exists_isMaxOn
    (nonempty_iff_ne_empty.mpr hempty) continuous_id.continuousOn
  let a := (b+lo)/2
  let c := (hi+T)/2
  have hba : b < a := by dsimp [a]; linarith [(hsθ hlo).1]
  have hac : a < c := by
    have hlohi : lo ≤ hi := hmin hhi
    dsimp [a,c]; linarith [(hsθ hlo).1,(hsθ hhi).2]
  have hcT : c < T := by dsimp [c]; linarith [(hsθ hhi).2]
  have hsθac : tsupport θ ⊆ Icc a c := fun t ht => by
    have hlot : lo ≤ t := hmin ht
    have hthi : t ≤ hi := hmax ht
    constructor <;> dsimp [a,c] <;> linarith [(hsθ hlo).1,(hsθ hhi).2]
  let Q0 := sourceTimeExtension b T Q
  let F0 := fun i => sourceTimeExtension b T (fun y => F y i)
  let R0 := sourceTimeExtension b T R
  let E0 := sourceTimeExtension b T E
  have hQ0 : MemLp Q0 p.q μfull := sourceTimeExtension_memLp Q hE.value_memLp
  have hF0 (i : Fin n) : MemLp (F0 i) p.dual.q μfull :=
    sourceTimeExtension_memLp _ (hF.eval_piLp i)
  have hR0 : MemLp R0 p.dual.q μfull := sourceTimeExtension_memLp R hR
  have hE0 : Integrable E0 μfull :=
    memLp_one_iff_integrable.mp (sourceTimeExtension_memLp E (memLp_one_iff_integrable.mpr hEi))
  have hE0id (y : Space n × ℝ) : E0 y = cappedPositiveEnergy k (Q0 y) := by
    by_cases ht : y.2 ∈ Ioo b T
    · simp [E0,Q0,E,sourceTimeExtension,ht]
    · simp [E0,Q0,E,sourceTimeExtension,ht,cappedPositiveEnergy_eq_zero_of_nonpos hk.le le_rfl]
  let s : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hs (j : ℕ) : 0 < s j := by dsimp [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hstpos : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hst,Eventually.of_forall hs⟩
  let A := fun j (y : Space n × ℝ) => (s j)⁻¹*(Q0 y-Q0 (y.1,y.2-s j))
  let Fs := fun j (y : Space n × ℝ) => HilbertVec.ofVec fun i =>
    backwardTimeAverage (s j) (fun t => F0 i (y.1,t)) y.2
  let Rs := fun j (y : Space n × ℝ) => backwardTimeAverage (s j) (fun t => R0 (y.1,t)) y.2
  let DE := fun j (y : Space n × ℝ) => (s j)⁻¹*(E0 y-E0 (y.1,y.2-s j))*θ y.2
  have hAs (j : ℕ) : MemLp (A j) p.q μ :=
    ((hQ0.sub (hQ0.comp_measurePreserving (spatialTimeTranslate_measurePreserving μx (-s j)))).const_smul (s j)⁻¹).mono_measure hμ
  have hFs (j : ℕ) : MemLp (Fs j) p.dual.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact (memLp_spatial_backwardTimeAverage μx p.dual (hF0 i) (hs j)).mono_measure hμ
  have hRs (j : ℕ) : MemLp (Rs j) p.dual.q μ :=
    (memLp_spatial_backwardTimeAverage μx p.dual hR0 (hs j)).mono_measure hμ
  have hFconv : Tendsto (fun j => eLpNorm (fun y => Fs j y-F y) p.dual.q μ) atTop (𝓝 0) := by
    apply FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p.dual
      (fun j => ((hFs j).sub hF).aestronglyMeasurable)
    intro i
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_averages_tendsto p.dual (hF.eval_piLp i) hs hst
  have hRconv := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.backward_averages_tendsto p.dual hR hs hst
  have hθtop : MemLp (fun y : Space n × ℝ => θ y.2) ∞ μ :=
    (hθ.continuous.memLp_of_hasCompactSupport hcθ : MemLp θ ∞ (volume.restrict (Ioo b T))).comp_snd μx
  have hval : MemLp (fun y => θ y.2*C y) p.q μ := hθtop.fun_mul hCE.value_memLp
  have hgrad : MemLp (fun y => θ y.2 • GC y) p.q μ := hθtop.smul hCE.gradient_memLp
  have hcapdual : MemLp C p.dual.q μ := by
    apply MemLp.of_bound hCE.value_memLp.aestronglyMeasurable k
    exact Eventually.of_forall fun y => by
      change ‖min k (max (Q y) 0)‖ ≤ k
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hk.le (le_max_right _ _))]
      exact min_le_left _ _
  have hvaldual : MemLp (fun y => θ y.2*C y) p.dual.q μ := hθtop.fun_mul hcapdual
  have hFlim := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair
    p hF hgrad hFs (fun _ => hgrad) hFconv (by simp)
  have hRlim := tendsto_integral_reaction_pairing p hR hval hRs (fun _ => hval) hRconv (by simp)
  have hDEi (j : ℕ) : Integrable (DE j) μfull := by
    have hshift : Integrable (fun y => E0 (y.1,y.2-s j)) μfull := by
      simpa only [Function.comp_def,sub_eq_add_neg] using
        (spatialTimeTranslate_measurePreserving μx (-s j)).integrable_comp_of_integrable hE0
    have hi := ((hE0.sub hshift).const_mul (s j)⁻¹).mul_bdd
      (hθ.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        change ‖θ y.2‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1]; exact (hθ01 y.2).2)
    exact hi
  have hDEeq (j : ℕ) : (∫ y, DE j y ∂μ) = ∫ y, DE j y ∂μfull := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.integral_cylinder_eq_full_of_time_support
    intro y hy
    have h0 : θ y.2 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hsθ ht))
    simp [DE,h0]
  have hElim := (PParabolic.Equation.LocalEnergy.Weak.tendsto_backward_primitive_pairing μx E0 hE0 θ hθ hcθ).comp hstpos
  have hEpair : (∫ y, E0 y*deriv θ y.2 ∂μfull) = ∫ y, E y*deriv θ y.2 ∂μ :=
    (sourceTimeExtension_pairing_eq E (fun y => deriv θ y.2)).symm
  rw [hEpair] at hElim
  have hTlim : Tendsto (fun j => ∫ y, DE j y ∂μ) atTop
      (𝓝 (-(∫ y, E y*deriv θ y.2 ∂μ))) := by
    change Tendsto (fun j => ∫ y, DE j y ∂μfull) atTop
      (𝓝 (-(∫ y, E y*deriv θ y.2 ∂μ))) at hElim
    simpa only [hDEeq] using hElim
  have hsum : -(∫ y, E y*deriv θ y.2 ∂μ) +
      (∫ y, inner ℝ (F y) (θ y.2 • GC y) ∂μ) -
        (∫ y, R y*(θ y.2*C y) ∂μ) ≤ 0 := by
    apply tendsto_residual_sum_nonpos (l := atTop) (T := fun j => ∫ y, DE j y ∂μ)
      (F := fun j => ∫ y, inner ℝ (Fs j y) (θ y.2 • GC y) ∂μ)
      (R := fun j => ∫ y, Rs j y*(θ y.2*C y) ∂μ) ?_ hTlim hFlim hRlim
    filter_upwards [hst.eventually (eventually_lt_nhds (show 0 < (a-b)/2 by linarith only [hba]))] with j hj
    have houter : b+2*s j < a := by linarith only [hj]
    have hraw := PParabolic.Comparison.Energy.capped_test_residual_nonpos_of_backward_residual p ho hb Q GQ hE z hzsec
      Q0 F0 R0 hQ0 hF0 hR0 (hback (s j) (hs j)) (hs j) hk houter hac hcT
      θ hθ hcθ hθ01 hsθac
    have hTI : Integrable (fun y => A j y*(θ y.2*C y)) μ := (hAs j).integrable_mul hvaldual
    have hFI : Integrable (fun y => inner ℝ (Fs j y) (θ y.2 • GC y)) μ :=
      PParabolic.Analysis.Internal.integrable_dual_inner p (hFs j) hgrad
    have hRI : Integrable (fun y => Rs j y*(θ y.2*C y)) μ := (hRs j).integrable_mul hval
    change (∫ y, A j y*(θ y.2*C y)+inner ℝ (Fs j y) (θ y.2 • GC y)-Rs j y*(θ y.2*C y) ∂μ) ≤ 0 at hraw
    rw [integral_sub (f := fun y => A j y*(θ y.2*C y)+inner ℝ (Fs j y) (θ y.2 • GC y))
      (g := fun y => Rs j y*(θ y.2*C y)) (hTI.add hFI) hRI,
      integral_add (f := fun y => A j y*(θ y.2*C y))
        (g := fun y => inner ℝ (Fs j y) (θ y.2 • GC y)) hTI hFI] at hraw
    have htime : (∫ y, DE j y ∂μ) ≤ ∫ y, A j y*(θ y.2*C y) ∂μ := by
      apply integral_mono_ae ((hDEi j).mono_measure hμ) hTI
      have hmem : ∀ᵐ y ∂μ, y.2 ∈ Ioo b T :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
          (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hmem] with y hy
      have hQid : Q0 y = Q y := by simp [Q0,sourceTimeExtension,hy]
      have hc := PParabolic.Equation.LocalEnergy.Weak.cappedPositiveEnergy_sub_le k (Q0 (y.1,y.2-s j)) (Q0 y)
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr (hs j).le)) (hθ01 y.2).1
      rw [hQid] at hm
      dsimp only [DE,A,C]
      rw [hE0id,hE0id,hQid]
      nlinarith only [hm]
    linarith only [htime,hraw]
  change (∫ y, inner ℝ (F y) (θ y.2 • GC y) ∂μ) ≤
    (∫ y, E y*deriv θ y.2 ∂μ)+(∫ y, R y*(θ y.2*C y) ∂μ)
  linarith only [hsum]


end PParabolic.Comparison.Energy

end
