/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.FullProductApproximation
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.AveragedDifferencePath
public import PParabolic.Equation.Weak.AveragedResidual.SourceExtensionWindow
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! The actual capped auxiliary test from the outer backward average meets
the full-product hypotheses of the original fixed-width residual theorem. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.AveragedResidual
open Wiener.LocalEnergy.Weak.Testing
open LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.original_data_shifted_auxiliary_fixed_width_residual
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M a c : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {reaction : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M reaction)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp reaction u zu du)
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU)
    (zU : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hzU : MemLp zU p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zU t).scalarLp ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zU t).gradientLp)
    (hUshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n))
    (hVweak : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) V)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hzV : MemLp zV p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zV t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => V (x,t.val)) ∧
      ((zV t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => GV (x,t.val)))
    (hVnonneg : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ V y)
    {h k δ : ℝ} (hh : 0 < h) (hk : 0 < k) (hδ : 0 < δ)
    (houter : b+2*h < a) (haux : δ < a-(b+2*h))
    (hac : a < c) (hcT : c < T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1)
    (hsη : tsupport η ⊆ Icc a c) :
    let Qbar : PParabolic.Space n × ℝ → ℝ := fun y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U (y.1,t)) y.2 -
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2
    let GQbar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GU z i) (y.1,t)) y.2) -
      PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GV z i) (y.1,t)) y.2)
    let Hsrc : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
    let Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      if 0 < Qbar y ∧ Qbar y < k then GQbar y else 0
    let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun v => Gsrc v i) (y.1,s)) y.2
    let W : PParabolic.Space n × ℝ → ℝ := fun y => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc (y.1,s)) y.2) 0
    let f : PParabolic.Space n × ℝ → ℝ := fun y => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
    ∃ R : PParabolic.Space n × ℝ → ℝ,
      (∀ x (t : PParabolic.FunctionSpaces.Evolution.Time b T), R (x,t.val) = reaction x t (U (x,t.val))) ∧
      (∀ q : ℝ≥0∞, MemLp R q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      Integrable (fun y => h⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => U z-V z) y -
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => U z-V z) (y.1,y.2-h))*f y) μ ∧
      (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
          (fun z => PParabolic.Equation.pFlux p (GU z) i-PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2 * G y i) μ) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R (y.1,t)) y.2*f y) μ ∧
      (∫ y, h⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => U z-V z) y -
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => U z-V z) (y.1,y.2-h))*f y +
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
          (fun z => PParabolic.Equation.pFlux p (GU z) i-PParabolic.Equation.pFlux p (GV z) i) (y.1,t)) y.2*G y i) -
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R (y.1,t)) y.2*f y ∂μ) ≤ 0 := by
  let Qbar : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T U (y.1,t)) y.2 -
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (y.1,t)) y.2
  let GQbar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GU z i) (y.1,t)) y.2) -
    PParabolic.HilbertVec.ofVec (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun z => GV z i) (y.1,t)) y.2)
  let Hsrc : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
  let Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0 < Qbar y ∧ Qbar y < k then GQbar y else 0
  let HavgShift : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T
      (fun v => Gsrc v i) (y.1,s)) y.2
  let WShift : PParabolic.Space n × ℝ → ℝ := fun y => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
    (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc (y.1,s)) y.2) 0
  let fShift : PParabolic.Space n × ℝ → ℝ := fun y => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y)
  let GShift : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    η y.2 • (if 0 < WShift y ∧ WShift y ≤ k then HavgShift y else 0)
  let Havg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
      (fun v => Gsrc v i) (y.1,s)) y.2
  let W : PParabolic.Space n × ℝ → ℝ := fun y => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
    (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc (y.1,s)) y.2) 0
  let f : PParabolic.Space n × ℝ → ℝ := fun y => η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W y)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    η y.2 • (if 0 < W y ∧ W y ≤ k then Havg y else 0)
  have hCylinder : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hVnonneg' : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y := by
    rw [hCylinder]
    exact hVnonneg
  have hVspace : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ V (y.1,y.2.val) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hVnonneg'
  have hVslice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hVspace
  have hVprofileNonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (zV t).val.fst x := by
    filter_upwards [hVrep,hVslice] with t ht hs
    filter_upwards [ht.1,hs] with x hx hxpos
    rw [hx]
    exact hxpos
  obtain ⟨hQ,⟨z,hzsec⟩⟩ :=
    PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_backward_average_difference_positive_path hU hV zU hzU hUrep
      zV hzV hVrep hVprofileNonneg hh
  let Hsrc0 : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (Qbar y)
  let Gsrc0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if 0 < Qbar y ∧ Qbar y < k then GQbar y else 0
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -Qbar y
  let GN : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -GQbar y
  have hN : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T N GN := by
    simpa only [N,GN,Qbar,GQbar] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hQ))
  have hcond (y : PParabolic.Space n × ℝ) :
      (0-k < N y ∧ N y < 0) ↔ 0 < Qbar y ∧ Qbar y < k := by
    constructor
    · rintro ⟨hlo,hhi⟩
      dsimp only [N] at hlo hhi
      constructor <;> linarith
    · rintro ⟨hlo,hhi⟩
      dsimp only [N]
      constructor <;> linarith
  have hHE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Hsrc0 Gsrc0 := by
    have hcap := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hN) ho hb 0 k hk)
    simpa [Hsrc0,Gsrc0,N,GN,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,hcond,and_comm] using hcap
  have hHEshift : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D (b+2*h) T Hsrc0 Gsrc0 :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hHE) (by intro x hx; exact hx) (by
      intro t ht
      exact ⟨by linarith [ht.1],ht.2⟩))
  have hbb' : b < b+2*h := by linarith
  have hηzero (t : ℝ) (ht : t ∉ Icc a c) : η t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => ht (hsη hs))
  have hscalarEq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Icc a c) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc0 (y.1,s)) y.2 =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Hsrc0 (y.1,s)) y.2 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_sourceExtension_eq_on_window
      hbb' haux hy hcT Hsrc0 y.1
  have hvectorEq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Icc a c) : HavgShift y = Havg y := by
    apply PiLp.ext
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_sourceExtension_eq_on_window
      hbb' haux hy hcT (fun z => Gsrc0 z i) y.1
  have hWEq (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Icc a c) : WShift y = W y := by
    dsimp only [WShift,W]
    rw [hscalarEq y hy]
  have hfEq : fShift = f := by
    funext y
    by_cases hy : y.2 ∈ Icc a c
    · simp [fShift,f,hWEq y hy]
    · simp [fShift,f,hηzero y.2 hy]
  have hGEq : GShift = G := by
    funext y
    by_cases hy : y.2 ∈ Icc a c
    · simp [GShift,G,hWEq y hy,hvectorEq y hy]
    · simp [GShift,G,hηzero y.2 hy]
  let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict D).prod volume
  let μcyl : Measure (PParabolic.Space n × ℝ) := volume.restrict (D ×ˢ Ioo (b+2*h) T)
  have hfiniteD : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hfiniteTime : IsFiniteMeasure (volume.restrict (Ioo (b+2*h) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := hfiniteD
  let : IsFiniteMeasure (volume.restrict (Ioo (b+2*h) T)) := hfiniteTime
  have hfiniteCyl : IsFiniteMeasure μcyl := by
    change IsFiniteMeasure (volume.restrict (D ×ˢ Ioo (b+2*h) T))
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    infer_instance
  let : IsFiniteMeasure μcyl := hfiniteCyl
  have hmeasure : μcyl = μ.restrict (Set.univ ×ˢ Ioo (b+2*h) T) := by
    dsimp only [μ,μcyl]
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_univ]
  have hle : μcyl ≤ μ := by rw [hmeasure]; exact Measure.restrict_le_self
  have hHsrcExt : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc0) p.q
      ((volume.restrict D).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp Hsrc0 hHEshift.value_memLp
  have hHavgMem : MemLp HavgShift p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    have hKi := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => Gsrc0 y i)
      (hHEshift.gradient_memLp.eval_piLp i)
    have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p hKi hδ
    simpa only [HavgShift,PParabolic.HilbertVec.ofVec,PiLp.toLp_apply,μ] using hAvg
  have hWsource : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ
      (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension (b+2*h) T Hsrc0 (y.1,s)) y.2) p.q μ := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p hHsrcExt hδ
  have hWmeas : AEStronglyMeasurable WShift μ :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hWsource.aestronglyMeasurable
  have hηjoint : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => η y.2) μ :=
    (hη.continuous.comp continuous_snd).aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable fShift μ := by
    have hcap : AEStronglyMeasurable
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y)) μ := by
      have hcont : Continuous (fun x : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k x) := by
        change Continuous (fun x : ℝ => min k (max x 0))
        exact continuous_const.min (continuous_id.max continuous_const)
      exact hcont.comp_aestronglyMeasurable hWmeas
    exact hηjoint.mul hcap
  have hfbound : ∀ y, |fShift y| ≤ k := by
    intro y
    dsimp only [fShift]
    rw [abs_mul,abs_of_nonneg (hη01 y.2).1]
    have hcap0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) :=
      le_min hk.le (le_max_right _ _)
    have hcapK : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) ≤ k := min_le_left _ _
    rw [abs_of_nonneg hcap0]
    calc
      η y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) ≤ 1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) :=
        mul_le_mul_of_nonneg_right (hη01 y.2).2 hcap0
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (WShift y) := one_mul _
      _ ≤ k := hcapK
  let Msk : Set (PParabolic.Space n × ℝ) := {y | 0 < WShift y ∧ WShift y ≤ k}
  have hMsk : NullMeasurableSet Msk μ := by
    change NullMeasurableSet ({y | (0 : ℝ) < WShift y} ∩ {y | WShift y ≤ k}) μ
    exact (nullMeasurableSet_lt aemeasurable_const hWmeas.aemeasurable).inter
      (nullMeasurableSet_le hWmeas.aemeasurable aemeasurable_const)
  have hηtop : MemLp (fun y : PParabolic.Space n × ℝ => η y.2) ∞ μ := by
    apply memLp_top_of_bound hηjoint 1
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (hη01 y.2).1]
    exact (hη01 y.2).2
  have hGmem : MemLp GShift p.q μ := by
    have hIndAes : AEStronglyMeasurable (Msk.indicator HavgShift) μ :=
      hHavgMem.aestronglyMeasurable.indicator₀ hMsk
    have hInd : MemLp (Msk.indicator HavgShift) p.q μ := by
      apply hHavgMem.norm.mono' hIndAes
      filter_upwards [] with y
      by_cases hy : y ∈ Msk
      · simp [hy]
      · simp [hy]
    have hsmul : MemLp (fun y => η y.2 • Msk.indicator HavgShift y) p.q μ :=
      hηtop.smul hInd
    have heq : GShift =ᵐ[μ] fun y => η y.2 • Msk.indicator HavgShift y := by
      filter_upwards [] with y
      by_cases hy : 0 < WShift y ∧ WShift y ≤ k
      · have hy' : y ∈ Msk := hy
        simp [GShift,Msk,hy,hy']
      · have hy' : y ∉ Msk := hy
        simp [GShift,Msk,hy,hy']
    exact hsmul.ae_eq heq.symm
  have hfzero : ∀ y, y ∉ (Set.univ ×ˢ Ioo (b+2*h) T) → fShift y = 0 := by
    intro y hy
    have ht : y.2 ∉ Icc a c := by
      intro hs
      exact hy ⟨mem_univ _,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
    simp [fShift,hηzero y.2 ht]
  have hGzero : ∀ i y, y ∉ (Set.univ ×ˢ Ioo (b+2*h) T) → GShift y i = 0 := by
    intro i y hy
    have ht : y.2 ∉ Icc a c := by
      intro hs
      exact hy ⟨mem_univ _,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
    simp [GShift,hηzero y.2 ht]
  obtain ⟨a',c',v,hba',ha'c',hc'T,hv,hvt,hvg,_hvtTime,hvnonneg⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.exists_smooth_capped_difference_backward_test_shifted
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      (b := b) (b' := b+2*h) (T := T) (a := a) (c := c)
      hbb' houter hac hcT hQ z hzsec hk hδ η hη hcη hη01 hsη
  have hvfull (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v j) ∧
      HasCompactSupport (v j) ∧ tsupport (v j) ⊆ D ×ˢ Icc a' c' ∧
      (∀ y, 0 ≤ v j y ∧ |v j y| ≤ k) := by
    exact ⟨(hv j).1,(hv j).2.1,(hv j).2.2.1,fun y => ⟨hvnonneg j y,(hv j).2.2.2 y⟩⟩
  have htest : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
      tsupport (v j) ⊆ PParabolic.spaceTimeCylinder D (b+h) T ∧ ∀ y, 0 ≤ v j y := by
    intro j
    refine ⟨(hv j).1,(hv j).2.1,?_,hvnonneg j⟩
    intro y hy
    have ht := (hv j).2.2.1 hy
    exact ⟨ht.1,by linarith [hba',ht.2.1],ht.2.2.trans_lt hc'T⟩
  have hfull := PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.bounded_smooth_zeroTrace_approximation_full_product
    (p := p) (D := D) hb (b' := b+2*h) (T := T) (a' := a') (c' := c')
    hba' hc'T (f := fShift) (G := GShift) hfmeas (M := k) hfbound hGmem hfzero hGzero
    v (fun j => ⟨(hv j).1,(hv j).2.1,(hv j).2.2.1⟩)
    (fun j y => ⟨hvnonneg j y,(hv j).2.2.2 y⟩) hvt hvg
  rcases hfull with ⟨hf,hfdual,hG,hvalMem,hvtFull,hvdualFull,hgradFull⟩
  have hvmem (j : ℕ) : MemLp (v j) p.q μ := (hvalMem j).1
  have hvdual (j : ℕ) : MemLp (v j) p.dual.q μ := (hvalMem j).2.1
  have hgradmem (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q μ :=
    (hvalMem j).2.2
  have hFixed := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.original_data_fixed_width_bounded_capped_residual
    hp hbt hreaction hu hU hUshare hVweak hV hh fShift GShift hf hfdual hG
    v htest hvmem hvdual hvtFull hvdualFull hgradmem hgradFull
  simpa only [hfEq,hGEq] using hFixed

end Wiener.LocalEnergy.Weak.AveragedResidual
end
