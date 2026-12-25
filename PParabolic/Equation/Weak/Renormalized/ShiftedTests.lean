/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.Translations
import PParabolic.Equation.Weak.Renormalized.RawAverages
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Actual future-state nonlinear tests for the discrete convex proof. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized
open AveragedResidual

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension {n : ℕ} {X : Type*} [Zero X]
    (D : Set (PParabolic.Space n)) (a c : ℝ) (f : PParabolic.Space n × ℝ → X) : PParabolic.Space n × ℝ → X :=
  (PParabolic.spaceTimeCylinder D a c).indicator f

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a c : ℝ} {r : ℝ≥0∞}
    {f : PParabolic.Space n × ℝ → X} (hf : MemLp f r (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c)) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c f) r volume := by
  apply (memLp_indicator_iff_restrict (hD.measurableSet.prod measurableSet_Ioo).nullMeasurableSet).2
  have heq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c = volume.restrict (PParabolic.spaceTimeCylinder D a c) :=
    Measure.prod_restrict D (Ioo a c)
  change MemLp f r (volume.restrict (PParabolic.spaceTimeCylinder D a c))
  rw [← heq]
  exact hf

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_eq_sourceTimeExtension {n : ℕ}
    {D : Set (PParabolic.Space n)} {a c : ℝ} (f : PParabolic.Space n × ℝ → ℝ)
    {x : PParabolic.Space n} (hx : x ∈ D) (t : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c f (x,t) = PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f (x,t) := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
  by_cases ht : t ∈ Ioo a c
  · exact (indicator_of_mem (show (x,t) ∈ PParabolic.spaceTimeCylinder D a c from ⟨hx,ht⟩) _).trans
      (indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo a c from ⟨mem_univ x,ht⟩) _).symm
  · exact (indicator_of_notMem (show (x,t) ∉ PParabolic.spaceTimeCylinder D a c from fun hy => ht hy.2) _).trans
      (indicator_of_notMem (show (x,t) ∉ univ ×ˢ Ioo a c from fun hy => ht hy.2) _).symm

/-- Actual raw source data produce the shifted spatial energy class. Temporal
zero extension is only used as an integrable representative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.shifted_hasEnergyOn {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G) (h d e : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D d e (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c V))
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c G)) := by
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate p (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hD hE.value_memLp) h
  have hg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate p (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_memLp hD hE.gradient_memLp) h
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d e ≤ (volume : Measure (PParabolic.Space n × ℝ)) :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  refine ⟨hv.mono_measure hμ, hg.mono_measure hμ, ?_⟩
  have hw := (measurePreserving_add_right (μ := (volume : Measure ℝ)) h).quasiMeasurePreserving.ae
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.sourceExtension_weakGradient hE)
  filter_upwards [ae_restrict_of_ae hw] with t ht
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := ht))
  · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_eq_sourceTimeExtension V hx (t+h)).symm
  · intro i
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    change PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => G z i) (x,t+h) =
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c G (x,t+h) i
    by_cases hs : t+h ∈ Ioo a c
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension,
        indicator_of_mem (show (x,t+h) ∈ univ ×ˢ Ioo a c from ⟨mem_univ x,hs⟩),
        indicator_of_mem (show (x,t+h) ∈ PParabolic.spaceTimeCylinder D a c from ⟨hx,hs⟩)]
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension,
        indicator_of_notMem (show (x,t+h) ∉ univ ×ˢ Ioo a c from fun hy => hs hy.2),
        indicator_of_notMem (show (x,t+h) ∉ PParabolic.spaceTimeCylinder D a c from fun hy => hs hy.2)]
      rfl

/-- The shifted original state has the original bounded range on genuine
interior times; no positivity is asserted across artificial extension edges. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.shifted_range {n : ℕ} {D : Set (PParabolic.Space n)} {a c h m M : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} (hD : IsOpen D) (hh : 0 ≤ h)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, V y ∈ Icc m M) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (c-h),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c V) y ∈ Icc m M := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c = volume.restrict (PParabolic.spaceTimeCylinder D a c) :=
    Measure.prod_restrict D (Ioo a c)
  rw [hμ] at hr
  have hr' := (ae_restrict_iff' (hD.measurableSet.prod measurableSet_Ioo)).mp hr
  have hs := (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving volume h).quasiMeasurePreserving.ae hr'
  have hμ' : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (c-h) = volume.restrict (PParabolic.spaceTimeCylinder D a (c-h)) :=
    Measure.prod_restrict D (Ioo a (c-h))
  rw [hμ']
  filter_upwards [ae_restrict_of_ae hs,
    ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with y hy hym
  have hyt : (y.1,y.2+h) ∈ PParabolic.spaceTimeCylinder D a c :=
    ⟨hym.1, hym.2.1.trans_le (le_add_of_nonneg_right hh), by linarith only [hym.2.2]⟩
  change (PParabolic.spaceTimeCylinder D a c).indicator V (y.1,y.2+h) ∈ _
  rw [indicator_of_mem hyt]
  exact hy hyt

/-- The original bounded local subsolution internally constructs the genuine
compact C1 future-state nonlinear test and inserts its mixed smooth
approximants into the actual averaged original PDE. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.local_source_shifted_nonlinear_residual {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T a c h m M : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, V y ∈ Icc m M)
    (hh : 0 < h) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder U a (c-h)) (hq0 : ∀ y, 0 ≤ q y)
    (N : ℝ → ℝ) (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A)
    (hN0 : ∀ s ∈ Icc m M, 0 ≤ N s) :
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c V
    let g := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c G
    let f := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h v)
    let dg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h v) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h g)
    let μ := (volume.restrict U).prod (volume : Measure ℝ)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V) y*f y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a c h G y i*dg y i) μ) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V) y*f y +
      ∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a c h G y i*dg y i ∂μ) ≤ 0 := by
  let hbU := hcU.isBounded.subset subset_closure
  have hE := H.localEnergy U hU hcU hUD a c hba hac hcT
  have hmono : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun t ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)
  have hrU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, V y ∈ Icc m M := ae_mono hmono hr
  have hsh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.shifted_hasEnergyOn hU hE h a (c-h)
  have hrsh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.shifted_range hU hh.le hrU
  let B := max |m| |M|
  have hnorm {x : ℝ} (hx : x ∈ Icc m M) : ‖x‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left |m| |M|)).trans
      ((neg_abs_le m).trans hx.1), hx.2.trans ((le_abs_self M).trans (le_max_right _ _))⟩
  have hbsh : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a (c-h),
      ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c V) y‖ ≤ B := hrsh.mono fun _ hx => hnorm hx
  obtain ⟨hf,hg⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hU hbU hsh B hbsh q hq hcq hsq N hN hA
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution hU hbU hsh B hbsh q hq hcq hsq N hN hA
  have hμeq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a (c-h) = volume.restrict (PParabolic.spaceTimeCylinder U a (c-h)) :=
    Measure.prod_restrict U (Ioo a (c-h))
  rw [hμeq] at hrsh
  have hf0 : ∀ᵐ y ∂volume,
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c V)) y := by
    filter_upwards [(ae_restrict_iff' (hU.measurableSet.prod measurableSet_Ioo)).mp hrsh] with y hy
    by_cases hym : y ∈ PParabolic.spaceTimeCylinder U a (c-h)
    · exact mul_nonneg (hq0 y) (hN0 _ (hy hym))
    · have hyq : y ∉ tsupport q := fun hyt => hym (hsq hyt)
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue, image_eq_zero_of_notMem_tsupport hyq, zero_mul, le_refl]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.local_source_mixed_residual_nonpos H U hU hcU hUD hba hac hcT hh B
    (hr.mono fun _ hx => hnorm hx) (tsupport q) hcq hsq _ _
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support _ _ _) hf hg hf0 hw

end Wiener.LocalEnergy.Weak.Renormalized
