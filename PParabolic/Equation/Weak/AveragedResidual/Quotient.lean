/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.Source
public import PParabolic.Equation.Weak.AveragedResidual.Membership
public import PParabolic.Equation.Weak.AveragedResidual.ScalarParts
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! The actual finite-forward-difference residual needed for mixed norm density.
The original source may have downward time jumps. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.AveragedResidual
variable {n : ℕ}

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (h : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ := h⁻¹*(v (y.1,y.2+h)-v y)

/-- On the interior forward-window cylinder the zero extension contributes
nothing: this is literally the finite difference of the original raw value. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient_sourceTimeExtension_eq {a c h : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (hh : 0≤h) (y : PParabolic.Space n × ℝ)
    (hy : y.2 ∈ Ioo a (c-h)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V) y =
      h⁻¹*(V (y.1,y.2+h)-V y) := by
  have ht : y ∈ univ ×ˢ Ioo a c := ⟨mem_univ _, hy.1, by linarith only [hy.2, hh]⟩
  have hth : (y.1,y.2+h) ∈ univ ×ˢ Ioo a c :=
    ⟨mem_univ _, by linarith only [hy.1, hh], by linarith only [hy.2]⟩
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_mem ht,
    indicator_of_mem hth]

/-- Every actual forward window on the interior cylinder samples the raw
original coefficient, so its zero-extended average equals its literal average. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq {a c h : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ)
    (hy : y.2 ∈ Ioo a (c-h)) :
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c f (y.1,t)) y.2 =
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2 := by
  unfold PParabolic.Analysis.Internal.movingTimeAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have ht : (y.1,y.2+s) ∈ univ ×ˢ Ioo a c :=
    ⟨mem_univ _, by linarith only [hy.1, hs.1], by linarith only [hy.2, hs.2]⟩
  exact indicator_of_mem ht _

/-- The finite forward difference retains every actual Lq class. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient {q : ℝ≥0∞} {D : Set (PParabolic.Space n)}
    {v : PParabolic.Space n × ℝ → ℝ} (hv : MemLp v q ((volume.restrict D).prod volume)) (h : ℝ) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v) q ((volume.restrict D).prod volume) :=
  ((hv.comp_measurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving (volume.restrict D) h)).sub
    hv).const_mul h⁻¹

private theorem test_value_memLp {D : Set (PParabolic.Space n)} {a c : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c)) (q : ℝ≥0∞) :
    MemLp φ.val q ((volume.restrict D).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
  exact (φ.property.1.continuous.memLp_of_hasCompactSupport (μ := volume.prod volume)
    φ.property.2.1).restrict _

/-- Genuine time integration by parts on almost every spatial fiber, followed by
Fubini. Local integrability and both product pairings are produced from the raw
Lp membership and actual compact test. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.integral_forwardDifferenceQuotient_test {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : MemLp v p.q ((volume.restrict D).prod volume))
    (hvi : Integrable v ((volume.restrict D).prod volume)) (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c)) :
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y)
      ((volume.restrict D).prod volume) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y ∂(volume.restrict D).prod volume) =
      -(∫ y, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
        ∂(volume.restrict D).prod volume) := by
  have hq := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hv h
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hqi := hq.integrable_mul (Wiener.LocalEnergy.Weak.AveragedResidual.test_value_memLp φ p.dual.q)
  change Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y) _ at hqi
  have htest : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) p.dual.q ((volume.restrict D).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q
      (volume.prod volume)).restrict _
  have havg := (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini (volume.restrict D) p p.dual
    p.holder_conjugate.symm h v (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) hv htest).2.1
  refine ⟨hqi, ?_⟩
  rw [integral_prod _ hqi, integral_prod _ havg, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hvi.prod_right_ae] with x hx
  have hs : tsupport (fun t => φ.val (x,t)) ⊆ Ioo a c := by
    have hsubset : tsupport (fun t => φ.val (x,t)) ⊆
        (fun t => (x,t)) ⁻¹' tsupport φ.val := by
      apply closure_minimal _ (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
      intro t ht
      exact subset_tsupport φ.val ht
    exact fun t ht => (φ.property.2.2 (hsubset ht)).2
  have hφx : ContDiff ℝ ∞ (fun t => φ.val (x,t)) :=
    φ.property.1.comp (contDiff_const.prodMk contDiff_id)
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.integral_differenceQuotient_mul hx.locallyIntegrable hh hφx hs
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient,
    PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section φ.property.1 x] using heq

/-- Finite-cylinder boundedness gives the literal L2 class of the actual
zero-extended finite forward difference. No time regularity is required. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_two_sourceDifferenceQuotient {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (B : ℝ) (hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, ‖V y‖≤B) (h : ℝ) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)) 2
      ((volume.restrict D).prod volume) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  have hv : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) :=
    MemLp.of_bound hE.value_memLp.aestronglyMeasurable B hB
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hv) h

/-- The actual compact smooth source residual in finite-forward-difference
form. This is obtained from the original PDE by temporal translation, averaging,
and actual AC integration by parts. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.source_forwardDifferenceQuotient_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a c V G) (hb : Bornology.IsBounded D)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G) (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) (hφ : ∀ y, 0≤φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => PParabolic.Equation.pFlux p (G y) i)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y +
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i ∂μ) ≤ 0 := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
  let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => PParabolic.Equation.pFlux p (G y) i)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  have hvi : Integrable v μ := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp
  obtain ⟨hti, hsi, hineq⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.source_forwardAverage_inequality H hE hh φ hφ
  obtain ⟨hqi, heq⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.integral_forwardDifferenceQuotient_test hv hvi hh φ
  refine ⟨hqi, hsi, ?_⟩
  rw [integral_add hqi (integrable_finsetSum Finset.univ (fun i _ => hsi i)), heq]
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => hsi i)) hti] at hineq
  linarith only [hineq]

/-- The local weak subsolution inequality gives the forward residual bound on
arbitrary joint interior tests. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.local_source_forwardDifferenceQuotient_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b<a) (hac : a<c) (hcT : c<T) (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder U a (c-h))) (hφ : ∀ y, 0≤φ.val y) :
    let μ := (volume.restrict U).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => PParabolic.Equation.pFlux p (G y) i)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y +
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i ∂μ) ≤ 0 :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.source_forwardDifferenceQuotient_inequality
    ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.restrict (h := H) (subset_closure.trans hUD) hba.le hcT.le))
    (hcU.isBounded.subset subset_closure)
    (H.localEnergy U hU hcU hUD a c hba hac hcT) hh φ hφ

/-- The bounded original source produces the exact mixed L2 / Lp' residual
coefficients needed to extend compact smooth testing by mixed norm density. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.local_source_residual_memberships {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b<a) (hac : a<c) (hcT : c<T) (hh : 0<h)
    (B : ℝ) (hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V y‖≤B) :
    let μ := (volume.restrict U).prod (volume : Measure ℝ)
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)) 2 μ ∧
    ∀ i : Fin n, MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2)
      p.dual.q μ := by
  have hE := H.localEnergy U hU hcU hUD a c hba hac hcT
  have hBound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, ‖V y‖≤B :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)) hB
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_two_sourceDifferenceQuotient (hcU.isBounded.subset subset_closure)
    hE B hBound h, ?_⟩
  intro i
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict U) p.dual
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).eval_piLp i)) hh

end Wiener.LocalEnergy.Weak.AveragedResidual
