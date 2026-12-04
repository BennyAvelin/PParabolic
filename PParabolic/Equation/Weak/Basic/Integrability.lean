/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Order.Compact


/-! Compact smooth weak tests have genuine integrable distributional integrands.-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Actual physical time derivatives of compact smooth tests belong to every Lq. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ) (q : ℝ≥0∞)
    (μ : Measure (PParabolic.Space n × ℝ)) [IsFiniteMeasureOnCompacts μ] :
    MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) q μ :=
  ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ (0, 1))

/-- Actual physical spatial gradients of compact smooth tests belong to every Lq. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ) (q : ℝ≥0∞)
    (μ : Measure (PParabolic.Space n × ℝ)) [IsFiniteMeasureOnCompacts μ] :
    MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) q μ := by
  apply MemLp.of_eval_piLp
  intro i
  exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0))

/-- On a finite spatial cylinder, full raw energy makes the literal compact-test
integrand integrable. This is derived, rather than required by the PDE carrier.-/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (hb : Bornology.IsBounded D) {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hp : Real.HolderConjugate p.val p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hp.ennrealOfReal
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hc (ENNReal.ofReal p.conjugate) μ
  have hg := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hφ hc p.q μ
  exact ((h.value_memLp.neg).integrable_mul ht).add
    (PParabolic.Equation.Internal.integrable_pFlux_inner p h.gradient_memLp hg)

/-- Every compact subset of a nonempty open time cylinder is enclosed in a
compactly contained open spatial region and an interior time slab.-/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hD : IsOpen D) (hbT : b < T) {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K)
    (hKD : K ⊆ PParabolic.spaceTimeCylinder D b T) :
    ∃ U : Set (PParabolic.Space n), IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ D ∧
      ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧ K ⊆ PParabolic.spaceTimeCylinder U a c := by
  obtain ⟨U, hU, hKU, hUD, hcU⟩ := exists_open_between_and_isCompact_closure
    (hK.image continuous_fst) hD (by rintro x ⟨y, hy, rfl⟩; exact (hKD hy).1)
  refine ⟨U, hU, hcU, hUD, ?_⟩
  by_cases hne : K.Nonempty
  · let S := Prod.snd '' K
    have hS : IsCompact S := hK.image continuous_snd
    have hSne : S.Nonempty := hne.image Prod.snd
    have hmin : b < sInf S := by
      obtain ⟨y, hy, heq⟩ := hS.sInf_mem hSne
      rw [← heq]
      exact (hKD hy).2.1
    have hmax : sSup S < T := by
      obtain ⟨y, hy, heq⟩ := hS.sSup_mem hSne
      rw [← heq]
      exact (hKD hy).2.2
    have hle : sInf S ≤ sSup S := csInf_le hS.bddBelow (hS.sSup_mem hSne)
    refine ⟨(b + sInf S) / 2, (sSup S + T) / 2, by linarith,
      by linarith, by linarith, ?_⟩
    intro y hy
    have hyt : y.2 ∈ S := mem_image_of_mem Prod.snd hy
    have hyl := csInf_le hS.bddBelow hyt
    have hyu := le_csSup hS.bddAbove hyt
    exact ⟨hKU (mem_image_of_mem Prod.fst hy), by linarith, by linarith⟩
  · refine ⟨(2*b + T)/3, (b + 2*T)/3, by linarith, by linarith, by linarith, ?_⟩
    exact (Set.not_nonempty_iff_eq_empty.mp hne) ▸ empty_subset _

/-- Literal local source membership guarantees actual integrability of every
compact smooth distributional test on the whole original cylinder.-/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy.integrable_weakIntegrand {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G)
    (hD : IsOpen D) (hbT : b < T) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  obtain ⟨U, hU, hcU, hUD, a, c, hba, hac, hcT, hφU⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hbT φ.property.2.1 φ.property.2.2
  have hi := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := (h.localEnergy U hU hcU hUD a c hba hac hcT))
    (hcU.isBounded.subset subset_closure) φ.property.1 φ.property.2.1)
  have hs : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ) ⊆ PParabolic.spaceTimeCylinder U a c := by
    intro y hy
    by_contra hny
    exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V G φ
      (fun hm => hny (hφU hm)))
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ) (volume.prod volume) := by
    apply (integrableOn_iff_integrable_of_support_subset hs).mp
    simpa only [IntegrableOn, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, PParabolic.spaceTimeCylinder] using hi
  exact hglobal.mono_measure (by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_le_self)

end Wiener.LocalEnergy.Weak


noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PParabolic.Equation.Internal.LocalEnergy.Weak

/-- Local energy makes every signed compact smooth weak integrand integrable on the
whole cylinder. A top-exponent source and compact support give the same for the
source-test product; no equation identity is assumed.-/
theorem integrable_weakIntegrand_and_source_mul_test {n : ℕ} {p : PParabolic.Exponent} {R b T : ℝ}
    (_hR : 0 < R) (hbt : b < T)
    {U : PParabolic.Space n × ℝ → ℝ} {f : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p
      (PParabolic.euclideanBall R) b T U G)
    (hf : MemLp f ⊤
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T)) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) ∧
      Integrable (fun z => f z * φ.val z)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let μ : Measure (PParabolic.Space n × ℝ) :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  have hDbd : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbd.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hμle : μ ≤ volume := by
    rw [show μ = volume.restrict (PParabolic.spaceTimeCylinder D b T) from
      Measure.prod_restrict D (Ioo b T)]
    exact Measure.restrict_le_self
  intro φ
  have hweak : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ) μ := by
    exact henergy.integrable_weakIntegrand hD hbt φ
  have hφtop : MemLp φ.val ⊤ μ := by
    exact (φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1).mono_measure hμle
  have hsource : Integrable f μ := hf.integrable (by simp)
  have hsourceTest : Integrable (fun z => f z * φ.val z) μ := by
    apply (hsource.smul_of_top_right hφtop).congr
    filter_upwards with z
    exact mul_comm _ _
  exact ⟨hweak, hsourceTest⟩

end PParabolic.Equation.Internal.LocalEnergy.Weak
end
