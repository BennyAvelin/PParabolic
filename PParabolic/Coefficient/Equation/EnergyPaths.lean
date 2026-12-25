/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Coefficient.Penalty.Definitions
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.Analysis.MeasureTheory.ProbabilityAverages
import PParabolic.Analysis.BochnerFoundations.ClosedSubspace
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.LocalizedChainRuleSource
import PParabolic.Regularity.Nonlinear.Time.PrimitiveDifferentiability
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.DualPairing
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TimeComposition
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorSpatial
import PParabolic.Equation.Analysis.SmoothApproximation.MeasurableSpatialCore
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceFluxDual
import PParabolic.Comparison.DifferenceEnergy.MixedDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphSpanDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointMemLpFromSections
import PParabolic.FunctionSpaces.ParabolicSobolev.FluxDual

/-! Energy paths, carrier adapters, and smooth-test density for the coefficient comparison. -/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Internal

-- The generic dual normed-space instance is used only in the energy-test carrier section.
attribute [-instance] PParabolic.Analysis.Internal.Resolutivity.Dirichlet.dd51_sourceDualNormedSpace

open FunctionSpaces
open FunctionSpaces.Evolution

/-- The reflected Lions–Magenes construction gives the unique closed pivot path. -/
theorem _root_.PParabolic.Coefficient.Internal.showalterClosedEnergyPath {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (j : SobolevZero p hD →L[ℝ] ValueLp D) (hj : Function.Injective j) (hjd : DenseRange j)
    (hjv : ∀ v, (j v : Space n → ℝ) =ᵐ[spatialMeasure D] (v.val.fst : Space n → ℝ))
    (z : Time b T → SobolevZero p hD) (d : Time b T → StrongDual ℝ (SobolevZero p hD))
    (hz : MemLp z p.q (timeMeasure b T)) (hd : MemLp d p.dual.q (timeMeasure b T))
    (hweak : ∀ v : SobolevZero p hD, ∀ φ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t, inner ℝ (j (z t)) (j v) * deriv φ t.val ∂timeMeasure b T) =
        -(∫ t, d t v * φ t.val ∂timeMeasure b T)) :
    ∃! P : HPath D b T, (fun t => j (z t)) =ᵐ[timeMeasure b T]
      (fun t => P (Time.toClosed t)) ∧ HasPivotDerivative j P d := by
  have hweak' (v : SobolevZero p hD) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo b T) :
      (∫ t, d t v * φ t.val ∂timeMeasure b T) =
        -(∫ t, inner ℝ (j (z t)) (j v) * deriv φ t.val ∂timeMeasure b T) := by
    rw [hweak v φ hφ hc hs, neg_neg]
  obtain ⟨P, hP, _⟩ :=
    FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent j hbt hz hd hweak'
  refine ⟨P, ⟨hP.1, ?_⟩, ?_⟩
  · intro v φ hφ hc hs
    calc
      _ = ∫ t, inner ℝ (j (z t)) (j v) * deriv φ t.val ∂timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hP.1] with t ht
        rw [ht]
      _ = _ := hweak v φ hφ hc hs
  · intro Q hQ
    exact FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt Q P
      (hQ.1.symm.trans hP.1)

/-- The zero-threshold energy has a continuous Riesz derivative and a quadratic remainder. -/
theorem _root_.PParabolic.Coefficient.Internal.positivePartEnergyDifferentiability {n : ℕ}
    (D : Set (Space n)) (hD : MeasurableSet D) :
    let Φ := fun x : ValueLp D => (1/2 : ℝ) * ‖Lp.posPart x‖ ^ 2;
    LipschitzWith 1 (Lp.posPart : ValueLp D → ValueLp D) ∧ ConvexOn ℝ univ Φ ∧
      ContDiff ℝ 1 Φ ∧ ∀ x h : ValueLp D, HasFDerivAt Φ (innerSL ℝ (Lp.posPart x)) x ∧
        0 ≤ Φ (x+h) - Φ x - inner ℝ (Lp.posPart x) h ∧
        Φ (x+h) - Φ x - inner ℝ (Lp.posPart x) h ≤ (1/2 : ℝ) * ‖h‖^2 := by
  let Φ := fun x : ValueLp D => (1 / 2 : ℝ) * ‖Lp.posPart x‖ ^ 2
  change LipschitzWith 1 (Lp.posPart : ValueLp D → ValueLp D) ∧ ConvexOn ℝ univ Φ ∧
    ContDiff ℝ 1 Φ ∧ _
  have hLip : LipschitzWith 1 (Lp.posPart : ValueLp D → ValueLp D) :=
    Lp.lipschitzWith_pos_part.lipschitzWith_compLp (max_eq_right le_rfl)
  let L := fun x : ValueLp D => innerSL ℝ (Lp.posPart x)
  have hR (x h : ValueLp D) :
      0 ≤ Φ (x + h) - Φ x - L x h ∧
        Φ (x + h) - Φ x - L x h ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    simpa only [Φ, L, Analysis.Internal.Analysis.positivePartEnergy,
      Analysis.Internal.Analysis.positivePartEnergyDerivative_apply, sub_zero, innerSL_apply_apply]
      using Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds x 0 h
  have hDeriv (x : ValueLp D) : HasFDerivAt Φ (L x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hball : ∀ᶠ h : ValueLp D in 𝓝 0, ‖h‖ < 2 * c := by
      exact Metric.eventually_nhds_iff.mpr ⟨2 * c, by positivity, fun h hh => by
        simpa [dist_eq_norm] using hh⟩
    filter_upwards [hball] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (hR x h).1]
    exact (hR x h).2.trans (by nlinarith [norm_nonneg h])
  refine ⟨hLip, ⟨convex_univ, ?_⟩, ?_, fun x h => ⟨hDeriv x, hR x h⟩⟩
  · intro x _ y _ a b ha hb hab
    let z := a • x + b • y
    have hx := (hR z (x - z)).1
    have hy := (hR z (y - z)).1
    rw [add_sub_cancel] at hx hy
    have hz : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      exact sub_self z
    have hL : a * L z (x - z) + b * L z (y - z) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hz, map_zero]
    have heq : a * Φ z + b * Φ z = Φ z := by rw [← add_mul, hab, one_mul]
    change Φ z ≤ a * Φ x + b * Φ y
    linarith only [mul_nonneg ha hx, mul_nonneg hb hy, hL, heq]
  · exact contDiff_one_iff_hasFDerivAt.mpr ⟨L, (innerSL ℝ).continuous.comp hLip.continuous, hDeriv⟩

section NonnegativeTests

open Comparison.Internal.Resolutivity.Dirichlet

set_option maxHeartbeats 600000 in
private theorem sobolev_nonpos_of_smooth_tensors {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (L : Lp (SobolevZero p hD) p.q (timeMeasure b T) →L[ℝ] ℝ)
    (htest : ∀ (z : SobolevZero p hD) (φ : Space n → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ),
      tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      z.val = FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hcφ →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
        tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t) →
        ∀ hm : MemLp (fun t : Time b T => θ t.val • z) p.q (timeMeasure b T),
          L (hm.toLp (fun t => θ t.val • z)) ≤ 0)
    (w : Time b T → SobolevZero p hD) (hw : MemLp w p.q (timeMeasure b T))
    (hw₀ : ∀ᵐ τ ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (w τ).val.fst x)
    (J : Set ℝ) (hJ : IsCompact J) (hJI : J ⊆ Ioo b T)
    (htime : ∀ᵐ τ ∂timeMeasure b T, τ.val ∉ J → w τ = 0) :
    L (hw.toLp w) ≤ 0 := by
  let S : Set (SobolevZero p hD) := {z | z = 0 ∨ ∃ (φ : Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ),
    tsupport φ ⊆ D ∧ (∀ x, 0 ≤ φ x) ∧
    z.val = FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hcφ}
  have hS₀ : (0 : SobolevZero p hD) ∈ S := Or.inl rfl
  have hclosure : ∀ᵐ t ∂timeMeasure b T, w t ∈ closure S := by
    filter_upwards [hw₀] with t ht
    obtain ⟨zs, hzs, hlim⟩ :=
      FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_smoothClasses_tendsto p hD (w t) ht
    choose φ hφ hc hs hpos heq using hzs
    let ys (k : ℕ) : SobolevZero p hD := ⟨(zs k).val, by
      rw [heq k]
      exact FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD
        (φ k) (hφ k) (hc k) (hs k)⟩
    apply mem_closure_of_tendsto (f := ys) (b := atTop)
    · apply tendsto_subtype_rng.mpr
      exact (continuous_subtype_val.tendsto (ZeroTraceClass.toSobolev p hD (w t))).comp hlim
    · exact Eventually.of_forall fun k => Or.inr ⟨φ k, hφ k, hc k, hs k, hpos k, heq k⟩
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsSeparable (spatialMeasure D) := inferInstance
  let : Fact (p.q ≠ (⊤ : ℝ≥0∞)) := ⟨p.q_lt_top.ne⟩
  let : SecondCountableTopology (SobolevLpPair p D) := by
    change SecondCountableTopology (WithLp p.q
      (Lp ℝ p.q (spatialMeasure D) × Lp (HilbertVec n) p.q (spatialMeasure D)))
    infer_instance
  let : TopologicalSpace.SeparableSpace (SobolevZero p hD) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace {z // z ∈ zeroTraceGraph p hD})
  obtain ⟨s, hm, hs, hlim⟩ :=
    Equation.Internal.exists_simple_approximation_in_closure (timeMeasure b T) p S hS₀ w hw hclosure
  have hex : ∃ a c : ℝ, b < a ∧ c < T ∧ J ⊆ Icc a c := by
    by_cases hne : J.Nonempty
    · obtain ⟨a, ha, hamin⟩ := hJ.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨c, hc, hcmax⟩ := hJ.exists_isMaxOn hne continuous_id.continuousOn
      exact ⟨a, c, (hJI ha).1, (hJI hc).2, fun t ht => ⟨hamin ht, hcmax ht⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨(b + T) / 2, (b + T) / 2, by linarith, by linarith, by simp [hne]⟩
  obtain ⟨a, c, hba, hcT, hJsub⟩ := hex
  refine nonpos_of_compactTime_exists_approximants p b T a c hba hcT S L ?_ w hw ?_
  · intro z hz θ hθ hcθ hsθ hθ₀ hθm
    rcases hz with hz | ⟨φ, hφ, hcφ, hsφ, hφ₀, heq⟩
    · subst z
      have hzero : (fun t : Time b T => θ t.val • (0 : SobolevZero p hD)) = 0 := by
        funext t
        exact smul_zero _
      have hzeroLp : hθm.toLp (fun t : Time b T => θ t.val • (0 : SobolevZero p hD)) = 0 := by
        apply Lp.ext
        exact hθm.coeFn_toLp.trans
          ((Filter.EventuallyEq.of_eq hzero).trans (Lp.coeFn_zero _ _ _).symm)
      rw [hzeroLp, L.map_zero]
    · exact htest z φ hφ hcφ hsφ hφ₀ heq θ hθ hcθ hsθ hθ₀ hθm
  · apply restrict_simple_approx_preserves_convergence w S hS₀ s hm hs hlim
      {t | t.val ∈ Icc a c} (measurableSet_Icc.preimage measurable_subtype_coe)
    filter_upwards [htime] with t ht ht'
    exact ht fun hj => ht' (hJsub hj)

set_option maxHeartbeats 1000000 in
/-- Nonnegative smooth tests suffice for the dual and flux inequality on compact time slabs. -/
theorem _root_.PParabolic.Coefficient.Internal.nonnegativeEnergyTestDensity {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (A : StructureOperator n) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
    (hGu : MemLp (fun z => A z (Gu z)) p.dual.q (volume.restrict (spaceTimeCylinder D b T)))
    (hGv : MemLp (fun z => A z (Gv z)) p.dual.q (volume.restrict (spaceTimeCylinder D b T)))
    (d : Time b T → StrongDual ℝ (SobolevZero p hD)) (hd : MemLp d p.dual.q (timeMeasure b T))
    (F : Time b T → StrongDual ℝ (SobolevZero p hD)) (hF : MemLp F p.dual.q (timeMeasure b T))
    (hineq : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T),
      (∀ z, 0 ≤ φ.val z) → ∀ wφ : Time b T → SobolevZero p hD,
      (∀ᵐ τ ∂timeMeasure b T, ((wφ τ).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        (fun x => φ.val (x,τ.val))) →
        (∫ τ, (d τ - F τ) (wφ τ) ∂timeMeasure b T) +
        (∫ z in spaceTimeCylinder D b T, inner ℝ ((fun z => A z (Gu z) - A z (Gv z)) z)
          (_root_.PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) ≤ 0)
    (w : Time b T → SobolevZero p hD) (hw : MemLp w p.q (timeMeasure b T))
    (hw₀ : ∀ᵐ τ ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (w τ).val.fst x)
    (J : Set ℝ) (hJ : IsCompact J) (hJI : J ⊆ Ioo b T)
    (htime : ∀ᵐ τ ∂timeMeasure b T, τ.val ∉ J → w τ = 0) :
    (∫ τ, (d τ - F τ) (w τ) ∂timeMeasure b T) +
    (∫ τ, (∫ x in D, inner ℝ ((fun z => A z (Gu z) - A z (Gv z)) (x,τ.val))
      ((w τ).val.snd x)) ∂timeMeasure b T) ≤ 0 := by
  let μ := spatialMeasure D
  let ν := Evolution.timeMeasure b T
  let B := fun z : Space n × ℝ => A z (Gu z) - A z (Gv z)
  let liftTime := fun z : Space n × Time b T => (z.1, z.2.val)
  have hemb : MeasurableEmbedding liftTime :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioo)
  have hmap : Measure.map liftTime (spaceTimeMeasure D b T) =
      volume.restrict (spaceTimeCylinder D b T) := by
    change Measure.map (Prod.map id Subtype.val) (μ.prod ν) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe, Measure.map_id]
    change μ.prod (Measure.map Subtype.val (volume.comap Subtype.val)) = _
    rw [map_comap_subtype_coe measurableSet_Ioo, spaceTimeCylinder,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hB : MemLp (B ∘ liftTime) p.dual.q (spaceTimeMeasure D b T) := by
    rw [← hemb.memLp_map_measure_iff, hmap]
    exact hGu.sub hGv
  let Bp := hB.toLp (B ∘ liftTime)
  obtain ⟨e, he, _⟩ := FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    hDb b T (E := HilbertVec n) p.dual
  have hBsec : ∀ᵐ t ∂ν, (e Bp t : Space n → HilbertVec n) =ᵐ[μ] fun x => B (x, t.val) := by
    have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Bp (x, t) = B (x, t.val) :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hB.coeFn_toLp)
    filter_upwards [he Bp, hsec] with t ht ht'
    exact ht.trans ht'
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let : NormedAddCommGroup (SobolevZero p hD) :=
    inferInstanceAs (NormedAddCommGroup ↥(zeroTraceGraph p hD))
  let : NormedSpace ℝ (SobolevZero p hD) := (zeroTraceGraph p hD).normedSpace
  let K := SobolevZero.fluxDensityToDual p hD
  have hK : MemLp (fun t => K (e Bp t)) p.dual.q ν := by
    refine (Lp.memLp (e Bp)).of_le_mul (c := ‖K‖) ?_ ?_
    · exact K.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (e Bp))
    · exact ae_of_all _ fun t => K.le_opNorm (e Bp t)
  have hdF := hd.sub hF
  obtain ⟨L₁, hL₁⟩ := exists_sourceTimeDualPairing (X := SobolevZero p hD) p
    (fun t => d t - F t) hdF
  obtain ⟨L₂, hL₂⟩ := exists_sourceTimeDualPairing (X := SobolevZero p hD) p (fun t => K (e Bp t)) hK
  let L := L₁ + L₂
  have hLeval (v : Time b T → SobolevZero p hD) (hv : MemLp v p.q ν) :
      L (hv.toLp v) = (∫ τ, (d τ - F τ) (v τ) ∂ν) +
      (∫ τ, (∫ x in D, inner ℝ (B (x, τ.val)) ((v τ).val.snd x)) ∂ν) := by
    change L₁ (hv.toLp v) + L₂ (hv.toLp v) = _
    rw [hL₁, hL₂]
    congr 1
    apply integral_congr_ae
    filter_upwards [hBsec] with t ht
    change SobolevZero.fluxDensityToDual p hD (e Bp t) (v t) = _
    rw [SobolevZero.fluxDensityToDual_apply]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  rw [← hLeval w hw]
  refine sobolev_nonpos_of_smooth_tensors p hD hDb hbt L ?_ w hw hw₀ J hJ hJI htime
  intro z φ hφ hcφ hsφ hφ₀ hz θ hθ hcθ hsθ hθ₀ hm
  let f : Space n × ℝ → ℝ := fun y => φ y.1 * θ y.2
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (hφ.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hprod := Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ
  have hfc : HasCompactSupport f := (hcφ.prod hcθ).of_isClosed_subset (isClosed_tsupport _) hprod
  let ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T) :=
    ⟨f, hf, hfc, hprod.trans (prod_mono hsφ hsθ)⟩
  have hnonneg : ∀ y, 0 ≤ ψ.val y := fun y => mul_nonneg (hφ₀ y.1) (hθ₀ y.2)
  have hφm : MemLp φ p.q μ := (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D
  have hφval : (z.val.fst : Space n → ℝ) =ᵐ[μ] φ := by
    rw [hz]
    exact hφm.coeFn_toLp
  have hval : ∀ᵐ t ∂ν, ((θ t.val • z).val.fst : Space n → ℝ) =ᵐ[μ]
      fun x => ψ.val (x, t.val) := by
    apply Eventually.of_forall
    intro t
    change ((θ t.val • z.val.fst : Lp ℝ p.q μ) : Space n → ℝ) =ᵐ[μ] fun x => φ x * θ t.val
    filter_upwards [Lp.coeFn_smul (θ t.val) z.val.fst, hφval] with x hx hx'
    rw [hx, Pi.smul_apply, hx', smul_eq_mul, mul_comm]
  have hφgrad : (z.val.snd : Space n → HilbertVec n) =ᵐ[μ] smoothSpatialGradient φ := by
    rw [hz]
    exact (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hcφ).coeFn_toLp
  have hgrad_eq : ∀ t : Time b T, ((θ t.val • z).val.snd : Space n → HilbertVec n) =ᵐ[μ]
      fun x => Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (x, t.val) := by
    intro t
    change ((θ t.val • z.val.snd : Lp (HilbertVec n) p.q μ) : Space n → HilbertVec n) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_smul (θ t.val) z.val.snd, hφgrad] with x hx hx'
    rw [hx, Pi.smul_apply, hx']
    exact (tensor_test_spatial_gradient φ θ hφ hθ x t.val).symm
  have hflux : (∫ y in spaceTimeCylinder D b T,
      inner ℝ (B y) (Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)) =
      ∫ t, (∫ x in D, inner ℝ (B (x, t.val)) ((θ t.val • z).val.snd x)) ∂ν := by
    have hG : MemLp (Equation.LocalEnergy.Weak.testSpatialGradient ψ.val) p.q
        (volume.restrict (spaceTimeCylinder D b T)) :=
      Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hf hfc p.q
        (volume.restrict (spaceTimeCylinder D b T))
    have hI := Analysis.Internal.integrable_dual_inner p (hGu.sub hGv) hG
    let I := fun y => inner ℝ (B y) (Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y)
    change (∫ y, I y ∂volume.restrict (spaceTimeCylinder D b T)) = _
    rw [← hmap, hemb.integral_map, spaceTimeMeasure, integral_prod_symm]
    · apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      apply integral_congr_ae
      filter_upwards [hgrad_eq t] with x hx
      exact congrArg (inner ℝ (B (x, t.val))) hx.symm
    · change Integrable (I ∘ liftTime) (spaceTimeMeasure D b T)
      rw [← hemb.integrable_map_iff, hmap]
      exact hI
  rw [hLeval, ← hflux]
  exact hineq ψ hnonneg (fun t => θ t.val • z) hval

end NonnegativeTests

private theorem memLp_precompose_dual_local {α E M : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    (a : E →L[ℝ] M) {μ : Measure α} {q : ℝ≥0∞}
    {d : α → StrongDual ℝ M} (hd : MemLp d q μ) :
    MemLp (fun t => (d t).comp a) q μ :=
  ((ContinuousLinearMap.compL ℝ E M ℝ).flip a).comp_memLp' hd

theorem _root_.PParabolic.Coefficient.Internal.memLp_precomposeDual
    {α E M : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    (a : E →L[ℝ] M) {μ : Measure α} {q : ℝ≥0∞}
    {d : α → StrongDual ℝ M} (hd : MemLp d q μ) :
    MemLp (fun t => (d t).comp a) q μ :=
  PParabolic.Coefficient.Internal.memLp_precompose_dual_local a hd

set_option maxHeartbeats 900000 in
/-- The graph projection and its inverse transport the literal pivot and dual data. -/
theorem _root_.PParabolic.Coefficient.Internal.mixedEmbeddedCarrier {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) :
    ∃ (e : MixedGraph p hD ≃L[ℝ] SobolevZero p hD) (j : SobolevZero p hD →L[ℝ] ValueLp D),
      (∀ v : MixedGraph p hD, e v = v.val.fst ∧
        j (e v) = FunctionSpaces.Internal.sourceMixedInclusion p hD v) ∧
      Function.Injective j ∧ DenseRange j ∧
      (∀ v : SobolevZero p hD, (j v : Space n → ℝ) =ᵐ[spatialMeasure D]
        (v.val.fst : Space n → ℝ)) ∧
      ∀ (b T : ℝ) (_hbT : b < T) (P : HPath D b T) (v : Time b T → MixedGraph p hD)
        (d : Time b T → StrongDual ℝ (MixedGraph p hD)),
        let vE := fun t => e (v t);
        let dE := fun t => (d t).comp e.symm.toContinuousLinearMap;
        (MemLp v p.q (timeMeasure b T) ↔ MemLp vE p.q (timeMeasure b T)) ∧
        (MemLp d p.dual.q (timeMeasure b T) ↔ MemLp dE p.dual.q (timeMeasure b T)) ∧
        (HasPivotDerivative (FunctionSpaces.Internal.sourceMixedInclusion p hD) P d ↔
          HasPivotDerivative j P dE) ∧
        ((∀ᵐ t ∂timeMeasure b T, FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) =
          P.interior t) ↔ (∀ᵐ t ∂timeMeasure b T, j (vE t) = P.interior t)) ∧
        ∀ t : Time b T, dE t (vE t) = d t (v t) := by
  let fst : MixedGraph p hD →L[ℝ] SobolevZero p hD :=
    (WithLp.fstL 1 ℝ (SobolevZero p hD) (ValueLp D)).comp (MixedGraph p hD).subtypeL
  let snd := FunctionSpaces.Internal.sourceMixedInclusion p hD
  have hfst : Function.Bijective fst := by
    constructor
    · intro v w h
      change v.val.fst = w.val.fst at h
      apply (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
      apply Lp.ext
      have hv : (v.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] v.val.snd := v.property
      have hw : (w.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] w.val.snd := w.property
      rw [h] at hv
      exact hv.symm.trans hw
    · intro v
      let hv := ZeroTraceClass.value_memLp_two hn hD hDb p hp v
      exact ⟨⟨WithLp.toLp 1 (v, hv.toLp _), hv.coeFn_toLp.symm⟩, rfl⟩
  let e := (LinearEquiv.ofBijective fst.toLinearMap hfst).toContinuousLinearEquivOfContinuous
    fst.continuous
  let j := snd.comp e.symm.toContinuousLinearMap
  have hje (v : MixedGraph p hD) : j (e v) = snd v := by
    change snd (e.symm (e v)) = snd v
    rw [e.symm_apply_apply]
  refine ⟨e, j, fun v => ⟨rfl, hje v⟩, ?_, ?_, ?_, ?_⟩
  · exact (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD).comp e.symm.injective
  · intro x
    apply closure_mono _ (FunctionSpaces.Internal.sourceMixedInclusion_dense p hD hDb x)
    rintro _ ⟨v, rfl⟩
    exact ⟨e v, hje v⟩
  · intro v
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [hje]
    have hw : (w.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] w.val.snd := w.property
    exact hw.symm
  · intro b T hbT P v d
    dsimp only
    refine ⟨⟨e.toContinuousLinearMap.comp_memLp', ?_⟩,
      ⟨fun hd => memLp_precompose_dual_local e.symm.toContinuousLinearMap hd, ?_⟩,
      ⟨?_, ?_⟩, ?_, ?_⟩
    · intro hv
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using!
        e.symm.toContinuousLinearMap.comp_memLp' hv
    · intro hd
      have hinv := memLp_precompose_dual_local e.toContinuousLinearMap hd
      apply hinv.ae_eq
      apply Eventually.of_forall
      intro t
      apply ContinuousLinearMap.ext
      intro x
      change d t (e.symm (e x)) = d t x
      rw [e.symm_apply_apply]
    · intro h w φ hφ hc hs
      obtain ⟨x, rfl⟩ := e.surjective w
      simpa only [hje, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e.symm_apply_apply] using h x φ hφ hc hs
    · intro h w φ hφ hc hs
      simpa only [hje, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e.symm_apply_apply] using h (e w) φ hφ hc hs
    · simp only [hje, snd]
    · intro t
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]

section BochnerTime

open FunctionSpaces.Internal.Evolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem time_mem_lp_iff {b T : ℝ} {q : ℝ≥0∞} {w : ℝ → X} :
    MemLp (fun t : Time b T => w t.val) q (timeMeasure b T) ↔
      MemLp w q (volume.restrict (Ioo b T)) := by
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
  rfl

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem time_norm_eq (b T : ℝ) (q : ℝ≥0∞) (w : ℝ → X) :
    eLpNorm (fun t : Time b T => w t.val) q (timeMeasure b T) =
      eLpNorm w q (volume.restrict (Icc b T)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := b) (b := T)),
    ← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
  rfl

omit [CompleteSpace X] in
private theorem time_slice_integral_eq {b T : ℝ} (s t : ClosedTime b T) (hst : s.val ≤ t.val)
    (w : ℝ → X) :
    (∫ τ, w τ.val ∂timeSliceMeasure s t) = ∫ x in s.val..t.val, w x := by
  change (∫ τ in timeSlice s t, w τ.val ∂timeMeasure b T) = _
  rw [← integral_indicator (measurableSet_timeSlice s t)]
  have heq : (fun τ : Time b T => (timeSlice s t).indicator (fun τ => w τ.val) τ) =
      fun τ => (Ioc s.val t.val).indicator w τ.val := by
    funext τ
    exact Set.indicator_comp_right (s := Ioc s.val t.val) (g := w) (x := τ) Subtype.val
  rw [heq]
  change (∫ τ : Time b T, (Ioc s.val t.val).indicator w τ.val ∂volume.comap Subtype.val) = _
  rw [integral_subtype_comap measurableSet_Ioo, setIntegral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s.val) (b := t.val)] with x hx
  change (x ∈ Ioo b T ∩ Ioc s.val t.val) ↔ x ∈ Ioc s.val t.val
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hx' : x ∈ Ioo s.val t.val := hx.mpr h
  exact ⟨s.property.1.trans_lt hx'.1, hx'.2.trans_le t.property.2⟩

private theorem tendsto_time_translate {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (⊤ : ℝ≥0∞))
    {w : ℝ → X} (hw : MemLp w q volume) :
    Tendsto (fun h : ℝ => eLpNorm (fun t => w (t + h) - w t) q volume) (𝓝 0) (𝓝 0) := by
  exact (IntervalPartition.translation_density_isometry q hq w hw).2.1

private theorem time_convolution_bound {q : ℝ≥0∞} (hq : 1 ≤ q) (hqf : q ≠ (⊤ : ℝ≥0∞))
    {w : ℝ → X} (hw : MemLp w q volume) (hwI : Integrable w)
    {k : ℝ → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) (hk₀ : ∀ s, 0 ≤ k s)
    (hk₁ : ∫ s, k s = 1) {C : ℝ≥0∞}
    (hC : ∀ s, k s ≠ 0 → eLpNorm (fun t => w (t - s) - w t) q volume ≤ C) :
    eLpNorm (fun t => (∫ s, k s • w (t - s)) - w t) q volume ≤ C := by
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (k s))
  let : IsProbabilityMeasure ν :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability hk hc hk₀ hk₁
  have hshift : MeasurePreserving (fun z : ℝ × ℝ => z.1 - z.2) (volume.prod ν) volume := by
    exact (measurePreserving_fst (μ := (volume : Measure ℝ)) (ν := ν)).comp
      (measurePreserving_sub_prod (volume : Measure ℝ) ν)
  have hprod := (hw.aestronglyMeasurable.comp_measurePreserving hshift).sub
    (hw.aestronglyMeasurable.comp_fst (ν := ν))
  have hbound : ∀ᵐ s ∂ν, eLpNorm (fun t => w (t - s) - w t) q volume ≤ C := by
    apply (ae_withDensity_iff hk.measurable.ennreal_ofReal).2
    exact Eventually.of_forall fun s hs => hC s (fun h => hs (by simp [h]))
  have h := PParabolic.Analysis.eLpNorm_integral_prod_le_of_ae_eLpNorm_le q hq
    (ne_of_gt (zero_lt_one.trans_le hq)) hqf hprod hbound
  refine (le_of_eq (eLpNorm_congr_ae ?_)).trans h
  filter_upwards [(hshift.integrable_comp_of_integrable hwI).prod_right_ae] with t ht
  change (∫ s, k s • w (t - s)) - w t = ∫ s, (w (t - s) - w t) ∂ν
  change Integrable (fun s => w (t - s)) ν at ht
  rw [integral_sub ht (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  exact congrArg (· - w t)
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral hk hk₀ _).symm

/-- The Bochner primitive and strong time approximations on compact interior intervals. -/
theorem _root_.PParabolic.Coefficient.Internal.separableBochnerTime {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (b T : ℝ) (hbt : b < T) (q : ℝ≥0∞) (hq : 1 ≤ q) (hqf : q ≠ (⊤ : ℝ≥0∞)) :
    (∀ (z d : ℝ → X) (hz : MemLp z q (volume.restrict (Ioo b T)))
      (hd : MemLp d q (volume.restrict (Ioo b T)))
      (hder : HasBochnerDerivative (b := b) (T := T) z d),
      (∃ Z : ℝ → X, AbsolutelyContinuousOnInterval Z b T ∧
        Z =ᵐ[volume.restrict (Ioo b T)] z ∧ ∀ s t : ClosedTime b T, s.val ≤ t.val →
          Z t.val - Z s.val = ∫ τ in s.val..t.val, d τ) ∧
      (∀ b₁ T₁ : ℝ, b < b₁ → b₁ ≤ T₁ → T₁ < T →
        Tendsto (fun h => eLpNorm (fun t => h⁻¹ • (z (t+h) - z t) - d t) q
          (volume.restrict (Icc b₁ T₁))) (𝓝[>] (0:ℝ)) (𝓝 0))) ∧
    (∀ w : ℝ → X, MemLp w q (volume.restrict (Ioo b T)) →
      ∀ b₁ T₁ : ℝ, b < b₁ → b₁ ≤ T₁ → T₁ < T →
        Tendsto (fun h => eLpNorm (fun t => w (t+h) - w t) q
          (volume.restrict (Icc b₁ T₁))) (𝓝 (0:ℝ)) (𝓝 0)) ∧
    (∀ w : ℝ → X, MemLp w q (volume.restrict (Ioo b T)) →
      ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → tsupport ρ ⊆ Icc (-1) 1 →
        (∀ x, 0 ≤ ρ x) → (∫ x, ρ x) = 1 →
      ∀ b₁ T₁ : ℝ, b < b₁ → b₁ ≤ T₁ → T₁ < T →
        Tendsto (fun h => eLpNorm (fun t => (∫ s, (h⁻¹ * ρ (s/h)) • w (t-s)) - w t) q
          (volume.restrict (Icc b₁ T₁))) (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have hrestrict {w : ℝ → X} (hw : MemLp w q (volume.restrict (Ioo b T))) :
      MemLp ((Ioo b T).indicator w) q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hw
  refine ⟨?_, ?_, ?_⟩
  · intro z d hz hd hder
    let u : Time b T → X := fun t => z t.val
    let f : Time b T → X := fun t => d t.val
    have hu : MemLp u q (timeMeasure b T) := time_mem_lp_iff.mpr hz
    have hf : MemLp f q (timeMeasure b T) := time_mem_lp_iff.mpr hd
    have hweak (L : StrongDual ℝ X) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo b T) :
        (∫ t, L (u t) * deriv φ t.val ∂timeMeasure b T) =
          -(∫ t, L (f t) * φ t.val ∂timeMeasure b T) := by
      have hleft := integrable_time_smul (hu.integrable hq) (hφ.continuous_deriv (by simp))
      have hright := integrable_time_smul (hf.integrable hq) hφ.continuous
      have h := hder φ hφ hc hs
      change (∫ t in Ioo b T, deriv φ t • z t) = -(∫ t in Ioo b T, φ t • d t) at h
      rw [← integral_subtype_comap measurableSet_Ioo, ← integral_subtype_comap measurableSet_Ioo] at h
      change (∫ t, deriv φ t.val • u t ∂timeMeasure b T) =
        -(∫ t, φ t.val • f t ∂timeMeasure b T) at h
      have hscalar := congrArg L h
      rw [map_neg, ← L.integral_comp_comm hleft, ← L.integral_comp_comm hright] at hscalar
      simpa only [map_smul, smul_eq_mul, mul_comm] using hscalar
    obtain ⟨Z, hZ, hae, _, hinc⟩ :=
      FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative
        hbt (hu.integrable hq) (hf.integrable hq) hweak
    refine ⟨⟨Z, hZ, ?_, ?_⟩, ?_⟩
    · rw [← map_comap_subtype_coe measurableSet_Ioo]
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hae.symm
    · intro s t hst
      exact (hinc s t hst).trans (time_slice_integral_eq s t hst d)
    · intro a c hba hac hcT
      have hl := (FunctionSpaces.Internal.Evolution.AbstractEnergy.forward_difference_quotients
        hbt q hqf u f hu hf hweak hba hac hcT).2
      refine hl.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hcT))] with h hh hsmall
      rw [← time_norm_eq]
      congr 1
      funext t
      have ht : t.val ∈ Ioo b T := ⟨hba.trans t.property.1, t.property.2.trans hcT⟩
      have hth : t.val + h ∈ Ioo b T := by
        change 0 < h at hh
        change h < T - c at hsmall
        exact ⟨by linarith [ht.1], by linarith [t.property.2]⟩
      change h⁻¹ • (IntervalPartition.zeroExtend u (t.val + h) -
          IntervalPartition.zeroExtend u t.val) - IntervalPartition.zeroExtend f t.val = _
      simp [IntervalPartition.zeroExtend, ht, hth, u, f]
  · intro w hw a c hba hac hcT
    let W := (Ioo b T).indicator w
    have hlim := tendsto_time_translate hqf (hrestrict hw)
    have hsmall : 0 < min (a - b) (T - c) := lt_min (sub_pos.mpr hba) (sub_pos.mpr hcT)
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε),
      Metric.ball_mem_nhds (0 : ℝ) hsmall] with h hh hb
    have hdist : |h| < min (a - b) (T - c) := by simpa [Real.dist_eq] using hb
    have heq : (fun t => w (t + h) - w t) =ᵐ[volume.restrict (Icc a c)]
        (fun t => W (t + h) - W t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht₀ : t ∈ Ioo b T := ⟨hba.trans_le ht.1, ht.2.trans_lt hcT⟩
      have ht₁ : t + h ∈ Ioo b T := by
        have hl := abs_lt.mp (hdist.trans_le (min_le_left _ _))
        have hr := abs_lt.mp (hdist.trans_le (min_le_right _ _))
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [W, ht₀, ht₁]
    rw [eLpNorm_congr_ae heq]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hh.le
  · intro w hw ρ hρ hsup hpos hmass a c hba hac hcT
    let W := (Ioo b T).indicator w
    have hW : MemLp W q volume := hrestrict hw
    have hWI : Integrable W :=
      (integrable_indicator_iff measurableSet_Ioo).2 (hw.integrable hq)
    have htran := tendsto_time_translate hqf hW
    have hsmall : 0 < min (a - b) (T - c) := lt_min (sub_pos.mpr hba) (sub_pos.mpr hcT)
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := exists_between hε
    obtain ⟨δ, hδ, hδbound⟩ := Metric.mem_nhds_iff.mp
      (htran.eventually (gt_mem_nhds hη))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (lt_min hδ hsmall))] with h hh hsmall'
    change 0 < h at hh
    change h < min δ (min (a - b) (T - c)) at hsmall'
    let k : ℝ → ℝ := fun s => h⁻¹ * ρ (s / h)
    have hk : Continuous k := continuous_const.mul (hρ.continuous.comp (continuous_id.div_const h))
    have hks (s : ℝ) (hs : k s ≠ 0) : |s| ≤ h := by
      have hs' : s / h ∈ Icc (-1 : ℝ) 1 :=
        hsup (subset_tsupport _ (show ρ (s / h) ≠ 0 from fun hz => hs (by simp [k, hz])))
      have hs'' : |s / h| ≤ 1 := abs_le.mpr hs'
      rwa [abs_div, abs_of_pos hh, div_le_iff₀ hh, one_mul] at hs''

    have hkc : HasCompactSupport k := by
      apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      intro s hs
      exact abs_le.mp (hks s hs)
    have hk₁ : ∫ s, k s = 1 := by
      simp only [k, div_eq_mul_inv, integral_const_mul, Measure.integral_comp_mul_right,
        inv_inv, abs_of_pos hh, hmass, smul_eq_mul, mul_one, inv_mul_cancel₀ hh.ne']
    have hconv := time_convolution_bound hq hqf hW hWI hk hkc
      (fun s => mul_nonneg (inv_nonneg.mpr hh.le) (hpos _)) hk₁ (C := η) (by
        intro s hs
        have hball : -s ∈ Metric.ball 0 δ := by
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg] using
            (hks s hs).trans_lt (hsmall'.trans_le (min_le_left _ _))
        have hb := hδbound hball
        change eLpNorm (fun t => W (t + -s) - W t) q volume < η at hb
        simpa only [sub_eq_add_neg] using hb.le)
    refine (eLpNorm_congr_ae ?_).trans_le
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hconv.trans hηε.le))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht₀ : t ∈ Ioo b T := ⟨hba.trans_le ht.1, ht.2.trans_lt hcT⟩
    change (∫ s, k s • w (t - s)) - w t = (∫ s, k s • W (t - s)) - W t
    rw [show W t = w t from indicator_of_mem ht₀ w]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with s
    by_cases hs : k s = 0
    · simp [hs]
    · have hsh := abs_le.mp (hks s hs)
      have hl := (hsmall'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
      have hr := (hsmall'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      have hts : t - s ∈ Ioo b T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [show W (t - s) = w (t - s) from indicator_of_mem hts w]

end BochnerTime

/-- Both profiles and their weak derivative identity factor through one closed real span. -/
theorem _root_.PParabolic.Coefficient.Internal.commonSeparableDerivativeCarrier
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b T : ℝ) (hbt : b < T) (q : ℝ≥0∞) (hq : 1 ≤ q) (hqf : q ≠ (⊤ : ℝ≥0∞))
    (z d : ℝ → X) (hz : MemLp z q (volume.restrict (Ioo b T)))
    (hd : MemLp d q (volume.restrict (Ioo b T)))
    (hder : HasBochnerDerivative (b := b) (T := T) z d) :
    ∃ (Y : Submodule ℝ X) (_hY : IsClosed (Y : Set X)),
      TopologicalSpace.IsSeparable (Y : Set X) ∧ ∃ (v g : ℝ → Y),
      MemLp v q (volume.restrict (Ioo b T)) ∧ MemLp g q (volume.restrict (Ioo b T)) ∧
      (fun t => (v t : X)) =ᵐ[volume.restrict (Ioo b T)] z ∧
      (fun t => (g t : X)) =ᵐ[volume.restrict (Ioo b T)] d ∧
      HasBochnerDerivative (b := b) (T := T) v g := by
  let μ := volume.restrict (Ioo b T)
  let z₀ := hz.aestronglyMeasurable.mk z
  let d₀ := hd.aestronglyMeasurable.mk d
  have hz₀ : StronglyMeasurable z₀ := hz.aestronglyMeasurable.stronglyMeasurable_mk
  have hd₀ : StronglyMeasurable d₀ := hd.aestronglyMeasurable.stronglyMeasurable_mk
  let S := Submodule.span ℝ (range z₀ ∪ range d₀)
  let Y := S.topologicalClosure
  have hY : IsClosed (Y : Set X) := S.isClosed_topologicalClosure
  have hSep : TopologicalSpace.IsSeparable (Y : Set X) :=
    ((hz₀.isSeparable_range.union hd₀.isSeparable_range).span (R := ℝ)).closure
  let : CompleteSpace Y := hY.completeSpace_coe
  let : Fact (1 ≤ q) := ⟨hq⟩
  have liftProfile (f f₀ : ℝ → X) (hf : MemLp f q μ) (hf₀ : StronglyMeasurable f₀)
      (heq : f₀ =ᵐ[μ] f) (hr : range f₀ ⊆ (Y : Set X)) :
      ∃ v : ℝ → Y, MemLp v q μ ∧ (fun t => (v t : X)) =ᵐ[μ] f := by
    obtain ⟨v, _, hval, hbound⟩ :=
      PParabolic.Analysis.Internal.BochnerFoundations.exists_closedSubspace_profile
        μ Y hY (ContinuousLinearEquiv.refl ℝ Y) f₀ hf₀
        (Eventually.of_forall fun t => hr (mem_range_self t))
    refine ⟨v, (hbound q hqf 1 (fun y => by simp) (hf.ae_eq heq.symm)).1, ?_⟩
    exact hval.trans heq
  have hsub : range z₀ ∪ range d₀ ⊆ (Y : Set X) :=
    fun _ hx => S.le_topologicalClosure (Submodule.subset_span hx)
  obtain ⟨v, hv, hva⟩ := liftProfile z z₀ hz hz₀ hz.aestronglyMeasurable.ae_eq_mk.symm
    (subset_union_left.trans hsub)
  obtain ⟨g, hg, hga⟩ := liftProfile d d₀ hd hd₀ hd.aestronglyMeasurable.ae_eq_mk.symm
    (subset_union_right.trans hsub)
  refine ⟨Y, hY, hSep, v, g, hv, hg, hva, hga, ?_⟩
  intro φ hφ hc hs
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  obtain ⟨C₁, hC₁⟩ := hc.deriv.exists_bound_of_continuous hφ'
  obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hvi : Integrable (fun t => deriv φ t • v t) μ :=
    (hv.integrable hq).bdd_smul C₁ hφ'.aestronglyMeasurable (Eventually.of_forall hC₁)
  have hgi : Integrable (fun t => φ t • g t) μ :=
    (hg.integrable hq).bdd_smul C₂ hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall hC₂)
  apply Subtype.coe_injective
  change Y.subtypeL (∫ t, deriv φ t • v t ∂μ) =
    Y.subtypeL (-(∫ t, φ t • g t ∂μ))
  rw [map_neg, ← Y.subtypeL.integral_comp_comm hvi, ← Y.subtypeL.integral_comp_comm hgi]
  have hV : (fun t => Y.subtypeL (deriv φ t • v t)) =ᵐ[μ] fun t => deriv φ t • z t := by
    filter_upwards [hva] with t ht
    rw [map_smul]
    exact congrArg (deriv φ t • ·) ht
  have hG : (fun t => Y.subtypeL (φ t • g t)) =ᵐ[μ] fun t => φ t • d t := by
    filter_upwards [hga] with t ht
    rw [map_smul]
    exact congrArg (φ t • ·) ht
  rw [integral_congr_ae hV, integral_congr_ae hG]
  exact hder φ hφ hc hs

/-- The Bochner fundamental theorem gives the closed-time representative used in the initial trace. -/
theorem _root_.PParabolic.Coefficient.Internal.bochnerTimePrimitive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b T : ℝ) (hbt : b < T) (q : ℝ≥0∞) (hq : 1 ≤ q) (hqf : q ≠ (⊤ : ℝ≥0∞))
    (z d : ℝ → X) (hz : MemLp z q (volume.restrict (Ioo b T)))
    (hd : MemLp d q (volume.restrict (Ioo b T)))
    (hder : HasBochnerDerivative (b := b) (T := T) z d) :
    ∃ Z : ℝ → X, AbsolutelyContinuousOnInterval Z b T ∧
      Z =ᵐ[volume.restrict (Ioo b T)] z ∧ ∀ s t : ClosedTime b T, s.val ≤ t.val →
        Z t.val - Z s.val = ∫ τ in s.val..t.val, d τ := by
  obtain ⟨Y, hY, hSep, v, g, hv, hg, hva, hga, hvg⟩ :=
    commonSeparableDerivativeCarrier b T hbt q hq hqf z d hz hd hder
  let : CompleteSpace Y := hY.completeSpace_coe
  let : TopologicalSpace.SeparableSpace Y := hSep.separableSpace
  obtain ⟨W, hWac, hWa, hWinc⟩ := ((separableBochnerTime b T hbt q hq hqf).1 v g hv hg hvg).1
  let j := Y.subtypeₗᵢ
  refine ⟨fun t => j (W t), ?_, (hWa.fun_comp j).trans hva, ?_⟩
  · simpa only [AbsolutelyContinuousOnInterval, j.isometry.dist_eq] using hWac
  · intro s t hst
    have hgaSlice : (fun τ => j (g τ)) =ᵐ[volume.restrict (Ioo s.val t.val)] d :=
      ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo s.property.1 t.property.2) hga
    calc
      j (W t.val) - j (W s.val) = j (W t.val - W s.val) := (j.map_sub _ _).symm
      _ = j (∫ τ in s.val..t.val, g τ) := congrArg j (hWinc s t hst)
      _ = ∫ τ in s.val..t.val, j (g τ) := (j.intervalIntegral_comp_comm g).symm
      _ = ∫ τ in s.val..t.val, d τ := by
        rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
          ← restrict_Ioo_eq_restrict_Ioc]
        exact integral_congr_ae hgaSlice

/-- Strong local Bochner time differences and translations. -/
theorem _root_.PParabolic.Coefficient.Internal.bochnerTimeDifferenceQuotients
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b T : ℝ) (hbt : b < T) (q : ℝ≥0∞) (hq : 1 ≤ q) (hqf : q ≠ (⊤ : ℝ≥0∞)) :
    (∀ (z d : ℝ → X) (hz : MemLp z q (volume.restrict (Ioo b T)))
      (hd : MemLp d q (volume.restrict (Ioo b T)))
      (hder : HasBochnerDerivative (b := b) (T := T) z d),
      ∀ b₁ T₁ : ℝ, b < b₁ → b₁ ≤ T₁ → T₁ < T →
        Tendsto (fun h => eLpNorm (fun t => h⁻¹ • (z (t+h) - z t) - d t) q
          (volume.restrict (Icc b₁ T₁))) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
    (∀ w : ℝ → X, MemLp w q (volume.restrict (Ioo b T)) →
      ∀ b₁ T₁ : ℝ, b < b₁ → b₁ ≤ T₁ → T₁ < T →
        Tendsto (fun h => eLpNorm (fun t => w (t+h) - w t) q
          (volume.restrict (Icc b₁ T₁))) (𝓝 (0:ℝ)) (𝓝 0)) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have extend {w : ℝ → X} (hw : MemLp w q (volume.restrict (Ioo b T))) :
      MemLp ((Ioo b T).indicator w) q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hw
  constructor
  · intro z d hz hd hder a c hba _ hcT
    obtain ⟨Z, _, hZ, hinc⟩ := bochnerTimePrimitive b T hbt q hq hqf z d hz hd hder
    have hZvol : ∀ᵐ t ∂volume, t ∈ Ioo b T → Z t = z t :=
      (ae_restrict_iff' measurableSet_Ioo).mp hZ
    let D := (Ioo b T).indicator d
    have hD : MemLp D q volume := extend hd
    have hlim := tendsto_time_translate hqf hD
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    obtain ⟨δ, hδ, hδbound⟩ := Metric.mem_nhds_iff.mp
      (hlim.eventually (gt_mem_nhds hε))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (lt_min hδ (sub_pos.mpr hcT)))] with h hh hsmall
    change 0 < h at hh
    change h < min δ (T - c) at hsmall
    let ν : Measure ℝ := ENNReal.ofReal h⁻¹ • volume.restrict (Ioc 0 h)
    let : IsProbabilityMeasure ν := ⟨by
      simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le), inv_mul_cancel₀ hh.ne',
        ENNReal.ofReal_one]⟩
    have hshift : MeasurePreserving (fun x : ℝ × ℝ => x.1 + x.2)
        (volume.prod ν) volume :=
      (measurePreserving_fst (μ := (volume : Measure ℝ)) (ν := ν)).comp
        (measurePreserving_add_prod volume ν)
    have hprod := (hD.aestronglyMeasurable.comp_measurePreserving hshift).sub
      (hD.aestronglyMeasurable.comp_fst (ν := ν))
    have hbound : ∀ᵐ s ∂ν, eLpNorm (fun t => D (t+s) - D t) q volume ≤ ε := by
      apply Measure.ae_smul_measure
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hball : s ∈ Metric.ball 0 δ := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1] using
          hs.2.trans_lt (hsmall.trans_le (min_le_left _ _))
      exact (hδbound hball).le
    have havg := PParabolic.Analysis.eLpNorm_integral_prod_le_of_ae_eLpNorm_le q hq
      (ne_of_gt (zero_lt_one.trans_le hq)) hqf hprod hbound
    refine (eLpNorm_congr_ae ?_).trans_le
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans havg)
    have hZshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hZvol
    filter_upwards [ae_restrict_of_ae hZvol, ae_restrict_of_ae hZshift,
      ae_restrict_mem measurableSet_Icc] with t htZ htZh ht
    have ht₀ : t ∈ Ioo b T := ⟨hba.trans_le ht.1, ht.2.trans_lt hcT⟩
    have ht₁ : t + h ∈ Ioo b T :=
      ⟨ht₀.1.trans (lt_add_of_pos_right _ hh),
        by linarith only [ht.2, hsmall.trans_le (min_le_right δ (T - c))]⟩
    have hle : t ≤ t+h := le_add_of_nonneg_right hh.le
    have hstep : Z (t+h) - Z t = ∫ s in t..t+h, d s :=
      hinc ⟨t, ht₀.1.le, ht₀.2.le⟩ ⟨t+h, ht₁.1.le, ht₁.2.le⟩ hle
    have hDi : IntegrableOn (fun s => D (t+s)) (Ioc 0 h) :=
      ((hD.comp_measurePreserving (measurePreserving_add_left volume t)).restrict _).integrable hq
    have hchange : (∫ s in Ioc 0 h, D (t+s)) = ∫ s in t..t+h, d s := by
      rw [← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_comp_add_left,
        add_zero, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Ioo b T := ⟨ht₀.1.trans hs.1, hs.2.trans_lt ht₁.2⟩
      exact indicator_of_mem hs' d
    change h⁻¹ • (z (t+h) - z t) - d t = ∫ s, (D (t+s) - D t) ∂ν
    rw [← htZ ht₀, ← htZh ht₁, hstep]
    simp only [ν, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hh.le)]
    rw [integral_sub hDi (integrable_const _), hchange, integral_const, smul_sub,
      measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hh.le, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
      show D t = d t from indicator_of_mem ht₀ d]
  · intro w hw a c hba _ hcT
    have hlim := tendsto_time_translate hqf (extend hw)
    have hsmall : 0 < min (a - b) (T - c) := lt_min (sub_pos.mpr hba) (sub_pos.mpr hcT)
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε),
      Metric.ball_mem_nhds (0 : ℝ) hsmall] with h hh hb
    have hdist : |h| < min (a - b) (T - c) := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hb
    refine (eLpNorm_congr_ae ?_).trans_le
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hh.le)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht₀ : t ∈ Ioo b T := ⟨hba.trans_le ht.1, ht.2.trans_lt hcT⟩
    have ht₁ : t + h ∈ Ioo b T := by
      have hl := abs_lt.mp (hdist.trans_le (min_le_left _ _))
      have hr := abs_lt.mp (hdist.trans_le (min_le_right _ _))
      exact ⟨by linarith only [ht.1, hl.1], by linarith only [ht.2, hr.2]⟩
    simp only [indicator_of_mem ht₀, indicator_of_mem ht₁]

private def lipschitzCutoffWitness {n : ℕ} {D : Set (Space n)} {q : Space n → ℝ}
    {K : ℝ≥0} (hq : LipschitzWith K q) (hqc : HasCompactSupport q) : W1pFunction D ∞ where
  toFun := q
  grad x i := lineDeriv ℝ q x (FunctionSpaces.Internal.basisVec i)
  memLp := (hq.continuous.memLp_of_hasCompactSupport hqc).restrict D
  gradMemLp i := (hq.memLp_lineDeriv (μ := volume) (FunctionSpaces.Internal.basisVec i)).restrict D
  hasWeakGradient i φ hφ hc hs := by
    let e := FunctionSpaces.Internal.basisVec i
    obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
    change (∫ x in D, q x * fderiv ℝ φ x e) =
      -(∫ x in D, lineDeriv ℝ q x e * φ x)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      mul_eq_zero_of_right _ (by rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h)),
        zero_apply])),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))))]
    rw [hq.integral_lineDeriv_mul_eq (μ := volume) hL hc e, ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change q x * fderiv ℝ φ x e = -(lineDeriv ℝ φ x (-e) * q x)
      rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
      ring

private theorem continuous_memLp_on_Icc {X : Type*} [NormedAddCommGroup X]
    {f : ℝ → X} (hf : Continuous f) (s t : ℝ) (q : ℝ≥0∞) :
    MemLp f q (volume.restrict (Icc s t)) := by
  let : IsFiniteMeasure (volume.restrict (Icc s t)) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc s t))
  exact (memLp_const C).mono' hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hC x hx)

private theorem integral_scalar_quotient_limit {F : ℝ → ℝ} (hF : Continuous F)
    {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun h : ℝ => ∫ x in Icc s t, h⁻¹ * (F (x+h) - F x))
      (𝓝[>] 0) (𝓝 (F t - F s)) := by
  have havg (x : ℝ) : Tendsto (fun h : ℝ => h⁻¹ * ∫ r in x..x+h, F r)
      (𝓝[>] 0) (𝓝 (F x)) := by
    have H := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable x x)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
    have H' := H.tendsto_slope_zero_right
    simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] using H'
  apply ((havg t).sub (havg s)).congr
  intro h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (show IntervalIntegrable (fun x => F (x+h)) volume s t from
      (hF.comp (continuous_add_const h)).intervalIntegrable s t)
      (hF.intervalIntegrable s t), intervalIntegral.integral_comp_add_right]
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) s (s+h)) (hF.intervalIntegrable (s+h) (t+h))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) s t) (hF.intervalIntegrable t (t+h))
  rw [← mul_sub]
  apply congrArg (h⁻¹ * ·)
  linarith only [ha, hb]

section ConvexTime

open FunctionSpaces.Internal.Evolution
open FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual hToDual_apply)

private theorem time_zero_extend_coe {X : Type*} [Zero X] {b T : ℝ}
    (f : Time b T → X) (t : Time b T) : IntervalPartition.zeroExtend f t.val = f t := by
  rw [IntervalPartition.zeroExtend, dif_pos t.property]

private theorem time_zero_extend_memLp {X : Type*} [NormedAddCommGroup X]
    {b T : ℝ} {q : ℝ≥0∞} {f : Time b T → X} (hf : MemLp f q (timeMeasure b T)) :
    MemLp (IntervalPartition.zeroExtend f) q volume := by
  have hres : MemLp (IntervalPartition.zeroExtend f) q (volume.restrict (Ioo b T)) :=
    time_mem_lp_iff.mp (by simpa only [time_zero_extend_coe] using hf)
  rw [← memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet] at hres
  exact hres.ae_eq (Eventually.of_forall fun x => by
    by_cases hx : x ∈ Ioo b T <;> simp [hx, IntervalPartition.zeroExtend])

private theorem continuous_pivot_difference {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (hbt : b < T) (p : Exponent) (j : V →L[ℝ] H)
    (Z : C(ClosedTime b T, H)) {d : Time b T → StrongDual ℝ V}
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasPivotDerivative j Z d)
    {s t : ℝ} (hbs : b < s) (hst : s ≤ t) (htT : t < T) :
    Tendsto (fun h : ℝ => eLpNorm (fun x =>
      h⁻¹ • hToDual j (Z (projIcc b T hbt.le (x+h)) - Z (projIcc b T hbt.le x)) -
        IntervalPartition.zeroExtend d x) p.dual.q (volume.restrict (Icc s t)))
      (𝓝[>] 0) (𝓝 0) := by
  let U : ℝ → StrongDual ℝ V := fun x => hToDual j (Z (projIcc b T hbt.le x))
  have hU : Continuous U := (hToDual j).continuous.comp (Z.continuous.comp continuous_projIcc)
  have he (τ : Time b T) : U τ.val = hToDual j (Z (Time.toClosed τ)) := by
    dsimp only [U]
    rw [show projIcc b T hbt.le τ.val = Time.toClosed τ from projIcc_of_mem _ (Time.toClosed τ).property]
  have hUlp : MemLp U p.dual.q (volume.restrict (Ioo b T)) :=
    (continuous_memLp_on_Icc hU b T p.dual.q).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hdLp : MemLp (IntervalPartition.zeroExtend d) p.dual.q (volume.restrict (Ioo b T)) :=
    (time_zero_extend_memLp hd).restrict _
  have hweak : HasBochnerDerivative (b := b) (T := T) U (IntervalPartition.zeroExtend d) := by
    intro φ hφ hc hs
    have hφ' := hφ.continuous_deriv (by simp)
    obtain ⟨C₁, hC₁⟩ := hc.deriv.exists_bound_of_continuous hφ'
    obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuous hφ.continuous
    have hi₁ : Integrable (fun τ : Time b T => deriv φ τ.val • U τ.val)
        (timeMeasure b T) := ((time_mem_lp_iff.mpr hUlp).integrable p.dual.q_one_lt.le).bdd_smul C₁
      (hφ'.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun τ : Time b T => hC₁ τ.val)
    have hi₂ : Integrable (fun τ : Time b T => φ τ.val • d τ)
        (timeMeasure b T) := (hd.integrable p.dual.q_one_lt.le).bdd_smul C₂
      (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun τ : Time b T => hC₂ τ.val)
    have hvec : (∫ τ : Time b T, deriv φ τ.val • U τ.val ∂timeMeasure b T) =
        -(∫ τ, φ τ.val • d τ ∂timeMeasure b T) := by
      ext v
      let ev : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      change ev (∫ τ : Time b T, deriv φ τ.val • U τ.val ∂timeMeasure b T) =
        ev (-(∫ τ, φ τ.val • d τ ∂timeMeasure b T))
      rw [map_neg, ← ev.integral_comp_comm hi₁, ← ev.integral_comp_comm hi₂]
      simpa only [map_smul, smul_eq_mul, ev, ContinuousLinearMap.apply_apply, he,
        hToDual_apply, mul_comm] using hder v φ hφ hc hs
    change (∫ x in Ioo b T, deriv φ x • U x) =
      -(∫ x in Ioo b T, φ x • IntervalPartition.zeroExtend d x)
    rw [← integral_subtype_comap measurableSet_Ioo, ← integral_subtype_comap measurableSet_Ioo]
    simpa only [Evolution.timeMeasure, time_zero_extend_coe] using hvec
  have hl := (bochnerTimeDifferenceQuotients b T hbt p.dual.q
    p.dual.q_one_lt.le p.dual.q_lt_top.ne).1 U (IntervalPartition.zeroExtend d)
      hUlp hdLp hweak s t hbs hst htT
  simpa only [U, map_sub] using hl

private theorem dual_pairing_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {μ : Measure ℝ} {a : ℝ → V} {d : ℝ → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ) :
    Integrable (fun x => d x (a x)) μ := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hd ha)

private theorem dual_pairing_integral_tendsto {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {μ : Measure ℝ} {a : ℝ → V} {d : ℝ → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ)
    {ι : Type*} {l : Filter ι} {A : ι → ℝ → V} {D : ι → ℝ → StrongDual ℝ V}
    (hA : ∀ i, MemLp (A i) p.q μ) (hD : ∀ i, MemLp (D i) p.dual.q μ)
    (hAl : Tendsto (fun i => eLpNorm (A i - a) p.q μ) l (𝓝 0))
    (hDl : Tendsto (fun i => eLpNorm (D i - d) p.dual.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, D i x (A i x) ∂μ) l (𝓝 (∫ x, d x (a x) ∂μ)) := by
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let B := (NormedSpace.inclusionInDoubleDual ℝ V).lpPairing μ p.q p.dual.q
  have hA' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' A hA a ha).mpr hAl
  have hD' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D hD d hd).mpr hDl
  have hcontinuous : Continuous (fun z : Lp V p.q μ × Lp (StrongDual ℝ V) p.dual.q μ =>
      B z.1 z.2) := (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have he (f : ℝ → V) (g : ℝ → StrongDual ℝ V) (hf : MemLp f p.q μ)
      (hg : MemLp g p.dual.q μ) : B (hf.toLp f) (hg.toLp g) = ∫ x, g x (f x) ∂μ := by
    rw [show B (hf.toLp f) (hg.toLp g) = ∫ x, hg.toLp g x (hf.toLp f x) ∂μ from
      (NormedSpace.inclusionInDoubleDual ℝ V).lpPairing_eq_integral _ _]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hlim := (hcontinuous.tendsto _).comp (hA'.prodMk_nhds hD')
  change Tendsto (fun i => B ((hA i).toLp (A i)) ((hD i).toLp (D i))) l
    (𝓝 (B (ha.toLp a) (hd.toLp d))) at hlim
  simpa only [he] using hlim

/-- Integrate the forward convexity bounds over any compact interior interval. -/
private theorem convex_pivot_chain {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (hbt : b < T) (p : Exponent) (j : V →L[ℝ] H)
    (Z : C(ClosedTime b T, H)) {d : Time b T → StrongDual ℝ V}
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasPivotDerivative j Z d)
    {w : Time b T → V} (hw : MemLp w p.q (timeMeasure b T))
    (Φ : H → ℝ) (hΦ : Continuous Φ) (G : H → H)
    (hsupport : ∀ a c : H, inner ℝ (c-a) (G a) ≤ Φ c - Φ a ∧
      Φ c - Φ a ≤ inner ℝ (c-a) (G c))
    (hvalue : ∀ᵐ τ ∂timeMeasure b T, j (w τ) = G (Z (Time.toClosed τ))) :
    let F := fun t : ClosedTime b T => Φ (Z t)
    ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E b T ∧ (∀ t : ClosedTime b T, E t.val = F t) ∧
      (∀ᵐ τ ∂timeMeasure b T, HasDerivAt E (d τ (w τ)) τ.val) ∧
      ∀ s t : ClosedTime b T, s.val ≤ t.val →
        F t - F s = ∫ τ, d τ (w τ) ∂timeSliceMeasure s t ∧
        ∀ ρ : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzOnWith K ρ (Icc b T)) →
          (∫ τ, ρ τ.val * d τ (w τ) ∂timeSliceMeasure s t) =
            ρ t.val * F t - ρ s.val * F s -
              ∫ τ, deriv ρ τ.val * F (Time.toClosed τ) ∂timeSliceMeasure s t := by
  let z : ℝ → H := fun x => Z (projIcc b T hbt.le x)
  let f : ℝ → ℝ := Φ ∘ z
  have hz : Continuous z := Z.continuous.comp continuous_projIcc
  have hf : Continuous f := hΦ.comp hz
  have hzclosed (t : ClosedTime b T) : z t.val = Z t := by
    dsimp only [z]
    rw [projIcc_of_mem _ t.property]
  let W := IntervalPartition.zeroExtend w
  let D := IntervalPartition.zeroExtend d
  let g : ℝ → ℝ := fun x => D x (W x)
  have hW : MemLp W p.q volume := time_zero_extend_memLp hw
  have hD : MemLp D p.dual.q volume := time_zero_extend_memLp hd
  have hg : Integrable g volume := dual_pairing_integrable p hW hD
  have hgtime (τ : Time b T) : g τ.val = d τ (w τ) := by
    dsimp only [g, D, W]
    rw [time_zero_extend_coe, time_zero_extend_coe]
  have hval : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → j (W x) = G (z x) := by
    apply ae_mem_Ioo_imp_of_ae_timeMeasure
    filter_upwards [hvalue] with τ hτ
    change j (IntervalPartition.zeroExtend w τ.val) = G (z (Time.toClosed τ).val)
    rw [time_zero_extend_coe, hzclosed (Time.toClosed τ)]
    exact hτ
  have hinc (s t : ℝ) (hbs : b < s) (hst : s ≤ t) (htT : t < T) :
      f t - f s = ∫ x in s..t, g x := by
    let μ := volume.restrict (Icc s t)
    let Q := fun (h x : ℝ) => h⁻¹ • hToDual j (z (x+h) - z x)
    let R := fun (h x : ℝ) => W (x+h)
    let M := fun (h x : ℝ) => h⁻¹ * (f (x+h) - f x)
    have hWμ : MemLp W p.q μ := hW.restrict _
    have hDμ : MemLp D p.dual.q μ := hD.restrict _
    have hR (h : ℝ) : MemLp (R h) p.q μ :=
      (hW.comp_measurePreserving (measurePreserving_add_right volume h)).restrict _
    have hQ (h : ℝ) : MemLp (Q h) p.dual.q μ :=
      continuous_memLp_on_Icc (by dsimp only [Q]; fun_prop) s t p.dual.q
    have hM (h : ℝ) : Integrable (M h) μ :=
      (continuous_memLp_on_Icc (by dsimp only [M]; fun_prop) s t 1).integrable le_rfl
    have hQl : Tendsto (fun h => eLpNorm (Q h - D) p.dual.q μ) (𝓝[>] 0) (𝓝 0) :=
      continuous_pivot_difference hbt p j Z hd hder hbs hst htT
    have hRl : Tendsto (fun h => eLpNorm (R h - W) p.q μ) (𝓝[>] 0) (𝓝 0) := by
      have hl := (bochnerTimeDifferenceQuotients b T hbt p.q p.q_one_lt.le p.q_lt_top.ne).2
        W (hW.restrict _) s t hbs hst htT
      exact hl.mono_left nhdsWithin_le_nhds
    have hlow := dual_pairing_integral_tendsto p hWμ hDμ (fun _ => hWμ) hQ
      (by simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds) hQl
    have hupp := dual_pairing_integral_tendsto p hWμ hDμ hR hQ hRl hQl
    have hbnd : ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ᵐ x ∂μ, Q h x (W x) ≤ M h x) ∧ (∀ᵐ x ∂μ, M h x ≤ Q h x (R h x)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htT))] with h hh hsmall
      have hh' : 0 < h := hh
      have hsmall' : h < T-t := hsmall
      have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hval
      have hpt : ∀ᵐ x ∂μ, Q h x (W x) ≤ M h x ∧ M h x ≤ Q h x (R h x) := by
        filter_upwards [ae_restrict_of_ae hval, ae_restrict_of_ae hshift,
          ae_restrict_mem measurableSet_Icc] with x hx hx' hxt
        have h₀ : x ∈ Ioo b T := ⟨hbs.trans_le hxt.1, hxt.2.trans_lt htT⟩
        have h₁ : x+h ∈ Ioo b T := ⟨by linarith [h₀.1], by linarith [hxt.2]⟩
        have he₀ := hx h₀
        have he₁ := hx' h₁
        dsimp only [Q, M, R, f, Function.comp_apply]
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          hToDual_apply, hToDual_apply, he₀, he₁]
        exact ⟨mul_le_mul_of_nonneg_left (hsupport (z x) (z (x+h))).1 (inv_nonneg.mpr hh'.le),
          mul_le_mul_of_nonneg_left (hsupport (z x) (z (x+h))).2 (inv_nonneg.mpr hh'.le)⟩
      exact ⟨hpt.mono fun _ hx => hx.1, hpt.mono fun _ hx => hx.2⟩
    have hmid : Tendsto (fun h => ∫ x, M h x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, g x ∂μ)) := by
      apply hlow.squeeze' hupp
      · filter_upwards [hbnd] with h hh
        exact integral_mono_ae (dual_pairing_integrable p hWμ (hQ h)) (hM h) hh.1
      · filter_upwards [hbnd] with h hh
        exact integral_mono_ae (hM h) (dual_pairing_integrable p (hR h) (hQ h)) hh.2
    rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
    exact tendsto_nhds_unique (integral_scalar_quotient_limit hf hst) hmid
  let m := (b+T)/2
  let E : ℝ → ℝ := fun x => f m + ∫ r in m..x, g r
  have hm : m ∈ Ioo b T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hE : Continuous E :=
    continuous_const.add (hg.continuous_primitive m)
  have hEeq : EqOn E f (Icc b T) := by
    rw [← closure_Ioo hbt.ne]
    apply closure_minimal ?_ (isClosed_eq hE hf)
    intro x hx
    change E x = f x
    rcases le_total m x with hx' | hx'
    · have h := hinc m x hm.1 hx' hx.2
      dsimp only [E]
      linarith only [h]
    · have h := hinc x m hx.1 hx' hm.2
      dsimp only [E]
      rw [intervalIntegral.integral_symm]
      linarith only [h]
  have hEac : AbsolutelyContinuousOnInterval E b T := by
    apply (contDiff_const (c := f m) (n := (1 : ℕ∞))).contDiffOn.absolutelyContinuousOnInterval.add
    apply hg.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    simpa only [uIcc_of_le hbt.le] using Ioo_subset_Icc_self hm
  have hEend (t : ClosedTime b T) : E t.val = Φ (Z t) := by
    rw [hEeq t.property]
    exact congrArg Φ (hzclosed t)
  have hderE : ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt E (g x) x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with x hx
    exact (hx m).const_add _
  have hderTime : ∀ᵐ τ ∂timeMeasure b T, HasDerivAt E (d τ (w τ)) τ.val := by
    filter_upwards [ae_timeMeasure_of_ae_volume hderE] with τ hτ
    simpa only [hgtime] using hτ
  refine ⟨E, hEac, hEend, hderTime, ?_⟩
  intro s t hst
  have hinc' : E t.val - E s.val = ∫ r in s.val..t.val, g r := by
    simpa only [E, add_sub_add_left_eq_sub] using
      intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable (a := m) (b := t.val))
        (hg.intervalIntegrable (a := m) (b := s.val))
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [← hEend t, ← hEend s, hinc', ← integral_timeSliceMeasure_comp s t hst]
    exact integral_congr_ae (Eventually.of_forall hgtime)
  · rintro ρ ⟨K, hρ⟩
    have hsubset : uIcc s.val t.val ⊆ uIcc b T := by
      rw [uIcc_of_le hst, uIcc_of_le hbt.le]
      exact Icc_subset_Icc s.property.1 t.property.2
    have hρac : AbsolutelyContinuousOnInterval ρ b T :=
      (show LipschitzOnWith K ρ (uIcc b T) by rwa [uIcc_of_le hbt.le]).absolutelyContinuousOnInterval
    have hparts := (hρac.mono hsubset).integral_mul_deriv_eq_deriv_mul (hEac.mono hsubset)
    have hleft : (∫ r in s.val..t.val, ρ r * deriv E r) =
        ∫ r in s.val..t.val, ρ r * g r := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderE] with r hr _
      rw [hr.deriv]
    rw [hleft, hEend t, hEend s, ← integral_timeSliceMeasure_comp s t hst,
      ← integral_timeSliceMeasure_comp s t hst] at hparts
    convert hparts using 1
    · exact integral_congr_ae (Eventually.of_forall fun τ => congrArg (ρ τ.val * ·) (hgtime τ).symm)
    · congr 1
      exact integral_congr_ae (Eventually.of_forall fun τ =>
        congrArg (deriv ρ τ.val * ·) (hEend (Time.toClosed τ)).symm)

/-- The positive-part energy has its derivative and integral increments on the original pivot path. -/
theorem _root_.PParabolic.Coefficient.Internal.truncatedChainRule {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (j : SobolevZero p hD →L[ℝ] ValueLp D) (hj : Function.Injective j) (hjd : DenseRange j)
    (hjv : ∀ v, (j v : Space n → ℝ) =ᵐ[spatialMeasure D] (v.val.fst : Space n → ℝ))
    (Z : HPath D b T) (d : Time b T → StrongDual ℝ (SobolevZero p hD))
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasPivotDerivative j Z d)
    (w : Time b T → SobolevZero p hD) (hw : MemLp w p.q (timeMeasure b T))
    (hplus : ∀ᵐ t ∂timeMeasure b T, j (w t) = Lp.posPart (Z (Time.toClosed t))) :
    (∃ Ξ : ℝ → ℝ, AbsolutelyContinuousOnInterval Ξ b T ∧
      (∀ t : ClosedTime b T, Ξ t.val = (1/2 : ℝ) * ‖Lp.posPart (Z t)‖^2) ∧
      ∀ᵐ t ∂timeMeasure b T, HasDerivAt Ξ (d t (w t)) t.val) ∧
    ∀ (s t : ClosedTime b T), s.val ≤ t.val →
      (1/2 : ℝ) * ‖Lp.posPart (Z t)‖^2 - (1/2 : ℝ) * ‖Lp.posPart (Z s)‖^2 =
        ∫ τ, d τ (w τ) ∂_root_.PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let Φ := fun x : ValueLp D => (1/2 : ℝ) * ‖Lp.posPart x‖^2
  obtain ⟨_, _, hΦ, hR⟩ := positivePartEnergyDifferentiability D hD.measurableSet
  have hsupport (a c : ValueLp D) :
      inner ℝ (c - a) (Lp.posPart a) ≤ Φ c - Φ a ∧
        Φ c - Φ a ≤ inner ℝ (c - a) (Lp.posPart c) := by
    have hl := (hR a (c - a)).2.1
    have hu := (hR c (a - c)).2.1
    rw [add_sub_cancel, real_inner_comm (c - a) (Lp.posPart a)] at hl
    have he : inner ℝ (Lp.posPart c) (a - c) = -inner ℝ (c - a) (Lp.posPart c) := by
      rw [← neg_sub c a, inner_neg_right, real_inner_comm (c - a) (Lp.posPart c)]
    rw [add_sub_cancel, he] at hu
    change 0 ≤ Φ a - Φ c - (-inner ℝ (c - a) (Lp.posPart c)) at hu
    exact ⟨sub_nonneg.mp hl, by linarith only [hu]⟩
  obtain ⟨Ξ, hΞac, hΞeq, hΞderiv, hΞinc⟩ :=
    convex_pivot_chain hbt p j Z hd hder hw Φ hΦ.continuous Lp.posPart hsupport hplus
  exact ⟨⟨Ξ, hΞac, hΞeq, hΞderiv⟩, fun s t hst => (hΞinc s t hst).1⟩

end ConvexTime

open FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial in
open Regularity.Internal.LocalEnergy.Nonlinear.Time in
/-- The compact spatial multiplier gives the test on the embedded Sobolev carrier. -/
theorem _root_.PParabolic.Coefficient.Internal.localizedChainRule {n : ℕ}
    (p : Exponent) (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDL : Analysis.HasLipschitzBoundary D)
    (b T : ℝ) (hbt : b < T) (j : SobolevZero p hD →L[ℝ] ValueLp D) (hj : Function.Injective j) (hjd : DenseRange j) (hjv : ∀ v, (j v : Space n → ℝ) =ᵐ[spatialMeasure D] (v.val.fst : Space n → ℝ))
    (Z : HPath D b T) (d : Time b T → StrongDual ℝ (SobolevZero p hD)) (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasPivotDerivative j Z d)
    (u : Time b T → Sobolev p hD) (hu : MemLp u p.q (timeMeasure b T))
    (huZ : ∀ᵐ t ∂timeMeasure b T, ((u t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (Z (Time.toClosed t) : Space n → ℝ))
    (q : Space n → ℝ) (hq : ∃ K : ℝ≥0, LipschitzWith K q) (hq₀ : ∀ x, 0 ≤ q x)
    (hqc : HasCompactSupport q) (hqD : tsupport q ⊆ D)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g)
    (hgb : ∃ M, ∀ x, |deriv (deriv g) x| ≤ M) :
    let I := fun t : ClosedTime b T => ∫ x in D, q x * g (Z t x);
    ∃ w : Time b T → SobolevZero p hD, MemLp w p.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T, (j (w t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        (fun x => q x * deriv g (Z (Time.toClosed t) x))) ∧
      (∃ Ξ : ℝ → ℝ, AbsolutelyContinuousOnInterval Ξ b T ∧ ∀ t : ClosedTime b T, Ξ t.val = I t) ∧
      ∀ (s t : ClosedTime b T), s.val ≤ t.val →
        I t - I s = (∫ τ, d τ (w τ) ∂_root_.PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        ∀ (ρ : ℝ → ℝ), (∃ K : ℝ≥0, LipschitzOnWith K ρ (Icc b T)) →
          (∫ τ, ρ τ.val * d τ (w τ) ∂_root_.PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
          ρ t.val * I t - ρ s.val * I s - ∫ τ, deriv ρ τ.val * I (Time.toClosed τ) ∂_root_.PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨K, hK⟩ := hq
  obtain ⟨M, hM⟩ := hgb
  let Q := lipschitzCutoffWitness (D := D) hK hqc
  have hQ₀ : ∀ᵐ x ∂spatialMeasure D, 0 ≤ Q.toFun x := Eventually.of_forall hq₀
  have hQs : ∀ᵐ x ∂spatialMeasure D, x ∉ tsupport q → Q.toFun x = 0 :=
    Eventually.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx
  let W := localizedChainRuleVMap p hD hDb Q hQ₀ hqc hqD hQs g hg hc hM
  let e := (localizedZeroTraceSubspaceClassEquiv p hD).symm
  let w : Time b T → SobolevZero p hD := fun t => e (W (u t))
  have hw₀ := memLp_localizedChainRuleVMap p hD hDb Q hQ₀ hqc hqD hQs g hg hc hM hu
  have hw : MemLp w p.q (timeMeasure b T) :=
    hw₀.of_le (e.continuous.comp_aestronglyMeasurable hw₀.aestronglyMeasurable)
      (Eventually.of_forall fun t => (e.norm_map (W (u t))).le)
  have hwv : ∀ᵐ t ∂timeMeasure b T, (j (w t) : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => q x * deriv g (Z (Time.toClosed t) x) := by
    filter_upwards [huZ] with t ht
    refine (hjv (w t)).trans ?_
    have hproduct := localizedChainRuleMap_value_ae p hD hDb Q g hg hM (u t)
    filter_upwards [hproduct, ht] with x hx hxt
    change (localizedChainRuleMap p hD hDb Q g hg hM (u t)).val.fst x = _
    rw [hx, hxt]
    rfl
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hJ (x : ℝ) : HasDerivAt g (deriv g x) x := (hg.differentiable (by norm_num) x).hasDerivAt
  have hGl := FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hg.deriv' hM
  have hGm : Monotone (deriv g) :=
    fun x y hxy => hc.monotoneOn_deriv (fun z _ => (hJ z).differentiableAt)
      (mem_univ x) (mem_univ y) hxy
  obtain ⟨B, hB⟩ := hqc.exists_bound_of_continuous hK.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg (q 0)).trans (hB 0)
  have hqb (x : Space n) : q x ≤ B := (le_abs_self _).trans (hB x)
  obtain ⟨_, _, hΦ, hdata, _, _⟩ := primitiveEnergy_frechet_and_remainder μ g (deriv g)
    M.toNNReal hJ hGl hGm q hK.continuous.measurable B hB₀ hq₀ hqb
  let Φ := primitiveEnergy (μ := μ) q g
  let G : ValueLp D → ValueLp D := fun v => (hdata v).2.1.toLp _
  have hG (v : ValueLp D) : (G v : Space n → ℝ) =ᵐ[μ] fun x => q x * deriv g (v x) :=
    (hdata v).2.1.coeFn_toLp
  have hsupport (a c : ValueLp D) : inner ℝ (c-a) (G a) ≤ Φ c - Φ a ∧
      Φ c - Φ a ≤ inner ℝ (c-a) (G c) := by
    dsimp only [Φ, primitiveEnergy]
    rw [← integral_sub (hdata c).1 (hdata a).1, L2.inner_def, L2.inner_def]
    constructor
    · apply integral_mono_ae (L2.integrable_inner (c-a) (G a)) ((hdata c).1.sub (hdata a).1)
      filter_upwards [Lp.coeFn_sub c a, hG a] with x hx hx'
      simp only [hx, Pi.sub_apply, hx', Real.inner_apply]
      have h := mul_le_mul_of_nonneg_left (primitive_sub_bounds hJ hGm (c x) (a x)).1 (hq₀ x)
      linarith only [h]
    · apply integral_mono_ae ((hdata c).1.sub (hdata a).1) (L2.integrable_inner (c-a) (G c))
      filter_upwards [Lp.coeFn_sub c a, hG c] with x hx hx'
      simp only [hx, Pi.sub_apply, hx', Real.inner_apply]
      have h := mul_le_mul_of_nonneg_left (primitive_sub_bounds hJ hGm (c x) (a x)).2 (hq₀ x)
      linarith only [h]
  have hwG : ∀ᵐ t ∂timeMeasure b T, j (w t) = G (Z (Time.toClosed t)) := by
    filter_upwards [hwv] with t ht
    exact Lp.ext (ht.trans (hG (Z (Time.toClosed t))).symm)
  obtain ⟨E, hEac, hEeq, _, hchain⟩ := convex_pivot_chain hbt p j Z hd hder hw Φ hΦ G hsupport hwG
  exact ⟨w, hw, hwv, ⟨E, hEac, hEeq⟩, hchain⟩

section PositivePartComparison

open FunctionSpaces.Internal.Evolution (timeSlice measurableSet_timeSlice)
open FunctionSpaces.Internal.Replacement.Order

private def timeCylinderInclusion {n : ℕ} {b T : ℝ} :
    Space n × Time b T → Space n × ℝ :=
  Prod.map id Subtype.val

private theorem time_cylinder_inclusion_measurableEmbedding {n : ℕ} {b T : ℝ} :
    MeasurableEmbedding (timeCylinderInclusion (n := n) (b := b) (T := T)) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioo)

private theorem time_cylinder_inclusion_map {n : ℕ} (D : Set (Space n)) (b T : ℝ) :
    Measure.map timeCylinderInclusion (spaceTimeMeasure D b T) =
      volume.restrict (spaceTimeCylinder D b T) := by
  change Measure.map (Prod.map id Subtype.val) ((spatialMeasure D).prod (timeMeasure b T)) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe, Measure.map_id]
  change (spatialMeasure D).prod (Measure.map Subtype.val (volume.comap Subtype.val)) = _
  rw [map_comap_subtype_coe measurableSet_Ioo, spaceTimeCylinder,
    Measure.volume_eq_prod, ← Measure.prod_restrict]

private theorem time_cylinder_inclusion_map_slice {n : ℕ} (D : Set (Space n)) {b T : ℝ}
    (s t : ClosedTime b T) :
    Measure.map timeCylinderInclusion ((spatialMeasure D).prod (timeSliceMeasure s t)) =
      volume.restrict (spaceTimeCylinder D s.val t.val) := by
  let : IsFiniteMeasure (timeSliceMeasure s t) := inferInstanceAs
    (IsFiniteMeasure ((timeMeasure b T).restrict (timeSlice s t)))
  change Measure.map (Prod.map id Subtype.val) ((spatialMeasure D).prod _) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe, Measure.map_id]
  have htime : Measure.map Subtype.val (timeSliceMeasure s t) = volume.restrict (Ioo s.val t.val) := by
    change Measure.map Subtype.val
      ((timeMeasure b T).restrict (Subtype.val ⁻¹' Ioc s.val t.val)) = _
    rw [← Measure.restrict_map measurable_subtype_coe measurableSet_Ioc]
    change (Measure.map Subtype.val (volume.comap Subtype.val)).restrict _ = _
    rw [map_comap_subtype_coe measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioc]
    apply Measure.restrict_congr_set
    filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s.val) (b := t.val)]
      with x hx
    change (x ∈ Ioc s.val t.val ∩ Ioo b T) ↔ (x ∈ Ioo s.val t.val)
    exact ⟨fun h => hx.mpr h.1,
      fun h => ⟨hx.mp h, s.property.1.trans_lt h.1, h.2.trans_le t.property.2⟩⟩
  rw [htime, spaceTimeCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]

private theorem ae_time_space_of_prod_local {n : ℕ} {D : Set (Space n)} {b T : ℝ}
    {P : Space n × Time b T → Prop} (h : ∀ᵐ z ∂spaceTimeMeasure D b T, P z) :
    ∀ᵐ τ ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, P (x, τ) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := timeMeasure b T)
      (ν := spatialMeasure D)).quasiMeasurePreserving.ae h)

theorem _root_.PParabolic.Coefficient.Internal.ae_time_space_of_prod
    {n : ℕ} {D : Set (Space n)} {b T : ℝ}
    {P : Space n × Time b T → Prop} (h : ∀ᵐ z ∂spaceTimeMeasure D b T, P z) :
    ∀ᵐ τ ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, P (x, τ) :=
  PParabolic.Coefficient.Internal.ae_time_space_of_prod_local h

private theorem active_gradient_of_positive_value {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} (w : SobolevZero p hD) (a c : Sobolev p hD)
    (hval : ∀ᵐ x ∂spatialMeasure D, w.val.fst x = max (a.val.fst x - c.val.fst x) 0) :
    ∀ᵐ x ∂spatialMeasure D, w.val.snd x =
      if c.val.fst x < a.val.fst x then a.val.snd x - c.val.snd x else 0 := by
  have heq : ZeroTraceClass.toSobolev p hD w = positivePartClass (a - c) := by
    apply Sobolev.value_injective p hD
    apply Lp.ext
    filter_upwards [hval, positivePartClass_value_ae (a - c),
      Lp.coeFn_sub a.val.fst c.val.fst] with x hx hp hs
    change w.val.fst x = (positivePartClass (a - c)).val.fst x
    rw [hp]
    change w.val.fst x = max ((a.val.fst - c.val.fst) x) 0
    rw [hs, Pi.sub_apply]
    exact hx
  have hg := congrArg (fun z : Sobolev p hD => z.val.snd) heq
  change w.val.snd = (positivePartClass (a - c)).val.snd at hg
  rw [hg]
  filter_upwards [positivePartClass_gradient_ae (a - c),
    Lp.coeFn_sub a.val.fst c.val.fst, Lp.coeFn_sub a.val.snd c.val.snd] with x hx hv hs
  rw [hx]
  change (if 0 < (a.val.fst - c.val.fst) x then (a.val.snd - c.val.snd) x else 0) = _
  simp only [hv, hs, Pi.sub_apply, sub_pos]

private theorem nonpos_time_slice_of_compact_tests {b T : ℝ} {f : Time b T → ℝ}
    (hf : Integrable f (timeMeasure b T))
    (h : ∀ (E : Set (Time b T)), MeasurableSet E → ∀ (J : Set ℝ), IsCompact J →
      J ⊆ Ioo b T → E ⊆ Subtype.val ⁻¹' J → (∫ τ in E, f τ ∂timeMeasure b T) ≤ 0)
    (s t : ClosedTime b T) : (∫ τ, f τ ∂timeSliceMeasure s t) ≤ 0 := by
  let : LocallyCompactSpace (Time b T) := isOpen_Ioo.locallyCompactSpace
  let K := compactCovering (Time b T)
  let E (k : ℕ) := timeSlice s t ∩ K k
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_timeSlice s t).inter (isCompact_compactCovering _ _).measurableSet
  have hE : Monotone E := fun _ _ hkl => inter_subset_inter_right _ (compactCovering_subset _ hkl)
  have hUnion : ⋃ k, E k = timeSlice s t := by
    rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
  have hlim := tendsto_setIntegral_of_monotone hEm hE hf.integrableOn
  rw [hUnion] at hlim
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  exact h (E k) (hEm k) (Subtype.val '' K k)
    ((isCompact_compactCovering _ _).image continuous_subtype_val)
    (fun _ ⟨τ, _, he⟩ => he ▸ τ.property)
    (fun τ hτ => ⟨τ, hτ.2, rfl⟩)

private theorem comparison_pivot_derivative_sub {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} {b T : ℝ} (j : SobolevZero p hD →L[ℝ] ValueLp D)
    {Pu Pv : HPath D b T} {du dv : Time b T → StrongDual ℝ (SobolevZero p hD)}
    (hdu : MemLp du p.dual.q (timeMeasure b T)) (hdv : MemLp dv p.dual.q (timeMeasure b T))
    (hu : HasPivotDerivative j Pu du) (hv : HasPivotDerivative j Pv dv) :
    HasPivotDerivative j (Pu - Pv) (du - dv) := by
  let : NormedAddCommGroup (SobolevZero p hD) :=
    inferInstanceAs (NormedAddCommGroup ↥(zeroTraceGraph p hD))
  let : NormedSpace ℝ (SobolevZero p hD) := (zeroTraceGraph p hD).normedSpace
  intro a φ hφ hcφ hφI
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hc : Continuous (Time.toClosed : Time b T → ClosedTime b T) :=
    FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T
  have hP (P : HPath D b T) :
      Integrable (fun τ : Time b T => inner ℝ (P (Time.toClosed τ)) (j a) * deriv φ τ.val)
        (timeMeasure b T) := by
    let m := Measure.map (Time.toClosed : Time b T → ClosedTime b T) (timeMeasure b T)
    have hm : MeasurePreserving Time.toClosed (timeMeasure b T) m := ⟨hc.measurable, rfl⟩
    have hc' : Continuous (fun t : ClosedTime b T => inner ℝ (P t) (j a) * deriv φ t.val) :=
      (P.continuous.inner continuous_const).mul (hφ'.comp continuous_subtype_val)
    let : IsFiniteMeasure m := Measure.isFiniteMeasure_map (timeMeasure b T) Time.toClosed
    exact hm.integrable_comp_of_integrable
      (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨M, hM⟩ := hcφ.exists_bound_of_continuous hφ.continuous
  have hd (d : Time b T → StrongDual ℝ (SobolevZero p hD))
      (hdm : MemLp d p.dual.q (timeMeasure b T)) :
      Integrable (fun τ : Time b T => d τ a * φ τ.val) (timeMeasure b T) := by
    have hi := ((ContinuousLinearMap.apply ℝ ℝ) a).comp_memLp' hdm
    exact (hi.integrable (by exact p.dual.q_one_lt.le)).mul_bdd
      (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun τ => hM τ.val)
  simp only [ContinuousMap.sub_apply, Pi.sub_apply, inner_sub_left,
    sub_apply, sub_mul, integral_sub (hP Pu) (hP Pv),
    integral_sub (hd du hdu) (hd dv hdv), hu a φ hφ hcφ hφI, hv a φ hφ hcφ hφI]
  abel

set_option maxHeartbeats 1500000 in
/-- The zero-lateral positive part gives the closed-slab energy bound and comparison. -/
theorem _root_.PParabolic.Coefficient.Internal.positivePartEnergyComparison {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (j : SobolevZero p hD →L[ℝ] ValueLp D) (hj : Function.Injective j) (hjd : DenseRange j)
    (hjv : ∀ v, (j v : Space n → ℝ) =ᵐ[spatialMeasure D] (v.val.fst : Space n → ℝ))
    (A : StructureOperator n) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
    (hum : AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder D b T)))
    (hvm : AEStronglyMeasurable v (volume.restrict (spaceTimeCylinder D b T)))
    (hGu : MemLp (fun z => A z (Gu z)) p.dual.q (volume.restrict (spaceTimeCylinder D b T)))
    (hGv : MemLp (fun z => A z (Gv z)) p.dual.q (volume.restrict (spaceTimeCylinder D b T)))
    (du dv : Time b T → StrongDual ℝ (SobolevZero p hD))
    (hdu : MemLp du p.dual.q (timeMeasure b T)) (hdv : MemLp dv p.dual.q (timeMeasure b T))
    (Pu Pv : HPath D b T)
    (hPu : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u Pu (Time.toClosed t))
    (hPv : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice v Pv (Time.toClosed t))
    (hdu' : HasPivotDerivative j Pu du) (hdv' : HasPivotDerivative j Pv dv)
    (F : Time b T → StrongDual ℝ (SobolevZero p hD)) (hF : MemLp F p.dual.q (timeMeasure b T))
    (zu zv : Time b T → Sobolev p hD)
    (hzu : MemLp zu p.q (timeMeasure b T)) (hzv : MemLp zv p.q (timeMeasure b T))
    (hz : ∀ᵐ τ ∂timeMeasure b T,
      ((zu τ).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => u (x, τ.val)) ∧
      ((zv τ).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => v (x, τ.val)) ∧
      ((zu τ).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => Gu (x, τ.val)) ∧
      ((zv τ).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => Gv (x, τ.val)))
    (hmono : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
      ∀ ξ η, 0 ≤ inner ℝ (A z ξ - A z η) (ξ - η))
    (w : Time b T → SobolevZero p hD) (hw : MemLp w p.q (timeMeasure b T))
    (hplus : ∀ᵐ τ ∂timeMeasure b T, j (w τ) = Lp.posPart (Pu (Time.toClosed τ) - Pv (Time.toClosed τ)))
    (hineq : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T), (∀ z, 0 ≤ φ.val z) →
      ∀ wφ : Time b T → SobolevZero p hD,
        (∀ᵐ τ ∂timeMeasure b T,
          ((wφ τ).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => φ.val (x, τ.val))) →
        (∫ τ, (du τ - dv τ - F τ) (wφ τ) ∂timeMeasure b T) +
        (∫ z in spaceTimeCylinder D b T, inner ℝ ((fun z => A z (Gu z) - A z (Gv z)) z)
          (_root_.PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) ≤ 0) :
    let Φ := fun t => (1/2 : ℝ) * ‖Lp.posPart (Pu t - Pv t)‖^2;
    (∀ (s t : ClosedTime b T), s.val ≤ t.val → Φ t - Φ s +
      (∫ z in spaceTimeCylinder D s.val t.val,
        if v z < u z then inner ℝ ((fun z => A z (Gu z) - A z (Gv z)) z) (Gu z - Gv z) else 0) ≤
      ∫ τ, F τ (w τ) ∂_root_.PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    ((∀ᵐ τ ∂timeMeasure b T, F τ (w τ) ≤ 0) → Φ (initialTime hbt) = 0 →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T), u z ≤ v z) := by
  classical
  let : NormedAddCommGroup (SobolevZero p hD) :=
    inferInstanceAs (NormedAddCommGroup ↥(zeroTraceGraph p hD))
  let : NormedSpace ℝ (SobolevZero p hD) := (zeroTraceGraph p hD).normedSpace
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let μ := spatialMeasure D
  let ν := Evolution.timeMeasure b T
  let Z : HPath D b T := Pu - Pv
  let d : Time b T → StrongDual ℝ (SobolevZero p hD) := du - dv
  let Φ := fun t : ClosedTime b T => (1/2 : ℝ) * ‖Lp.posPart (Z t)‖^2
  let B := fun z : Space n × ℝ => A z (Gu z) - A z (Gv z)
  let L := fun z : Space n × ℝ => if v z < u z then inner ℝ (B z) (Gu z - Gv z) else 0
  let Q := fun τ : Time b T => ∫ x, inner ℝ (B (x, τ.val)) ((w τ).val.snd x) ∂μ
  let liftTime := timeCylinderInclusion (n := n) (b := b) (T := T)
  have hemb : MeasurableEmbedding liftTime := time_cylinder_inclusion_measurableEmbedding
  have hmap : MeasurePreserving liftTime (spaceTimeMeasure D b T)
      (volume.restrict (spaceTimeCylinder D b T)) :=
    ⟨hemb.measurable, time_cylinder_inclusion_map D b T⟩
  have hd : MemLp d p.dual.q ν := by
    simpa only [d, ν] using hdu.sub hdv
  have hder : HasPivotDerivative j Z d := comparison_pivot_derivative_sub j hdu hdv hdu' hdv'
  have henergy (s t : ClosedTime b T) (hst : s.val ≤ t.val) :
      Φ t - Φ s = ∫ τ, d τ (w τ) ∂timeSliceMeasure s t :=
    (truncatedChainRule p D hD hDb hDL b T hbt j hj hjd hjv Z d hd hder w hw hplus).2 s t hst
  have hvalue : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ, (w τ).val.fst x = max (u (x, τ.val) - v (x, τ.val)) 0 := by
    filter_upwards [hplus, hPu, hPv] with τ hτ huτ hvτ
    change (fun x => u (x, τ.val)) =ᵐ[μ] (Pu (Time.toClosed τ) : Space n → ℝ) at huτ
    change (fun x => v (x, τ.val)) =ᵐ[μ] (Pv (Time.toClosed τ) : Space n → ℝ) at hvτ
    have hjτ := hjv (w τ)
    rw [hτ] at hjτ
    filter_upwards [hjτ, Lp.coeFn_posPart (Pu (Time.toClosed τ) - Pv (Time.toClosed τ)),
      Lp.coeFn_sub (Pu (Time.toClosed τ)) (Pv (Time.toClosed τ)), huτ, hvτ]
      with x hjx hpos hsub hux hvx
    rw [← hjx, hpos, hsub, Pi.sub_apply, ← hux, ← hvx]
  have hw₀ : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ, 0 ≤ (w τ).val.fst x :=
    hvalue.mono fun _ ht => ht.mono fun _ hx => hx.symm ▸ le_max_right _ _
  have hgrad : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ, (w τ).val.snd x =
      if v (x, τ.val) < u (x, τ.val) then Gu (x, τ.val) - Gv (x, τ.val) else 0 := by
    filter_upwards [hvalue, hz] with τ hτ hzτ
    obtain ⟨huτ, hvτ, hGuτ, hGvτ⟩ := hzτ
    have hval : ∀ᵐ x ∂μ, (w τ).val.fst x = max ((zu τ).val.fst x - (zv τ).val.fst x) 0 := by
      filter_upwards [hτ, huτ, hvτ] with x hx hu hv
      rwa [hu, hv]
    filter_upwards [active_gradient_of_positive_value (w τ) (zu τ) (zv τ) hval,
      huτ, hvτ, hGuτ, hGvτ] with x hx hu hv hgu hgv
    rwa [hu, hv, hgu, hgv] at hx
  have hmask : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ, inner ℝ (B (x, τ.val)) ((w τ).val.snd x) = L (x, τ.val) := by
    filter_upwards [hgrad] with τ hτ
    filter_upwards [hτ] with x hx
    rw [hx]
    simp only [L, apply_ite (inner ℝ (B (x, τ.val))), inner_zero_right]
  have hL₀ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T), 0 ≤ L z := by
    filter_upwards [hmono] with z hz
    dsimp only [L, B]
    split_ifs
    · exact hz (Gu z) (Gv z)
    · exact le_rfl
  have hQ₀ : ∀ᵐ τ ∂ν, 0 ≤ Q τ := by
    have hsec := ae_time_space_of_prod_local (hmap.quasiMeasurePreserving.ae hL₀)
    filter_upwards [hsec, hmask] with τ hτ hm
    apply integral_nonneg_of_ae
    filter_upwards [hτ, hm] with x hx hxe
    exact hxe.symm ▸ hx
  have hQ : Integrable Q ν := by
    let ws := fun τ => ZeroTraceClass.toSobolev p hD (w τ)
    have hws : MemLp ws p.q ν :=
      hw.of_le ((ZeroTraceClass.toSobolev p hD).continuous.comp_aestronglyMeasurable
        hw.aestronglyMeasurable) (ae_of_all _ fun τ => ((ZeroTraceClass.toSobolev p hD).norm_map (w τ)).le)
    obtain ⟨_, G, _, _, hsec, hmem⟩ :=
      FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p hD b T ws
        hws.aestronglyMeasurable
    let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
    have hG := ((hmem p.q p.q_lt_top.ne hws).2.2 rfl).2.1
    have hB : MemLp (B ∘ liftTime) p.dual.q (spaceTimeMeasure D b T) :=
      (hGu.sub hGv).comp_measurePreserving hmap
    have hI := Analysis.Internal.integrable_dual_inner p hB hG
    refine hI.integral_prod_right.congr ?_
    filter_upwards [hsec] with τ hτ
    apply integral_congr_ae
    filter_upwards [hτ.2.1] with x hx
    exact congrArg (inner ℝ (B (x, τ.val))) hx.symm
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hDpair : Integrable (fun τ => d τ (w τ)) ν :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hd hw)
  have hFpair : Integrable (fun τ => F τ (w τ)) ν :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hF hw)
  let f := fun τ => d τ (w τ) - F τ (w τ) + Q τ
  have hDF : Integrable (fun τ => d τ (w τ) - F τ (w τ)) ν := hDpair.sub hFpair
  have hf : Integrable f ν := hDF.add hQ
  have hlocal (E : Set (Time b T)) (hE : MeasurableSet E) (J : Set ℝ) (hJ : IsCompact J)
      (hJI : J ⊆ Ioo b T) (hEJ : E ⊆ Subtype.val ⁻¹' J) : (∫ τ in E, f τ ∂ν) ≤ 0 := by
    let wE := E.indicator w
    have hwE : MemLp wE p.q ν := hw.indicator hE.nullMeasurableSet
    have hwE₀ : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ, 0 ≤ (wE τ).val.fst x := by
      filter_upwards [hw₀] with τ hτ
      by_cases h : τ ∈ E
      · simpa only [wE, indicator_of_mem h] using hτ
      · rw [show wE τ = 0 from indicator_of_notMem h w]
        filter_upwards [Lp.coeFn_zero ℝ p.q μ] with x hx
        exact hx.symm ▸ le_rfl
    have htime : ∀ᵐ τ ∂ν, τ.val ∉ J → wE τ = 0 :=
      ae_of_all _ fun τ hτ => indicator_of_notMem (fun h => hτ (hEJ h)) _
    have hi := nonnegativeEnergyTestDensity p D hD hDb hDL b T hbt A u v Gu Gv hGu hGv
      d hd F hF hineq wE hwE hwE₀ J hJ hJI htime
    have hdual : (fun τ => (d τ - F τ) (wE τ)) = E.indicator (fun τ => d τ (w τ) - F τ (w τ)) := by
      funext τ
      by_cases h : τ ∈ E
      · simp only [wE, indicator_of_mem h, sub_apply]
      · simp only [wE, indicator_of_notMem h, map_zero]
    have hflux : (fun τ : Time b T => ∫ x in D, inner ℝ (B (x, τ.val)) ((wE τ).val.snd x)) =
        E.indicator Q := by
      funext τ
      by_cases h : τ ∈ E
      · simp only [wE, indicator_of_mem h, Q, μ, spatialMeasure]
      · rw [show wE τ = 0 from indicator_of_notMem h w, indicator_of_notMem h]
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero (HilbertVec n) p.q μ] with x hx
        change inner ℝ (B (x, τ.val)) ((0 : Lp (HilbertVec n) p.q μ) x) = 0
        change ((0 : Lp (HilbertVec n) p.q μ) : Space n → HilbertVec n) x = 0 at hx
        rw [hx, inner_zero_right]
    change (∫ τ, (d τ - F τ) (wE τ) ∂ν) +
      (∫ τ, (∫ x in D, inner ℝ (B (x, τ.val)) ((wE τ).val.snd x)) ∂ν) ≤ 0 at hi
    rw [hdual, hflux, integral_indicator hE, integral_indicator hE] at hi
    change (∫ τ in E, d τ (w τ) - F τ (w τ) + Q τ ∂ν) ≤ 0
    rwa [integral_add (hDF.integrableOn (s := E)) (hQ.integrableOn (s := E))]
  have hslice (s t : ClosedTime b T) : (∫ τ, f τ ∂timeSliceMeasure s t) ≤ 0 :=
    nonpos_time_slice_of_compact_tests hf hlocal s t
  have hincrement (s t : ClosedTime b T) (hst : s.val ≤ t.val) :
      Φ t - Φ s + (∫ τ, Q τ ∂timeSliceMeasure s t) ≤
        ∫ τ, F τ (w τ) ∂timeSliceMeasure s t := by
    have hi := hslice s t
    change (∫ τ in timeSlice s t, (d τ (w τ) - F τ (w τ)) + Q τ ∂ν) ≤ 0 at hi
    rw [integral_add (hDF.integrableOn (s := timeSlice s t)) (hQ.integrableOn (s := timeSlice s t)),
      integral_sub hDpair.integrableOn hFpair.integrableOn] at hi
    change (∫ τ, d τ (w τ) ∂timeSliceMeasure s t) - (∫ τ, F τ (w τ) ∂timeSliceMeasure s t) +
      (∫ τ, Q τ ∂timeSliceMeasure s t) ≤ 0 at hi
    rw [← henergy s t hst] at hi
    linarith only [hi]
  -- The raw gradients are specified slice by slice. Fubini identifies their
  -- space-time pairing whenever it is integrable. The slice pairing is always
  -- integrable and nonnegative, so it also bounds the totalized integral.
  have hbound (s t : ClosedTime b T) :
      (∫ z in spaceTimeCylinder D s.val t.val, L z) ≤ ∫ τ, Q τ ∂timeSliceMeasure s t := by
    by_cases hL : IntegrableOn L (spaceTimeCylinder D s.val t.val)
    · let : IsFiniteMeasure (timeSliceMeasure s t) := inferInstanceAs
        (IsFiniteMeasure (ν.restrict (timeSlice s t)))
      rw [← time_cylinder_inclusion_map_slice D s t, hemb.integral_map, integral_prod_symm]
      · apply le_of_eq
        apply integral_congr_ae
        filter_upwards [hmask.filter_mono (ae_mono Measure.restrict_le_self)] with τ hτ
        apply integral_congr_ae
        filter_upwards [hτ] with x hx
        exact hx.symm
      · change Integrable (L ∘ liftTime) (μ.prod (timeSliceMeasure s t))
        rwa [← hemb.integrable_map_iff, time_cylinder_inclusion_map_slice]
    · rw [integral_undef hL]
      exact integral_nonneg_of_ae (hQ₀.filter_mono (ae_mono Measure.restrict_le_self))
  change (∀ (s t : ClosedTime b T), s.val ≤ t.val →
    Φ t - Φ s + (∫ z in spaceTimeCylinder D s.val t.val, L z) ≤
      ∫ τ, F τ (w τ) ∂timeSliceMeasure s t) ∧
    ((∀ᵐ τ ∂ν, F τ (w τ) ≤ 0) → Φ (initialTime hbt) = 0 →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T), u z ≤ v z)
  refine ⟨fun s t hst => (add_le_add le_rfl (hbound s t)).trans (hincrement s t hst), ?_⟩
  intro hF₀ hinit
  have hzero (t : ClosedTime b T) : Lp.posPart (Z t) = 0 := by
    let s := initialTime hbt
    have h := hincrement s t t.property.1
    have hQst : 0 ≤ ∫ τ, Q τ ∂timeSliceMeasure s t :=
      integral_nonneg_of_ae (hQ₀.filter_mono (ae_mono Measure.restrict_le_self))
    have hFst : (∫ τ, F τ (w τ) ∂timeSliceMeasure s t) ≤ 0 :=
      integral_nonpos_of_ae (hF₀.filter_mono (ae_mono Measure.restrict_le_self))
    have hΦ : Φ t ≤ 0 := by
      change Φ s = 0 at hinit
      linarith only [h, hQst, hFst, hinit]
    apply norm_eq_zero.mp
    change (1/2 : ℝ) * ‖Lp.posPart (Z t)‖^2 ≤ 0 at hΦ
    have hsq : ‖Lp.posPart (Z t)‖^2 ≤ 0 := by linarith only [hΦ]
    exact (sq_nonpos_iff _).mp hsq
  have hs : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ, u (x, τ.val) ≤ v (x, τ.val) := by
    filter_upwards [hPu, hPv] with τ huτ hvτ
    have he := Lp.coeFn_posPart (Z (Time.toClosed τ))
    rw [hzero] at he
    change (fun x => u (x, τ.val)) =ᵐ[μ] (Pu (Time.toClosed τ) : Space n → ℝ) at huτ
    change (fun x => v (x, τ.val)) =ᵐ[μ] (Pv (Time.toClosed τ) : Space n → ℝ) at hvτ
    filter_upwards [he, Lp.coeFn_zero ℝ 2 μ,
      Lp.coeFn_sub (Pu (Time.toClosed τ)) (Pv (Time.toClosed τ)), huτ, hvτ]
      with x hpos h0 hsub hu hv
    change (Z (Time.toClosed τ) : Space n → ℝ) x = _ at hsub
    rw [hsub, Pi.sub_apply, ← hu, ← hv, h0] at hpos
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hpos.symm)
  have hU := hum.comp_measurePreserving hmap
  have hV := hvm.comp_measurePreserving hmap
  let U := hU.mk (u ∘ liftTime)
  let V := hV.mk (v ∘ liftTime)
  have hu : (u ∘ liftTime) =ᵐ[spaceTimeMeasure D b T] U := hU.ae_eq_mk
  have hv : (v ∘ liftTime) =ᵐ[spaceTimeMeasure D b T] V := hV.ae_eq_mk
  have hm : MeasurableSet {z | U z ≤ V z} :=
    measurableSet_le hU.stronglyMeasurable_mk.measurable hV.stronglyMeasurable_mk.measurable
  have hsec : ∀ᵐ τ ∂ν, ∀ᵐ x ∂μ, U (x, τ) ≤ V (x, τ) := by
    filter_upwards [ae_time_space_of_prod_local hu, ae_time_space_of_prod_local hv, hs] with τ huτ hvτ hτ
    filter_upwards [huτ, hvτ, hτ] with x hux hvx hx
    rw [← hux, ← hvx]
    exact hx
  have hUV : ∀ᵐ z ∂spaceTimeMeasure D b T, U z ≤ V z := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    exact (Measure.ae_ae_comm hm).2 hsec
  rw [← hmap.map_eq, hemb.ae_map_iff]
  filter_upwards [hUV, hu, hv] with z hz hu' hv'
  exact hu'.trans_le (hz.trans_eq hv'.symm)

end PositivePartComparison

section EnergyTestCarrier

open FunctionSpaces FunctionSpaces.Evolution FunctionSpaces.Internal
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff
  memLp_spaceTimeMeasure_iff)
open Equation.LocalEnergy.Weak (cylinderMeasure)

attribute [local instance] PParabolic.Analysis.Internal.Resolutivity.Dirichlet.dd51_sourceDualNormedSpace

private theorem carrier_slab_measure_local {n : ℕ} (D : Set (Space n)) (b T : ℝ) :
    cylinderMeasure D b T = volume.restrict (spaceTimeCylinder D b T) := by
  rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

theorem _root_.PParabolic.Coefficient.Internal.carrier_slab_measure
    {n : ℕ} (D : Set (Space n)) (b T : ℝ) :
    cylinderMeasure D b T = volume.restrict (spaceTimeCylinder D b T) :=
  PParabolic.Coefficient.Internal.carrier_slab_measure_local D b T

/-- Recover the mixed graph profile from the lateral trace and bounded pivot slices. -/
theorem _root_.PParabolic.Coefficient.Internal.mixed_profile_of_bounded_slices
    {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G)
    (P : Time b T → ValueLp D.carrier) (hPm : MemLp P ∞ (timeMeasure b T))
    (hP : ∀ᵐ t ∂timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D.carrier]
      (P t : Space n → ℝ)) :
    ∃ Z : Time b T → MixedGraph p D.isOpen, MemLp Z p.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Z t) = P t) ∧
      (∀ᵐ t ∂timeMeasure b T,
        ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
          fun x => G (x,t.val)) := by
  obtain ⟨w, hw, hws⟩ := htrace
  have hw' := (memLp_timeMeasure_iff (b := b) (T := T)).mpr hw
  have hws' := (ae_timeMeasure_iff (b := b) (T := T)).mpr hws
  have hp : MemLp P p.q (timeMeasure b T) := hPm.mono_exponent le_top
  let L : Time b T → WithLp 1 (SobolevZero p D.isOpen × ValueLp D.carrier) :=
    fun t => WithLp.toLp 1 (w t.val, P t)
  have hL : MemLp L p.q (timeMeasure b T) := by
    refine (hw'.norm.add hp.norm).mono' (WithLp.prod_continuous_toLp 1 _ _ |>.comp_aestronglyMeasurable
      (hw'.aestronglyMeasurable.prodMk hp.aestronglyMeasurable)) ?_
    exact Eventually.of_forall fun t => (WithLp.prod_norm_eq_of_L1 (L t)).le
  have hgraph : ∀ᵐ t ∂timeMeasure b T, ∃ Z : MixedGraph p D.isOpen, Z.val = L t := by
    filter_upwards [hP, hws'] with t ht hs
    exact ⟨⟨L t, hs.1.trans ht⟩, rfl⟩
  obtain ⟨Z, hZ⟩ := Filter.skolem.mp hgraph
  have hZ' : (fun t => (Z t).val) =ᵐ[timeMeasure b T] L := hZ
  have hZm : AEStronglyMeasurable Z (timeMeasure b T) := Topology.IsEmbedding.aestronglyMeasurable_comp_iff Topology.IsEmbedding.subtypeVal
    |>.mp (hL.aestronglyMeasurable.congr hZ'.symm)
  exact ⟨Z, hL.congr_norm hZm (hZ'.symm.fun_comp norm),
    hZ.mono fun t ht => congrArg (fun w : WithLp 1 (SobolevZero p D.isOpen × ValueLp D.carrier) =>
      w.snd) ht,
    (hZ.and hws').mono fun t ht => by rw [ht.1]; exact ht.2.2⟩

theorem _root_.PParabolic.Coefficient.Internal.carrier_mixed_profile
    {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {P : HPath D.carrier b T}
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G)
    (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t)) :
    ∃ Z : Time b T → MixedGraph p D.isOpen, MemLp Z p.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Z t) = P.interior t) ∧
      (∀ᵐ t ∂timeMeasure b T,
        ((Z t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
          fun x => G (x,t.val)) :=
  Coefficient.Internal.mixed_profile_of_bounded_slices p D htrace P.interior (P.memLp_interior ∞) hP

/-- A zero lateral profile gives slab integrability of its spatial gradient. -/
theorem _root_.PParabolic.Coefficient.Internal.carrier_gradient_memLp
    {n : ℕ} (p : Exponent) {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G) :
    MemLp G p.q (cylinderMeasure D.carrier b T) := by
  obtain ⟨w, hw, hws⟩ := htrace
  let X := Lp ℝ p.q (spatialMeasure D.carrier)
  let Y := Lp (HilbertVec n) p.q (spatialMeasure D.carrier)
  let J := (WithLp.sndL p.q ℝ X Y).comp (zeroTraceGraph p D.isOpen).subtypeL
  have hw' := (memLp_timeMeasure_iff (b := b) (T := T)).mpr hw
  have hG := hu.1.rawEnergy.2.1
  have hg : AEStronglyMeasurable (fun z : Space n × Time b T => G (z.1,z.2.val))
      (spaceTimeMeasure D.carrier b T) := by
    rw [← carrier_slab_measure_local] at hG
    rw [← Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D.carrier b T] at hG
    exact hG.comp_aemeasurable
      (Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).measurable.aemeasurable
  have hGslab := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_memLp_of_time_sections
    D.carrier b T p.q p.q_lt_top.ne _ hg
    (fun t => J (w t.val)) (J.comp_memLp' hw')
    ((ae_timeMeasure_iff (b := b) (T := T)).mpr hws |>.mono fun _ ht => ht.2.symm)
  exact memLp_spaceTimeMeasure_iff.mp hGslab

/-- The structural growth bound gives dual-exponent integrability of the slab flux. -/
theorem _root_.PParabolic.Coefficient.Internal.carrier_flux_memLp
    {n : ℕ} (p : Exponent) {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G) :
    MemLp (fun z => A z (G z)) p.dual.q (cylinderMeasure D.carrier b T) := by
  rw [carrier_slab_measure_local]
  apply memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self
  rw [← carrier_slab_measure_local]
  exact Coefficient.Internal.carrier_gradient_memLp p (ν := ν) (Λ := Λ) D hu htrace

private def carrierPrecomposePairing {V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : V →L[ℝ] X) (F : Y →L[ℝ] StrongDual ℝ X) : Y →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V X ℝ).flip G).comp F

set_option maxHeartbeats 3000000 in
/-- Realize the source and flux pairings as a time-dependent dual of the mixed graph. -/
theorem _root_.PParabolic.Coefficient.Internal.carrier_slice_dual
    {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} {F : Space n × ℝ → HilbertVec n} {f : Space n × ℝ → ℝ}
    (hF : MemLp F p.dual.q (cylinderMeasure D.carrier b T))
    (hf : MemLp f ∞ (cylinderMeasure D.carrier b T)) :
    ∃ d : Time b T → StrongDual ℝ (MixedGraph p D.isOpen),
      MemLp d p.dual.q (timeMeasure b T) ∧
      ∀ᵐ t ∂timeMeasure b T, ∀ w : MixedGraph p D.isOpen,
        Integrable (fun x => inner ℝ (F (x,t.val)) (w.val.fst.val.snd x)) (spatialMeasure D.carrier) ∧
        Integrable (fun x => f (x,t.val) * w.val.snd x) (spatialMeasure D.carrier) ∧
        d t w = (∫ x, f (x,t.val) * w.val.snd x ∂spatialMeasure D.carrier) -
          (∫ x, inner ℝ (F (x,t.val)) (w.val.fst.val.snd x) ∂spatialMeasure D.carrier) := by
  let μ := spatialMeasure D.carrier
  let η := volume.restrict (Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hFjoint : MemLp F p.dual.q (μ.prod η) := hF
  obtain ⟨L, hL, hLF⟩ := Analysis.Internal.exists_lp_sections (μ := μ) (ν := η) p.dual F hFjoint
  have hf' : MemLp f ∞ (μ.prod η) := hf
  have hfDual : MemLp f p.dual.q (μ.prod η) := hf'.mono_exponent le_top
  obtain ⟨R, hR, hRf⟩ := Analysis.Internal.exists_lp_sections (μ := μ) (ν := η) p.dual f hfDual
  have hl := (memLp_timeMeasure_iff (b := b) (T := T)).mpr hL
  have hr := (memLp_timeMeasure_iff (b := b) (T := T)).mpr hR
  obtain ⟨e, he, heq⟩ := FunctionSpaces.Internal.Resolutivity.Dirichlet.exists_source_graph_flux_dual
    p D.isOpen (fun t => L t.val) hl
  let V := MixedGraph p D.isOpen
  let X := Lp ℝ p.q μ
  let P : V →L[ℝ] X := (WithLp.fstL p.q ℝ X (Lp (HilbertVec n) p.q μ)).comp
    ((zeroTraceGraph p D.isOpen).subtypeL.comp
      ((WithLp.fstL 1 ℝ (ZeroTraceClass p D.isOpen) (ValueLp D.carrier)).comp
        (MixedGraph p D.isOpen).subtypeL))
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let J : Lp ℝ p.dual.q μ →L[ℝ] StrongDual ℝ V :=
    carrierPrecomposePairing P ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q)
  refine ⟨fun t => J (R t.val) + e t, (J.comp_memLp' hr).add he, ?_⟩
  filter_upwards [(ae_timeMeasure_iff (b := b) (T := T)).mpr hLF,
    (ae_timeMeasure_iff (b := b) (T := T)).mpr hRf] with t htF htf
  intro w
  have hFi := Analysis.Internal.integrable_dual_inner p (Lp.memLp (L t.val)) (Lp.memLp w.val.fst.val.snd)
  have hfi := (Lp.memLp (R t.val)).integrable_mul (Lp.memLp (P w))
  have hFe : (fun x => inner ℝ (L t.val x) (w.val.fst.val.snd x)) =ᵐ[μ]
      fun x => inner ℝ (F (x,t.val)) (w.val.fst.val.snd x) :=
    htF.mono fun x hx => congrArg (fun y => inner ℝ y (w.val.fst.val.snd x)) hx
  have hfe : (fun x => R t.val x * P w x) =ᵐ[μ] fun x => f (x,t.val) * w.val.snd x :=
    htf.mul w.property
  refine ⟨hFi.congr hFe, hfi.congr hfe, ?_⟩
  rw [add_apply]
  change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q (R t.val) (P w)) + e t w = _
  rw [ContinuousLinearMap.lpPairing_eq_integral, heq t w, integral_congr_ae hFe, ← sub_eq_add_neg]
  exact congrArg (fun r : ℝ => r - _) (integral_congr_ae hfe)

set_option maxHeartbeats 800000 in
private theorem carrier_tensor_extension {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} (P : Time b T → ValueLp D.carrier)
    (hp : MemLp P ∞ (timeMeasure b T))
    (d : Time b T → StrongDual ℝ (MixedGraph p D.isOpen)) (hd : MemLp d p.dual.q (timeMeasure b T))
    (hweak : ∀ (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D.carrier)
      (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      let w : MixedGraph p D.isOpen :=
        ⟨WithLp.toLp 1 (Comparison.Internal.supportedSmoothMixedGraph p D.isOpen ψ hψ hcψ hsψ).val,
          (Comparison.Internal.supportedSmoothMixedGraph p D.isOpen ψ hψ hcψ hsψ).property⟩
      (∫ t, inner ℝ (P t) (sourceMixedInclusion p D.isOpen w) * deriv φ t.val
        ∂timeMeasure b T) = -(∫ t, d t w * φ t.val ∂timeMeasure b T)) :
    ∀ (w : MixedGraph p D.isOpen) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t, inner ℝ (P t) (sourceMixedInclusion p D.isOpen w) * deriv φ t.val
        ∂timeMeasure b T) = -(∫ t, d t w * φ t.val ∂timeMeasure b T) := by
  classical
  intro w φ hφ hcφ hsφ
  let m := timeMeasure b T
  let J := sourceMixedAdjoint p D.isOpen
  have hl : Integrable (fun t => deriv φ t.val • J (P t)) m :=
    ((J.comp_memLp' hp).integrable (by simp)).smul_of_top_right
    (FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T)
      (hφ.continuous_deriv (by simp)) ∞)
  have hr : Integrable (fun t => φ t.val • d t) m :=
    (hd.integrable p.dual.q_one_lt.le).smul_of_top_right
    (FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hφ.continuous ∞)
  let L : StrongDual ℝ (MixedGraph p D.isOpen) := ∫ t, deriv φ t.val • J (P t) ∂m
  let R : StrongDual ℝ (MixedGraph p D.isOpen) := -(∫ t, φ t.val • d t ∂m)
  have hL (v : MixedGraph p D.isOpen) : L v =
      ∫ t, inner ℝ (P t) (sourceMixedInclusion p D.isOpen v) * deriv φ t.val ∂m := by
    change (∫ t, deriv φ t.val • J (P t) ∂m) v = _
    rw [ContinuousLinearMap.integral_apply hl]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hR (v : MixedGraph p D.isOpen) : R v = -(∫ t, d t v * φ t.val ∂m) := by
    change -((∫ t, φ t.val • d t ∂m) v) = _
    rw [ContinuousLinearMap.integral_apply hr]
    exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _))
  have hw : L w = R w := by
    by_cases hn : 1 ≤ n
    · let S : Set (MixedGraph p D.isOpen) := {v | ∃ (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D.carrier), (∀ x, 0 ≤ ψ x) ∧
        v = ⟨WithLp.toLp 1 (Comparison.Internal.supportedSmoothMixedGraph p D.isOpen ψ hψ hcψ hsψ).val,
          (Comparison.Internal.supportedSmoothMixedGraph p D.isOpen ψ hψ hcψ hsψ).property⟩}
      have hS : Dense (Submodule.span ℝ S : Set (MixedGraph p D.isOpen)) :=
        Dirichlet.Internal.Resolutivity.Dirichlet.source_nonnegative_smooth_graph_span_dense hn p D.isOpen
      have hker : Submodule.span ℝ S ≤ LinearMap.ker (L - R).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro v ⟨ψ, hψ, hcψ, hsψ, _, rfl⟩
        change L _ - R _ = 0
        rw [sub_eq_zero, hL, hR]
        exact hweak ψ hψ hcψ hsψ φ hφ hcφ hsφ
      exact closure_minimal (s := (Submodule.span ℝ S : Set (MixedGraph p D.isOpen)))
        (fun v hv => by
          have hk := hker hv
          change L v - R v = 0 at hk
          exact sub_eq_zero.mp hk) (isClosed_eq L.continuous R.continuous) (hS w)
    · have hzero : n = 0 := by omega
      subst n
      have hD : D.carrier = univ := by
        obtain ⟨x, hx⟩ := D.isConnected.nonempty
        exact eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      let ψ : Space 0 → ℝ := fun _ => w.val.snd 0
      have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const
      have hcψ : HasCompactSupport ψ := isCompact_univ.of_isClosed_subset (isClosed_tsupport ψ) (subset_univ _)
      have hsψ : tsupport ψ ⊆ D.carrier := by rw [hD]; exact subset_univ _
      let v : MixedGraph p D.isOpen :=
        ⟨WithLp.toLp 1 (Comparison.Internal.supportedSmoothMixedGraph p D.isOpen ψ hψ hcψ hsψ).val,
          (Comparison.Internal.supportedSmoothMixedGraph p D.isOpen ψ hψ hcψ hsψ).property⟩
      have hEq : v = w := by
        apply sourceMixedInclusion_injective p D.isOpen
        apply Lp.ext
        have htest : (sourceMixedInclusion p D.isOpen v : Space 0 → ℝ) =ᵐ[spatialMeasure D.carrier] ψ :=
          ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D.carrier).coeFn_toLp
        exact htest.mono fun x hx => hx.trans (congrArg (fun y => w.val.snd y) (Subsingleton.elim 0 x))
      rw [← hEq, hL, hR]
      exact hweak ψ hψ hcψ hsψ φ hφ hcφ hsφ
  exact (hL w).symm.trans (hw.trans (hR w))

set_option maxHeartbeats 800000 in
/-- Realize the slab balance for bounded pivot slices as a mixed-graph dual. -/
theorem _root_.PParabolic.Coefficient.Internal.slab_reaction_balance_of_bounded_slices
    {n : ℕ} (p : Exponent) {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G)
    (P : Time b T → ValueLp D.carrier) (hp : MemLp P ∞ (timeMeasure b T))
    (hP : ∀ᵐ t ∂timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D.carrier]
      (P t : Space n → ℝ)) :
    ∃ d : Time b T → StrongDual ℝ (MixedGraph p D.isOpen),
      MemLp d p.dual.q (timeMeasure b T) ∧ (∀ (w : MixedGraph p D.isOpen) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t, inner ℝ (P t) (sourceMixedInclusion p D.isOpen w) * deriv φ t.val
          ∂timeMeasure b T) = -(∫ t, d t w * φ t.val ∂timeMeasure b T)) ∧
      ∀ᵐ t ∂timeMeasure b T, ∀ w : MixedGraph p D.isOpen,
        Integrable (fun x => inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x))
          (spatialMeasure D.carrier) ∧
        Integrable (fun x => f (x,t.val) * w.val.snd x) (spatialMeasure D.carrier) ∧
        d t w = (∫ x, f (x,t.val) * w.val.snd x ∂spatialMeasure D.carrier) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x) ∂spatialMeasure D.carrier) := by
  have hf : MemLp f ∞ (cylinderMeasure D.carrier b T) := (carrier_slab_measure_local _ _ _).symm ▸ hu.1.source_memLp
  obtain ⟨d, hd, heq⟩ := Coefficient.Internal.carrier_slice_dual p D
    (Coefficient.Internal.carrier_flux_memLp p (ν := ν) (Λ := Λ) D hu htrace) hf
  refine ⟨d, hd, carrier_tensor_extension p D P hp d hd ?_, heq⟩
  intro ψ hψ hcψ hsψ φ hφ hcφ hsφ w
  have hv : (w.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] ψ :=
    ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D.carrier).coeFn_toLp
  have hg : (w.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
      smoothSpatialGradient ψ :=
    (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).coeFn_toLp
  have hl : (∫ t, inner ℝ (P t) (sourceMixedInclusion p D.isOpen w) * deriv φ t.val
      ∂timeMeasure b T) = ∫ t, (∫ x, u (x,t.val) * ψ x ∂spatialMeasure D.carrier) * deriv φ t.val
        ∂timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hP] with t ht
    congr 1
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht, hv] with x hx hψx
    change inner ℝ (P t x) (sourceMixedInclusion p D.isOpen w x) = _
    have hx' : u (x,t.val) = P t x := hx
    change inner ℝ (P t x) (w.val.snd x) = _
    rw [Real.inner_apply, ← hx', hψx, mul_comm]
  have hr : (∫ t, d t w * φ t.val ∂timeMeasure b T) =
      ∫ t, ((∫ x, f (x,t.val) * ψ x ∂spatialMeasure D.carrier) -
        (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (smoothSpatialGradient ψ x)
          ∂spatialMeasure D.carrier)) * φ t.val ∂timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    congr 1
    rw [(ht w).2.2, integral_congr_ae (hv.mono fun x hx => congrArg (fun r : ℝ => f (x,t.val) * r) hx),
      integral_congr_ae (hg.mono fun x hx => congrArg (inner ℝ (A (x,t.val) (G (x,t.val)))) hx)]
  rw [hl, hr]
  exact hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ φ hφ hcφ hsφ

theorem _root_.PParabolic.Coefficient.Internal.carrier_reaction_derivative
    {n : ℕ} (p : Exponent) {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo b T) u G)
    {P : HPath D.carrier b T} (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t)) :
    ∃ d : Time b T → StrongDual ℝ (MixedGraph p D.isOpen),
      MemLp d p.dual.q (timeMeasure b T) ∧ HasPivotDerivative (sourceMixedInclusion p D.isOpen) P d ∧
      ∀ᵐ t ∂timeMeasure b T, ∀ w : MixedGraph p D.isOpen,
        Integrable (fun x => inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x))
          (spatialMeasure D.carrier) ∧
        Integrable (fun x => f (x,t.val) * w.val.snd x) (spatialMeasure D.carrier) ∧
        d t w = (∫ x, f (x,t.val) * w.val.snd x ∂spatialMeasure D.carrier) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x) ∂spatialMeasure D.carrier) := by
  have hbalance := @Coefficient.Internal.slab_reaction_balance_of_bounded_slices
    n p ν Λ A _ D b T u f G hu htrace P.interior (P.memLp_interior ∞) hP
  refine hbalance.imp (fun d hd => ⟨hd.1, ?_, hd.2.2⟩)
  intro w φ hφ hcφ hsφ
  exact hd.2.1 w φ hφ hcφ hsφ


/-- A constant has a full Sobolev class with zero gradient on a finite-measure domain. -/
private theorem carrier_constant_class {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    [IsFiniteMeasure (spatialMeasure D)] (k : ℝ) :
    ∃ a : Sobolev p hD,
      (a.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun _ => k) ∧ a.val.snd = 0 := by
  have hk : MemLp (fun _ : Space n => k) p.q (spatialMeasure D) := memLp_const k
  let v := hk.toLp (fun _ => k)
  let pair : SobolevLpPair p D := WithLp.toLp p.q (v, 0)
  have hw : HasWeakGradientOn D (fun _ => k) (fun _ _ => 0) := by
    have hu : HasWeakGradientOn univ (fun _ : Space n => k) (fun _ _ => 0) := by
      intro i
      simpa only [fderiv_const_apply, zero_apply] using
        (FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i)
          (contDiff_const : ContDiff ℝ 1 (fun _ : Space n => k)))
    exact FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D) hu
  have hp : FunctionSpaces.Internal.IsSobolevPair p D pair := by
    apply (HasWeakGradientOn.Internal.congr_ae (hu := hw) hk.coeFn_toLp.symm)
    intro i
    filter_upwards [Lp.coeFn_zero (HilbertVec n) p.q (spatialMeasure D)] with x hx
    exact (congrArg (fun w : HilbertVec n => w i) hx).symm
  exact ⟨⟨pair, hp⟩, hk.coeFn_toLp, rfl⟩

/-- The truncation above a nonnegative level of a mixed-graph element. -/
private theorem carrier_level_classes {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {c : ℝ} (hc : 0 ≤ c) (z : MixedGraph p hD) :
    ∃ w : MixedGraph p hD,
      (w.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => max (z.val.snd x - c) 0) ∧
      (w.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => max (z.val.snd x - c) 0) ∧
      (w.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        SobolevTruncation.levelGradient c (z.val.fst.val.fst : Space n → ℝ)
          (z.val.fst.val.snd : Space n → HilbertVec n) := by
  let e := sourceMixedGraphToEnergy p hD z
  obtain ⟨u, huv, hug⟩ := e.represents
  obtain ⟨uPlus, huPlus, hgPlus⟩ := exists_w10p_positivePart p u hc
  have hcommon : (z.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] z.val.snd := z.property
  have hvalue : (z.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] u.toW1pFunction.toFun := by
    change (e.value : Space n → ℝ) =ᵐ[spatialMeasure D] _ at huv
    simpa [e, sourceMixedGraphToEnergy] using huv
  have hscalar : (z.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      u.toW1pFunction.toFun := hcommon.trans hvalue
  have hposRaw : (uPlus.toW1pFunction.toFun : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => max (z.val.snd x - c) 0 := by
    filter_upwards [hvalue] with x hv
    rw [congrFun huPlus x, hv]
  have hposL2 : MemLp (fun x => max (z.val.snd x - c) 0) 2 (spatialMeasure D) := by
    refine (Lp.memLp z.val.snd).of_le
      (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable z.val.snd)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (z.val.snd x)]) (abs_nonneg _)
  have huPlusL2 : MemLp uPlus.toW1pFunction.toFun 2 (spatialMeasure D) :=
    (memLp_congr_ae hposRaw).mpr hposL2
  let ePlus := EnergySpace.ofWitness p uPlus huPlusL2
  let wPlus := energyToSourceMixedGraph p hD ePlus
  have hwPlusValue : (wPlus.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => max (z.val.snd x - c) 0 := by
    change (ePlus.value : Space n → ℝ) =ᵐ[spatialMeasure D] _
    exact (EnergySpace.value_ofWitness p uPlus huPlusL2).trans hposRaw
  have hwPlusScalar : (wPlus.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => max (z.val.snd x - c) 0 := by
    change ((ePlus.toZeroTraceClass p hD).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] _
    exact (EnergySpace.toZeroTraceClass_value_ae p hD ePlus).trans
      ((EnergySpace.value_ofWitness p uPlus huPlusL2).trans hposRaw)
  have hwPlusGradient : (wPlus.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      SobolevTruncation.levelGradient c (z.val.fst.val.fst : Space n → ℝ)
        (z.val.fst.val.snd : Space n → HilbertVec n) := by
    have hraw : (fun x => HilbertVec.ofVec (uPlus.toW1pFunction.grad x)) =ᵐ[spatialMeasure D]
        SobolevTruncation.levelGradient c (z.val.fst.val.fst : Space n → ℝ)
          (z.val.fst.val.snd : Space n → HilbertVec n) := by
      filter_upwards [hscalar, hug] with x hs hg
      have hvec : uPlus.toW1pFunction.grad x =
          fun i => if c < z.val.fst.val.fst x then (z.val.fst.val.snd x) i else 0 := by
        funext i
        have hgcoord : (z.val.fst.val.snd x) i = u.toW1pFunction.grad x i := by
          change (HilbertVec.toVec (e.gradient x)) i = u.toW1pFunction.grad x i
          rw [hg]
        rw [congrFun (congrFun hgPlus x) i, hs, hgcoord]
      change HilbertVec.ofVec (uPlus.toW1pFunction.grad x) = _
      rw [hvec]
      ext i
      by_cases hx : c < z.val.fst.val.fst x
      · simp [SobolevTruncation.levelGradient, hx]
      · simp [SobolevTruncation.levelGradient, hx]
    change (ePlus.gradient : Space n → HilbertVec n) =ᵐ[spatialMeasure D] _
    exact (EnergySpace.gradient_ofWitness p uPlus huPlusL2).trans hraw
  exact ⟨wPlus, hwPlusValue, hwPlusScalar, hwPlusGradient⟩

/-- The chosen truncation above a nonnegative level. -/
private def carrierLevel {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {c : ℝ} (hc : 0 ≤ c) (z : MixedGraph p hD) : MixedGraph p hD :=
  Classical.choose (carrier_level_classes p hD hc z)

private theorem carrier_level_spec {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {c : ℝ} (hc : 0 ≤ c) (z : MixedGraph p hD) :
    ((carrierLevel p hD hc z).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
        (fun x => max (z.val.snd x - c) 0) ∧
      ((carrierLevel p hD hc z).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        (fun x => max (z.val.snd x - c) 0) ∧
      ((carrierLevel p hD hc z).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        SobolevTruncation.levelGradient c (z.val.fst.val.fst : Space n → ℝ)
          (z.val.fst.val.snd : Space n → HilbertVec n) :=
  Classical.choose_spec (carrier_level_classes p hD hc z)

private theorem carrier_level_norm_le {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {c : ℝ} (hc : 0 ≤ c) (z : MixedGraph p hD) :
    ‖carrierLevel p hD hc z‖ ≤ ‖z‖ := by
  obtain ⟨hv, hs, hg⟩ := carrier_level_spec p hD hc z
  have hcommon : (z.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] z.val.snd := z.property
  have hmax : ∀ s : ℝ, ‖max (s - c) 0‖ ≤ ‖s‖ := fun s => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self s]) (abs_nonneg s)
  have hvalNorm : ‖(carrierLevel p hD hc z).val.fst.val.fst‖ ≤ ‖z.val.fst.val.fst‖ :=
    Lp.norm_le_norm_of_ae_le (by
      filter_upwards [hs, hcommon] with x h1 h2
      rw [h1, h2]
      exact hmax _)
  have hgradNorm : ‖(carrierLevel p hD hc z).val.fst.val.snd‖ ≤ ‖z.val.fst.val.snd‖ :=
    Lp.norm_le_norm_of_ae_le (by
      filter_upwards [hg] with x h1
      rw [h1]
      exact norm_indicator_le_norm_self _ _)
  have hzeroNorm : ‖(carrierLevel p hD hc z).val.fst‖ ≤ ‖z.val.fst‖ := by
    rw [ZeroTraceClass.norm_eq p hD, ZeroTraceClass.norm_eq p hD]
    exact Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hvalNorm p.pos.le)
        (Real.rpow_le_rpow (norm_nonneg _) hgradNorm p.pos.le))
      (one_div_nonneg.mpr p.pos.le)
  have hHNorm : ‖(carrierLevel p hD hc z).val.snd‖ ≤ ‖z.val.snd‖ :=
    Lp.norm_le_norm_of_ae_le (by
      filter_upwards [hv] with x h1
      rw [h1]
      exact hmax _)
  rw [sourceMixedGraph_norm p hD, sourceMixedGraph_norm p hD]
  exact add_le_add hzeroNorm hHNorm

set_option maxHeartbeats 800000 in
private theorem carrier_level_continuous {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {c : ℝ} (hc : 0 ≤ c) :
    Continuous (carrierLevel p hD hc) := by
  have : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨a, ha, -⟩ := carrier_constant_class p hD c
  have hcL : MemLp (fun _ : Space n => c) 2 (spatialMeasure D) := memLp_const c
  let cL : ValueLp D := hcL.toLp (fun _ => c)
  have hsob : ∀ z, ZeroTraceClass.toSobolev p hD (carrierLevel p hD hc z).val.fst =
      FunctionSpaces.Internal.Replacement.Order.positivePartClass (sourceMixedGraphToSobolev p hD z - a) := by
    intro z
    apply Sobolev.value_injective p hD
    have hsub : (((sourceMixedGraphToSobolev p hD z - a).val.fst : Lp ℝ p.q (spatialMeasure D)) : Space n → ℝ)
        =ᵐ[spatialMeasure D] fun x => (sourceMixedGraphToSobolev p hD z).val.fst x - a.val.fst x :=
      Lp.coeFn_sub (sourceMixedGraphToSobolev p hD z).val.fst a.val.fst
    apply Lp.ext
    filter_upwards [(carrier_level_spec p hD hc z).2.1, z.property, ha, hsub,
      FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (sourceMixedGraphToSobolev p hD z - a)]
      with x h1 h2 h3 h4 h5
    change (carrierLevel p hD hc z).val.fst.val.fst x = _
    rw [h1, h5, h4, h3]
    change max (z.val.snd x - c) 0 = max (z.val.fst.val.fst x - c) 0
    rw [h2]
  have hH : ∀ z, (carrierLevel p hD hc z).val.snd = Lp.posPart (z.val.snd - cL) := by
    intro z
    apply Lp.ext
    filter_upwards [(carrier_level_spec p hD hc z).1, Lp.coeFn_posPart (z.val.snd - cL),
      Lp.coeFn_sub z.val.snd cL, hcL.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.sub_apply, h4]
  apply continuous_iff_seqContinuous.2
  intro zs z hseq
  have hS : Tendsto (fun k => FunctionSpaces.Internal.Replacement.Order.positivePartClass (sourceMixedGraphToSobolev p hD (zs k) - a))
      atTop (𝓝 (FunctionSpaces.Internal.Replacement.Order.positivePartClass (sourceMixedGraphToSobolev p hD z - a))) :=
    ((FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp
      ((sourceMixedGraphToSobolev p hD).continuous.sub continuous_const)).tendsto z).comp hseq
  have hzero : Tendsto (fun k => (carrierLevel p hD hc (zs k)).val.fst) atTop
      (𝓝 (carrierLevel p hD hc z).val.fst) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    apply ((tendsto_iff_norm_sub_tendsto_zero).1 hS).congr
    intro k
    have h := (ZeroTraceClass.toSobolev p hD).norm_map
      ((carrierLevel p hD hc (zs k)).val.fst - (carrierLevel p hD hc z).val.fst)
    rw [LinearIsometry.map_sub, hsob (zs k), hsob z] at h
    exact h
  have hHt : Tendsto (fun k => (carrierLevel p hD hc (zs k)).val.snd) atTop
      (𝓝 (carrierLevel p hD hc z).val.snd) := by
    simp only [hH]
    exact ((Lp.continuous_posPart.comp
      (((WithLp.continuous_snd 1 _ _).comp continuous_subtype_val).sub continuous_const)).tendsto z).comp hseq
  apply tendsto_subtype_rng.mpr
  exact ((WithLp.homeomorphProd 1 _ _).symm.continuous.tendsto _).comp (hzero.prodMk_nhds hHt)

private theorem carrier_level_memLp {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {c : ℝ} (hc : 0 ≤ c) {b T : ℝ}
    {Z : Time b T → MixedGraph p hD} (hZ : MemLp Z p.q (timeMeasure b T)) :
    MemLp (fun τ => carrierLevel p hD hc (Z τ)) p.q (timeMeasure b T) :=
  hZ.of_le ((carrier_level_continuous p hD hb hc).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Eventually.of_forall fun τ => carrier_level_norm_le p hD hc (Z τ))

private theorem carrier_ordered_part_local {n : ℕ} (p : Exponent) (D : ReferenceDomain n) {b T : ℝ}
    {P V : HPath D.carrier b T} {Zu Zv : Time b T → MixedGraph p D.isOpen}
    (hZu : MemLp Zu p.q (timeMeasure b T)) (hZv : MemLp Zv p.q (timeMeasure b T))
    (hZuP : ∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Zu t) = P.interior t)
    (hZvV : ∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Zv t) = V.interior t) :
    ∃ w : Time b T → MixedGraph p D.isOpen, MemLp w p.q (timeMeasure b T) ∧
      ∀ᵐ τ ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (w τ) =
        Lp.posPart (P (Time.toClosed τ) - V (Time.toClosed τ)) := by
  refine ⟨fun τ => carrierLevel p D.isOpen le_rfl (Zu τ - Zv τ),
    carrier_level_memLp p D.isOpen D.isBounded le_rfl (hZu.sub hZv), ?_⟩
  filter_upwards [hZuP, hZvV] with τ h1 h2
  have hsub : (Zu τ - Zv τ).val.snd = P (Time.toClosed τ) - V (Time.toClosed τ) := by
    exact (map_sub (sourceMixedInclusion p D.isOpen) (Zu τ) (Zv τ)).trans
      (congrArg₂ (fun x y : ValueLp D.carrier => x - y) h1 h2)
  change (carrierLevel p D.isOpen le_rfl (Zu τ - Zv τ)).val.snd = _
  apply Lp.ext
  filter_upwards [(carrier_level_spec p D.isOpen le_rfl (Zu τ - Zv τ)).1,
    Lp.coeFn_posPart (P (Time.toClosed τ) - V (Time.toClosed τ))] with x hx hpos
  rw [hx, hpos, sub_zero, hsub]

theorem _root_.PParabolic.Coefficient.Internal.carrier_ordered_part
    {n : ℕ} (p : Exponent) (D : ReferenceDomain n) {b T : ℝ}
    {P V : HPath D.carrier b T} {Zu Zv : Time b T → MixedGraph p D.isOpen}
    (hZu : MemLp Zu p.q (timeMeasure b T)) (hZv : MemLp Zv p.q (timeMeasure b T))
    (hZuP : ∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Zu t) = P.interior t)
    (hZvV : ∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Zv t) = V.interior t) :
    ∃ w : Time b T → MixedGraph p D.isOpen, MemLp w p.q (timeMeasure b T) ∧
      ∀ᵐ τ ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (w τ) =
        Lp.posPart (P (Time.toClosed τ) - V (Time.toClosed τ)) :=
  PParabolic.Coefficient.Internal.carrier_ordered_part_local p D hZu hZv hZuP hZvV

private theorem carrier_upper_part {n : ℕ} (p : Exponent) (D : ReferenceDomain n) {b T : ℝ}
    {P : HPath D.carrier b T} {Zu : Time b T → MixedGraph p D.isOpen}
    (hZu : MemLp Zu p.q (timeMeasure b T))
    (hZuP : ∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Zu t) = P.interior t)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ w : Time b T → MixedGraph p D.isOpen, MemLp w p.q (timeMeasure b T) ∧
      ∀ᵐ τ ∂timeMeasure b T, ((w τ).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
        (fun x => max (P (Time.toClosed τ) x - c) 0) := by
  refine ⟨fun τ => carrierLevel p D.isOpen hc (Zu τ),
    carrier_level_memLp p D.isOpen D.isBounded hc hZu, ?_⟩
  filter_upwards [hZuP] with τ h1
  have h1' : (Zu τ).val.snd = P (Time.toClosed τ) := h1
  have hspec := (carrier_level_spec p D.isOpen hc (Zu τ)).1
  rw [h1'] at hspec
  exact hspec

private theorem carrier_lower_part {n : ℕ} (p : Exponent) (D : ReferenceDomain n) {b T : ℝ}
    {P : HPath D.carrier b T} {Zu : Time b T → MixedGraph p D.isOpen}
    (hZu : MemLp Zu p.q (timeMeasure b T))
    (hZuP : ∀ᵐ t ∂timeMeasure b T, sourceMixedInclusion p D.isOpen (Zu t) = P.interior t)
    (c : ℝ) (hc : c ≤ 0) :
    ∃ w : Time b T → MixedGraph p D.isOpen, MemLp w p.q (timeMeasure b T) ∧
      ∀ᵐ τ ∂timeMeasure b T, ((w τ).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
        (fun x => max (c - P (Time.toClosed τ) x) 0) := by
  have hc' : 0 ≤ -c := neg_nonneg.mpr hc
  refine ⟨fun τ => carrierLevel p D.isOpen hc' (-Zu τ),
    carrier_level_memLp p D.isOpen D.isBounded hc' hZu.neg, ?_⟩
  filter_upwards [hZuP] with τ h1
  have hneg : (-Zu τ).val.snd = -P (Time.toClosed τ) := by
    exact (map_neg (sourceMixedInclusion p D.isOpen) (Zu τ)).trans
      (congrArg (fun x : ValueLp D.carrier => -x) h1)
  have hspec := (carrier_level_spec p D.isOpen hc' (-Zu τ)).1
  rw [hneg] at hspec
  filter_upwards [hspec, Lp.coeFn_neg (P (Time.toClosed τ))] with x hx hn
  rw [hx, hn, Pi.neg_apply]
  congr 1
  ring


end EnergyTestCarrier

set_option maxHeartbeats 800000 in
/-- The weak penalty equation supplies the mixed dual derivative of the energy path,
and the solution, its ordered positive differences and its constant truncations are
mixed energy-test carriers. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyEnergyTestCarrier {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) (k : PositiveIndex) (T : ℝ) (hT : Q.bottom < T) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (hf : f = clippedSource k ψ.function u ∨ f = penaltySource k ψ.function u) (hu : HasZeroSlabSolution p A Q.domain hT u G f) (P : HPath Q.domain.carrier Q.bottom T) (hP : ∀ᵐ τ ∂timeMeasure Q.bottom T, IsIdentifiedSlice u P (Time.toClosed τ)) : ∃ d : Time Q.bottom T → StrongDual ℝ (MixedGraph p Q.domain.isOpen), MemLp d p.dual.q (timeMeasure Q.bottom T) ∧ HasPivotDerivative (FunctionSpaces.Internal.sourceMixedInclusion p Q.domain.isOpen) P d ∧ (∀ᵐ τ ∂timeMeasure Q.bottom T, ∀ (w : MixedGraph p Q.domain.isOpen), d τ w = ∫ x in Q.domain.carrier, (f) (x,τ.val) * w.val.snd x - inner ℝ (A (x,τ.val) (G (x,τ.val))) (w.val.fst.val.snd x)) ∧ (∀ (v : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) (k' : PositiveIndex) (hv : HasZeroSlabSolution p A Q.domain hT v J (clippedSource k' ψ.function v)) (V : HPath Q.domain.carrier Q.bottom T) (hV : ∀ᵐ τ ∂timeMeasure Q.bottom T, IsIdentifiedSlice v V (Time.toClosed τ)), ∃ w : Time Q.bottom T → MixedGraph p Q.domain.isOpen, MemLp w p.q (timeMeasure Q.bottom T) ∧ ∀ᵐ τ ∂timeMeasure Q.bottom T, FunctionSpaces.Internal.sourceMixedInclusion p Q.domain.isOpen (w τ) = Lp.posPart (P (Time.toClosed τ) - V (Time.toClosed τ))) ∧ (∀ c : ℝ, 0 ≤ c → ∃ w : Time Q.bottom T → MixedGraph p Q.domain.isOpen, MemLp w p.q (timeMeasure Q.bottom T) ∧ ∀ᵐ τ ∂timeMeasure Q.bottom T, ((w τ).val.snd : Space n → ℝ) =ᵐ[spatialMeasure Q.domain.carrier] (fun x => max (P (Time.toClosed τ) x - c) 0)) ∧ (∀ c : ℝ, c ≤ 0 → ∃ w : Time Q.bottom T → MixedGraph p Q.domain.isOpen, MemLp w p.q (timeMeasure Q.bottom T) ∧ ∀ᵐ τ ∂timeMeasure Q.bottom T, ((w τ).val.snd : Space n → ℝ) =ᵐ[spatialMeasure Q.domain.carrier] (fun x => max (c - P (Time.toClosed τ) x) 0)) := by
  have hweak : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder Q.domain.carrier Q.bottom T) u G f := hu.1
  have htrace : HasZeroLateralProfile p Q.domain (Ioo Q.bottom T) u G := hu.2.1
  obtain ⟨d, hd, hderiv, heq⟩ :=
    Coefficient.Internal.carrier_reaction_derivative p (ν := ν) (Λ := Λ) (A := A)
      Q.domain (b := Q.bottom) (T := T) (u := u) (f := f) (G := G) hweak htrace (P := P) hP
  have hZex := Coefficient.Internal.carrier_mixed_profile p Q.domain (b := Q.bottom) (T := T)
    (u := u) (G := G) (P := P) htrace hP
  obtain ⟨Zu, hZu, hZuP, -⟩ := hZex
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hd
  · exact hderiv
  rotate_left 2
  · exact carrier_upper_part p Q.domain hZu hZuP
  · exact carrier_lower_part p Q.domain hZu hZuP
  · filter_upwards [heq] with τ hτ w
    obtain ⟨hi1, hi2, hdw⟩ := hτ w
    rw [hdw, ← integral_sub hi2 hi1]
  · intro v J k' hv V hV
    have hvtrace : HasZeroLateralProfile p Q.domain (Ioo Q.bottom T) v J := hv.2.1
    have hZvex := Coefficient.Internal.carrier_mixed_profile p Q.domain (b := Q.bottom) (T := T)
      (u := v) (G := J) (P := V) hvtrace hV
    obtain ⟨Zv, hZv, hZvV, -⟩ := hZvex
    exact carrier_ordered_part_local p Q.domain hZu hZv hZuP hZvV

end PParabolic.Coefficient.Internal
