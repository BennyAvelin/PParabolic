/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Equation.Weak.Density.Coordinates
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

private theorem integral_add_zero_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem integral_const_mul_testTimeDerivative_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {φ : PParabolic.Analysis.smoothTestSubmodule U} (k : ℝ) :
    (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0 := by
  have hglobalProd : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂(volume : Measure (PParabolic.Space n)).prod volume) = 0 := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ k
  have hglobal : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
    rw [Measure.volume_eq_prod]
    exact hglobalProd
  have hrestrict : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) =
      ∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm))
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
  rw [hrestrict]
  exact hglobal

private theorem integral_weakIntegrand_add_const_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (k : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y+k) G φ.val z ∂volume.restrict U) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z ∂volume.restrict U := by
  have hprod : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
      ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hi : Integrable (fun z => (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict U) :=
    (hglobal.mono_measure Measure.restrict_le_self).const_mul (-k)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y+k) G φ.val =ᵐ[volume.restrict U]
      fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z + (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    filter_upwards [] with z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [integral_congr_ae heq]
  exact integral_add_zero_local _ _ hi
    (integral_const_mul_testTimeDerivative_open (φ := φ) (-k))

private theorem rawEnergy_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z+k) G := by
  refine ⟨h.1.add aestronglyMeasurable_const, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hE := h.2.2 D hD hDc a b hab hDU
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := hE) (hDc.isBounded.subset subset_closure) k)

private theorem raw_supersolution_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z+k) G := by
  refine ⟨rawEnergy_add_const h.1 k, ?_⟩
  intro φ hφ
  rw [integral_weakIntegrand_add_const_open]
  exact h.2 φ hφ

/-- A bounded a.e. convergent sequence of subsolutions has the actual limit as subsolution. -/
private theorem bounded_subsolution_shift_limit_general {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (M : ℝ) (_hM : 0 ≤ M)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSubsolution p U (v j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, |v j z| ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    (∀ j, ∃ G, PParabolic.IsWeakSupersolutionWith p U (fun z => -v j z + M) G) ∧
    (∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ -v j z + M ∧ -v j z + M ≤ 2*M) ∧
    (∀ᵐ z ∂volume.restrict U, Tendsto (fun j => -v j z + M) atTop (𝓝 (-u z + M))) ∧
    (∃ H, PParabolic.IsWeakSupersolutionWith p U (fun z => -u z + M) H) ∧
    PParabolic.IsWeakSubsolution p U u := by
  classical
  let w : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => -v j z + M
  let wlim : PParabolic.Space n × ℝ → ℝ := fun z => -u z + M
  have hs (j : ℕ) : PParabolic.IsWeakSupersolution p U (fun z => -v j z) := by
    apply (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U _).mpr
    simpa only [neg_neg] using hv j
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    Classical.choose (PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw (hs j))
  have hr (j : ℕ) : PParabolic.IsWeakSupersolutionWith p U (w j) (G j) :=
    raw_supersolution_add_const (Classical.choose_spec
      (PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw (hs j))) M
  have hbound (j : ℕ) : ∀ᵐ z ∂volume.restrict U, 0 ≤ w j z ∧ w j z ≤ 2*M := by
    filter_upwards [hb j] with z hz
    have h := abs_le.mp hz
    dsimp [w]
    constructor <;> linarith
  have hconv : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => w j z) atTop (𝓝 (wlim z)) := by
    filter_upwards [hlim] with z hz
    exact hz.neg.add_const M
  obtain ⟨H, hH, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general hn p U hU (2*M)
    w G wlim hr hbound hconv
  have hback := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (raw_supersolution_add_const hH (-M))))
  have hsub := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U _).mp hback
  have hfinal : PParabolic.IsWeakSubsolution p U u := by
    convert hsub using 1; ext z; simp [wlim]
  exact ⟨fun j => ⟨G j, hr j⟩, hbound, hconv, ⟨H, hH⟩, hfinal⟩

/-- Bounded subsolutions retain the actual almost-everywhere limit. -/
theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.bounded_subsolution_limit_general {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (M : ℝ) (hM : 0 ≤ M)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSubsolution p U (v j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, |v j z| ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    PParabolic.IsWeakSubsolution p U u :=
  (Wiener.LocalEnergy.Weak.bounded_subsolution_shift_limit_general hn p U hU M hM v u hv hb hlim).2.2.2.2

/-- In spatial dimension one the limit is a supersolution with a coherent gradient,
including the conclusion obtained by lifting to and descending from a product domain. -/
private theorem bounded_subsolution_actual_limit_descended_one_dimensional {p : PParabolic.Exponent}
    (U : Set (PParabolic.Space 1 × ℝ)) (hU : IsOpen U) (M : ℝ) (hM : 0 ≤ M)
    (v : ℕ → PParabolic.Space 1 × ℝ → ℝ) (u : PParabolic.Space 1 × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSubsolution p U (v j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, |v j z| ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    (∃ H, PParabolic.IsWeakSupersolutionWith p U (fun z => -u z+M) H) ∧
      PParabolic.IsWeakSubsolution p U u := by
  have h := bounded_subsolution_shift_limit_general (n := 1) (by norm_num)
    p U hU M hM v u hv hb hlim
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

end Wiener.LocalEnergy.Weak



open Wiener
open Wiener.LocalEnergy.Weak.Density
namespace Wiener.LocalEnergy.Weak

private noncomputable def dummyLiftCoord (z : PParabolic.Space 2 × ℝ) : ℝ × (PParabolic.Space 1 × ℝ) := by
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  exact ((q (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := 2) z)).1,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := 1)).symm (q (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := 2) z)).2)

private theorem dummyLiftCoord_measurePreserving :
    MeasurePreserving dummyLiftCoord (volume : Measure (PParabolic.Space 2 × ℝ))
      (volume : Measure (ℝ × (PParabolic.Space 1 × ℝ))) := by
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let c := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := 2)
  let b := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := 1)
  have hc : MeasurePreserving c volume volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
  have hq : MeasurePreserving q volume ((volume : Measure ℝ).prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let bm : (PParabolic.Space 1 × ℝ) ≃ᵐ (Fin 2 → ℝ) := {
    toEquiv := b.toEquiv
    measurable_toFun := b.continuous.measurable
    measurable_invFun := b.symm.continuous.measurable }
  have hbe : MeasurePreserving bm volume volume := by
    change MeasurePreserving b volume volume
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
  have hb : MeasurePreserving b.symm volume volume := hbe.symm
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod hb
  have h := hp.comp (hq.comp hc)
  have hfun : (Prod.map id b.symm ∘ q ∘ c) = dummyLiftCoord := by
    funext z
    rfl
  rw [Measure.volume_eq_prod]
  rw [← hfun]
  exact h

private theorem dummyLiftCoord_apply (z : PParabolic.Space 2 × ℝ) :
    dummyLiftCoord z = (z.1 1, (fun _ : Fin 1 => z.1 0, z.2)) := by
  apply Prod.ext
  · change PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := 2) z 2 = z.1 1
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_eq_cons]
    change Fin.cases z.2 (fun i : Fin 2 => z.1 i) (Fin.succ (1 : Fin 2)) = z.1 1
    rfl
  · change (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := 1)).symm
      (Fin.removeNth 2 (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := 2) z)) =
        (fun _ : Fin 1 => z.1 0, z.2)
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symm_apply]
    apply Prod.ext
    · funext i
      fin_cases i
      simp [Fin.tail, Fin.removeNth, Fin.succAbove, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_eq_cons]
    · simp [Fin.removeNth, Fin.succAbove]

private noncomputable def dummyLiftCoordBaseFirst (z : PParabolic.Space 2 × ℝ) : (PParabolic.Space 1 × ℝ) × ℝ :=
  ((dummyLiftCoord z).2, (dummyLiftCoord z).1)

private theorem dummyLiftCoordBaseFirst_measurePreserving :
    MeasurePreserving dummyLiftCoordBaseFirst (volume : Measure (PParabolic.Space 2 × ℝ))
      (volume : Measure ((PParabolic.Space 1 × ℝ) × ℝ)) := by
  have hs : MeasurePreserving Prod.swap
      (volume : Measure (ℝ × (PParabolic.Space 1 × ℝ)))
      (volume : Measure ((PParabolic.Space 1 × ℝ) × ℝ)) := Measure.measurePreserving_swap
  have h := hs.comp dummyLiftCoord_measurePreserving
  change MeasurePreserving (fun z => (dummyLiftCoord z).swap) _ _
  exact h

private theorem dummyLiftCoordBaseFirst_apply (z : PParabolic.Space 2 × ℝ) :
    dummyLiftCoordBaseFirst z = ((fun _ : Fin 1 => z.1 0, z.2), z.1 1) := by
  rw [dummyLiftCoordBaseFirst, dummyLiftCoord_apply]

noncomputable def _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed : PParabolic.HilbertVec 1 →L[ℝ] PParabolic.HilbertVec 2 :=
  (PParabolic.HilbertVec.ofVecL 2).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0).comp
      (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0))

private theorem dummyGradientEmbed_coordinates (g : PParabolic.HilbertVec 1) :
    (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed g).toVec = fun i : Fin 2 => if i = 0 then g 0 else 0 := by
  funext i
  fin_cases i <;> simp [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed, PParabolic.HilbertVec.toVec, PParabolic.HilbertVec.ofVecL,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, PiLp.proj_apply]

private theorem dummyGradientEmbed_norm (g : PParabolic.HilbertVec 1) :
    ‖PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed g‖ = ‖g‖ := by
  have hsq : ‖PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [PParabolic.HilbertVec.norm_sq_eq_sum_sq, PParabolic.HilbertVec.norm_sq_eq_sum_sq]
    change (∑ i : Fin 2, ((PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed g).toVec i) ^ 2) =
      ∑ i : Fin 1, (g.toVec i) ^ 2
    rw [dummyGradientEmbed_coordinates]
    simp
  nlinarith [norm_nonneg (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed g), norm_nonneg g]

private noncomputable def dummySpatialCoordEquiv : PParabolic.Space 2 ≃ᵐ (PParabolic.Space 1 × ℝ) := by
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  let sw : (ℝ × PParabolic.Space 1) ≃ᵐ (PParabolic.Space 1 × ℝ) := {
    toEquiv := Equiv.prodComm _ _
    measurable_toFun := (continuous_snd.prodMk continuous_fst).measurable
    measurable_invFun := (continuous_snd.prodMk continuous_fst).measurable }
  exact q.trans sw

private theorem dummySpatialCoord_measurePreserving :
    MeasurePreserving dummySpatialCoordEquiv (volume : Measure (PParabolic.Space 2))
      (volume : Measure (PParabolic.Space 1 × ℝ)) := by
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  let sw : (ℝ × PParabolic.Space 1) ≃ᵐ (PParabolic.Space 1 × ℝ) := {
    toEquiv := Equiv.prodComm _ _
    measurable_toFun := (continuous_snd.prodMk continuous_fst).measurable
    measurable_invFun := (continuous_snd.prodMk continuous_fst).measurable }
  have hq : MeasurePreserving q volume ((volume : Measure ℝ).prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  have hs : MeasurePreserving Prod.swap
      ((volume : Measure ℝ).prod (volume : Measure (PParabolic.Space 1)))
      ((volume : Measure (PParabolic.Space 1)).prod volume) := Measure.measurePreserving_swap
  have h := hs.comp hq
  change MeasurePreserving (fun z : Fin 2 → ℝ => (q z).swap) volume
    ((volume : Measure (PParabolic.Space 1)).prod volume)
  exact h

private theorem dummySpatialCoordEquiv_apply (z : PParabolic.Space 2) :
    dummySpatialCoordEquiv z = (fun _ : Fin 1 => z 0, z 1) := by
  apply Prod.ext
  · funext i
    fin_cases i
    simp [dummySpatialCoordEquiv, MeasurableEquiv.piFinSuccAbove_apply,
      Equiv.prodComm, Fin.insertNthEquiv, Fin.removeNth, Fin.succAbove]
  · simp [dummySpatialCoordEquiv, MeasurableEquiv.piFinSuccAbove_apply,
      Equiv.prodComm, Fin.insertNthEquiv, Fin.succAbove]

private noncomputable def dummyLiftCoordBaseFirstEquiv :
    (PParabolic.Space 2 × ℝ) ≃ᵐ ((PParabolic.Space 1 × ℝ) × ℝ) :=
  (dummySpatialCoordEquiv.prodCongr (MeasurableEquiv.refl ℝ)).trans
    ((MeasurableEquiv.prodAssoc).trans
      (((MeasurableEquiv.refl (PParabolic.Space 1)).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm))

private theorem dummyLiftCoordBaseFirst_eq_equiv :
    dummyLiftCoordBaseFirst = dummyLiftCoordBaseFirstEquiv := by
  funext z
  change dummyLiftCoordBaseFirst z =
    (((dummySpatialCoordEquiv z.1).1, z.2), (dummySpatialCoordEquiv z.1).2)
  rw [dummyLiftCoordBaseFirst_apply, dummySpatialCoordEquiv_apply]

private def dummyLiftSpatialBox (V : Set (PParabolic.Space 1)) : Set (PParabolic.Space 2) :=
  {z | (fun _ : Fin 1 => z 0) ∈ V ∧ z 1 ∈ Ioo (-1) 1}

private theorem dummyLiftSpatialBox_measurePreserving {V : Set (PParabolic.Space 1)}
    (hV : IsOpen V) :
    MeasurePreserving dummySpatialCoordEquiv
      (volume.restrict (dummyLiftSpatialBox V))
      ((volume.restrict V).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
  have hset : MeasurableSet (V ×ˢ Ioo (-1 : ℝ) 1) :=
    hV.measurableSet.prod measurableSet_Ioo
  have hmp := dummySpatialCoord_measurePreserving.restrict_preimage hset
  have hpre : dummySpatialCoordEquiv ⁻¹' (V ×ˢ Ioo (-1 : ℝ) 1) =
      dummyLiftSpatialBox V := by
    ext z
    change dummySpatialCoordEquiv z ∈ V ×ˢ Ioo (-1 : ℝ) 1 ↔ _
    rw [dummySpatialCoordEquiv_apply]
    rfl
  rw [hpre] at hmp
  have htarget : volume.restrict (V ×ˢ Ioo (-1 : ℝ) 1) =
      (volume.restrict V).prod (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (Measure.prod_restrict V (Ioo (-1 : ℝ) 1)).symm
  rw [htarget] at hmp
  exact hmp

@[expose] def _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (u : PParabolic.Space 1 × ℝ → ℝ) (z : PParabolic.Space 2 × ℝ) : ℝ :=
  u (fun _ : Fin 1 => z.1 0, z.2)

@[expose] def _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1)
    (z : PParabolic.Space 2 × ℝ) : PParabolic.HilbertVec 2 :=
  PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G (fun _ : Fin 1 => z.1 0, z.2))

private theorem dummyLiftSpatialBox_preimage_cylinder {V : Set (PParabolic.Space 1)} {a b : ℝ} :
    dummyLiftCoordBaseFirst ⁻¹' ((V ×ˢ Ioo a b) ×ˢ Ioo (-1) 1) =
      PParabolic.spaceTimeCylinder (dummyLiftSpatialBox V) a b := by
  ext z
  simp only [Set.mem_preimage, dummyLiftCoordBaseFirst_apply, Set.mem_prod,
    Set.mem_Ioo, PParabolic.spaceTimeCylinder, dummyLiftSpatialBox]
  change ((fun _ : Fin 1 => z.1 0) ∈ V ∧ a < z.2 ∧ z.2 < b) ∧
      -1 < z.1 1 ∧ z.1 1 < 1 ↔
    ((fun _ : Fin 1 => z.1 0) ∈ V ∧ -1 < z.1 1 ∧ z.1 1 < 1) ∧
      a < z.2 ∧ z.2 < b
  tauto



private theorem dummyLiftRectangular_target_measure {V : Set (PParabolic.Space 1)} {a b : ℝ} :
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b).prod (volume.restrict (Ioo (-1 : ℝ) 1)) =
      volume.restrict ((V ×ˢ Ioo a b) ×ˢ Ioo (-1 : ℝ) 1) := by
  change (((volume.restrict V).prod (volume.restrict (Ioo a b))).prod
    (volume.restrict (Ioo (-1 : ℝ) 1))) = _
  rw [Measure.prod_restrict, Measure.prod_restrict]
  rfl

private theorem dummyLiftRectangular_source_measure {V : Set (PParabolic.Space 1)} {a b : ℝ} :
    volume.restrict (PParabolic.spaceTimeCylinder (dummyLiftSpatialBox V) a b) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (dummyLiftSpatialBox V) a b := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  rfl


private theorem dummyLiftRectangular_measurePreserving {V : Set (PParabolic.Space 1)} {a b : ℝ}
    (hV : IsOpen V) :
    MeasurePreserving dummyLiftCoordBaseFirst
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (dummyLiftSpatialBox V) a b)
      ((PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
  have hR : MeasurableSet ((V ×ˢ Ioo a b) ×ˢ Ioo (-1 : ℝ) 1) :=
    (hV.measurableSet.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hmp := dummyLiftCoordBaseFirst_measurePreserving.restrict_preimage hR
  rw [dummyLiftSpatialBox_preimage_cylinder] at hmp
  rw [dummyLiftRectangular_source_measure] at hmp
  rw [← dummyLiftRectangular_target_measure] at hmp
  exact hmp



private theorem dummyLiftRectangular_valueMemLp {p : PParabolic.Exponent} {V : Set (PParabolic.Space 1)}
    {a b : ℝ} {u : PParabolic.Space 1 × ℝ → ℝ} {G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1}
    (hV : IsOpen V) (hbase : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V a b u G) :
    MemLp (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (dummyLiftSpatialBox V) a b) := by
  let μ := (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b).prod (volume.restrict (Ioo (-1 : ℝ) 1))
  have hmp := dummyLiftRectangular_measurePreserving (V := V) (a := a) (b := b) hV
  have hval : MemLp (fun z : (PParabolic.Space 1 × ℝ) × ℝ => u z.1) p.q μ :=
    hbase.value_memLp.comp_fst (volume.restrict (Ioo (-1 : ℝ) 1))
  have hval' := hval.comp_measurePreserving hmp
  have hvalEq : (fun z : PParabolic.Space 2 × ℝ => u (dummyLiftCoordBaseFirst z).1) = PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u := by
    funext z
    rw [dummyLiftCoordBaseFirst_apply]
    rfl
  change MemLp (fun z => u (dummyLiftCoordBaseFirst z).1) p.q _ at hval'
  rw [hvalEq] at hval'
  exact hval'


private theorem dummyLiftRectangular_gradientMemLp {p : PParabolic.Exponent} {V : Set (PParabolic.Space 1)}
    {a b : ℝ} {u : PParabolic.Space 1 × ℝ → ℝ} {G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1}
    (hV : IsOpen V) (hbase : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V a b u G) :
    MemLp (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (dummyLiftSpatialBox V) a b) := by
  let μ := (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b).prod (volume.restrict (Ioo (-1 : ℝ) 1))
  have hmp := dummyLiftRectangular_measurePreserving (V := V) (a := a) (b := b) hV
  have hgrad0 : MemLp (fun z : (PParabolic.Space 1 × ℝ) × ℝ => G z.1) p.q μ :=
    hbase.gradient_memLp.comp_fst (volume.restrict (Ioo (-1 : ℝ) 1))
  have hgrad : MemLp (fun z : (PParabolic.Space 1 × ℝ) × ℝ => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G z.1)) p.q μ :=
    PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed.comp_memLp' hgrad0
  have hgrad' := hgrad.comp_measurePreserving hmp
  change MemLp (fun z => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G (dummyLiftCoordBaseFirst z).1)) p.q _ at hgrad'
  have hgradEq : (fun z : PParabolic.Space 2 × ℝ =>
      PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G (dummyLiftCoordBaseFirst z).1)) = PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G := by
    funext z
    rw [dummyLiftCoordBaseFirst_apply]
    rfl
  rw [hgradEq] at hgrad'
  exact hgrad'


private theorem dummyLiftRectangular_memLp_of_hasEnergy {p : PParabolic.Exponent} {V : Set (PParabolic.Space 1)}
    {a b : ℝ} {u : PParabolic.Space 1 × ℝ → ℝ} {G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1}
    (hV : IsOpen V) (hbase : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V a b u G) :
    MemLp (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (dummyLiftSpatialBox V) a b) ∧
    MemLp (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (dummyLiftSpatialBox V) a b) :=
  ⟨dummyLiftRectangular_valueMemLp hV hbase,
    dummyLiftRectangular_gradientMemLp hV hbase⟩


@[expose] def _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain (U : Set (PParabolic.Space 1 × ℝ)) : Set (PParabolic.Space 2 × ℝ) :=
  {z | (fun _ : Fin 1 => z.1 0, z.2) ∈ U ∧ z.1 1 ∈ Ioo (-1 : ℝ) 1}

private theorem dummyLiftOpenDomain_preimage {U : Set (PParabolic.Space 1 × ℝ)} :
    dummyLiftCoordBaseFirst ⁻¹' (U ×ˢ Ioo (-1 : ℝ) 1) = PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U := by
  ext z
  simp only [Set.mem_preimage, dummyLiftCoordBaseFirst_apply, Set.mem_prod,
    Set.mem_Ioo, PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain, Set.mem_ofPred_eq]

private theorem dummyLift_ae_of_ae {U : Set (PParabolic.Space 1 × ℝ)} (hU : IsOpen U)
    {P : PParabolic.Space 1 × ℝ → Prop} (hP : ∀ᵐ z ∂(volume.restrict U), P z) :
    ∀ᵐ z ∂(volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)),
      P (fun _ : Fin 1 => z.1 0, z.2) := by
  let μ : Measure (PParabolic.Space 1 × ℝ) := volume.restrict U
  let ν : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  have hbad : μ {x | ¬ P x} = 0 := ae_iff.mp hP
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hbad
  have hNgood : ∀ᵐ x ∂μ, x ∉ N := by
    rw [ae_iff]
    have hNzero' : μ {x | x ∈ N} = 0 := hNzero
    simpa only [not_not] using hNzero'
  have hNprod : (μ.prod ν) {z : (PParabolic.Space 1 × ℝ) × ℝ | z.1 ∈ N} = 0 := by
    change (μ.prod ν) (Prod.fst ⁻¹' N) = 0
    rw [Measure.measure_prod_null (hNmeas.preimage measurable_fst)]
    filter_upwards [hNgood] with x hx
    have hsection : (fun y : ℝ => (x,y)) ⁻¹' (Prod.fst ⁻¹' N) = (∅ : Set ℝ) := by
      ext y
      simp [hx]
    rw [hsection]
    simp
  have hgood : ∀ᵐ z ∂(μ.prod ν), P z.1 := by
    filter_upwards [show ∀ᵐ z ∂(μ.prod ν), z.1 ∉ N from by
      rw [ae_iff]
      simpa only [not_not] using hNprod] with z hz
    by_contra h
    exact hz (hNsub h)
  have hpre : dummyLiftCoordBaseFirst ⁻¹' (U ×ˢ Ioo (-1 : ℝ) 1) =
      PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U := dummyLiftOpenDomain_preimage
  have hset : MeasurableSet (U ×ˢ Ioo (-1 : ℝ) 1) :=
    hU.measurableSet.prod measurableSet_Ioo
  have hmp := dummyLiftCoordBaseFirst_measurePreserving.restrict_preimage hset
  have htarget : volume.restrict (U ×ˢ Ioo (-1 : ℝ) 1) = μ.prod ν :=
    (Measure.prod_restrict U (Ioo (-1 : ℝ) 1)).symm
  rw [hpre, htarget] at hmp
  have hlift := hmp.quasiMeasurePreserving.ae hgood
  filter_upwards [hlift] with z hz
  simpa only [dummyLiftCoordBaseFirst_apply] using hz


private theorem dummyLift_bounds_and_limit {U : Set (PParabolic.Space 1 × ℝ)} (hU : IsOpen U)
    {M : ℝ} {w : PParabolic.Space 1 × ℝ → ℝ} {wj : ℕ → PParabolic.Space 1 × ℝ → ℝ}
    (hb : ∀ j, ∀ᵐ z ∂(volume.restrict U), 0 ≤ wj j z ∧ wj j z ≤ 2*M)
    (hlim : ∀ᵐ z ∂(volume.restrict U),
      Tendsto (fun j => wj j z) atTop (𝓝 (w z))) :
    (∀ j, ∀ᵐ z ∂(volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)),
      0 ≤ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (wj j) z ∧ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (wj j) z ≤ 2*M) ∧
    (∀ᵐ z ∂(volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)),
      Tendsto (fun j => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (wj j) z) atTop
        (𝓝 (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w z))) := by
  constructor
  · intro j
    have hj := dummyLift_ae_of_ae hU (hb j)
    filter_upwards [hj] with z hz
    simpa only [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue] using hz
  · have h := dummyLift_ae_of_ae hU hlim
    filter_upwards [h] with z hz
    simpa only [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue] using hz


private noncomputable def dummySpatialInsertL : PParabolic.Space 1 →L[ℝ] PParabolic.Space 2 :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)

private noncomputable def dummySpatialYInsertL : ℝ →L[ℝ] PParabolic.Space 2 :=
  ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 1

private def dummySpatialEmbed (y : ℝ) (x : PParabolic.Space 1) : PParabolic.Space 2 :=
  dummySpatialYInsertL y + dummySpatialInsertL x

private theorem dummySpatialInsertL_apply (x : PParabolic.Space 1) :
    dummySpatialInsertL x = fun i : Fin 2 => if i = 0 then x 0 else 0 := by
  funext i
  fin_cases i <;> simp [dummySpatialInsertL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, ContinuousLinearMap.proj_apply]

private theorem dummySpatialEmbed_coordinates (y : ℝ) (x : PParabolic.Space 1) :
    dummySpatialEmbed y x = fun i : Fin 2 => if i = 0 then x 0 else y := by
  funext i
  fin_cases i <;> simp [dummySpatialEmbed, dummySpatialInsertL_apply,
    dummySpatialYInsertL, ContinuousLinearMap.single_apply]

private theorem dummySpatialSection_fderiv_x {φ : PParabolic.Space 2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) (x : PParabolic.Space 1) :
    fderiv ℝ (fun z : PParabolic.Space 1 => φ (dummySpatialEmbed y z)) x (PParabolic.FunctionSpaces.Internal.basisVec 0) =
      fderiv ℝ φ (dummySpatialEmbed y x) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
  have hφd : DifferentiableAt ℝ φ (dummySpatialEmbed y x) :=
    (hφ.differentiable (by simp)).differentiableAt
  have hEd : DifferentiableAt ℝ (dummySpatialEmbed y) x := by
    unfold dummySpatialEmbed
    fun_prop
  have hcomp := fderiv_comp x hφd hEd
  have hE : fderiv ℝ (dummySpatialEmbed y) x = dummySpatialInsertL := by
    unfold dummySpatialEmbed
    change fderiv ℝ ((fun _ : PParabolic.Space 1 => dummySpatialYInsertL y) +
      (dummySpatialInsertL : PParabolic.Space 1 → PParabolic.Space 2)) x = _
    have hc' : DifferentiableAt ℝ (fun _ : PParabolic.Space 1 => dummySpatialYInsertL y) x :=
      differentiableAt_const _
    rw [fderiv_add hc' dummySpatialInsertL.differentiableAt]
    simp
  change fderiv ℝ (φ ∘ dummySpatialEmbed y) x (PParabolic.FunctionSpaces.Internal.basisVec 0) = _
  rw [hcomp, hE]
  change fderiv ℝ φ (dummySpatialEmbed y x) (dummySpatialInsertL (PParabolic.FunctionSpaces.Internal.basisVec 0)) = _
  rw [dummySpatialInsertL_apply]
  congr 1
  funext i
  fin_cases i <;> simp [PParabolic.FunctionSpaces.Internal.basisVec]



private theorem dummySpatialYInsertL_apply (r : ℝ) :
    dummySpatialYInsertL r = fun i : Fin 2 => if i = 1 then r else 0 := by
  funext i
  fin_cases i <;> simp [dummySpatialYInsertL, ContinuousLinearMap.single_apply]

private theorem dummySpatialSection_deriv_y {φ : PParabolic.Space 2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x₀ : ℝ) (y : ℝ) :
    deriv (fun r : ℝ => φ (dummySpatialEmbed r (fun _ : Fin 1 => x₀))) y =
      fderiv ℝ φ (dummySpatialEmbed y (fun _ : Fin 1 => x₀)) (PParabolic.FunctionSpaces.Internal.basisVec 1) := by
  let x : PParabolic.Space 1 := fun _ => x₀
  have hφd : DifferentiableAt ℝ φ (dummySpatialEmbed y x) :=
    (hφ.differentiable (by simp)).differentiableAt
  have hEd : DifferentiableAt ℝ (fun r => dummySpatialEmbed r x) y := by
    unfold dummySpatialEmbed
    fun_prop
  have hcomp := fderiv_comp y hφd hEd
  have hE : fderiv ℝ (fun r => dummySpatialEmbed r x) y = dummySpatialYInsertL := by
    change fderiv ℝ ((dummySpatialYInsertL : ℝ → PParabolic.Space 2) +
      (fun _ : ℝ => dummySpatialInsertL x)) y = _
    have hc : DifferentiableAt ℝ (fun _ : ℝ => dummySpatialInsertL x) y :=
      differentiableAt_const _
    rw [fderiv_add dummySpatialYInsertL.differentiableAt hc]
    simp
  change fderiv ℝ (φ ∘ fun r => dummySpatialEmbed r x) y 1 = _
  rw [hcomp, hE]
  change fderiv ℝ φ (dummySpatialEmbed y x) (dummySpatialYInsertL 1) = _
  rw [dummySpatialYInsertL_apply]
  congr 1
  funext i
  fin_cases i <;> simp [PParabolic.FunctionSpaces.Internal.basisVec]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

/-- The dummy-coordinate gradient embedding commutes with the physical
Euclidean p-flux, including at zero. -/
private theorem dummyGradientEmbed_pFlux {p : PParabolic.Exponent} (g : PParabolic.HilbertVec 1) :
    PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed g) = PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (PParabolic.Equation.pFlux p g) := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [PParabolic.Equation.pFlux, dummyGradientEmbed_norm, PiLp.smul_apply, smul_eq_mul]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

/-- Restrict a lifted test to a fixed dummy-coordinate section. -/
private def dummyLiftTestSection (φ : PParabolic.Space 2 × ℝ → ℝ) (y : ℝ)
    (z : PParabolic.Space 1 × ℝ) : ℝ := φ (dummySpatialEmbed y z.1, z.2)

private theorem dummyLiftTestSection_contDiff {φ : PParabolic.Space 2 × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dummyLiftTestSection φ y) := by
  unfold dummyLiftTestSection
  have hsp : ContDiff ℝ (⊤ : ℕ∞) (dummySpatialEmbed y) := by
    unfold dummySpatialEmbed
    fun_prop
  have hE : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : PParabolic.Space 1 × ℝ => (dummySpatialEmbed y z.1, z.2)) := by
    have hE₁ : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : PParabolic.Space 1 × ℝ => dummySpatialEmbed y z.1) := hsp.comp contDiff_fst
    exact hE₁.prodMk contDiff_snd
  exact hφ.comp hE

private theorem dummyLiftPoint_fderiv (y : ℝ) (z : PParabolic.Space 1 × ℝ)
    (v : PParabolic.Space 1 × ℝ) :
    fderiv ℝ (fun q : PParabolic.Space 1 × ℝ => (dummySpatialEmbed y q.1, q.2)) z v =
      (dummySpatialInsertL v.1, v.2) := by
  have hfirst : HasFDerivAt
      (fun q : PParabolic.Space 1 × ℝ => dummySpatialEmbed y q.1)
      (dummySpatialInsertL.comp (ContinuousLinearMap.fst ℝ (PParabolic.Space 1) ℝ)) z := by
    simpa [dummySpatialEmbed, Function.comp_def] using
      (dummySpatialInsertL.hasFDerivAt.comp z hasFDerivAt_fst).const_add
        (dummySpatialYInsertL y)
  have hsecond : HasFDerivAt Prod.snd
      (ContinuousLinearMap.snd ℝ (PParabolic.Space 1) ℝ) z := hasFDerivAt_snd
  have hpair := hfirst.prodMk hsecond
  rw [hpair.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
  rfl

private theorem dummyLiftTestSection_timeDerivative {φ : PParabolic.Space 2 × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) (z : PParabolic.Space 1 × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (dummyLiftTestSection φ y) z =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (dummySpatialEmbed y z.1, z.2) := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section
    (dummyLiftTestSection_contDiff hφ y) z.1 z.2,
    PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section hφ (dummySpatialEmbed y z.1) z.2]
  rfl

private theorem dummyLiftTestSection_xDerivative {φ : PParabolic.Space 2 × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) (z : PParabolic.Space 1 × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (dummyLiftTestSection φ y) z 0 =
      fderiv ℝ (fun x : PParabolic.Space 2 => φ (x, z.2))
        (dummySpatialEmbed y z.1) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
  change fderiv ℝ (fun q : PParabolic.Space 1 × ℝ =>
      φ (dummySpatialEmbed y q.1, q.2)) z (PParabolic.FunctionSpaces.Internal.basisVec 0, 0) = _
  let E : PParabolic.Space 1 × ℝ → PParabolic.Space 2 × ℝ := fun q => (dummySpatialEmbed y q.1, q.2)
  have hφd : DifferentiableAt ℝ φ (E z) :=
    ((hφ.differentiable (by simp)).differentiableAt)
  have hE : ContDiff ℝ (⊤ : ℕ∞) E := by
    have hsp : ContDiff ℝ (⊤ : ℕ∞) (dummySpatialEmbed y) := by
      unfold dummySpatialEmbed
      fun_prop
    exact (hsp.comp contDiff_fst).prodMk contDiff_snd
  have hEd : DifferentiableAt ℝ E z :=
    (hE.differentiable (by simp)).differentiableAt
  have hcomp := fderiv_comp z hφd hEd
  have hfun : (fun q : PParabolic.Space 1 × ℝ => φ (dummySpatialEmbed y q.1, q.2)) = φ ∘ E := rfl
  rw [hfun]
  change (fderiv ℝ (φ ∘ E) z) (PParabolic.FunctionSpaces.Internal.basisVec 0, 0) = _
  calc
    (fderiv ℝ (φ ∘ E) z) (PParabolic.FunctionSpaces.Internal.basisVec 0, 0) =
        fderiv ℝ φ (E z) (dummySpatialInsertL (PParabolic.FunctionSpaces.Internal.basisVec 0), 0) := by
          rw [hcomp]
          change fderiv ℝ φ (E z) (fderiv ℝ E z (PParabolic.FunctionSpaces.Internal.basisVec 0, 0)) = _
          have hEZ : fderiv ℝ E z (PParabolic.FunctionSpaces.Internal.basisVec 0, 0) =
              (dummySpatialInsertL (PParabolic.FunctionSpaces.Internal.basisVec 0), 0) := by
            simpa only [E] using dummyLiftPoint_fderiv y z (PParabolic.FunctionSpaces.Internal.basisVec 0, 0)
          rw [hEZ]
    _ = fderiv ℝ φ (dummySpatialEmbed y z.1, z.2) (PParabolic.FunctionSpaces.Internal.basisVec 0, 0) := by
      congr 1
    _ = fderiv ℝ (fun x : PParabolic.Space 2 => φ (x, z.2))
        (dummySpatialEmbed y z.1) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
      have hslice : HasFDerivAt (fun x : PParabolic.Space 2 => (x, z.2))
          (ContinuousLinearMap.inl ℝ (PParabolic.Space 2) ℝ) (dummySpatialEmbed y z.1) :=
        hasFDerivAt_prodMk_left _ _
      have hc := hφd.hasFDerivAt.comp (dummySpatialEmbed y z.1) hslice
      have hc' : fderiv ℝ (fun x : PParabolic.Space 2 => φ (x, z.2))
          (dummySpatialEmbed y z.1) =
          (fderiv ℝ φ (dummySpatialEmbed y z.1, z.2)).comp
            (ContinuousLinearMap.inl ℝ (PParabolic.Space 2) ℝ) := by
        simpa only [Function.comp_def] using hc.fderiv
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
        (congrArg (fun L : PParabolic.Space 2 →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec 0)) hc').symm

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

private theorem dummyLiftTestSection_yDerivative {φ : PParabolic.Space 2 × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) (z : PParabolic.Space 1 × ℝ) :
    deriv (fun r : ℝ => φ (dummySpatialEmbed r z.1, z.2)) y =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (dummySpatialEmbed y z.1, z.2) 1 := by
  have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space 2 => (x, z.2)) := by
    fun_prop
  have hφt : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space 2 => φ (x, z.2)) :=
    hφ.comp hslice
  have hy := dummySpatialSection_deriv_y hφt (z.1 0) y
  have hφd : DifferentiableAt ℝ φ (dummySpatialEmbed y z.1, z.2) :=
    (hφ.differentiable (by simp)).differentiableAt
  have hsliceDeriv : HasFDerivAt (fun x : PParabolic.Space 2 => (x, z.2))
      (ContinuousLinearMap.inl ℝ (PParabolic.Space 2) ℝ) (dummySpatialEmbed y z.1) :=
    hasFDerivAt_prodMk_left _ _
  have hcomp := hφd.hasFDerivAt.comp (dummySpatialEmbed y z.1) hsliceDeriv
  have hcomp' : fderiv ℝ (fun x : PParabolic.Space 2 => φ (x, z.2))
      (dummySpatialEmbed y z.1) =
      (fderiv ℝ φ (dummySpatialEmbed y z.1, z.2)).comp
        (ContinuousLinearMap.inl ℝ (PParabolic.Space 2) ℝ) := by
    simpa only [Function.comp_def] using hcomp.fderiv
  have hcoord : (fun _ : Fin 1 => z.1 0) = z.1 := by
    funext i
    fin_cases i
    rfl
  rw [hcoord] at hy
  rw [hcomp'] at hy
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hy
  change deriv (fun r : ℝ => φ (dummySpatialEmbed r z.1, z.2)) y =
    (fderiv ℝ φ (dummySpatialEmbed y z.1, z.2)) (PParabolic.FunctionSpaces.Internal.basisVec 1, 0)
  exact hy

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

private theorem dummyLiftTest_lift_xDerivative {φ : PParabolic.Space 2 × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) (z : PParabolic.Space 1 × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (dummySpatialEmbed y z.1, z.2) 0 =
      fderiv ℝ (fun x : PParabolic.Space 2 => φ (x, z.2))
        (dummySpatialEmbed y z.1) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
  have hslice : HasFDerivAt (fun x : PParabolic.Space 2 => (x, z.2))
      (ContinuousLinearMap.inl ℝ (PParabolic.Space 2) ℝ) (dummySpatialEmbed y z.1) :=
    hasFDerivAt_prodMk_left _ _
  have hφd : DifferentiableAt ℝ φ (dummySpatialEmbed y z.1, z.2) :=
    (hφ.differentiable (by simp)).differentiableAt
  have hc := hφd.hasFDerivAt.comp (dummySpatialEmbed y z.1) hslice
  have hc' : fderiv ℝ (fun x : PParabolic.Space 2 => φ (x, z.2))
      (dummySpatialEmbed y z.1) =
      (fderiv ℝ φ (dummySpatialEmbed y z.1, z.2)).comp
        (ContinuousLinearMap.inl ℝ (PParabolic.Space 2) ℝ) := by
    simpa only [Function.comp_def] using hc.fderiv
  change fderiv ℝ φ (dummySpatialEmbed y z.1, z.2) (PParabolic.FunctionSpaces.Internal.basisVec 0, 0) = _
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
    (congrArg (fun L : PParabolic.Space 2 →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec 0)) hc').symm

private theorem inner_dummyGradientEmbed {v : PParabolic.HilbertVec 1} {w : PParabolic.HilbertVec 2} :
    inner ℝ (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed v) w = v 0 * w 0 := by
  have hv0 : (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed v) 0 = v 0 := by
    simpa [PParabolic.HilbertVec.toVec] using congrFun (dummyGradientEmbed_coordinates v) 0
  have hv1 : (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed v) 1 = 0 := by
    simpa [PParabolic.HilbertVec.toVec] using congrFun (dummyGradientEmbed_coordinates v) 1
  simp [PiLp.inner_apply, RCLike.inner_apply, hv0, hv1]
  ring

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

private theorem inner_oneDim {v w : PParabolic.HilbertVec 1} :
    inner ℝ v w = v 0 * w 0 := by
  simp [PiLp.inner_apply, RCLike.inner_apply]
  ring

private theorem dummyLift_weakIntegrand_section {p : PParabolic.Exponent}
    {u : PParabolic.Space 1 × ℝ → ℝ} {G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1}
    {φ : PParabolic.Space 2 × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (z : PParabolic.Space 2 × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ z =
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (dummyLiftTestSection φ (z.1 1))
        ((fun _ : Fin 1 => z.1 0), z.2) := by
  let y : ℝ := z.1 1
  let base : PParabolic.Space 1 × ℝ := ((fun _ : Fin 1 => z.1 0), z.2)
  have hpoint : (dummySpatialEmbed y base.1, base.2) = z := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [dummySpatialEmbed_coordinates, y, base]
    · rfl
  have htime := dummyLiftTestSection_timeDerivative hφ y base
  have hliftx := dummyLiftTest_lift_xDerivative hφ y base
  have hbasex := dummyLiftTestSection_xDerivative hφ y base
  have hx : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z 0 =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (dummyLiftTestSection φ y) base 0 := by
    calc
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z 0 =
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (dummySpatialEmbed y base.1, base.2) 0 := by
        rw [hpoint]
      _ = fderiv ℝ (fun x : PParabolic.Space 2 => φ (x, base.2))
          (dummySpatialEmbed y base.1) (PParabolic.FunctionSpaces.Internal.basisVec 0) := hliftx
      _ = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (dummyLiftTestSection φ y) base 0 := hbasex.symm
  have hinner : inner ℝ (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (PParabolic.Equation.pFlux p (G base)))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) =
      inner ℝ (PParabolic.Equation.pFlux p (G base))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (dummyLiftTestSection φ y) base) := by
    rw [inner_dummyGradientEmbed, inner_oneDim, hx]
  have htime' : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (dummyLiftTestSection φ y) base =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z := htime.trans (by rw [hpoint])
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue, PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient]
  rw [dummyGradientEmbed_pFlux, ← htime', hinner]

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

/-- A compact lifted spatial cylinder has a source spatial buffer whose full
closed time slab remains in the original open set. -/
private theorem dummyLift_base_buffer {U : Set (PParabolic.Space 1 × ℝ)} {D : Set (PParabolic.Space 2)}
    {a b : ℝ} (hU : IsOpen U) (hcD : IsCompact (closure D)) (hab : a ≤ b)
    (hsub : closure D ×ˢ Icc a b ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) :
    ∃ V : Set (PParabolic.Space 1), IsOpen V ∧ IsCompact (closure V) ∧
      closure D ⊆ dummyLiftSpatialBox V ∧ closure V ×ˢ Icc a b ⊆ U := by
  let π : PParabolic.Space 2 → PParabolic.Space 1 := fun z _ => z 0
  have hπ : Continuous π := by
    unfold π
    fun_prop
  let K := π '' closure D
  have hK : IsCompact K := hcD.image hπ
  have hKslab : K ×ˢ Icc a b ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨z, hz, rfl⟩ := hx
    have ht' : t ∈ Icc a b := ht
    have hza : (z, t) ∈ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U := hsub ⟨hz, ht'⟩
    simpa [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain] using hza.1
  obtain ⟨V₀, J, hV₀, hJ, hKV₀, hIJ, hVJ⟩ :=
    generalized_tube_lemma hK isCompact_Icc hU hKslab
  obtain ⟨V, hV, hKV, hVV₀, hcV⟩ :=
    exists_open_between_and_isCompact_closure hK hV₀ hKV₀
  refine ⟨V, hV, hcV, ?_, ?_⟩
  · intro z hz
    have hzV : π z ∈ V := hKV ⟨z, hz, rfl⟩
    have hzt : z 1 ∈ Ioo (-1) 1 := by
      have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
      have hza : (z, a) ∈ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U := hsub ⟨hz, ha⟩
      exact hza.2
    exact ⟨by simpa [π] using hzV, hzt⟩
  · intro z hz
    apply hVJ
    exact ⟨hVV₀ hz.1, hIJ hz.2⟩

/-- The coordinate rearrangement identifies the lifted open set with the
product of the source open set and the bounded dummy-coordinate interval. -/
private theorem dummyLiftOpen_measurePreserving {U : Set (PParabolic.Space 1 × ℝ)}
    (hU : IsOpen U) :
    MeasurePreserving dummyLiftCoordBaseFirst
      (volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U))
      ((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
  have hset : MeasurableSet (U ×ˢ Ioo (-1 : ℝ) 1) :=
    hU.measurableSet.prod measurableSet_Ioo
  have hmp := dummyLiftCoordBaseFirst_measurePreserving.restrict_preimage hset
  rw [dummyLiftOpenDomain_preimage] at hmp
  have htarget : volume.restrict (U ×ˢ Ioo (-1 : ℝ) 1) =
      (volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (Measure.prod_restrict U (Ioo (-1 : ℝ) 1)).symm
  rw [htarget] at hmp
  exact hmp

/-- Every fixed dummy-coordinate section of a lifted compact smooth test is a
compact smooth test on the source open set. -/
private theorem dummyLiftTestSection_mem {U : Set (PParabolic.Space 1 × ℝ)}
    {φ : PParabolic.Space 2 × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφU : tsupport φ ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
    (y : ℝ) : dummyLiftTestSection φ y ∈ PParabolic.Analysis.smoothTestSubmodule U := by
  have hcont : Continuous (fun z : PParabolic.Space 2 × ℝ =>
      ((fun _ : Fin 1 => z.1 0), z.2)) := by
    fun_prop
  let K := (fun z : PParabolic.Space 2 × ℝ => ((fun _ : Fin 1 => z.1 0), z.2)) '' tsupport φ
  have hK : IsCompact K := hcφ.image hcont
  have hKU : K ⊆ U := by
    rintro z ⟨q, hq, rfl⟩
    exact hφU hq |>.1
  refine ⟨dummyLiftTestSection_contDiff hφ y, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact hK
    have hsupp : Function.support (dummyLiftTestSection φ y) ⊆ K := by
      intro z hz
      let q : PParabolic.Space 2 × ℝ := (dummySpatialEmbed y z.1, z.2)
      have hq : q ∈ Function.support φ := by
        simpa [q, dummyLiftTestSection, Function.mem_support] using hz
      refine ⟨q, (subset_tsupport φ) hq, ?_⟩
      apply Prod.ext
      · funext i
        fin_cases i; simp [q, dummySpatialEmbed_coordinates]
      · rfl
    exact hsupp
  · have hsupp : Function.support (dummyLiftTestSection φ y) ⊆ K := by
      intro z hz
      let q : PParabolic.Space 2 × ℝ := (dummySpatialEmbed y z.1, z.2)
      have hq : q ∈ Function.support φ := by
        simpa [q, dummyLiftTestSection, Function.mem_support] using hz
      refine ⟨q, (subset_tsupport φ) hq, ?_⟩
      apply Prod.ext
      · funext i
        fin_cases i; simp [q, dummySpatialEmbed_coordinates]
      · rfl
    exact (closure_minimal hsupp hK.isClosed).trans hKU

/-- Fubini transfers the source supersolution inequality to a lifted test once
the test integrand is integrable on the source product cylinder. -/
private theorem dummyLift_test_inequality_of_product_integrable {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space 1 × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space 1 × ℝ → ℝ} {G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    {φ : PParabolic.Space 2 × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφU : tsupport φ ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
    (hφpos : ∀ z, 0 ≤ φ z)
    (hLiftInt : Integrable
      (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ)
      (volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U))) :
    (0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ z
      ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)) ∧
    Integrable (fun q : (PParabolic.Space 1 × ℝ) × ℝ =>
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (dummyLiftTestSection φ q.2) q.1)
      ((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) ∧
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ z
      ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)) =
      ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (dummyLiftTestSection φ q.2) q.1
        ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
  let F : (PParabolic.Space 1 × ℝ) × ℝ → ℝ := fun q =>
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (dummyLiftTestSection φ q.2) q.1
  have hmp := dummyLiftOpen_measurePreserving hU
  rw [dummyLiftCoordBaseFirst_eq_equiv] at hmp
  have hinv := MeasurePreserving.symm dummyLiftCoordBaseFirstEquiv hmp
  have hemb : MeasurableEmbedding dummyLiftCoordBaseFirstEquiv :=
    dummyLiftCoordBaseFirstEquiv.measurableEmbedding
  have hpoint (z : PParabolic.Space 2 × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ z =
        F (dummyLiftCoordBaseFirst z) := by
    rw [dummyLiftCoordBaseFirst_apply]
    exact dummyLift_weakIntegrand_section hφ z
  have hcompEq :
      (fun q => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ
        (dummyLiftCoordBaseFirstEquiv.symm q)) = F := by
    funext q
    calc
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ
          (dummyLiftCoordBaseFirstEquiv.symm q) =
          F (dummyLiftCoordBaseFirst (dummyLiftCoordBaseFirstEquiv.symm q)) :=
            hpoint (dummyLiftCoordBaseFirstEquiv.symm q)
      _ = F q := by rw [dummyLiftCoordBaseFirst_eq_equiv]; simp
  have hF : Integrable F ((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    have hiff := hinv.integrable_comp
      (g := fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ z)
      hLiftInt.aestronglyMeasurable
    exact hcompEq ▸ hiff.mpr hLiftInt
  have hsections (y : ℝ) :
      0 ≤ ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (dummyLiftTestSection φ y) z := by
    have htest := dummyLiftTestSection_mem hφ hcφ hφU y
    apply hu.2 (⟨dummyLiftTestSection φ y, htest⟩ : PParabolic.Analysis.smoothTestSubmodule U)
    intro z
    exact hφpos (dummySpatialEmbed y z.1, z.2)
  have hnonneg :
      0 ≤ ∫ q, F q ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
      rw [integral_prod_symm F hF]
      apply integral_nonneg
      intro y
      exact hsections y
  have hmap :
      (∫ q, F q ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1)))) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ z
        ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) := by
    calc
      (∫ q, F q ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1)))) =
          ∫ z, F (dummyLiftCoordBaseFirstEquiv z)
            ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) :=
              (hmp.integral_comp hemb F).symm
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ z
          ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) := by
        apply integral_congr_ae
        filter_upwards with z
        calc
          F (dummyLiftCoordBaseFirstEquiv z) = F (dummyLiftCoordBaseFirst z) := by
            rw [dummyLiftCoordBaseFirst_eq_equiv]
          _ = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) φ z :=
            (hpoint z).symm
  exact ⟨hnonneg.trans_eq hmap, hF, hmap.symm⟩

end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak

private def dummyLiftSpatialTestSection (φ : PParabolic.Space 2 → ℝ) (y : ℝ) (x : PParabolic.Space 1) : ℝ :=
  φ (dummySpatialEmbed y x)

private theorem dummyLiftSpatialTestSection_contDiff {φ : PParabolic.Space 2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dummyLiftSpatialTestSection φ y) := by
  unfold dummyLiftSpatialTestSection
  have hE : ContDiff ℝ (⊤ : ℕ∞) (dummySpatialEmbed y) := by
    unfold dummySpatialEmbed
    fun_prop
  exact hφ.comp hE

private theorem dummyLiftSpatialTestSection_mem {V : Set (PParabolic.Space 1)}
    {φ : PParabolic.Space 2 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφV : tsupport φ ⊆ dummyLiftSpatialBox V)
    (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dummyLiftSpatialTestSection φ y) ∧
      HasCompactSupport (dummyLiftSpatialTestSection φ y) ∧
      tsupport (dummyLiftSpatialTestSection φ y) ⊆ V := by
  have hπ : Continuous (fun z : PParabolic.Space 2 => fun _ : Fin 1 => z 0) := by
    fun_prop
  let K := (fun z : PParabolic.Space 2 => fun _ : Fin 1 => z 0) '' tsupport φ
  have hK : IsCompact K := hcφ.image hπ
  have hKV : K ⊆ V := by
    rintro x ⟨z, hz, rfl⟩
    exact (hφV hz).1
  have hsupp : Function.support (dummyLiftSpatialTestSection φ y) ⊆ K := by
    intro x hx
    let z : PParabolic.Space 2 := dummySpatialEmbed y x
    have hz : z ∈ Function.support φ := by
      simpa [z, dummyLiftSpatialTestSection, Function.mem_support] using hx
    refine ⟨z, (subset_tsupport φ) hz, ?_⟩
    funext i
    fin_cases i
    simp [z, dummySpatialEmbed_coordinates]
  have hts : tsupport (dummyLiftSpatialTestSection φ y) ⊆ K :=
    closure_minimal hsupp hK.isClosed
  exact ⟨dummyLiftSpatialTestSection_contDiff hφ y,
    HasCompactSupport.of_support_subset_isCompact hK hsupp, hts.trans hKV⟩

private theorem dummySpatialCoordEquiv_symm_apply (x : PParabolic.Space 1) (y : ℝ) :
    dummySpatialCoordEquiv.symm (x, y) = dummySpatialEmbed y x := by
  apply dummySpatialCoordEquiv.injective
  rw [dummySpatialCoordEquiv.apply_symm_apply, dummySpatialCoordEquiv_apply,
    dummySpatialEmbed_coordinates]
  apply Prod.ext
  · funext i
    fin_cases i; rfl
  · rfl

private theorem dummyLift_integrable_mul_test_l1 {n : ℕ} {D : Set (PParabolic.Space n)}
    {f h : PParabolic.Space n → ℝ} (hf : Integrable f (volume.restrict D))
    (hh : Continuous h) (hc : HasCompactSupport h) :
    Integrable (fun x => f x * h x) (volume.restrict D) := by
  obtain ⟨C, hC⟩ := hh.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hbound : ∀ x, ‖h x‖ ≤ C := fun x => hC (Set.mem_range_self x)
  have hi := hf.bdd_mul hh.aestronglyMeasurable (Eventually.of_forall hbound)
  exact hi.congr (Eventually.of_forall fun x => mul_comm _ _)

private theorem dummyLift_spatial_value_integrable {V : Set (PParabolic.Space 1)}
    (hV : IsOpen V) {u : PParabolic.Space 1 → ℝ} (hu : Integrable u (volume.restrict V)) :
    Integrable (fun z : PParabolic.Space 2 => u (fun _ : Fin 1 => z 0))
      (volume.restrict (dummyLiftSpatialBox V)) := by
  let ν : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let μ : Measure (PParabolic.Space 1) := volume.restrict V
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hset : MeasurableSet (V ×ˢ Ioo (-1 : ℝ) 1) :=
    hV.measurableSet.prod measurableSet_Ioo
  have hmp := dummySpatialCoord_measurePreserving.restrict_preimage hset
  have hpre : dummySpatialCoordEquiv ⁻¹' (V ×ˢ Ioo (-1 : ℝ) 1) =
      dummyLiftSpatialBox V := by
    ext z
    change dummySpatialCoordEquiv z ∈ V ×ˢ Ioo (-1 : ℝ) 1 ↔ _
    rw [dummySpatialCoordEquiv_apply]
    rfl
  rw [hpre] at hmp
  have hprod : volume.restrict (V ×ˢ Ioo (-1 : ℝ) 1) = μ.prod ν :=
    (Measure.prod_restrict V (Ioo (-1 : ℝ) 1)).symm
  rw [hprod] at hmp
  have hbase : Integrable (fun q : PParabolic.Space 1 × ℝ => u q.1) (μ.prod ν) :=
    hu.comp_fst ν
  have hiff := hmp.integrable_comp
    (g := fun q : PParabolic.Space 1 × ℝ => u q.1) hbase.aestronglyMeasurable
  have hlift : Integrable (fun z : PParabolic.Space 2 => u (dummySpatialCoordEquiv z).1)
      (volume.restrict (dummyLiftSpatialBox V)) := hiff.mpr hbase
  exact hlift.congr (Eventually.of_forall fun z => by
    change u (dummySpatialCoordEquiv z).1 = _
    rw [dummySpatialCoordEquiv_apply])

private theorem dummyLift_spatial_weakGradient_of_integrable {V : Set (PParabolic.Space 1)}
    (hV : IsOpen V) {u : PParabolic.Space 1 → ℝ} {g : PParabolic.Space 1 → PParabolic.Space 1}
    (hbase : PParabolic.FunctionSpaces.HasWeakGradientOn V u g)
    {φ : PParabolic.Space 2 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφV : tsupport φ ⊆ dummyLiftSpatialBox V)
    (hIx : Integrable
      (fun z : PParabolic.Space 2 => u (fun _ : Fin 1 => z 0) *
        fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 0)) (volume.restrict (dummyLiftSpatialBox V)))
    (hIg : Integrable
      (fun z : PParabolic.Space 2 => g (fun _ : Fin 1 => z 0) 0 * φ z)
      (volume.restrict (dummyLiftSpatialBox V)))
    (hIy : Integrable
      (fun z : PParabolic.Space 2 => u (fun _ : Fin 1 => z 0) *
        fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 1)) (volume.restrict (dummyLiftSpatialBox V))) :
    (∫ z in dummyLiftSpatialBox V,
      u (fun _ : Fin 1 => z 0) * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 0)) =
        -∫ z in dummyLiftSpatialBox V, g (fun _ : Fin 1 => z 0) 0 * φ z ∧
    (∫ z in dummyLiftSpatialBox V,
      u (fun _ : Fin 1 => z 0) * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 1)) = 0 := by
  let μ := volume.restrict V
  let ν := volume.restrict (Ioo (-1 : ℝ) 1)
  let prodμ := μ.prod ν
  let liftX : PParabolic.Space 2 → ℝ := fun z =>
    u (fun _ : Fin 1 => z 0) * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 0)
  let liftG : PParabolic.Space 2 → ℝ := fun z => g (fun _ : Fin 1 => z 0) 0 * φ z
  let liftY : PParabolic.Space 2 → ℝ := fun z =>
    u (fun _ : Fin 1 => z 0) * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 1)
  let F₁ : PParabolic.Space 1 × ℝ → ℝ := fun q => liftX (dummySpatialCoordEquiv.symm q)
  let F₂ : PParabolic.Space 1 × ℝ → ℝ := fun q => liftG (dummySpatialCoordEquiv.symm q)
  let F₃ : PParabolic.Space 1 × ℝ → ℝ := fun q => liftY (dummySpatialCoordEquiv.symm q)
  have hmp := dummyLiftSpatialBox_measurePreserving hV
  have hinv := MeasurePreserving.symm dummySpatialCoordEquiv hmp
  have hpre : dummySpatialCoordEquiv ⁻¹' (V ×ˢ Ioo (-1 : ℝ) 1) =
      dummyLiftSpatialBox V := by
    ext z
    change dummySpatialCoordEquiv z ∈ V ×ˢ Ioo (-1 : ℝ) 1 ↔ _
    rw [dummySpatialCoordEquiv_apply]
    rfl
  have hbox : MeasurableSet (dummyLiftSpatialBox V) := by
    rw [← hpre]
    exact (hV.measurableSet.prod measurableSet_Ioo).preimage dummySpatialCoordEquiv.measurable
  have hF₁ : Integrable F₁ prodμ := by
    have hh := hinv.integrable_comp (g := liftX) hIx.aestronglyMeasurable
    exact hh.mpr hIx
  have hF₂ : Integrable F₂ prodμ := by
    have hh := hinv.integrable_comp (g := liftG) hIg.aestronglyMeasurable
    exact hh.mpr hIg
  have hF₃ : Integrable F₃ prodμ := by
    have hh := hinv.integrable_comp (g := liftY) hIy.aestronglyMeasurable
    exact hh.mpr hIy
  have hXrow (y : ℝ) :
      (∫ x in V, u x * fderiv ℝ (dummyLiftSpatialTestSection φ y) x
        (PParabolic.FunctionSpaces.Internal.basisVec 0)) =
      -∫ x in V, g x 0 * dummyLiftSpatialTestSection φ y x := by
    have htest := dummyLiftSpatialTestSection_mem hφ hcφ hφV y
    exact hbase 0 (dummyLiftSpatialTestSection φ y) htest.1 htest.2.1 htest.2.2
  have hXprod :
      (∫ q, F₁ q ∂prodμ) = -(∫ q, F₂ q ∂prodμ) := by
    calc
      (∫ q, F₁ q ∂prodμ) =
          ∫ y, ∫ x, F₁ (x,y) ∂μ ∂ν := integral_prod_symm F₁ hF₁
      _ = ∫ y, -(∫ x, F₂ (x,y) ∂μ) ∂ν := by
        apply integral_congr_ae
        filter_upwards with y
        have hy := hXrow y
        have hleft : (fun x : PParabolic.Space 1 => F₁ (x,y)) = fun x =>
            u x * fderiv ℝ (dummyLiftSpatialTestSection φ y) x (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
          funext x
          simp only [F₁, liftX]
          rw [dummySpatialCoordEquiv_symm_apply]
          have hx : (fun _ : Fin 1 => (dummySpatialEmbed y x) 0) = x := by
            funext i
            fin_cases i
            simp [dummySpatialEmbed_coordinates]
          rw [hx]
          exact congrArg (fun r => u x * r)
            (dummySpatialSection_fderiv_x hφ y x).symm
        have hright : (fun x : PParabolic.Space 1 => F₂ (x,y)) = fun x =>
            g x 0 * dummyLiftSpatialTestSection φ y x := by
          funext x
          simp only [F₂, liftG, dummySpatialCoordEquiv_symm_apply]
          have hx : (fun _ : Fin 1 => (dummySpatialEmbed y x) 0) = x := by
            funext i
            fin_cases i
            simp [dummySpatialEmbed_coordinates]
          rw [hx]
          rfl
        have hy' : (∫ x, u x *
            fderiv ℝ (dummyLiftSpatialTestSection φ y) x (PParabolic.FunctionSpaces.Internal.basisVec 0) ∂μ) =
            -∫ x, g x 0 * dummyLiftSpatialTestSection φ y x ∂μ := by
          simpa [μ] using hy
        simpa only [hleft, hright] using hy'
      _ = -(∫ q, F₂ q ∂prodμ) := by
        rw [integral_neg, ← integral_prod_symm F₂ hF₂]
  have hXmap :
      (∫ z in dummyLiftSpatialBox V, liftX z) = ∫ q, F₁ q ∂prodμ := by
    calc
      (∫ z in dummyLiftSpatialBox V, liftX z) =
          ∫ z in dummyLiftSpatialBox V,
            F₁ (dummySpatialCoordEquiv z) := by
              apply setIntegral_congr_fun hbox
              intro z hz
              simp [F₁, liftX]
      _ = ∫ q, F₁ q ∂prodμ := hmp.integral_comp
        dummySpatialCoordEquiv.measurableEmbedding F₁
  have hGmap :
      (∫ z in dummyLiftSpatialBox V, liftG z) = ∫ q, F₂ q ∂prodμ := by
    calc
      (∫ z in dummyLiftSpatialBox V, liftG z) =
          ∫ z in dummyLiftSpatialBox V,
            F₂ (dummySpatialCoordEquiv z) := by
              apply setIntegral_congr_fun hbox
              intro z hz
              simp [F₂, liftG]
      _ = ∫ q, F₂ q ∂prodμ := hmp.integral_comp
        dummySpatialCoordEquiv.measurableEmbedding F₂
  have hYmap :
      (∫ z in dummyLiftSpatialBox V, liftY z) = ∫ q, F₃ q ∂prodμ := by
    calc
      (∫ z in dummyLiftSpatialBox V, liftY z) =
          ∫ z in dummyLiftSpatialBox V,
            F₃ (dummySpatialCoordEquiv z) := by
              apply setIntegral_congr_fun hbox
              intro z hz
              simp [F₃, liftY]
      _ = ∫ q, F₃ q ∂prodμ := hmp.integral_comp
        dummySpatialCoordEquiv.measurableEmbedding F₃
  have hYrow (x : PParabolic.Space 1) :
      (∫ y in Ioo (-1 : ℝ) 1, deriv (fun r => φ (dummySpatialEmbed r x)) y) = 0 := by
    let f : ℝ → ℝ := fun y => φ (dummySpatialEmbed y x)
    have hf : ContDiff ℝ 1 f := by
      have hE : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => dummySpatialEmbed y x) := by
        unfold dummySpatialEmbed
        fun_prop
      exact (hφ.comp hE).of_le (by simp)
    have hcomp : HasCompactSupport f := by
      let K := (fun z : PParabolic.Space 2 => z 1) '' tsupport φ
      have hπy : Continuous (fun z : PParabolic.Space 2 => z 1) := by fun_prop
      have hK : IsCompact K := hcφ.image hπy
      have hsupp : Function.support f ⊆ K := by
        intro y hy
        refine ⟨dummySpatialEmbed y x, ?_, ?_⟩
        · have hq : dummySpatialEmbed y x ∈ Function.support φ := by
            simpa [f, Function.mem_support] using hy
          exact (subset_tsupport φ) hq
        · simp [dummySpatialEmbed_coordinates]
      exact HasCompactSupport.of_support_subset_isCompact hK hsupp
    have hft : ∀ y ∉ Ioo (-1 : ℝ) 1, deriv f y = 0 := by
      intro y hy
      have hnot : y ∉ tsupport f := by
        intro hyts
        apply hy
        have hπy : Continuous (fun z : PParabolic.Space 2 => z 1) := by fun_prop
        have hK : tsupport f ⊆ (fun z : PParabolic.Space 2 => z 1) '' tsupport φ := by
          apply closure_minimal ?_ (hcφ.image hπy).isClosed
          intro r hr
          let z := dummySpatialEmbed r x
          have hz : z ∈ Function.support φ := by
            simpa [f, z, Function.mem_support] using hr
          exact ⟨z, (subset_tsupport φ) hz, by simp [z, dummySpatialEmbed_coordinates]⟩
        obtain ⟨z, hz, hzy⟩ := hK hyts
        rw [← hzy]
        exact (hφV hz).2
      have hd := fderiv_of_notMem_tsupport ℝ hnot
      simp [f, deriv, hd]
    have hderivInt : Integrable (deriv f) volume :=
      hf.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport hcomp.deriv
    have hfInt : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hcomp
    have hzero : (∫ y, deriv f y) = 0 :=
      integral_eq_zero_of_hasDerivAt_of_integrable
        (fun y => (hf.differentiable one_ne_zero y).hasDerivAt) hderivInt hfInt
    calc
      (∫ y in Ioo (-1 : ℝ) 1, deriv f y) = ∫ y, deriv f y := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact hft y hy
      _ = 0 := hzero
  have hYprod : (∫ q, F₃ q ∂prodμ) = 0 := by
    rw [integral_prod F₃ hF₃]
    calc
      (∫ x, ∫ y, F₃ (x,y) ∂ν ∂μ) = ∫ x, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        have hsection : (fun y : ℝ => F₃ (x,y)) = fun y =>
            u x * deriv (fun r => φ (dummySpatialEmbed r x)) y := by
          funext y
          simp only [F₃, liftY, dummySpatialCoordEquiv_symm_apply]
          have hx : (fun _ : Fin 1 => (dummySpatialEmbed y x) 0) = x := by
            funext i
            fin_cases i
            simp [dummySpatialEmbed_coordinates]
          rw [hx]
          have hx0 : x = (fun _ : Fin 1 => x 0) := by
            funext i
            fin_cases i
            rfl
          rw [hx0, ← dummySpatialSection_deriv_y hφ (x 0) y]
        rw [hsection]
        change (∫ y, u x * deriv (fun r => φ (dummySpatialEmbed r x)) y ∂ν) = 0
        simpa [ν, integral_const_mul] using congrArg (fun a : ℝ => u x * a) (hYrow x)
      _ = 0 := by simp
  constructor
  · rw [hXmap, hGmap, hXprod]
  · rw [hYmap, hYprod]

private theorem dummyLift_spatial_weakGradient_of_slice_integrable {V : Set (PParabolic.Space 1)}
    (hV : IsOpen V) {u : PParabolic.Space 1 → ℝ} {g : PParabolic.Space 1 → PParabolic.Space 1}
    (hbase : PParabolic.FunctionSpaces.HasWeakGradientOn V u g)
    (hu : Integrable u (volume.restrict V))
    (hg : Integrable (fun x => g x 0) (volume.restrict V)) :
    PParabolic.FunctionSpaces.HasWeakGradientOn (dummyLiftSpatialBox V)
      (fun z => u (fun _ : Fin 1 => z 0))
      (fun z i => if i = 0 then g (fun _ : Fin 1 => z 0) 0 else 0) := by
  have hval := dummyLift_spatial_value_integrable hV hu
  have hgrad := dummyLift_spatial_value_integrable hV hg
  have htest {φ : PParabolic.Space 2 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hcφ : HasCompactSupport φ) (hφV : tsupport φ ⊆ dummyLiftSpatialBox V) :
      (∫ z in dummyLiftSpatialBox V,
        u (fun _ : Fin 1 => z 0) * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 0)) =
          -∫ z in dummyLiftSpatialBox V, g (fun _ : Fin 1 => z 0) 0 * φ z ∧
      (∫ z in dummyLiftSpatialBox V,
        u (fun _ : Fin 1 => z 0) * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 1)) = 0 := by
    have hφd (k : Fin 2) : Continuous
        (fun z : PParabolic.Space 2 => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec k)) := by
      exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcφd (k : Fin 2) : HasCompactSupport
        (fun z : PParabolic.Space 2 => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec k)) :=
      hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec k)
    have hboundD (k : Fin 2) : ∃ C : ℝ, ∀ z,
        ‖fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec k)‖ ≤ C := by
      obtain ⟨C, hC⟩ := (hφd k).norm.bddAbove_range_of_hasCompactSupport
        (hcφd k).norm
      exact ⟨C, fun z => hC (Set.mem_range_self z)⟩
    obtain ⟨C₀, hC₀⟩ := hboundD 0
    obtain ⟨C₁, hC₁⟩ := hboundD 1
    obtain ⟨Cφ, hCφ⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
    have hIx : Integrable
        (fun z : PParabolic.Space 2 => u (fun _ : Fin 1 => z 0) *
          fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 0)) (volume.restrict (dummyLiftSpatialBox V)) :=
      hval.mul_bdd (hφd 0).aestronglyMeasurable (Eventually.of_forall hC₀)
    have hIy : Integrable
        (fun z : PParabolic.Space 2 => u (fun _ : Fin 1 => z 0) *
          fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec 1)) (volume.restrict (dummyLiftSpatialBox V)) :=
      hval.mul_bdd (hφd 1).aestronglyMeasurable (Eventually.of_forall hC₁)
    have hIg : Integrable
        (fun z : PParabolic.Space 2 => g (fun _ : Fin 1 => z 0) 0 * φ z)
          (volume.restrict (dummyLiftSpatialBox V)) :=
      hgrad.mul_bdd hφ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => hCφ (Set.mem_range_self z))
    exact dummyLift_spatial_weakGradient_of_integrable hV hbase hφ hcφ hφV
      hIx hIg hIy
  intro i
  fin_cases i
  · intro φ hφ hcφ hφV
    exact (htest hφ hcφ hφV).1
  · intro φ hφ hcφ hφV
    simpa [PParabolic.FunctionSpaces.Internal.basisVec] using (htest hφ hcφ hφV).2

private theorem dummyLift_weakGradient_mono {D E : Set (PParabolic.Space 2)}
    {u : PParabolic.Space 2 → ℝ} {g : PParabolic.Space 2 → PParabolic.Space 2}
    (hweak : PParabolic.FunctionSpaces.HasWeakGradientOn E u g) (hDE : D ⊆ E) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D u g := by
  intro i φ hφ hcφ hφD
  have hderivSupport : tsupport (fun z => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hφD
  have hleftFull : (∫ z in D, u z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ z, u z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hderivSupport h)), mul_zero]
  have hleftE : (∫ z in E, u z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ z, u z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hDE (hderivSupport h))), mul_zero]
  have hrightFull : (∫ z in D, g z i * φ z) = ∫ z, g z i * φ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hφD h)), mul_zero]
  have hrightE : (∫ z in E, g z i * φ z) = ∫ z, g z i * φ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hDE (hφD h))), mul_zero]
  calc
    (∫ z in D, u z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i)) = ∫ z, u z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i) := hleftFull
    _ = ∫ z in E, u z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i) := hleftE.symm
    _ = -(∫ z in E, g z i * φ z) := hweak i φ hφ hcφ (hφD.trans hDE)
    _ = -(∫ z in D, g z i * φ z) := by rw [hrightE, hrightFull]

private theorem dummyLift_spatial_weakGradient_of_hasEnergy {p : PParabolic.Exponent}
    {V : Set (PParabolic.Space 1)} {a b : ℝ} {u : PParabolic.Space 1 × ℝ → ℝ}
    {G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1}
    (hV : IsOpen V) (hcV : IsCompact (closure V))
    (hbase : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V a b u G) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      PParabolic.FunctionSpaces.HasWeakGradientOn (dummyLiftSpatialBox V)
        (fun z => u (fun _ : Fin 1 => z 0, t))
        (fun z i => if i = 0 then G (fun _ : Fin 1 => z 0, t) 0 else 0) := by
  have hVlt : volume V < ∞ :=
    (measure_mono subset_closure).trans_lt hcV.measure_lt_top
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hVlt.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b) := by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    infer_instance
  have huInt : Integrable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b) :=
    hbase.value_memLp.integrable p.q_one_lt.le
  have hG0mem : MemLp (fun z : PParabolic.Space 1 × ℝ => G z 0) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b) := hbase.gradient_memLp.eval_piLp 0
  have hG0Int : Integrable (fun z : PParabolic.Space 1 × ℝ => G z 0)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V a b) := hG0mem.integrable p.q_one_lt.le
  have huSections : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      Integrable (fun x : PParabolic.Space 1 => u (x,t)) (volume.restrict V) := by
    change Integrable u ((volume.restrict V).prod (volume.restrict (Ioo a b))) at huInt
    exact (integrable_prod_iff' huInt.aestronglyMeasurable).mp huInt |>.1
  have hGSections : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      Integrable (fun x : PParabolic.Space 1 => G (x,t) 0) (volume.restrict V) := by
    change Integrable (fun z : PParabolic.Space 1 × ℝ => G z 0)
      ((volume.restrict V).prod (volume.restrict (Ioo a b))) at hG0Int
    exact (integrable_prod_iff' hG0Int.aestronglyMeasurable).mp hG0Int |>.1
  filter_upwards [hbase.weakGradient, huSections, hGSections]
    with t hweak hu htG
  exact dummyLift_spatial_weakGradient_of_slice_integrable hV hweak hu htG

private theorem dummyLift_hasEnergyOn_from_source {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space 1 × ℝ)} {u : PParabolic.Space 1 × ℝ → ℝ}
    {G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1} (hU : IsOpen U)
    (hsource : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    {D : Set (PParabolic.Space 2)} (hcD : IsCompact (closure D))
    {a b : ℝ} (hab : a < b)
    (hsub : closure D ×ˢ Icc a b ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) := by
  obtain ⟨V, hV, hcV, hbufD, hbufU⟩ :=
    dummyLift_base_buffer hU hcD hab.le hsub
  have hbase : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V a b u G :=
    hsource.2.2 V hV hcV a b hab hbufU
  have hmem := dummyLiftRectangular_memLp_of_hasEnergy hV hbase
  have hDsub : D ⊆ dummyLiftSpatialBox V := fun z hz => hbufD (subset_closure hz)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (dummyLiftSpatialBox V) a b := by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (prod_mono hDsub subset_rfl) le_rfl
  refine ⟨hmem.1.mono_measure hmeasure, hmem.2.mono_measure hmeasure, ?_⟩
  filter_upwards [dummyLift_spatial_weakGradient_of_hasEnergy hV hcV hbase]
    with t ht
  have hweak := dummyLift_weakGradient_mono ht hDsub
  simpa [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue, PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient, PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed] using hweak

private theorem dummyLift_raw_supersolution_of_source {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space 1 × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space 1 × ℝ → ℝ} {G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) := by
  have hLiftU : IsOpen (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) := by
    rw [← dummyLiftOpenDomain_preimage]
    have hcBase : Continuous (fun z : PParabolic.Space 2 × ℝ =>
        ((fun _ : Fin 1 => z.1 0, z.2), z.1 1)) := by fun_prop
    have hc : Continuous dummyLiftCoordBaseFirst := by
      convert hcBase using 1
      funext z
      exact dummyLiftCoordBaseFirst_apply z
    exact (hU.prod isOpen_Ioo).preimage hc
  let ν : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmp := dummyLiftOpen_measurePreserving hU
  have huProd : AEStronglyMeasurable (fun q : (PParabolic.Space 1 × ℝ) × ℝ => u q.1)
      ((volume.restrict U).prod ν) := hu.1.1.comp_fst
  have huLift : AEStronglyMeasurable (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u)
      (volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)) := by
    have h := huProd.comp_measurePreserving hmp
    have heq : (fun z : PParabolic.Space 2 × ℝ => u (dummyLiftCoordBaseFirst z).1) =
        PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u := by
      funext z
      rw [dummyLiftCoordBaseFirst_apply]
      rfl
    exact heq ▸ h
  have hGProd : AEStronglyMeasurable
      (fun q : (PParabolic.Space 1 × ℝ) × ℝ => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G q.1))
      ((volume.restrict U).prod ν) :=
    PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed.continuous.comp_aestronglyMeasurable (hu.1.2.1.comp_fst)
  have hGLift : AEStronglyMeasurable (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G)
      (volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)) := by
    have h := hGProd.comp_measurePreserving hmp
    have heq : (fun z : PParabolic.Space 2 × ℝ =>
        PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G (dummyLiftCoordBaseFirst z).1)) = PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G := by
      funext z
      rw [dummyLiftCoordBaseFirst_apply]
      rfl
    exact heq ▸ h
  have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) := by
    refine ⟨huLift, hGLift, ?_⟩
    intro D hD hcD a b hab hsub
    exact dummyLift_hasEnergyOn_from_source hU hu.1 hcD hab hsub
  refine ⟨henergy, ?_⟩
  intro φ hφpos
  have hLiftInt := henergy.integrable_weakIntegrand
    hLiftU φ
  exact (dummyLift_test_inequality_of_product_integrable hU hu
    (φ := φ.val) φ.property.1 φ.property.2.1 φ.property.2.2 hφpos hLiftInt
    ).1

private def dummyLiftSectionDerivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℝ × (PParabolic.Space 1 × ℝ) → E) (y : ℝ)
    (z : PParabolic.Space 1 × ℝ) : (PParabolic.Space 1 × ℝ) →L[ℝ] E :=
  fderiv ℝ (fun z' => F (y,z')) z

private theorem dummyLiftSectionDerivative_contDiff {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × (PParabolic.Space 1 × ℝ) → E}
    (hF : ContDiff ℝ (m + 1) F) :
    ContDiff ℝ m (fun q : ℝ × (PParabolic.Space 1 × ℝ) =>
      dummyLiftSectionDerivative F q.1 q.2) := by
  let A := ℝ × (PParabolic.Space 1 × ℝ)
  let f : A → (PParabolic.Space 1 × ℝ) → E := fun q z => F (q.1,z)
  have hmap : ContDiff ℝ (m + 1)
      (fun q : (ℝ × (PParabolic.Space 1 × ℝ)) × (PParabolic.Space 1 × ℝ) => (q.1.1,q.2)) := by fun_prop
  have huncurry : ContDiff ℝ (m + 1) (Function.uncurry f) := by
    change ContDiff ℝ (m + 1)
      (fun q : (ℝ × (PParabolic.Space 1 × ℝ)) × (PParabolic.Space 1 × ℝ) => F (q.1.1,q.2))
    exact hF.comp hmap
  have hfst : ContDiff ℝ m (fun q : A => q.2) := contDiff_snd
  have h := ContDiff.fderiv huncurry hfst (by simp)
  simpa [dummyLiftSectionDerivative, f, A] using h

private theorem dummyLift_integral_contDiff_finite :
    ∀ (m : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ℝ × (PParabolic.Space 1 × ℝ) → E), ContDiff ℝ m F →
      ContDiff ℝ m (fun z : PParabolic.Space 1 × ℝ =>
        ∫ y in Ioo (-1 : ℝ) 1, F (y,z)) := by
  intro m
  induction m with
  | zero =>
      intro E _ _ F hF
      have hF0 : ContDiff ℝ 0 F := by simpa using hF
      have hFcont : Continuous F := contDiff_zero.mp hF0
      have hcont : Continuous (fun z : PParabolic.Space 1 × ℝ =>
          ∫ y in Ioo (-1 : ℝ) 1, F (y,z)) := by
        apply continuous_iff_continuousAt.mpr
        intro x
        let K := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall x 1
        have hK : IsCompact K :=
          isCompact_Icc.prod (isCompact_closedBall x 1)
        have hFc : Continuous (fun q : ℝ × (PParabolic.Space 1 × ℝ) => F q) := hFcont
        obtain ⟨C,hC⟩ := hK.bddAbove_image hFc.continuousOn.norm
        have hcont_y (z : PParabolic.Space 1 × ℝ) : Continuous (fun y : ℝ => F (y,z)) :=
          hFc.comp (continuous_id.prodMk (continuous_const (y := z)))
        have hcont_x (y : ℝ) : Continuous (fun z : PParabolic.Space 1 × ℝ => F (y,z)) :=
          hFc.comp (continuous_const.prodMk continuous_id)
        have hbound : ∀ᶠ z in 𝓝 x, ∀ᵐ y ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
            ‖F (y,z)‖ ≤ C := by
          filter_upwards [Metric.closedBall_mem_nhds (x := x) (ε := (1 : ℝ))
            (by norm_num : (0 : ℝ) < 1)] with z hz
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          exact hC (mem_image_of_mem _ ⟨⟨hy.1.le,hy.2.le⟩,hz⟩)
        have h := continuousAt_of_dominated
          (μ := volume.restrict (Ioo (-1 : ℝ) 1))
          (F := fun z y => F (y,z)) (bound := fun _ => C)
          (Eventually.of_forall fun z => (hcont_y z).aestronglyMeasurable)
          hbound (integrable_const C)
          (Eventually.of_forall fun y => (hcont_x y).continuousAt)
        simpa using h
      exact contDiff_zero.mpr hcont
  | succ m ih =>
      intro E _ _ F hF
      rw [Nat.cast_succ]
      rw [contDiff_succ_iff_fderiv]
      let F' : ℝ × (PParabolic.Space 1 × ℝ) → (PParabolic.Space 1 × ℝ →L[ℝ] E) :=
        fun q => dummyLiftSectionDerivative F q.1 q.2
      have hF' : ContDiff ℝ m F' := dummyLiftSectionDerivative_contDiff hF
      have hF'c : Continuous (fun q : ℝ × (PParabolic.Space 1 × ℝ) => F' q) := hF'.continuous
      have hF'bound (x : PParabolic.Space 1 × ℝ) :
          ∃ C : ℝ, ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall x 1,
            ‖F' q‖ ≤ C := by
        obtain ⟨C,hC⟩ :=
          (isCompact_Icc.prod (isCompact_closedBall x 1)).bddAbove_image
            hF'c.continuousOn.norm
        refine ⟨C,fun q hq => ?_⟩
        exact hC (mem_image_of_mem _ hq)
      have hAt (x : PParabolic.Space 1 × ℝ) :
          HasFDerivAt
            (fun z : PParabolic.Space 1 × ℝ => ∫ y in Ioo (-1 : ℝ) 1, F (y,z))
            (∫ y in Ioo (-1 : ℝ) 1, F' (y,x)) x := by
        obtain ⟨C,hC⟩ := hF'bound x
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le
          (μ := volume.restrict (Ioo (-1 : ℝ) 1))
          (F := fun z y => F (y,z)) (F' := fun z y => F' (y,z))
          (s := Metric.closedBall x 1) (bound := fun _ => C)
          (Metric.closedBall_mem_nhds (x := x) (ε := (1 : ℝ))
            (by norm_num : (0 : ℝ) < 1))
        · exact Eventually.of_forall fun z =>
            (hF.continuous.comp
              (continuous_id.prodMk (continuous_const (y := z)))).aestronglyMeasurable
                (μ := volume.restrict (Ioo (-1 : ℝ) 1))
        · obtain ⟨C₀,hC₀⟩ :=
            isCompact_Icc.bddAbove_image
              ((hF.continuous.comp
                (continuous_id.prodMk (continuous_const (y := x)))).continuousOn.norm)
          have hsec : Continuous (fun y : ℝ => F (y,x)) := by fun_prop
          have hmeas : AEStronglyMeasurable (fun y : ℝ => F (y,x))
              (volume.restrict (Ioo (-1 : ℝ) 1)) :=
            hsec.aestronglyMeasurable
          apply Integrable.mono' (integrable_const C₀) hmeas
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          exact hC₀ (mem_image_of_mem _ ⟨hy.1.le,hy.2.le⟩)
        · have hcont : Continuous (fun y : ℝ => F' (y,x)) := by fun_prop
          exact hcont.aestronglyMeasurable
            (μ := volume.restrict (Ioo (-1 : ℝ) 1))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          intro z hz
          have hq : (y,z) ∈ Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall x 1 :=
            ⟨⟨hy.1.le,hy.2.le⟩,hz⟩
          exact hC (y,z) hq
        · exact integrable_const C
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          intro z hz
          have hsmooth : ContDiff ℝ 1 (fun z' : PParabolic.Space 1 × ℝ => F (y,z')) :=
            (hF.of_le (by norm_num)).comp
              (contDiff_const.prodMk contDiff_id)
          have hdiffAt :=
            (hsmooth.differentiable (by norm_num)).differentiableAt (x := z)
          exact hdiffAt.hasFDerivAt
      have hderivEq :
          fderiv ℝ (fun z : PParabolic.Space 1 × ℝ => ∫ y in Ioo (-1 : ℝ) 1, F (y,z)) =
            fun z => ∫ y in Ioo (-1 : ℝ) 1, F' (y,z) := by
        funext x
        exact (hAt x).fderiv
      have hdiff : Differentiable ℝ
          (fun z : PParabolic.Space 1 × ℝ => ∫ y in Ioo (-1 : ℝ) 1, F (y,z)) := by
        intro x
        exact (hAt x).differentiableAt
      refine ⟨hdiff, ?_, ?_⟩
      · intro hω
        norm_num at hω
      · rw [hderivEq]
        exact ih (PParabolic.Space 1 × ℝ →L[ℝ] E) F' hF'

private theorem dummyLift_integral_contDiff {F : ℝ × (PParabolic.Space 1 × ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : PParabolic.Space 1 × ℝ =>
      ∫ y in Ioo (-1 : ℝ) 1, F (y,z)) := by
  apply contDiff_infty.mpr
  intro m
  exact dummyLift_integral_contDiff_finite m ℝ F
    (hF.of_le (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)))

private theorem dummyLift_integrated_test_support {U : Set (PParabolic.Space 1 × ℝ)}
    {φ : PParabolic.Space 2 × ℝ → ℝ} (hφsmooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
    (hφpos : ∀ z, 0 ≤ φ z) :
    ∃ ψ : PParabolic.Space 1 × ℝ → ℝ,
      (∀ z, ψ z = ∫ y in Ioo (-1 : ℝ) 1, dummyLiftTestSection φ y z) ∧
      (∀ z, 0 ≤ ψ z) ∧ ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ U := by
  let π : PParabolic.Space 2 × ℝ → PParabolic.Space 1 × ℝ :=
    fun z => ((fun _ : Fin 1 => z.1 0), z.2)
  have hπ : Continuous π := by
    fun_prop
  let K := π '' tsupport φ
  have hK : IsCompact K := hcφ.image hπ
  have hKU : K ⊆ U := by
    rintro z ⟨q, hq, rfl⟩
    exact (hφU hq).1
  let ψ : PParabolic.Space 1 × ℝ → ℝ := fun z =>
    ∫ y in Ioo (-1 : ℝ) 1, dummyLiftTestSection φ y z
  have hF : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (PParabolic.Space 1 × ℝ) => dummyLiftTestSection φ q.1 q.2) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (PParabolic.Space 1 × ℝ) =>
          (dummySpatialEmbed q.1 q.2.1,q.2.2)) := by
      unfold dummySpatialEmbed
      fun_prop
    exact hφsmooth.comp hmap
  have hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    dsimp [ψ]
    exact dummyLift_integral_contDiff hF
  have hψpos : ∀ z, 0 ≤ ψ z := by
    intro z
    dsimp [ψ]
    apply integral_nonneg
    intro y
    exact hφpos (dummySpatialEmbed y z.1, z.2)
  have hψsupport : Function.support ψ ⊆ K := by
    intro z hz
    change ψ z ≠ 0 at hz
    by_contra hzK
    have hzero (y : ℝ) : dummyLiftTestSection φ y z = 0 := by
      by_contra hy
      have hφnz : φ (dummySpatialEmbed y z.1, z.2) ≠ 0 := by
        simpa [dummyLiftTestSection] using hy
      have hφsupp : (dummySpatialEmbed y z.1, z.2) ∈ tsupport φ :=
        subset_tsupport φ (by simpa [Function.mem_support] using hφnz)
      have hπeq : π (dummySpatialEmbed y z.1, z.2) = z := by
        apply Prod.ext
        · funext i
          fin_cases i
          simp [π, dummySpatialEmbed_coordinates]
        · rfl
      exact hzK ⟨(dummySpatialEmbed y z.1, z.2), hφsupp, hπeq⟩
    have hψzero : ψ z = 0 := by
      dsimp [ψ]
      simp [hzero]
    exact hz hψzero
  have hcψ : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hK hψsupport
  refine ⟨ψ, ?_, hψpos, hψsmooth, hcψ, ?_⟩
  · intro z
    rfl
  · exact (closure_minimal hψsupport hK.isClosed).trans hKU

private theorem dummyLift_bounded_supersolution_limit {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space 1 × ℝ)} (hU : IsOpen U) (M : ℝ)
    (w : ℕ → PParabolic.Space 1 × ℝ → ℝ) (G : ℕ → PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1)
    (u : PParabolic.Space 1 × ℝ → ℝ)
    (hw : ∀ j, PParabolic.IsWeakSupersolutionWith p U (w j) (G j))
    (hcoh : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (w j) (G j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ w j z ∧ w j z ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => w j z) atTop (𝓝 (u z))) :
    (∀ g : PParabolic.HilbertVec 1,
      PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed g) = PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (PParabolic.Equation.pFlux p g)) ∧
    (∀ z, z ∈ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U ↔
      dummyLiftCoordBaseFirst z ∈ U ×ˢ Ioo (-1 : ℝ) 1) ∧
    (∀ j (z : PParabolic.Space 2 × ℝ),
      PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) z = (w j) (fun _ : Fin 1 => z.1 0, z.2) ∧
      PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j) z =
        PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G j (fun _ : Fin 1 => z.1 0, z.2))) ∧
    (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (w j) (G j)) ∧
    (∀ j, ∀ {φ : PParabolic.Space 2 × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U →
      (∀ z, 0 ≤ φ z) → ∃ ψ : PParabolic.Space 1 × ℝ → ℝ,
        (∀ z, ψ z = ∫ y in Ioo (-1 : ℝ) 1, dummyLiftTestSection φ y z) ∧
        (∀ z, 0 ≤ ψ z) ∧ ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
        0 ≤ ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j) ψ z) ∧
    (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
      (∀ z, 0 ≤ φ.val z) →
      (∀ y, dummyLiftTestSection φ.val y ∈ PParabolic.Analysis.smoothTestSubmodule U) ∧
      (∀ y, 0 ≤ ∫ z in U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j) (dummyLiftTestSection φ.val y) z) ∧
      Integrable (fun q : (PParabolic.Space 1 × ℝ) × ℝ =>
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j) (dummyLiftTestSection φ.val q.2) q.1)
        ((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) ∧
      0 ≤ ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j)
        (dummyLiftTestSection φ.val q.2) q.1
        ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j))
        (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) φ.val z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)) =
        ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j) (dummyLiftTestSection φ.val q.2) q.1
          ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1)))) ∧
    (∀ j, ∀ D : Set (PParabolic.Space 2), IsOpen D → IsCompact (closure D) →
      ∀ a b : ℝ, a < b → closure D ×ˢ Icc a b ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) ∧
      MemLp (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      MemLp (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) (x,t))
          (fun x i => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j) (x,t) i)) ∧
    (∀ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j))) ∧
    (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j))) ∧
    (∀ j, PParabolic.IsWeakSupersolution p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j))) ∧
    (∀ j, PParabolic.IsWeakSupersolutionWith p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j))) ∧
    (∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
      0 ≤ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) z ∧ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) z ≤ M) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
      Tendsto (fun j => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) z) atTop
        (𝓝 (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u z))) ∧
    ∃ H : PParabolic.Space 2 × ℝ → PParabolic.HilbertVec 2,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) H ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) H ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) := by
  have hLiftU : IsOpen (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) := by
    rw [← dummyLiftOpenDomain_preimage]
    have hcBase : Continuous (fun z : PParabolic.Space 2 × ℝ =>
        ((fun _ : Fin 1 => z.1 0, z.2), z.1 1)) := by fun_prop
    have hc : Continuous dummyLiftCoordBaseFirst := by
      convert hcBase using 1
      funext z
      exact dummyLiftCoordBaseFirst_apply z
    exact (hU.prod isOpen_Ioo).preimage hc
  have henergy : ∀ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) :=
    fun j => (dummyLift_raw_supersolution_of_source hU (hw j)).1
  have hsuper : ∀ j, PParabolic.IsWeakSupersolutionWith p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) :=
    fun j => dummyLift_raw_supersolution_of_source hU (hw j)
  have hcohLift : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) := by
    intro j
    refine ⟨(henergy j).2.1, ?_⟩
    intro D hD a b hab hcyl hsub
    have hclosureEq : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hcompactProduct : IsCompact (closure D ×ˢ Icc a b) :=
      hclosureEq ▸ hcyl
    have hcompactD : IsCompact (closure D) := by
      have hproj : IsCompact (Prod.fst '' (closure D ×ˢ Icc a b)) :=
        hcompactProduct.image continuous_fst
      have himage : Prod.fst '' (closure D ×ˢ Icc a b) = closure D := by
        ext x
        constructor
        · rintro ⟨q,⟨hq,_⟩,rfl⟩
          exact hq
        · intro hx
          exact ⟨(x,a),⟨hx,⟨le_rfl,hab.le⟩⟩,rfl⟩
      simpa [himage] using hproj
    have hsubProduct : closure D ×ˢ Icc a b ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U := by
      rw [← hclosureEq]
      exact hsub
    exact (henergy j).2.2 D hD hcompactD a b hab hsubProduct
  have hbound : ∀ j, ∀ᵐ z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
      0 ≤ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) z ∧ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) z ≤ M := by
    intro j
    have h := dummyLift_ae_of_ae hU (hb j)
    simpa [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue] using h
  have hlimit : ∀ᵐ z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
      Tendsto (fun j => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) z) atTop
        (𝓝 (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u z)) := by
    have h := dummyLift_ae_of_ae hU hlim
    simpa [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue] using h
  have htests : ∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
      (∀ z, 0 ≤ φ.val z) →
      (∀ y, dummyLiftTestSection φ.val y ∈ PParabolic.Analysis.smoothTestSubmodule U) ∧
      (∀ y, 0 ≤ ∫ z in U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j) (dummyLiftTestSection φ.val y) z) ∧
      Integrable (fun q : (PParabolic.Space 1 × ℝ) × ℝ =>
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j) (dummyLiftTestSection φ.val q.2) q.1)
        ((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) ∧
      0 ≤ ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j)
        (dummyLiftTestSection φ.val q.2) q.1
        ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j))
        (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) φ.val z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)) =
        ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j) (dummyLiftTestSection φ.val q.2) q.1
          ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    intro j φ hφpos
    have hφInt := (henergy j).integrable_weakIntegrand hLiftU φ
    have htransfer := dummyLift_test_inequality_of_product_integrable hU (hw j)
      (φ := φ.val) φ.property.1 φ.property.2.1 φ.property.2.2 hφpos hφInt
    have hsections : ∀ y, 0 ≤ ∫ z in U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j) (dummyLiftTestSection φ.val y) z := by
      intro y
      have htest := dummyLiftTestSection_mem φ.property.1 φ.property.2.1
        φ.property.2.2 y
      apply (hw j).2 (⟨dummyLiftTestSection φ.val y, htest⟩ : PParabolic.Analysis.smoothTestSubmodule U)
      intro z
      exact hφpos (dummySpatialEmbed y z.1, z.2)
    have hproductNonneg : 0 ≤ ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (w j) (G j)
        (dummyLiftTestSection φ.val q.2) q.1
        ∂((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
      rw [← htransfer.2.2]
      exact htransfer.1
    refine ⟨?_, hsections, htransfer.2.1, hproductNonneg, htransfer.2.2⟩
    intro y
    exact dummyLiftTestSection_mem φ.property.1 φ.property.2.1
      φ.property.2.2 y
  have hLocal : ∀ j, ∀ D : Set (PParabolic.Space 2), IsOpen D → IsCompact (closure D) →
      ∀ a b : ℝ, a < b → closure D ×ˢ Icc a b ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) ∧
      MemLp (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      MemLp (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j) (x,t))
          (fun x i => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j) (x,t) i) := by
    intro j D hD hcD a b hab hsub
    let E := (henergy j).2.2 D hD hcD a b hab hsub
    exact ⟨E, E.value_memLp, E.gradient_memLp, E.weakGradient⟩
  obtain ⟨H, hH, _haux⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general
    (n := 2) (by norm_num) p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) hLiftU M
    (fun j => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (w j)) (fun j => PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient (G j))
    (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue u) hsuper hbound hlimit
  exact ⟨dummyGradientEmbed_pFlux,
    fun z => by rw [← dummyLiftOpenDomain_preimage]; rfl,
    fun j z => ⟨rfl,rfl⟩, hcoh, fun j φ hφ hcφ hφU hφpos => by
      obtain ⟨ψ,hψeq,hψpos,hψsmooth,hcψ,hψU⟩ :=
        dummyLift_integrated_test_support hφ hcφ hφU hφpos
      have hψmem : ψ ∈ PParabolic.Analysis.smoothTestSubmodule U := by
        exact ⟨hψsmooth,hcψ,hψU⟩
      exact ⟨ψ,hψeq,hψpos,hψsmooth,hcψ,hψU,
        (hw j).2 ⟨ψ,hψmem⟩ hψpos⟩,
    htests, hLocal, henergy, hcohLift, fun j => (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hsuper j))),
    hsuper, hbound, hlimit, H, hH, hH.1.coherent, (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hH))⟩


end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

/-- The one-dimensional descent, with the normalized compact dummy-coordinate
  test, the average of the designated lifted gradient, and the unique lifted
  limit gradient all tied to the original actual limit. -/
private theorem bounded_subsolution_actual_limit_descended_one_dimensional_source
    {p : PParabolic.Exponent} (U : Set (PParabolic.Space 1 × ℝ)) (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M)
    (v : ℕ → PParabolic.Space 1 × ℝ → ℝ) (u : PParabolic.Space 1 × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSubsolution p U (v j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, |v j z| ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    (ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩) ∧
      HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩) ∧
      Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩) ⊆
        Ioo (-1 : ℝ) 1 ∧
      tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩) ⊆
        Ioo (-1 : ℝ) 1 ∧
      (∀ y, 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩ y) ∧
      (∫ y in Ioo (-1 : ℝ) 1,
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩ y) = 1) ∧
    ∃ G : PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1,
    ∃ H : PParabolic.Space 2 × ℝ → PParabolic.HilbertVec 2,
      PParabolic.IsWeakSupersolutionWith p U (fun z => -u z + M) G ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => -u z + M) G ∧
      (∀ D : Set (PParabolic.Space 1), IsOpen D → ∀ a b : ℝ, a < b →
        IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) → closure (PParabolic.spaceTimeCylinder D a b) ⊆ U →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun z => -u z + M) G) ∧
      (∀ z, -u z + M = M - u z) ∧
      PParabolic.IsWeakSubsolution p U u ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
        (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (fun z => -u z + M)) H ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
        (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (fun z => -u z + M)) H ∧
      (∀ z, PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (fun z => -u z + M) z =
        (fun z => -u z + M) (fun _ : Fin 1 => z.1 0, z.2)) ∧
      H =ᵐ[volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)]
        PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
        H z 0 = G (fun _ : Fin 1 => z.1 0, z.2) 0 ∧ H z 1 = 0) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U), (PParabolic.Equation.pFlux p (H z)) 1 = 0) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
        ∃ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
          (∀ z, ψ.val z = φ.val (fun _ : Fin 1 => z.1 0, z.2) *
            PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩ (z.1 1)) ∧
          0 ≤ ∫ z in PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (fun z => -u z + M)) H ψ.val z ∧
          ∫ z in PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue (fun z => -u z + M)) H ψ.val z =
            ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z + M) G φ.val z) ∧
      (∀ᵐ q ∂volume.restrict U,
        G q 0 = ∫ y in Ioo (-1 : ℝ) 1,
          PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩ y *
            (H (dummySpatialEmbed y q.1, q.2)) 0) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
        0 ≤ ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z + M) G φ.val z) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
        0 ≤ ∫ z in U,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y + M) G φ.val z) := by
  classical
  let η : ℝ → ℝ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨(1/2 : ℝ), by norm_num⟩
  let wj : ℕ → PParabolic.Space 1 × ℝ → ℝ := fun j z => -v j z + M
  let w : PParabolic.Space 1 × ℝ → ℝ := fun z => -u z + M
  have hηsmooth : ContDiff ℝ (⊤ : ℕ∞) η :=
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ⟨(1/2 : ℝ), by norm_num⟩
  have hηcompact : HasCompactSupport η :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ⟨(1/2 : ℝ), by norm_num⟩
  have hηsupport : Function.support η ⊆ Ioo (-1 : ℝ) 1 := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
    exact Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hηpos : ∀ y, 0 ≤ η y :=
    PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ⟨(1/2 : ℝ), by norm_num⟩
  have hηtsupport : tsupport η ⊆ Ioo (-1 : ℝ) 1 := by
    change closure (Function.support η) ⊆ Ioo (-1 : ℝ) 1
    have hclosure : closure (Function.support η) ⊆ Icc (-(1/2 : ℝ)) (1/2 : ℝ) := by
      apply closure_minimal ?_ isClosed_Icc
      rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
      exact Ioo_subset_Icc_self
    intro y hy
    have hy' := hclosure hy
    exact ⟨by norm_num at hy' ⊢; linarith, by norm_num at hy' ⊢; linarith⟩
  have hηint : (∫ y in Ioo (-1 : ℝ) 1, η y) = 1 := by
    have hindicator : (Ioo (-1 : ℝ) 1).indicator η = η := by
      funext y
      by_cases hy : y ∈ Ioo (-1 : ℝ) 1
      · simp [hy]
      · have hzero : η y = 0 := by
          by_contra hne
          have hmem : y ∈ Function.support η := by
            simpa [Function.mem_support] using hne
          exact hy (hηsupport hmem)
        simp [hy, hzero]
    calc
      (∫ y in Ioo (-1 : ℝ) 1, η y) = ∫ y, (Ioo (-1 : ℝ) 1).indicator η y := by
        rw [← integral_indicator measurableSet_Ioo]
      _ = ∫ y, η y := by rw [hindicator]
      _ = 1 := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ⟨(1/2 : ℝ), by norm_num⟩
  have hactual := bounded_subsolution_shift_limit_general
    (n := 1) (by norm_num) p U hU M hM v u hv hb hlim
  obtain ⟨G, hG⟩ := hactual.2.2.2.1
  have hsubu : PParabolic.IsWeakSubsolution p U u := hactual.2.2.2.2
  have hs (j : ℕ) : PParabolic.IsWeakSupersolution p U (fun z => -v j z) := by
    apply (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U _).mpr
    simpa only [neg_neg] using hv j
  let Gj : ℕ → PParabolic.Space 1 × ℝ → PParabolic.HilbertVec 1 := fun j =>
    Classical.choose (PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw (hs j))
  have hrawj (j : ℕ) : PParabolic.IsWeakSupersolutionWith p U (wj j) (Gj j) := by
    exact raw_supersolution_add_const
      (Classical.choose_spec (PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw (hs j))) M
  have hcohj (j : ℕ) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (wj j) (Gj j) :=
    (hrawj j).1.coherent
  have hboundj : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ wj j z ∧ wj j z ≤ 2*M :=
    hactual.2.1
  have hconvj : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => wj j z) atTop (𝓝 (w z)) := by
    simpa only [wj, w] using hactual.2.2.1
  have hLift := dummyLift_bounded_supersolution_limit hU (2*M) wj Gj w
    hrawj hcohj hboundj hconvj
  rcases hLift with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, H, hH, hHcoh, _⟩
  have hLiftU : IsOpen (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) := by
    rw [← dummyLiftOpenDomain_preimage]
    have hcBase : Continuous (fun z : PParabolic.Space 2 × ℝ =>
        ((fun _ : Fin 1 => z.1 0, z.2), z.1 1)) := by fun_prop
    have hc : Continuous dummyLiftCoordBaseFirst := by
      convert hcBase using 1
      funext z
      exact dummyLiftCoordBaseFirst_apply z
    exact (hU.prod isOpen_Ioo).preimage hc
  have hLiftG : PParabolic.IsWeakSupersolutionWith p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)
      (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) :=
    dummyLift_raw_supersolution_of_source hU hG
  have hGcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U w G := hG.1.coherent
  have hLiftGcoh := hLiftG.1.coherent
  obtain ⟨J, hJm, hJE, hJi, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hLiftU (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w)
      hH.1.localBochnerSobolev
  have hHJ : H =ᵐ[volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)] J :=
    (huniq H hH.1.coherent.1 hH.1.coherent.2).1.symm
  have hGJ : J =ᵐ[volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)] (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) :=
    (huniq (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) hLiftGcoh.1 hLiftGcoh.2).1
  have hEq : H =ᵐ[volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)] (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) :=
    hHJ.trans hGJ
  have hcoords : ∀ᵐ z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
      H z 0 = G (fun _ : Fin 1 => z.1 0, z.2) 0 ∧ H z 1 = 0 := by
    filter_upwards [hEq] with z hz
    have h0 : (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G (fun _ : Fin 1 => z.1 0, z.2))) 0 =
        G (fun _ : Fin 1 => z.1 0, z.2) 0 := by
      simpa [PParabolic.HilbertVec.toVec] using congrFun
        (dummyGradientEmbed_coordinates (G (fun _ : Fin 1 => z.1 0, z.2))) 0
    have h1 : (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (G (fun _ : Fin 1 => z.1 0, z.2))) 1 = 0 := by
      simpa [PParabolic.HilbertVec.toVec] using congrFun
        (dummyGradientEmbed_coordinates (G (fun _ : Fin 1 => z.1 0, z.2))) 1
    constructor
    · rw [hz]
      exact h0
    · rw [hz]
      exact h1
  have hproductTest : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      ∃ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
        (∀ z, ψ.val z = φ.val (fun _ : Fin 1 => z.1 0, z.2) * η (z.1 1)) ∧
        0 ≤ ∫ z in PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w) H ψ.val z ∧
        ∫ z in PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w) H ψ.val z =
          ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val z := by
    intro φ hφpos
    let ψfun : PParabolic.Space 2 × ℝ → ℝ := fun z =>
      φ.val (fun _ : Fin 1 => z.1 0, z.2) * η (z.1 1)
    have hbaseSmooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : PParabolic.Space 2 × ℝ => (fun _ : Fin 1 => z.1 0, z.2)) := by fun_prop
    have hySmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : PParabolic.Space 2 × ℝ => z.1 1) := by fun_prop
    have hφcomp : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : PParabolic.Space 2 × ℝ => φ.val (fun _ : Fin 1 => z.1 0, z.2)) :=
      φ.property.1.comp hbaseSmooth
    have hηcomp : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : PParabolic.Space 2 × ℝ => η (z.1 1)) := hηsmooth.comp hySmooth
    have hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψfun := by
      dsimp [ψfun]
      exact hφcomp.mul hηcomp
    let inv : (PParabolic.Space 1 × ℝ) × ℝ → PParabolic.Space 2 × ℝ := fun q =>
      (fun i : Fin 2 => if i = 0 then q.1.1 0 else q.2, q.1.2)
    have hinvCont : Continuous inv := by
      apply Continuous.prodMk
      · apply continuous_pi
        intro i
        fin_cases i <;> simp <;> fun_prop
      · fun_prop
    have hleft (q : (PParabolic.Space 1 × ℝ) × ℝ) :
        dummyLiftCoordBaseFirst (inv q) = q := by
      rw [dummyLiftCoordBaseFirst_apply]
      apply Prod.ext
      · apply Prod.ext
        · funext i
          fin_cases i
          all_goals simp [inv]
        · rfl
      · rfl
    let K : Set (PParabolic.Space 2 × ℝ) := inv '' (tsupport φ.val ×ˢ tsupport η)
    have hKcompact : IsCompact K :=
      (φ.property.2.1.prod hηcompact).image hinvCont
    have hsupp : Function.support ψfun ⊆ K := by
      intro z hz
      have hnzero : ψfun z ≠ 0 := by
        simpa only [Function.mem_support] using hz
      have hφnz : φ.val (fun _ : Fin 1 => z.1 0, z.2) ≠ 0 := by
        intro hzero
        exact hnzero (by simp [ψfun, hzero])
      have hηnz : η (z.1 1) ≠ 0 := by
        intro hzero
        exact hnzero (by simp [ψfun, hzero])
      have hφts : (fun _ : Fin 1 => z.1 0, z.2) ∈ tsupport φ.val :=
        subset_tsupport φ.val (by simpa [Function.mem_support] using hφnz)
      have hηts : z.1 1 ∈ tsupport η :=
        subset_tsupport η (by simpa [Function.mem_support] using hηnz)
      have hback : z = inv ((fun _ : Fin 1 => z.1 0, z.2), z.1 1) := by
        apply Prod.ext
        · funext i
          fin_cases i <;> simp [inv]
        · rfl
      exact ⟨_, ⟨hφts, hηts⟩, hback.symm⟩
    have hψcompact : HasCompactSupport ψfun :=
      HasCompactSupport.of_support_subset_isCompact hKcompact hsupp
    have hKsub : K ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U := by
      rintro z ⟨q, hq, rfl⟩
      rw [← dummyLiftOpenDomain_preimage]
      change dummyLiftCoordBaseFirst (inv q) ∈ U ×ˢ Ioo (-1 : ℝ) 1
      rw [hleft q]
      exact ⟨φ.property.2.2 hq.1, hηtsupport hq.2⟩
    have hψU : tsupport ψfun ⊆ PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U := by
      exact (closure_minimal hsupp hKcompact.isClosed).trans hKsub
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U) :=
      ⟨ψfun, hψsmooth, hψcompact, hψU⟩
    have hψpos : ∀ z, 0 ≤ ψ.val z := by
      intro z
      exact mul_nonneg (hφpos (fun _ : Fin 1 => z.1 0, z.2)) (hηpos (z.1 1))
    refine ⟨ψ, ?_, ?_, ?_⟩
    · intro z
      rfl
    · exact hH.2 ψ hψpos
    · have hLiftIntH := hH.1.integrable_weakIntegrand hLiftU ψ
      have hweakEq :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w) H ψ.val =ᵐ[
            volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U)]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) ψ.val := by
        filter_upwards [hEq] with z hz
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
      have hLiftIntDummy := hLiftIntH.congr hweakEq
      have htransport := dummyLift_test_inequality_of_product_integrable
        hU hG ψ.property.1 ψ.property.2.1 ψ.property.2.2 hψpos hLiftIntDummy
      let F : (PParabolic.Space 1 × ℝ) × ℝ → ℝ := fun q =>
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G (dummyLiftTestSection ψ.val q.2) q.1
      have hFInt : Integrable F
          ((volume.restrict U).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
        simpa [F] using htransport.2.1
      have hsection (y : ℝ) :
          dummyLiftTestSection ψ.val y = (η y) • φ.val := by
        funext q
        have hbase : (fun _ : Fin 1 => (dummySpatialEmbed y q.1) 0) = q.1 := by
          funext i
          fin_cases i
          simp [dummySpatialEmbed_coordinates]
        have hy : (dummySpatialEmbed y q.1) 1 = y := by
          simp [dummySpatialEmbed_coordinates]
        dsimp [dummyLiftTestSection, ψ, ψfun]
        rw [hbase]
        rw [hy]
        ring
      have hsectionIntegral (y : ℝ) :
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G
            (dummyLiftTestSection ψ.val y) z) =
          η y * (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val z) := by
        rw [hsection y,
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_const_smul_test p w G
            (φ.property.1.of_le (by simp)) (η y), integral_const_mul]
      have hFcalc :
          (∫ q, F q ∂((volume.restrict U).prod
            (volume.restrict (Ioo (-1 : ℝ) 1)))) =
          ∫ y in Ioo (-1 : ℝ) 1, η y *
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val z) := by
        rw [integral_prod_symm F hFInt]
        apply integral_congr_ae
        filter_upwards with y
        simpa [F] using hsectionIntegral y
      have hnorm :
          (∫ y in Ioo (-1 : ℝ) 1, η y *
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val z)) =
          ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val z := by
        calc
          _ = (∫ y in Ioo (-1 : ℝ) 1, η y) *
                (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val z) := by
              rw [← integral_mul_const]
          _ = _ := by rw [hηint, one_mul]
      have hHdummy :
          (∫ z in PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w) H ψ.val z) =
          ∫ z in PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) ψ.val z := by
        apply integral_congr_ae
        filter_upwards [hEq] with z hz
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
      calc
        _ = ∫ z in PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w) (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G) ψ.val z := hHdummy
        _ = ∫ q, F q ∂((volume.restrict U).prod
              (volume.restrict (Ioo (-1 : ℝ) 1))) := by
            simpa [F] using htransport.2.2
        _ = _ := hFcalc
        _ = _ := hnorm
  have hflux : ∀ᵐ z ∂volume.restrict (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftOpenDomain U),
      (PParabolic.Equation.pFlux p (H z)) 1 = 0 := by
    filter_upwards [hEq] with z hz
    rw [hz]
    rw [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient, dummyGradientEmbed_pFlux]
    have h1 : (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyGradientEmbed (PParabolic.Equation.pFlux p (G (fun _ : Fin 1 => z.1 0, z.2)))) 1 = 0 := by
      simpa [PParabolic.HilbertVec.toVec] using congrFun
        (dummyGradientEmbed_coordinates (PParabolic.Equation.pFlux p (G (fun _ : Fin 1 => z.1 0, z.2)))) 1
    exact h1
  have hlocal : ∀ D : Set (PParabolic.Space 1), IsOpen D → ∀ a b : ℝ, a < b →
      IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) → closure (PParabolic.spaceTimeCylinder D a b) ⊆ U →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b w G := by
    intro D hD a b hab hDc hsub
    exact hGcoh.2 D hD a b hab hDc hsub
  have hshift : ∀ z, w z = M - u z := by
    intro z
    dsimp [w]
    ring
  have hvalue : ∀ z, PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftValue w z = w (fun _ : Fin 1 => z.1 0, z.2) := by
    intro z
    rfl
  have havgDummy : ∀ q : PParabolic.Space 1 × ℝ,
      G q 0 = ∫ y in Ioo (-1 : ℝ) 1,
        η y * (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G (dummySpatialEmbed y q.1, q.2)) 0 := by
    intro q
    have hbase (y : ℝ) :
        (fun _ : Fin 1 => (dummySpatialEmbed y q.1) 0, q.2) = q := by
      apply Prod.ext
      · funext i
        fin_cases i
        simp [dummySpatialEmbed_coordinates]
      · rfl
    have hgrad (y : ℝ) :
        (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G (dummySpatialEmbed y q.1, q.2)) 0 = G q 0 := by
      rw [PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient]
      rw [hbase y]
      simpa [PParabolic.HilbertVec.toVec] using congrFun (dummyGradientEmbed_coordinates (G q)) 0
    calc
      G q 0 = (∫ y in Ioo (-1 : ℝ) 1, η y) * G q 0 := by rw [hηint, one_mul]
      _ = ∫ y in Ioo (-1 : ℝ) 1, η y * G q 0 := by
        rw [integral_mul_const]
      _ = ∫ y in Ioo (-1 : ℝ) 1, η y *
          (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G (dummySpatialEmbed y q.1, q.2)) 0 := by
        congr 1
        funext y
        rw [hgrad]
  have hEqProd : ∀ᵐ q ∂((volume.restrict U).prod
        (volume.restrict (Ioo (-1 : ℝ) 1))),
      H (dummyLiftCoordBaseFirstEquiv.symm q) =
        PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G (dummyLiftCoordBaseFirstEquiv.symm q) := by
    have hmp := dummyLiftOpen_measurePreserving hU
    rw [dummyLiftCoordBaseFirst_eq_equiv] at hmp
    have hinv := MeasurePreserving.symm dummyLiftCoordBaseFirstEquiv hmp
    exact hinv.quasiMeasurePreserving.ae hEq
  have hEqSections : ∀ᵐ q ∂volume.restrict U, ∀ᵐ y ∂volume.restrict (Ioo (-1 : ℝ) 1),
      H (dummySpatialEmbed y q.1, q.2) =
        PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G (dummySpatialEmbed y q.1, q.2) := by
    have hsections := Measure.ae_ae_of_ae_prod hEqProd
    filter_upwards [hsections] with q hq
    filter_upwards [hq] with y hy
    have hcoord : dummyLiftCoordBaseFirst
        (dummySpatialEmbed y q.1, q.2) = (q, y) := by
      rw [dummyLiftCoordBaseFirst_apply]
      apply Prod.ext
      · apply Prod.ext
        · funext i
          fin_cases i
          simp [dummySpatialEmbed_coordinates]
        · rfl
      · simp [dummySpatialEmbed_coordinates]
    have hcoordEquiv : dummyLiftCoordBaseFirstEquiv
        (dummySpatialEmbed y q.1, q.2) = (q, y) := by
      rw [← dummyLiftCoordBaseFirst_eq_equiv]
      exact hcoord
    have hinv : dummyLiftCoordBaseFirstEquiv.symm (q, y) =
        (dummySpatialEmbed y q.1, q.2) := by
      apply dummyLiftCoordBaseFirstEquiv.injective
      calc
        dummyLiftCoordBaseFirstEquiv
            (dummyLiftCoordBaseFirstEquiv.symm (q, y)) = (q, y) :=
          dummyLiftCoordBaseFirstEquiv.apply_symm_apply _
        _ = dummyLiftCoordBaseFirstEquiv (dummySpatialEmbed y q.1, q.2) :=
          hcoordEquiv.symm
    simpa only [hinv] using hy
  have havg : ∀ᵐ q ∂volume.restrict U,
      G q 0 = ∫ y in Ioo (-1 : ℝ) 1,
        η y * (H (dummySpatialEmbed y q.1, q.2)) 0 := by
    filter_upwards [hEqSections] with q hq
    have hInt :
        (∫ y in Ioo (-1 : ℝ) 1,
          η y * (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.dummyLiftGradient G (dummySpatialEmbed y q.1, q.2)) 0) =
        ∫ y in Ioo (-1 : ℝ) 1, η y *
          (H (dummySpatialEmbed y q.1, q.2)) 0 := by
      apply integral_congr_ae
      filter_upwards [hq] with y hy
      rw [← hy]
    exact (havgDummy q).trans hInt
  have hsub : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      0 ≤ ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G φ.val z := by
    intro φ hφ
    obtain ⟨ψ, hψ, hLiftNonneg, hIntegral⟩ := hproductTest φ hφ
    exact (le_trans hLiftNonneg (le_of_eq hIntegral))
  exact ⟨⟨hηsmooth, hηcompact, hηsupport, hηtsupport, hηpos, hηint⟩,
    G, H, hG, hGcoh, hlocal, hshift, hsubu, hH, hH.1.coherent,
    hvalue, hEq, hcoords, hflux, hproductTest, havg, hsub, fun φ hφ => hG.2 φ hφ⟩

end Wiener.LocalEnergy.Weak
