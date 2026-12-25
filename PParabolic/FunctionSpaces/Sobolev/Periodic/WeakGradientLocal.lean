/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.GraphCarrier
public import PParabolic.FunctionSpaces.Sobolev.Periodic.ChartTransport
import PParabolic.FunctionSpaces.Sobolev.WeakGradient
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

private theorem integral_torus_eq_chart {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (c : Space n) {U : Set (Space n)} (hU : IsOpen U) (hsub : U ⊆ cube ℓ c)
    (g : FlatTorus n ℓ → ℝ)
    (hg : AEStronglyMeasurable g (torusVolume n ℓ))
    (hzero : ∀ z ∉ quotient ℓ '' U, g z = 0) :
    (∫ z, g z ∂torusVolume n ℓ) = ∫ x in U, g (quotient ℓ x) ∂volume := by
  let hMP := measurePreserving_quotient_chart ℓ c hU.measurableSet hsub
  have hmap : Measure.map (quotient ℓ) (volume.restrict U) =
      (torusVolume n ℓ).restrict (quotient ℓ '' U) := hMP.map_eq
  have hgMap : AEStronglyMeasurable g (Measure.map (quotient ℓ) (volume.restrict U)) := by
    rw [hmap]
    exact hg.mono_measure Measure.restrict_le_self
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    ∫ z in quotient ℓ '' U, g z ∂torusVolume n ℓ =
        ∫ z, g z ∂(torusVolume n ℓ).restrict (quotient ℓ '' U) := rfl
    _ = ∫ z, g z ∂Measure.map (quotient ℓ) (volume.restrict U) := by rw [← hmap]
    _ = ∫ x, g (quotient ℓ x) ∂volume.restrict U :=
      MeasureTheory.integral_map hMP.measurable.aemeasurable hgMap
    _ = ∫ x in U, g (quotient ℓ x) ∂volume := rfl

private theorem memLp_gradient_coordinate {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {p : Exponent} (g : GradientLp n ℓ p) (i : Fin n) :
    MemLp (fun z => g z i) p.q (torusVolume n ℓ) := by
  have hg : MemLp g p.q (torusVolume n ℓ) := Lp.memLp g
  have hmeas : AEStronglyMeasurable (fun z => g z i) (torusVolume n ℓ) := by
    fun_prop
  refine hg.norm.of_le hmeas ?_
  filter_upwards with z
  calc
    ‖g z i‖ ≤ ‖g z‖ := PiLp.norm_apply_le (g z) i
    _ = ‖‖g z‖‖ := by simp

private theorem isBounded_cube {n : ℕ} (ℓ : ℝ) (c : Space n) :
    Bornology.IsBounded (cube ℓ c) := by
  rw [cube]
  have hset : {x : Space n | ∀ i, x i ∈ Ioo (c i - ℓ / 2) (c i + ℓ / 2)} =
      univ.pi (fun i => Ioo (c i - ℓ / 2) (c i + ℓ / 2)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [hset]
  apply (Bornology.isBounded_pi).2
  right
  intro i
  exact Metric.isBounded_Ioo (c i - ℓ / 2) (c i + ℓ / 2)

private theorem measurePreserving_chartRep {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] :
    MeasurePreserving (chartRep ℓ) (torusVolume n ℓ)
      (volume.restrict (cell ℓ 0)) := by
  let μ : Fin n → Measure ℝ := fun i => volume.restrict (Ioc (-(ℓ / 2)) (ℓ / 2))
  have hcoord (i : Fin n) : MeasurePreserving
      (fun z : AddCircle ℓ => (AddCircle.equivIoc ℓ (-(ℓ / 2)) z).1)
      volume (μ i) := by
    have h1 := AddCircle.measurePreserving_equivIoc ℓ (a := -(ℓ / 2))
    have h2 := measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
      (s := Ioc (-(ℓ / 2)) (-(ℓ / 2) + ℓ)) measurableSet_Ioc
    have h := h2.comp h1
    have hInt : -(ℓ / 2) + ℓ = ℓ / 2 := by ring
    have hfun : (fun z : AddCircle ℓ => (AddCircle.equivIoc ℓ (-(ℓ / 2)) z).1) =
        Subtype.val ∘ AddCircle.equivIoc ℓ (-(ℓ / 2)) := by rfl
    rw [hfun]
    simpa [μ, hInt] using h
  have hpi := measurePreserving_pi (fun _ : Fin n => (volume : Measure (AddCircle ℓ))) μ hcoord
  have hsource : volume.restrict (cell ℓ 0) = Measure.pi μ := by
    rw [volume_pi]
    have hcell : cell ℓ (0 : Space n) =
        univ.pi (fun i => Ioc (-(ℓ / 2)) (ℓ / 2)) := by
      ext x
      simp [cell]
    rw [hcell]
    simpa [μ] using Measure.restrict_pi_pi
      (fun _ : Fin n => (volume : Measure ℝ))
      (fun i => Ioc (-(ℓ / 2)) (ℓ / 2))
  change MeasurePreserving (fun z : FlatTorus n ℓ =>
      fun i => (AddCircle.equivIoc ℓ (-(ℓ / 2)) (z i)).1)
      (volume : Measure (Fin n → AddCircle ℓ)) (volume.restrict (cell ℓ 0))
  rw [hsource, volume_pi]
  exact hpi

private theorem cube_volume {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] :
    volume (cube ℓ (0 : Space n)) = ENNReal.ofReal (ℓ ^ n) := by
  have hset : cube ℓ (0 : Space n) = univ.pi (fun _ : Fin n => Ioo (-(ℓ / 2)) (ℓ / 2)) := by
    ext x
    simp [cube]
  rw [hset, volume_pi_pi]
  have hinterval : volume (Ioo (-(ℓ / 2)) (ℓ / 2)) = ENNReal.ofReal ℓ := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  simp only [hinterval, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (le_of_lt Fact.out) n).symm

private theorem cell_volume {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] :
    volume (cell ℓ (0 : Space n)) = ENNReal.ofReal (ℓ ^ n) := by
  have hset : cell ℓ (0 : Space n) = univ.pi (fun _ : Fin n => Ioc (-(ℓ / 2)) (ℓ / 2)) := by
    ext x
    simp [cell]
  rw [hset, volume_pi_pi]
  have hinterval : volume (Ioc (-(ℓ / 2)) (ℓ / 2)) = ENNReal.ofReal ℓ := by
    rw [Real.volume_Ioc]
    congr 1
    ring
  simp only [hinterval, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (le_of_lt Fact.out) n).symm

private theorem cube_ae_cell {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] :
    ∀ᵐ x ∂volume.restrict (cell ℓ (0 : Space n)), x ∈ cube ℓ 0 := by
  have hcube : cube ℓ (0 : Space n) ⊆ cell ℓ 0 := by
    intro x hx i
    exact ⟨(hx i).1, le_of_lt (hx i).2⟩
  have hcm : MeasurableSet (cube ℓ (0 : Space n)) :=
    (isOpen_cube ℓ 0).measurableSet
  have hdiff : volume (cell ℓ (0 : Space n) \ cube ℓ 0) = 0 := by
    have hfin : volume (cube ℓ (0 : Space n)) ≠ ∞ := by
      rw [cube_volume]
      exact ENNReal.ofReal_ne_top
    rw [measure_sdiff hcube hcm.nullMeasurableSet hfin, cell_volume, cube_volume]
    simp
  have hbad : (volume.restrict (cell ℓ (0 : Space n)))
      {x | x ∉ cube ℓ 0} = 0 := by
    change (volume.restrict (cell ℓ (0 : Space n))) (cube ℓ 0)ᶜ = 0
    rw [Measure.restrict_apply hcm.compl]
    simpa [Set.sdiff_eq, Set.inter_comm] using hdiff
  exact ae_iff.mpr hbad

theorem periodic_weak_gradient_pullback {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) (c : Space n) {U : Set (Space n)} (hU : IsOpen U)
    (hsub : U ⊆ cube ℓ c) (i : Fin n) :
    HasWeakPartialDerivOn U i (fun x => value2 u (quotient ℓ x))
      (fun x => gradient u (quotient ℓ x) i) := by
  intro ψ hψ hcompact hsupport
  let F : Space n × ℝ → ℝ := fun z => ψ z.1
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    exact hψ.comp (by fun_prop)
  let K : Set (Space n) := tsupport ψ
  have hK : IsCompact K := hcompact
  have hKU : K ⊆ U := hsupport
  have hzero : ∀ x t, x ∉ K → F (x, t) = 0 := by
    intro x t hx
    have hψzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [F, hψzero]
  have hlocal := periodize_local c hF hK hKU hsub hzero
  let Ψ : FlatTorus n ℓ → ℝ := fun z => periodize ℓ F (z, 0)
  have hΨlift : ContDiff ℝ (⊤ : ℕ∞) (Ψ ∘ quotient ℓ) := by
    have hperiodized := (periodize_lift_smooth (ℓ := ℓ) hF hK hzero).1
    have hsection : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => (x, (0 : ℝ))) := by
      fun_prop
    simpa [Ψ, Function.comp_def] using hperiodized.comp hsection
  have hΨ : ∀ x ∈ cube ℓ c, Ψ (quotient ℓ x) = ψ x := by
    intro x hx
    exact hlocal.1 x hx 0
  have hgradΨ : ∀ x ∈ cube ℓ c,
      periodicGradient ℓ Ψ (quotient ℓ x) i = (fderiv ℝ ψ x) (basisVec i) := by
    intro x hx
    have hgrad := hlocal.2.1 x hx 0
    have hFderiv : fderiv ℝ F (x, 0) (basisVec i, 0) =
        (fderiv ℝ ψ x) (basisVec i) := by
      change fderiv ℝ (fun y : Space n × ℝ => ψ y.1) (x, 0)
          (basisVec i, 0) = _
      have hcomp : fderiv ℝ (fun y : Space n × ℝ => ψ y.1) (x, (0 : ℝ)) =
          (fderiv ℝ ψ x).comp (ContinuousLinearMap.fst ℝ (Space n) ℝ) := by
        simpa only [fderiv_fst, Function.comp_def] using
          (fderiv_comp (x, (0 : ℝ)) (hψ.differentiable (by simp)).differentiableAt
            differentiableAt_fst)
      rw [hcomp]
      simp
    have hcoord := congrArg (fun v : HilbertVec n => v i) hgrad
    simpa [Ψ, HilbertVec.ofVec, hFderiv] using hcoord
  have hleftMeas : AEStronglyMeasurable
      (fun z => value2 u z * periodicGradient ℓ Ψ z i) (torusVolume n ℓ) := by
    have hu : AEStronglyMeasurable (value2 u : FlatTorus n ℓ → ℝ) (torusVolume n ℓ) :=
      Lp.aestronglyMeasurable _
    have hgrad : AEStronglyMeasurable
        (fun z => periodicGradient ℓ Ψ z i) (torusVolume n ℓ) := by
      have hcont : Continuous (periodicGradient ℓ Ψ) := continuous_periodicGradient hΨlift
      have hcoord : Continuous (fun z => periodicGradient ℓ Ψ z i) :=
        (continuous_apply i).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp hcont)
      exact hcoord.aestronglyMeasurable
    exact hu.mul hgrad
  have hrightMeas : AEStronglyMeasurable
      (fun z => gradient u z i * Ψ z) (torusVolume n ℓ) := by
    have hgrad : AEStronglyMeasurable
        (fun z => gradient u z i) (torusVolume n ℓ) := by fun_prop
    have hΨcont : Continuous Ψ := continuous_of_continuous_quotient_lift hΨlift.continuous
    have hΨmeas : AEStronglyMeasurable Ψ (torusVolume n ℓ) := hΨcont.aestronglyMeasurable
    exact hgrad.mul hΨmeas
  have hzeroGrad : ∀ z ∉ quotient ℓ '' U,
      value2 u z * periodicGradient ℓ Ψ z i = 0 := by
    intro z hz
    have hz' := (hlocal.2.2 z hz 0).2
    apply mul_eq_zero.mpr
    right
    change (periodicGradient ℓ (fun w => periodize ℓ F (w, 0)) z) i = 0
    exact congrArg (fun w : HilbertVec n => w i) hz'
  have hzeroValue : ∀ z ∉ quotient ℓ '' U,
      gradient u z i * Ψ z = 0 := by
    intro z hz
    have hz' := (hlocal.2.2 z hz 0).1
    apply mul_eq_zero.mpr
    right
    change periodize ℓ F (z, 0) = 0
    exact hz'
  have hleft := integral_torus_eq_chart c hU hsub
    (fun z => value2 u z * periodicGradient ℓ Ψ z i) hleftMeas hzeroGrad
  have hright := integral_torus_eq_chart c hU hsub
    (fun z => gradient u z i * Ψ z) hrightMeas hzeroValue
  have hweak := u.property.2 Ψ hΨlift i
  have hswap : (∫ z, value u z * periodicGradient ℓ Ψ z i ∂torusVolume n ℓ) =
      ∫ z, value2 u z * periodicGradient ℓ Ψ z i ∂torusVolume n ℓ := by
    apply integral_congr_ae
    filter_upwards [u.property.1] with z hz
    rw [hz]
  calc
    (∫ x in U, value2 u (quotient ℓ x) *
        (fderiv ℝ ψ x) (basisVec i) ∂volume) =
        ∫ z, value2 u z * periodicGradient ℓ Ψ z i ∂torusVolume n ℓ := by
      rw [hleft]
      apply setIntegral_congr_fun hU.measurableSet
      intro x hx
      simp only [hgradΨ x (hsub hx)]
    _ = -(∫ z, gradient u z i * Ψ z ∂torusVolume n ℓ) := by
      rw [← hswap]
      exact hweak
    _ = -(∫ x in U, gradient u (quotient ℓ x) i * ψ x ∂volume) := by
      rw [hright]
      congr 1
      apply setIntegral_congr_fun hU.measurableSet
      intro x hx
      simp only [hΨ x (hsub hx)]

theorem graph_ext_value2 {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {u v : Graph n ℓ p} (h : value2 u = value2 v) : u = v := by
  classical
  let U : Set (Space n) := cube ℓ (0 : Space n)
  have hUopen : IsOpen U := by simpa [U] using isOpen_cube ℓ (0 : Space n)
  have hUsub : U ⊆ cube ℓ (0 : Space n) := by rfl
  have hvalue2AE : (value2 u : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (value2 v : FlatTorus n ℓ → ℝ) := Lp.ext_iff.mp h
  have hvalue2Lift := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving_quotient ℓ) hvalue2AE
  have hvalue2U : (fun x => value2 u (quotient ℓ x)) =ᵐ[volume.restrict U]
      (fun x => value2 v (quotient ℓ x)) := by
    have hbad : volume {x | ¬ value2 u (quotient ℓ x) = value2 v (quotient ℓ x)} = 0 :=
      ae_iff.mp hvalue2Lift
    have hbadU : (volume.restrict U)
        {x | ¬ value2 u (quotient ℓ x) = value2 v (quotient ℓ x)} = 0 := by
      have hle : (volume.restrict U)
          {x | ¬ value2 u (quotient ℓ x) = value2 v (quotient ℓ x)} ≤ 0 := calc
        _ ≤ volume {x | ¬ value2 u (quotient ℓ x) = value2 v (quotient ℓ x)} :=
          (Measure.restrict_le_self (μ := volume)) _
        _ = 0 := hbad
      exact le_antisymm hle bot_le
    exact ae_iff.mpr hbadU
  have hweakU (w : Graph n ℓ p) (i : Fin n) :
      HasWeakPartialDerivOn U i (fun x => value2 w (quotient ℓ x))
        (fun x => gradient w (quotient ℓ x) i) := by
    exact periodic_weak_gradient_pullback w 0 hUopen hUsub i
  have hmemU (w : Graph n ℓ p) (i : Fin n) :
      MemLp (fun x => gradient w (quotient ℓ x) i) p.q (volume.restrict U) := by
    have hmem := memLp_gradient_coordinate (gradient w) i
    exact memLp_quotient_restrict_of_isBounded hmem (isBounded_cube ℓ 0)
  have hgradU : ∀ i : Fin n,
      (fun x => gradient u (quotient ℓ x) i) =ᵐ[volume.restrict U]
        (fun x => gradient v (quotient ℓ x) i) := by
    intro i
    have hweak_u := hweakU u i
    have hweak_u' : HasWeakPartialDerivOn U i (fun x => value2 v (quotient ℓ x))
        (fun x => gradient u (quotient ℓ x) i) :=
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.congr_ae
        hvalue2U Filter.EventuallyEq.rfl hweak_u
    exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.ae_eq hUopen
      (PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn hUopen p (hmemU u i))
      (PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn hUopen p (hmemU v i))
      hweak_u' (hweakU v i)
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hgradCell : ∀ i : Fin n,
      (fun x => gradient u (quotient ℓ x) i) =ᵐ[volume.restrict (cell ℓ 0)]
        (fun x => gradient v (quotient ℓ x) i) := by
    intro i
    change ∀ᵐ x ∂volume.restrict (cell ℓ 0),
      gradient u (quotient ℓ x) i = gradient v (quotient ℓ x) i
    have hglobal := (ae_restrict_iff' hUmeas).mp (hgradU i)
    have hbad : volume {x | ¬ (x ∈ U →
        gradient u (quotient ℓ x) i = gradient v (quotient ℓ x) i)} = 0 :=
      ae_iff.mp hglobal
    have hbadCell : (volume.restrict (cell ℓ 0))
        {x | ¬ (x ∈ U →
          gradient u (quotient ℓ x) i = gradient v (quotient ℓ x) i)} = 0 := by
      apply le_antisymm
      · exact (Measure.restrict_le_self (μ := volume)) _ |>.trans_eq hbad
      · exact bot_le
    have hglobalCell : ∀ᵐ x ∂volume.restrict (cell ℓ 0),
        x ∈ U → gradient u (quotient ℓ x) i = gradient v (quotient ℓ x) i :=
      ae_iff.mpr hbadCell
    filter_upwards [hglobalCell, cube_ae_cell] with x hx hxcube
    exact hx (by simpa [U] using hxcube)
  have hgradTorus : ∀ i : Fin n,
      (fun z => gradient u z i) =ᵐ[torusVolume n ℓ] (fun z => gradient v z i) := by
    intro i
    have h := (measurePreserving_chartRep (n := n) (ℓ := ℓ)).quasiMeasurePreserving.ae_eq
      (hgradCell i)
    filter_upwards [h] with z hz
    simpa [Function.comp_def, quotient_chartRep] using hz
  have hgradAE : (gradient u : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
      (gradient v : FlatTorus n ℓ → HilbertVec n) := by
    have hall : ∀ᵐ z ∂torusVolume n ℓ, ∀ i : Fin n, gradient u z i = gradient v z i :=
      ae_all_iff.2 hgradTorus
    filter_upwards [hall] with z hz
    exact PiLp.ext fun i => hz i
  have hvalueAE : (value u : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (value v : FlatTorus n ℓ → ℝ) := by
    exact u.property.1.trans (hvalue2AE.trans v.property.1.symm)
  have hvalue : value u = value v := Lp.ext hvalueAE
  have hgradient : gradient u = gradient v := Lp.ext hgradAE
  apply Subtype.ext
  apply WithLp.ext_iff 1 |>.mpr
  apply Prod.ext
  · exact hvalue
  · apply WithLp.ext_iff 1 |>.mpr
    apply Prod.ext
    · exact hgradient
    · exact h

end PParabolic.FunctionSpaces.Internal.Periodic
