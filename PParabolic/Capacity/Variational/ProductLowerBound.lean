/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.EllipticCapacity
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.GeneralReference.VariationalCapacity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PParabolic.Capacity.Variational.RayComparison
import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Product lower bounds for general-reference parabolic capacity. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology ContDiff

namespace PParabolic.GeneralReference

/-- For each t ∈ J, the time slice of a smooth product-obstacle competitor is
an admissible compactly supported smooth competitor for the elliptic capacity
of H in the reference domain. Its spatial energy bounds that capacity from
above. (manuscript, `sec:g-rough-sec`).
Compact `J` includes the empty and singleton cases. -/
theorem ellipticCapacity_le_slice_gradient_energy
    {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (_hpN : p.val < (n : ℝ))
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (H : Set (PParabolic.Space n)) (hH : IsCompact H)
    (hHD : H ⊆ D.carrier) (J : Set ℝ) (_hJ : IsCompact J)
    (hJb : J ⊆ Ioi b)
    (φ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ (univ : Set ℝ) ∧
        ∀ z ∈ PParabolic.GeneralReference.continuation D b,
          (H ×ˢ J).indicator (fun _ => (1 : ℝ)) z ≤ f z}) :
    ∀ t ∈ J,
      ContDiff ℝ (∞ : ℕ∞ω) (fun x : PParabolic.Space n => φ.val (x,t)) ∧
      HasCompactSupport (fun x : PParabolic.Space n => φ.val (x,t)) ∧
      tsupport (fun x : PParabolic.Space n => φ.val (x,t)) ⊆ D.carrier ∧
      (∀ x ∈ H, 1 ≤ φ.val (x,t)) ∧
      PParabolic.GeneralReference.ellipticCapacity p hp D.carrier
          D.geometry.1 H hH hHD ≤
        ∫⁻ x in D.carrier,
          ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
            (fun y : PParabolic.Space n => φ.val (y,t)) x‖ ^ p.val := by
  classical
  intro t ht
  rcases φ.property with ⟨hφsmooth, hφcompact, hφsupport, hφobstacle⟩
  let slice : PParabolic.Space n → ℝ := fun x => φ.val (x,t)
  have hslice_smooth : ContDiff ℝ (∞ : ℕ∞ω) slice := by
    exact hφsmooth.comp (contDiff_id.prodMk contDiff_const)
  let S : Set (PParabolic.Space n) := Prod.fst '' tsupport φ.val
  have hScompact : IsCompact S := hφcompact.isCompact.image continuous_fst
  have hslice_support_in_S : tsupport slice ⊆ S := by
    intro x hx
    have hx' := tsupport_comp_subset_preimage
      (f := fun x : PParabolic.Space n => (x,t)) φ.val (by fun_prop) hx
    exact ⟨(x,t), hx', rfl⟩
  have hslice_compact : HasCompactSupport slice :=
    HasCompactSupport.of_support_subset_isCompact hScompact (by
      intro x hx
      exact hslice_support_in_S (subset_tsupport _ hx))
  have hslice_support : tsupport slice ⊆ D.carrier := by
    intro x hx
    have hx' := tsupport_comp_subset_preimage
      (f := fun x : PParabolic.Space n => (x,t)) φ.val (by fun_prop) hx
    exact (hφsupport hx').1
  have hslice_obstacle : ∀ x ∈ H, 1 ≤ slice x := by
    intro x hx
    have hmem : (x,t) ∈ H ×ˢ J := ⟨hx, ht⟩
    have hz : (x,t) ∈ PParabolic.GeneralReference.continuation D b :=
      ⟨hHD hx, hJb ht⟩
    have hle := hφobstacle (x,t) hz
    simpa [slice, Set.indicator_of_mem hmem] using hle
  have hslice_elliptic :
      (∫⁻ x in D.carrier,
        ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient slice x‖ ^ p.val) ≥
        PParabolic.GeneralReference.ellipticCapacity p hp D.carrier
          D.geometry.1 H hH hHD := by
    let competitor : {f : PParabolic.Space n → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ∧ ∀ x ∈ H, 1 ≤ f x} :=
      ⟨slice, hslice_smooth, hslice_compact, hslice_support, hslice_obstacle⟩
    unfold PParabolic.GeneralReference.ellipticCapacity
    exact iInf_le _ competitor
  refine ⟨hslice_smooth, hslice_compact, hslice_support, hslice_obstacle, ?_⟩
  simpa [slice] using hslice_elliptic

private theorem mul_ellipticCapacity_le_variationalCapacity_product
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpN : p.val < (n : ℝ))
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (H : Set (PParabolic.Space n)) (hH : IsCompact H)
    (hHD : H ⊆ D.carrier) (J : Set ℝ) (hJ : IsCompact J)
    (hJb : J ⊆ Ioi b) :
    volume J * PParabolic.GeneralReference.ellipticCapacity p hp D.carrier
        D.geometry.1 H hH hHD ≤
      PParabolic.GeneralReference.variationalCapacity p hp D b (H ×ˢ J)
        (hH.prod hJ) (by
          rintro ⟨x, t⟩ ⟨hx, ht⟩
          exact ⟨hHD hx, hJb ht⟩) := by
  classical
  let EC := PParabolic.GeneralReference.ellipticCapacity p hp D.carrier
    D.geometry.1 H hH hHD
  unfold PParabolic.GeneralReference.variationalCapacity
  apply le_iInf
  intro φ
  let energy : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      φ.val z‖ ^ p.val
  have hgrad_cont :
      Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) := by
    change Continuous (fun z => PParabolic.HilbertVec.ofVec
      (fun i : Fin n =>
        (fderiv ℝ φ.val z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
    apply (PParabolic.HilbertVec.ofVecL n).continuous.comp
    exact continuous_pi fun i =>
      (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have henergy_meas : Measurable energy := by
    dsimp [energy]
    fun_prop
  have henergy_restrict :
      AEMeasurable energy
        ((volume.prod volume).restrict (D.carrier ×ˢ J)) :=
    henergy_meas.aemeasurable.mono_measure Measure.restrict_le_self
  have hTonelli :
      (∫⁻ z in D.carrier ×ˢ J, energy z ∂volume) =
        ∫⁻ t in J, ∫⁻ x in D.carrier, energy (x, t) ∂volume ∂volume := by
    change (∫⁻ z in D.carrier ×ˢ J, energy z ∂(volume.prod volume)) = _
    exact MeasureTheory.setLIntegral_prod_symm energy henergy_restrict
  have hslice_lower : ∀ t ∈ J,
      EC ≤ ∫⁻ x in D.carrier, energy (x, t) ∂volume := by
    intro t ht
    obtain ⟨hφsmooth, hφcompact, hφsupport, hobstacle⟩ := φ.property
    have hslice := ellipticCapacity_le_slice_gradient_energy hn p hp hpN D b
      H hH hHD J hJ hJb φ t ht
    have hgrad_eq (x : PParabolic.Space n) :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x, t) =
          PParabolic.FunctionSpaces.smoothSpatialGradient
            (fun y : PParabolic.Space n => φ.val (y, t)) x := by
      apply PiLp.ext
      intro i
      change (fderiv ℝ φ.val (x, t))
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
        (fderiv ℝ (fun y : PParabolic.Space n => φ.val (y, t)) x)
          (PParabolic.FunctionSpaces.Internal.basisVec i)
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
        (hφsmooth.differentiable (by norm_num)) x t
        (PParabolic.FunctionSpaces.Internal.basisVec i)).symm
    have hcapacity := hslice.2.2.2.2
    have hintegral :
        (∫⁻ x in D.carrier,
          ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient
            (fun y : PParabolic.Space n => φ.val (y, t)) x‖ ^ p.val) =
          ∫⁻ x in D.carrier, energy (x, t) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards with x
      simp [energy, hgrad_eq x]
    simpa [EC] using hcapacity.trans_eq hintegral
  have hiterated :
      volume J * EC ≤
        ∫⁻ t in J, ∫⁻ x in D.carrier, energy (x, t) ∂volume ∂volume := by
    calc
      volume J * EC = ∫⁻ t in J, EC ∂volume := by
        simp [mul_comm]
      _ ≤ ∫⁻ t in J, ∫⁻ x in D.carrier, energy (x, t) ∂volume ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
        exact hslice_lower t ht
  have hspace :
      volume J * EC ≤ ∫⁻ z in D.carrier ×ˢ J, energy z ∂volume := by
    rw [hTonelli]
    exact hiterated
  have hsubset : D.carrier ×ˢ J ⊆ PParabolic.GeneralReference.continuation D b := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, hJb ht⟩
  have hspace_cont :
      volume J * EC ≤ ∫⁻ z in PParabolic.GeneralReference.continuation D b,
        energy z ∂volume :=
    hspace.trans (lintegral_mono_set hsubset)
  exact hspace_cont.trans (le_add_right (le_refl _))

/-- (manuscript, `sec:g-rough-sec`):
Fix `n` and `p` with `2 ≤ n`, `2 < p.val`, and `p.val < (n: ℝ)`. There is a
constant `c > 0` such that for every reference cylinder `Q`, compact set
`H ⊆ Q.domain.carrier`, and interval `Icc s t ⊆ Ioo Q.bottom Q.top`, the
parabolic capacity of the unit-height datum with compact set `H ×ˢ Icc s t` is
at least `ENNReal.ofReal c * volume (Icc s t)` times the elliptic capacity of
`H` in `Q.domain.carrier`. -/
theorem exists_mul_ellipticCapacity_le_parabolicCapacity_product_unitHeight
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpN : p.val < (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Q : PParabolic.GeneralReference.ReferenceCylinder n)
      (H : Set (PParabolic.Space n)) (hH : IsCompact H)
      (hHQ : H ⊆ Q.domain.carrier) (s t : ℝ)
      (hJ : Icc s t ⊆ Ioo Q.bottom Q.top),
      let d : PParabolic.GeneralReference.CapacityDatum n :=
        { Q with
          height := 1
          height_pos := by norm_num
          compactSet := H ×ˢ Icc s t
          isCompact := hH.prod isCompact_Icc
          subset := fun _ hz => ⟨hHQ hz.1, hJ hz.2⟩ }
      ENNReal.ofReal c * volume (Icc s t) *
          PParabolic.GeneralReference.ellipticCapacity p hp Q.domain.carrier
            Q.domain.geometry.1 H hH hHQ ≤
        PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d := by
  obtain ⟨C, hC, hcomparison⟩ :=
    PParabolic.GeneralReference.exists_variationalCapacity_le_mul_parabolicCapacity_unitHeight
      hn p hp
  have hCpos : 0 < C := lt_trans zero_lt_one hC
  have hpW : PParabolic.IsWienerExponent n p := Or.inr hp
  refine ⟨1 / C, div_pos zero_lt_one hCpos, ?_⟩
  intro Q H hH hHQ s t hJ d
  let J : Set ℝ := Icc s t
  have hJcompact : IsCompact J := by
    simpa [J] using isCompact_Icc
  have hJbottom : J ⊆ Ioi Q.bottom := by
    intro τ hτ
    exact (hJ hτ).1
  have hVlower :
      volume J * PParabolic.GeneralReference.ellipticCapacity p hp
          Q.domain.carrier Q.domain.geometry.1 H hH hHQ ≤
        PParabolic.GeneralReference.variationalCapacity p hp Q.domain Q.bottom
          (H ×ˢ J) (hH.prod hJcompact) (by
            rintro ⟨x, τ⟩ ⟨hx, hτ⟩
            exact ⟨hHQ hx, hJbottom hτ⟩) :=
    mul_ellipticCapacity_le_variationalCapacity_product hn p hp hpN Q.domain Q.bottom
      H hH hHQ J hJcompact hJbottom
  have hdheight : d.height = 1 := rfl
  have hVupper := hcomparison d hdheight
  have hVupper_product :
      PParabolic.GeneralReference.variationalCapacity p hp Q.domain Q.bottom
          (H ×ˢ J) (hH.prod hJcompact) (by
            rintro ⟨x, τ⟩ ⟨hx, hτ⟩
            exact ⟨hHQ hx, hJbottom hτ⟩) ≤
        ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity
          hn p hpW d := by
    simpa [d, J] using hVupper
  have htarget :
      ENNReal.ofReal (1 / C) * (volume J *
          PParabolic.GeneralReference.ellipticCapacity p hp Q.domain.carrier
            Q.domain.geometry.1 H hH hHQ) ≤
        PParabolic.GeneralReference.parabolicCapacity hn p hpW d := by
    calc
      _ ≤ ENNReal.ofReal (1 / C) *
          (ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity
            hn p hpW d) := by
        apply mul_le_mul_right
        exact hVlower.trans hVupper_product
      _ = PParabolic.GeneralReference.parabolicCapacity hn p hpW d := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by norm_num) hCpos.le)]
        have hcancel : (1 / C) * C = 1 := by
          field_simp [ne_of_gt hCpos]
        rw [hcancel, ENNReal.ofReal_one, one_mul]
  simpa [J, mul_assoc] using htarget

end PParabolic.GeneralReference

