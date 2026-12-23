/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Reference

/-! The reference domain, cylinder and condenser under the change of variables. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set
open scoped ContDiff

namespace PParabolic.Coefficient

open Equation.LocalEnergy.Scaling
  (affineSpace affineSpaceHomeomorph affineSpaceTime affineSpaceTimeHomeomorph)
open Equation.Internal.LocalEnergy.Scaling (affine_cylinder_preimage)

variable {n : ℕ}

/-- Positive spatial affine charts preserve smooth reference boundaries. -/
theorem HasSmoothBoundary.affinePreimage {D : Set (Space n)}
    (hD : HasSmoothBoundary D) (x₀ : Space n) {r : ℝ} (hr : 0 < r) :
    HasSmoothBoundary (affineSpace x₀ r ⁻¹' D) := by
  let e := affineSpaceHomeomorph x₀ hr
  intro x hx
  have hex : e x ∈ frontier D :=
    show x ∈ e ⁻¹' frontier D from (e.preimage_frontier D).symm ▸ hx
  obtain ⟨V, g, hV, hxV, hg, hgx, hg', hDV⟩ := hD (e x) hex
  have hpre := hV.preimage e.continuous
  let X := affineSpace x₀ r
  let L : Space n →L[ℝ] Space n := r • ContinuousLinearMap.id ℝ (Space n)
  have hX : ContDiff ℝ ∞ X := contDiff_const.add (contDiff_id.const_smul r)
  have hXd : HasFDerivAt X L x := ((hasFDerivAt_id x).const_smul r).const_add x₀
  have hgd : HasFDerivAt g (fderiv ℝ g (X x)) (X x) :=
    ((hg.differentiableOn (by simp) _ hxV).differentiableAt
      (hV.mem_nhds hxV)).hasFDerivAt
  refine ⟨e ⁻¹' V, g ∘ X, hpre, hxV, hg.comp hX.contDiffOn (fun _ hz => hz), hgx, ?_, ?_⟩
  · rw [fderivWithin_of_isOpen hpre hxV, (hgd.comp x hXd).fderiv]
    intro hzero
    apply hg'
    rw [fderivWithin_of_isOpen hV hxV]
    ext y
    have h := DFunLike.congr_fun hzero (r⁻¹ • y)
    change (fderiv ℝ g (X x)) y = 0
    simpa [L, smul_smul, hr.ne'] using h
  · exact congrArg (fun S : Set (Space n) => X ⁻¹' S) hDV

/-- Pull back the smooth spatial base by `y ↦ x₀ + r • y`. -/
def ReferenceDomain.affinePreimage (D : ReferenceDomain n) (x₀ : Space n) {r : ℝ}
    (hr : 0 < r) : ReferenceDomain n := by
  let e := affineSpaceHomeomorph x₀ hr
  refine ⟨affineSpace x₀ r ⁻¹' D.carrier, D.isOpen.preimage e.continuous,
    e.isConnected_preimage.mpr D.isConnected, ?_, D.smooth.affinePreimage x₀ hr⟩
  exact (e.isCompact_preimage.mpr D.isBounded.isCompact_closure).isBounded.subset
    (preimage_mono subset_closure)

/-- Pull back the finite open cylinder by the same positive spatial and temporal chart. -/
def ReferenceCylinder.affinePreimage (Q : ReferenceCylinder n) (z₀ : Space n × ℝ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : ReferenceCylinder n where
  domain := Q.domain.affinePreimage z₀.1 hr
  bottom := (Q.bottom - z₀.2) / s
  top := (Q.top - z₀.2) / s
  bottom_lt_top := (div_lt_div_iff_of_pos_right hs).2 (sub_lt_sub_right Q.bottom_lt_top z₀.2)

/-- The normalized finite cylinder is exactly the preimage of the physical cylinder. -/
theorem ReferenceCylinder.cylinder_affinePreimage (Q : ReferenceCylinder n) (z₀ : Space n × ℝ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    cylinder (Q.affinePreimage z₀ hr hs) =
      affineSpaceTime z₀.1 z₀.2 r s ⁻¹' cylinder Q :=
  (affine_cylinder_preimage z₀.1 z₀.2 hs Q.domain.carrier Q.bottom Q.top).symm

/-- The normalized continuation ray uses the same spatial and temporal pullback. -/
theorem ReferenceCylinder.continuation_affinePreimage (Q : ReferenceCylinder n)
    (z₀ : Space n × ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    continuation (Q.affinePreimage z₀ hr hs).domain (Q.affinePreimage z₀ hr hs).bottom =
      affineSpaceTime z₀.1 z₀.2 r s ⁻¹' continuation Q.domain Q.bottom := by
  ext z
  change
    (affineSpace z₀.1 r z.1 ∈ Q.domain.carrier ∧ (Q.bottom - z₀.2) / s < z.2) ↔
      (affineSpace z₀.1 r z.1 ∈ Q.domain.carrier ∧ Q.bottom < z₀.2 + s * z.2)
  rw [div_lt_iff₀ hs, sub_lt_iff_lt_add, mul_comm z.2 s, add_comm (s * z.2) z₀.2]

/-- Pull back the compact obstacle and its finite cylinder, and divide its height by `q`. -/
def CapacityDatum.affinePreimage (d : CapacityDatum n) (z₀ : Space n × ℝ)
    {r q s : ℝ} (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) : CapacityDatum n where
  toReferenceCylinder := d.toReferenceCylinder.affinePreimage z₀ hr hs
  height := d.height / q
  compactSet := affineSpaceTime z₀.1 z₀.2 r s ⁻¹' d.compactSet
  height_pos := div_pos d.height_pos hq
  isCompact := (affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs).isCompact_preimage.mpr d.isCompact
  subset := by
    rw [d.toReferenceCylinder.cylinder_affinePreimage z₀ hr hs]
    exact preimage_mono d.subset

end PParabolic.Coefficient
