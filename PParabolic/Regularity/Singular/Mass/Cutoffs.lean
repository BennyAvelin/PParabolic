/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Annular.Cutoffs
public import PParabolic.Equation.Scaling.Geometry
import Mathlib.Tactic.Positivity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Structural cutoff pair and exact gradient localization for singular mass estimates. -/

public section
open Wiener Wiener.LocalEnergy MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.LocalEnergy.Singular

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_unit_mass_cutoffs (n : ℕ) :
    ∃ (χ η : PParabolic.Space n → ℝ) (K : ℝ), 0 < K ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ PParabolic.euclideanBall 4 ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ᶠ x in 𝓝ˢ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 7 / 2}, χ x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ K) ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x | (3 : ℝ) < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9 / 2} ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ᶠ x in 𝓝ˢ {x : PParabolic.Space n | (7 / 2 : ℝ) ≤ PParabolic.spatialLength x ∧
        PParabolic.spatialLength x ≤ 4}, η x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ K) := by
  have hlen := PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n
  have hcompact : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 7 / 2} :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_Iic.preimage hlen)
      ((PParabolic.Analysis.isBounded_euclideanBall (n := n) 4).subset (fun x hx => by
        change PParabolic.spatialLength x < 4
        linarith only [show PParabolic.spatialLength x ≤ (7 / 2 : ℝ) from hx]))
  have hcompactA : IsCompact {x : PParabolic.Space n | (7 / 2 : ℝ) ≤ PParabolic.spatialLength x ∧
      PParabolic.spatialLength x ≤ 4} :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_Icc.preimage hlen)
      ((PParabolic.Analysis.isBounded_euclideanBall (n := n) 5).subset (fun x hx => by
        change PParabolic.spatialLength x < 5
        linarith only [hx.2]))
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcompact
    (PParabolic.Analysis.isOpen_euclideanBall 4) (fun x hx => by
      change PParabolic.spatialLength x < 4
      linarith only [show PParabolic.spatialLength x ≤ (7 / 2 : ℝ) from hx])
  obtain ⟨η,hη,hcη,hsη,hη01,hη1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (U := {x : PParabolic.Space n | (3 : ℝ) < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9 / 2}) hcompactA
    (isOpen_Ioo.preimage hlen) (fun x hx => by
      constructor <;> linarith only [hx.1,hx.2])
  obtain ⟨Kχ,hKχ⟩ := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hχ.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcχ).norm
  obtain ⟨Kη,hKη⟩ := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hη.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcη).norm
  have hKχ0 : 0 ≤ Kχ := (norm_nonneg _).trans (hKχ (mem_range_self 0))
  have hKη0 : 0 ≤ Kη := (norm_nonneg _).trans (hKη (mem_range_self 0))
  refine ⟨χ,η,Kχ+Kη+1,by linarith only [hKχ0,hKη0],hχ,hcχ,hsχ,hχ01,hχ1,
    ?_,hη,hcη,hsη,hη01,hη1,?_⟩
  · intro x
    exact (hKχ (mem_range_self x)).trans (by linarith only [hKη0])
  · intro x
    exact (hKη (mem_range_self x)).trans (by linarith only [hKχ0])

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_comp_dilation {n : ℕ} (R : ℝ)
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (R⁻¹ • y)) x =
      R⁻¹ • PParabolic.FunctionSpaces.smoothSpatialGradient φ (R⁻¹ • x) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹
  have hf := ((hφ.differentiable (by norm_num)) (R⁻¹ • x)).hasFDerivAt.comp x hi
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => φ (R⁻¹ • y)) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
    R⁻¹ * fderiv ℝ φ (R⁻¹ • x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [show fderiv ℝ (fun y => φ (R⁻¹ • y)) x =
    (fderiv ℝ φ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) from hf.fderiv]
  change fderiv ℝ φ _ (R⁻¹ • PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [map_smul, smul_eq_mul]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_eq_zero_of_eventually_const {n : ℕ}
    {φ : PParabolic.Space n → ℝ} {x : PParabolic.Space n} {c : ℝ}
    (he : φ =ᶠ[𝓝 x] fun _ => c) : PParabolic.FunctionSpaces.smoothSpatialGradient φ x = 0 := by
  have hd : fderiv ℝ φ x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
  apply PiLp.ext
  intro i
  change fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [hd, zero_apply]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_cutoffs (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 0 < R →
      ∃ χ η : PParabolic.Space n → ℝ,
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ PParabolic.euclideanBall (4*R) ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x, PParabolic.spatialLength x ≤ 7*R/2 → χ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ K/R) ∧
        (∀ x, PParabolic.FunctionSpaces.smoothSpatialGradient χ x ≠ 0 →
          7*R/2 < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 4*R) ∧
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2} ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 7*R/2 ≤ PParabolic.spatialLength x → PParabolic.spatialLength x ≤ 4*R → η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ K/R) := by
  obtain ⟨χ,η,K,hK,hχ,hcχ,hsχ,hχ01,hχ1,hgχ,hη,hcη,hsη,hη01,hη1,hgη⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_unit_mass_cutoffs n
  refine ⟨K,hK,?_⟩
  intro R hR
  let e := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph (0 : PParabolic.Space n) hR).symm
  have he (x : PParabolic.Space n) : e x = R⁻¹ • x := by
    simp only [e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph_symm_apply, sub_zero]
  have hlen (x : PParabolic.Space n) : PParabolic.spatialLength (e x) = PParabolic.spatialLength x / R := by
    rw [he, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
    change ‖PParabolic.HilbertVec.ofVecL n (R⁻¹ • x)‖ = _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [div_eq_mul_inv, mul_comm]
    rfl
  have hgrad (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : PParabolic.Space n) :
      PParabolic.FunctionSpaces.smoothSpatialGradient (φ ∘ e) x = R⁻¹ • PParabolic.FunctionSpaces.smoothSpatialGradient φ (e x) := by
    have hefun : (e : PParabolic.Space n → PParabolic.Space n) = fun x => R⁻¹ • x := funext he
    rw [hefun]
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_comp_dilation R hφ x
  have hdiff : ContDiff ℝ ∞ (e : PParabolic.Space n → PParabolic.Space n) := by
    have hefun : (e : PParabolic.Space n → PParabolic.Space n) = fun x => R⁻¹ • x := funext he
    rw [hefun]
    fun_prop
  have hbound (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hg : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ K) (x : PParabolic.Space n) :
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient (φ ∘ e) x‖ ≤ K/R := by
    rw [hgrad φ hφ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      R⁻¹ * ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ (e x)‖ ≤ R⁻¹ * K :=
        mul_le_mul_of_nonneg_left (hg (e x)) (inv_nonneg.mpr hR.le)
      _ = K/R := by rw [div_eq_mul_inv, mul_comm]
  refine ⟨χ ∘ e,η ∘ e,hχ.comp hdiff,hcχ.comp_homeomorph e,?_,
    fun x => hχ01 (e x),?_,hbound χ hχ hgχ,?_,hη.comp hdiff,
    hcη.comp_homeomorph e,?_,fun x => hη01 (e x),?_,hbound η hη hgη⟩
  · rw [tsupport_comp_eq_preimage]
    intro x hx
    have hh := hsχ hx
    change PParabolic.spatialLength (e x) < 4 at hh
    rw [hlen, div_lt_iff₀ hR] at hh
    exact hh
  · intro x hx
    apply hχ1.self_of_nhdsSet
    change PParabolic.spatialLength (e x) ≤ 7/2
    rw [hlen, div_le_iff₀ hR]
    linarith only [hx]
  · intro x hne
    have hne' : PParabolic.FunctionSpaces.smoothSpatialGradient χ (e x) ≠ 0 := by
      intro hz
      apply hne
      rw [hgrad χ hχ, hz, smul_zero]
    constructor
    · by_contra hle
      apply hne'
      apply PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_eq_zero_of_eventually_const
      apply eventually_nhdsSet_iff_forall.mp hχ1
      change PParabolic.spatialLength (e x) ≤ 7/2
      rw [hlen, div_le_iff₀ hR]
      linarith only [not_lt.mp hle]
    · have hs : e x ∈ tsupport χ := by
        by_contra hout
        apply hne'
        apply PiLp.ext
        intro i
        change fderiv ℝ χ (e x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
        exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i))
          (fun hm => hout (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) hm))
      have hh := hsχ hs
      change PParabolic.spatialLength (e x) < 4 at hh
      rw [hlen, div_lt_iff₀ hR] at hh
      exact hh
  · rw [tsupport_comp_eq_preimage]
    intro x hx
    have hh := hsη hx
    change 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2
    change (3 : ℝ) < PParabolic.spatialLength (e x) ∧ PParabolic.spatialLength (e x) < 9/2 at hh
    rw [hlen] at hh
    have hlo := (lt_div_iff₀ hR).mp hh.1
    have hhi := (div_lt_iff₀ hR).mp hh.2
    constructor <;> linarith only [hlo,hhi]
  · intro x hlo hhi
    apply hη1.self_of_nhdsSet
    change (7/2 : ℝ) ≤ PParabolic.spatialLength (e x) ∧ PParabolic.spatialLength (e x) ≤ 4
    rw [hlen, le_div_iff₀ hR, div_le_iff₀ hR]
    constructor <;> linarith only [hlo,hhi]

end Wiener.LocalEnergy.Singular
