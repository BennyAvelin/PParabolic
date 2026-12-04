/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
import PParabolic.Regularity.Continuity.CutoffTransportEstimate
import PParabolic.Regularity.Continuity.BackwardTruncationCutoffs
import PParabolic.Regularity.Moser.Cutoff.Measures
import PParabolic.Equation.Weak.Basic.Restriction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory
open Wiener.LocalEnergy
open Wiener.LocalEnergy.Weak
open scoped NNReal
namespace Wiener.Resolutivity.Regularity

private theorem dr810_positive_reaction_to_homogeneous {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
    (hR : 0 < R) (hab : a < b) (hδ : 0 < δ) (hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b), 0 ≤ v z)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z))
        ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) := by
  have h := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_step1 p hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource
  intro φ hφ
  exact (h φ hφ).2.2.1

private theorem dr810_DR89_first_cutoff_application {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (hn : 1 ≤ n) (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
    (hR : 0 < R) (hab : a < b) (hδ : 0 < δ) (hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b), 0 ≤ v z)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b))
    (k : ℝ) (hk : 0 < k) (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0)
    (hζ : LipschitzWith L ζ) (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζsupport : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R})
    (hζbottom : ∀ x, ζ (x,a) = 0) :
    ∃ C : ℝ, 0 < C ∧
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
      let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
      let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
        fun z => if v z < k then -G z else 0
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
          (volume.restrict (Ioo a b)) +
        ENNReal.ofReal δ *
          (∫⁻ z, ENNReal.ofReal (ζ z^2 * ‖GW z‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
        ENNReal.ofReal C *
          (∫⁻ z, ENNReal.ofReal
            (δ * W z^p.val * ζ z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
             W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨C,hC,hparent⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_parent p hp2
  refine ⟨C,hC,?_⟩
  have h := hparent n hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource
    k hk ζ L hζ hζ01 hζsupport hζbottom
  exact h.2

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_lower_truncation_product_carrier {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (k : ℝ)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U
      (fun z => max (k-V z) 0)
      (fun z => if V z < k then -G z else 0))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hcD : IsCompact (closure D))
    {s t : ℝ} (hst : s < t)
    (hclosed : closure D ×ˢ Icc s t ⊆ U)
    (η : PParabolic.Space n × ℝ → ℝ) (hηC1 : ContDiff ℝ 1 η)
    (hcη : HasCompactSupport η)
    (hsη : ∀ τ ∈ Ioo s t, tsupport (fun x => η (x,τ)) ⊆ D) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t
      (fun z => η z * max (k-V z) 0)
      (fun z => η z • (if V z < k then -G z else 0) +
        max (k-V z) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z) ∧
    ∀ᵐ τ ∂volume.restrict (Ioo s t),
      ∃ f : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => η (x,τ) * max (k-V (x,τ)) 0) =ᵐ[volume.restrict D] f.toFun ∧
        (fun x => η (x,τ) • (if V (x,τ) < k then -G (x,τ) else 0) +
            max (k-V (x,τ)) 0 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η (x,τ)) =ᵐ[
              volume.restrict D] (fun x => PParabolic.HilbertVec.ofVec (f.grad x)) := by
  have hbD : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hE := hraw.2.2 D hD hcD s t hst hclosed
  have hprod := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.mul_compact_C1 (hu := hE) hD hbD hηC1 hcη hsη)
  have hzero : ∀ x τ, η (x,τ) = 0 →
      η (x,τ) * max (k-V (x,τ)) 0 = 0 := by
    intro x τ hz
    rw [hz]
    ring
  exact ⟨hprod, (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.zeroTrace_slices_of_cutoff_support (hE := hprod)
    hD hbD η hcη hsη hzero)⟩

private theorem dr810_cutoff_rhs_density_bound {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (j : ℕ) (k Cgrad Ctime δ : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (ζ : PParabolic.Space n × ℝ → ℝ)
    (A Q : Set (PParabolic.Space n × ℝ)) (z : PParabolic.Space n × ℝ)
    (hδ : 0 < δ) (hk : k ≤ 1) (hCgrad : 0 ≤ Cgrad) (hCtime : 0 ≤ Ctime)
    (hA : A = Q ∩ {z | V z < k}) (hzQ : z ∈ Q) (hV : 0 ≤ V z)
    (hζrange : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hgrad : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cgrad * (2:ℝ)^j)
    (htime : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Ctime * (2:ℝ)^j) :
    δ * (max (k-V z) 0)^p.val * ζ z^(2-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
      (max (k-V z) 0)^2 * ζ z *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
      δ * (Cgrad * (2:ℝ)^j)^p.val + Ctime * (2:ℝ)^j := by
  let W : ℝ := max (k-V z) 0
  have hWnonneg : 0 ≤ W := le_max_right _ _
  have hWle : W ≤ 1 := by
    dsimp [W]
    apply max_le
    · exact (sub_le_self _ hV).trans hk
    · norm_num
  have hWpow : W^p.val ≤ 1 := Real.rpow_le_one hWnonneg hWle p.pos.le
  have hζpow : ζ z^(2-p.val) ≤ 1 :=
    Real.rpow_le_one (hζrange z).1 (hζrange z).2 (by linarith)
  have hgradpow : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤
      (Cgrad*(2:ℝ)^j)^p.val :=
    Real.rpow_le_rpow (norm_nonneg _) hgrad p.pos.le
  have hgradpowNonneg : 0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hcoef : W^p.val * ζ z^(2-p.val) ≤ 1 := by
    calc
      _ ≤ 1 * ζ z^(2-p.val) :=
        mul_le_mul_of_nonneg_right hWpow (Real.rpow_nonneg (hζrange z).1 _)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hζpow (by norm_num)
      _ = 1 := by norm_num
  have hgradterm :
      δ * W^p.val * ζ z^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤
        δ * (Cgrad*(2:ℝ)^j)^p.val := by
    calc
      _ = δ * ((W^p.val * ζ z^(2-p.val)) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val) := by ring
      _ ≤ δ * (1 * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcoef hgradpowNonneg) hδ.le
      _ ≤ δ * (1 * (Cgrad*(2:ℝ)^j)^p.val) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgradpow (by norm_num)) hδ.le
      _ = δ * (Cgrad*(2:ℝ)^j)^p.val := by ring
  have hWsq : W^2 ≤ 1 := by
    calc
      W^2 = W * W := by ring
      _ ≤ 1 * 1 := mul_le_mul hWle hWle hWnonneg (by norm_num)
      _ = 1 := by norm_num
  have htimeTerm :
      W^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Ctime*(2:ℝ)^j := by
    calc
      _ = (W^2 * ζ z) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := by ring
      _ ≤ (1 * 1) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := by
        calc
          _ ≤ (1 * ζ z) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hWsq (hζrange z).1) (abs_nonneg _)
          _ ≤ (1 * 1) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hζrange z).2 (by norm_num))
              (abs_nonneg _)
      _ ≤ (1 * 1) * (Ctime*(2:ℝ)^j) :=
        mul_le_mul_of_nonneg_left htime (by norm_num)
      _ = Ctime*(2:ℝ)^j := by ring
  by_cases hzA : z ∈ A
  · exact add_le_add hgradterm htimeTerm
  · have hnot : ¬ V z < k := by
      intro hlt
      exact hzA (hA ▸ ⟨hzQ,hlt⟩)
    have hWzero : W = 0 := by
      dsimp [W]
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hnot))
    have hleft : δ * W^p.val * ζ z^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
        W^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| = 0 := by
      rw [hWzero]
      simp [p.pos.ne']
    rw [hleft]
    have hgradR : 0 ≤ (Cgrad*(2:ℝ)^j)^p.val :=
      Real.rpow_nonneg (mul_nonneg hCgrad (by positivity)) _
    exact add_nonneg (mul_nonneg hδ.le hgradR)
      (mul_nonneg hCtime (by positivity))


theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_source_cylinder_measure_identity {n : ℕ}
    (D : Set (PParabolic.Space n)) (a b : ℝ) (A : Set (PParabolic.Space n × ℝ))
    (hA : NullMeasurableSet A (volume.restrict (PParabolic.spaceTimeCylinder D a b)))
    (hAQ : A ⊆ PParabolic.spaceTimeCylinder D a b) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b A = volume A := by
  rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
  rw [Measure.restrict_apply₀ hA]
  congr 1
  exact Set.inter_eq_left.mpr hAQ


private theorem dr810_integrated_cutoff_error_bound {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (j : ℕ) (k Cgrad Ctime δ : ℝ)
    (V ζ : PParabolic.Space n × ℝ → ℝ) (A Q : Set (PParabolic.Space n × ℝ)) (D : Set (PParabolic.Space n))
    (a b : ℝ) (hD : IsOpen D) (hδ : 0 < δ) (hk : k ≤ 1)
    (hCgrad : 0 ≤ Cgrad) (hCtime : 0 ≤ Ctime)
    (hQ : Q = PParabolic.spaceTimeCylinder D a b)
    (hA : A = Q ∩ {z | V z < k})
    (hAnull : NullMeasurableSet A (volume.restrict Q))
    (hV : ∀ᵐ z ∂volume.restrict Q, 0 ≤ V z)
    (hζrange : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hgrad : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cgrad * (2:ℝ)^j)
    (htime : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Ctime * (2:ℝ)^j) :
    ∫⁻ z, ENNReal.ofReal
        (δ * (max (k-V z) 0)^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          (max (k-V z) 0)^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
      ENNReal.ofReal (δ * (Cgrad * (2:ℝ)^j)^p.val + Ctime * (2:ℝ)^j) *
        volume A := by
  have hQmeas : MeasurableSet Q := by
    rw [hQ]
    exact (hD.prod isOpen_Ioo).measurableSet
  have hAQ : A ⊆ Q := by
    rw [hA]
    exact Set.inter_subset_left
  have hμeq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict Q := by
    rw [hQ]
    exact PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D a b
  have hAμ : NullMeasurableSet A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    rw [hμeq]
    exact hAnull
  have hQmem : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, z ∈ Q := by
    rw [hμeq]
    exact ae_restrict_mem hQmeas
  have hpoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      ENNReal.ofReal
          (δ * (max (k-V z) 0)^p.val * ζ z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
            (max (k-V z) 0)^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ≤
        A.indicator (fun _ => ENNReal.ofReal
          (δ * (Cgrad * (2:ℝ)^j)^p.val + Ctime * (2:ℝ)^j)) z := by
    rw [hμeq]
    filter_upwards [hV, ae_restrict_mem hQmeas] with z hVz hzQ
    by_cases hzA : z ∈ A
    · rw [Set.indicator_of_mem hzA]
      have hbound := dr810_cutoff_rhs_density_bound p hp2 j k Cgrad Ctime δ
        V ζ A Q z hδ hk hCgrad hCtime hA hzQ hVz hζrange (hgrad z) (htime z)
      exact ENNReal.ofReal_le_ofReal hbound
    · have hnot : ¬ V z < k := by
        intro hlt
        exact hzA (by rw [hA]; exact ⟨hzQ,hlt⟩)
      have hW : max (k-V z) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hnot))
      simp [Set.indicator, hzA, hW, Real.zero_rpow p.pos.ne']
  calc
    _ ≤ ∫⁻ z, A.indicator (fun _ => ENNReal.ofReal
        (δ * (Cgrad * (2:ℝ)^j)^p.val + Ctime * (2:ℝ)^j)) z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (δ * (Cgrad * (2:ℝ)^j)^p.val + Ctime * (2:ℝ)^j) *
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b A := by
      rw [lintegral_indicator₀ hAμ]
      simp only [lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (δ * (Cgrad * (2:ℝ)^j)^p.val + Ctime * (2:ℝ)^j) *
        volume A := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_source_cylinder_measure_identity D a b A (by simpa [hQ] using hAnull)
        (by simpa [hQ] using hAQ)]



private theorem dr810_integrated_product_cutoff_gradient_bound {n : ℕ} (p : PParabolic.Exponent)
    (j : ℕ) (k Cgrad : ℝ) (V η : PParabolic.Space n × ℝ → ℝ)
    (A Q : Set (PParabolic.Space n × ℝ)) (D : Set (PParabolic.Space n)) (a b : ℝ)
    (hD : IsOpen D) (hQ : Q = PParabolic.spaceTimeCylinder D a b)
    (hk : k ≤ 1) (_hCgrad : 0 ≤ Cgrad)
    (hA : A = Q ∩ {z | V z < k})
    (hAnull : NullMeasurableSet A (volume.restrict Q))
    (hV : ∀ᵐ z ∂volume.restrict Q, 0 ≤ V z)
    (hgrad : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cgrad * (2:ℝ)^j) :
    ∫⁻ z, ENNReal.ofReal
        ((max (k-V z) 0)^p.val * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
      ENNReal.ofReal ((Cgrad * (2:ℝ)^j)^p.val) * volume A := by
  have hQmeas : MeasurableSet Q := by
    rw [hQ]
    exact (hD.prod isOpen_Ioo).measurableSet
  have hAQ : A ⊆ Q := by
    rw [hA]
    exact Set.inter_subset_left
  have hμeq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict Q := by
    rw [hQ]
    exact PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D a b
  have hAμ : NullMeasurableSet A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    rw [hμeq]
    exact hAnull
  have hpoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      ENNReal.ofReal
          ((max (k-V z) 0)^p.val * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val) ≤
        A.indicator (fun _ => ENNReal.ofReal ((Cgrad*(2:ℝ)^j)^p.val)) z := by
    rw [hμeq]
    filter_upwards [hV, ae_restrict_mem hQmeas] with z hVz hzQ
    by_cases hzA : z ∈ A
    · rw [Set.indicator_of_mem hzA]
      have hWnonneg : 0 ≤ max (k-V z) 0 := le_max_right _ _
      have hWle : max (k-V z) 0 ≤ 1 := by
        apply max_le
        · exact (sub_le_self _ hVz).trans hk
        · norm_num
      have hWpow : (max (k-V z) 0)^p.val ≤ 1 :=
        Real.rpow_le_one hWnonneg hWle p.pos.le
      have hgradPow : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val ≤
          (Cgrad*(2:ℝ)^j)^p.val :=
        Real.rpow_le_rpow (norm_nonneg _) (hgrad z) p.pos.le
      have hprod : (max (k-V z) 0)^p.val *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val ≤
          (Cgrad*(2:ℝ)^j)^p.val := by
        calc
          _ ≤ 1 * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val :=
            mul_le_mul_of_nonneg_right hWpow
              (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ 1 * (Cgrad*(2:ℝ)^j)^p.val :=
            mul_le_mul_of_nonneg_left hgradPow (by norm_num)
          _ = _ := by ring
      exact ENNReal.ofReal_le_ofReal hprod
    · have hnot : ¬ V z < k := by
        intro hlt
        exact hzA (by rw [hA]; exact ⟨hzQ,hlt⟩)
      have hW : max (k-V z) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hnot))
      rw [Set.indicator, if_neg hzA, hW]
      simp [Real.zero_rpow p.pos.ne']
  calc
    _ ≤ ∫⁻ z, A.indicator (fun _ => ENNReal.ofReal
        ((Cgrad*(2:ℝ)^j)^p.val)) z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b :=
      lintegral_mono_ae hpoint
    _ = ENNReal.ofReal ((Cgrad*(2:ℝ)^j)^p.val) *
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b A := by
      rw [lintegral_indicator₀ hAμ]
      simp only [lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal ((Cgrad*(2:ℝ)^j)^p.val) * volume A := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_source_cylinder_measure_identity D a b A
        (by simpa [hQ] using hAnull) (by simpa [hQ] using hAQ)]



private theorem dr810_raw_weak_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p V u G := by
  refine ⟨?_, ?_⟩
  · refine ⟨h.1.1.mono_measure (Measure.restrict_mono hVU le_rfl),
      h.1.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD hcD a b hab hDU
    exact h.1.2.2 D hD hcD a b hab (hDU.trans hVU)
  · intro φ hφ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
    have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hm => hy (φ.property.2.2 hm))
    have hzeroU (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val
        (fun hm => hy (ψ.property.2.2 hm))
    have hEq :
        (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume) =
          ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y ∂volume := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV,
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU]
    change 0 ≤ ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume
    rw [hEq]
    exact h.2 ψ fun y => hφ y

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_raw_energy_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hcD a b hab hDU
  exact h.2.2 D hD hcD a b hab (hDU.trans hVU)

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_positive_reaction_restrict_open {n : ℕ} (p : PParabolic.Exponent)
    (δ c : ℝ) {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-u z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*u z*(φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂volume.restrict U) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-u z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*u z*(φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂volume.restrict V := by
  intro φ hφ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
  have hnotV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) : y ∉ tsupport (φ : PParabolic.Space n × ℝ → ℝ) :=
    fun hm => hy (φ.property.2.2 hm)
  have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
      -u y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) y +
        δ*inner ℝ (PParabolic.Equation.pFlux p (G y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) y) -
        c*u y*(φ : PParabolic.Space n × ℝ → ℝ) y = 0 := by
    have ht := fderiv_of_notMem_tsupport ℝ (hnotV y hy)
    have hv : (φ : PParabolic.Space n × ℝ → ℝ) y = 0 :=
      image_eq_zero_of_notMem_tsupport (hnotV y hy)
    have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) y = 0 := by
      simp [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, ht]
    have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) y = 0 := by
      apply PiLp.ext
      intro i
      simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, ht, zero_apply,
        PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
    simp [htime, hgrad, hv]
  have hzeroU (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
      -u y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) y +
        δ*inner ℝ (PParabolic.Equation.pFlux p (G y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) y) -
        c*u y*(ψ : PParabolic.Space n × ℝ → ℝ) y = 0 := by
    have hm : y ∉ tsupport (ψ : PParabolic.Space n × ℝ → ℝ) :=
      fun hm => hy (ψ.property.2.2 hm)
    have ht := fderiv_of_notMem_tsupport ℝ hm
    have hv : (ψ : PParabolic.Space n × ℝ → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport hm
    have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) y = 0 := by
      simp [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, ht]
    have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) y = 0 := by
      apply PiLp.ext
      intro i
      simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, ht, zero_apply,
        PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
    simp [htime, hgrad, hv]
  have hEq :
      (∫ z in V,
        (-u z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*u z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume) =
      ∫ z in U,
        (-u z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z) -
          c*u z*(ψ : PParabolic.Space n × ℝ → ℝ) z) ∂volume := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU]
  change 0 ≤ ∫ z in V,
    (-u z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
      δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
      c*u z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume
  rw [hEq]
  exact hsource ψ (fun z => hφ z)



private theorem dr810_rpow_scaled_nat (p : PParabolic.Exponent) (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (C*(2:ℝ)^j)^p.val = C^p.val*(2:ℝ)^(p.val*(j:ℝ)) := by
  rw [Real.mul_rpow hC (by positivity)]
  congr 1
  calc
    ((2:ℝ)^j)^p.val = (2:ℝ)^((j:ℝ)*p.val) := by
      rw [← Real.rpow_natCast (2:ℝ) j]
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    _ = (2:ℝ)^(p.val*(j:ℝ)) := by congr 1; ring

private theorem dr810_two_pow_nat_le_rpow (p : PParabolic.Exponent) (j : ℕ) :
    (2:ℝ)^j ≤ (2:ℝ)^(p.val*(j:ℝ)) := by
  rw [← Real.rpow_natCast (2:ℝ) j]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  nlinarith [p.one_lt]



theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_claim2_composition {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C89 D : ℝ,
      0 < C89 ∧ 0 < D ∧
      D = ((2:ℝ)^(p.val-1) + (2:ℝ)^(p.val-1)/δ) * C89 *
            (δ*(64*(n:ℝ))^p.val +
              2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) +
          (2:ℝ)^(p.val-1)*(64*(n:ℝ))^p.val ∧
      ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 1 → ∀ j : ℕ,
        let rj : ℝ := 4+4/(2:ℝ)^j
        let kj : ℝ := 1/2+1/(2:ℝ)^(j+1)
        let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < rj}
        let aj : ℝ := -θ*(rj/8)^p.val
        let Qj : Set (PParabolic.Space n × ℝ) := Dj ×ˢ Ioo aj 0
        ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
          closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (-θ) 0 ⊆ U →
          ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
            0 ≤ c →
            PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G →
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
              (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
              0 ≤ ∫ z,
                (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
                  δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
                    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
                  c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z)
                ∂volume.restrict U) →
            (∀ᵐ z ∂volume.restrict U, 0 ≤ V z) →
            let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V z < kj}
            let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
            let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if V z < kj then -G z else 0
            ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
              LipschitzWith L ζ →
              (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
              (∀ t ∈ Icc aj 0, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ closure Dj) →
              (∀ x, ζ (x,aj) = 0) →
              (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (64*(n:ℝ))*(2:ℝ)^j) →
              (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
                (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) →
              ∀ (η : PParabolic.Space n × ℝ → ℝ),
                ContDiff ℝ 1 η → HasCompactSupport η →
                (∀ z, 0 ≤ η z ∧ η z ≤ 1) →
                ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) →
                  closure E ⊆ Dj →
                  (∀ t ∈ Icc aj 0,
                    tsupport (fun x : PParabolic.Space n => η (x,t)) ⊆ E) →
                  (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤
                    (64*(n:ℝ))*(2:ℝ)^j) →
                  (∀ z ∈ Qj, η z ≠ 0 → ζ z = 1) →
                  let F : PParabolic.Space n × ℝ → ℝ := fun z => η z * W z
                  let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
                    η z • GW z + W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
                  (∀ φ : PParabolic.Analysis.smoothTestSubmodule Qj, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
                    0 ≤ ∫ z,
                      (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
                        δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
                          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z))
                      ∂volume.restrict Qj) ∧
                  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Qj W GW ∧
                  (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0, 0 ≤ W z ∧ W z ≤ 1) ∧
                  (essSup (fun t => ∫⁻ x in Dj,
                      ENNReal.ofReal (ζ (x,t)^2*W (x,t)^2)) (volume.restrict (Ioo aj 0)) +
                    ENNReal.ofReal δ *
                      (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0) ≤
                    ENNReal.ofReal C89 *
                      (∫⁻ z, ENNReal.ofReal
                        (δ*W z^p.val*ζ z^(2-p.val)*
                            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                          W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0)) ∧
                  (∀ s t : ℝ, aj < s → s < t → t < 0 →
                    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t F HF ∧
                    ∀ᵐ τ ∂volume.restrict (Ioo s t),
                      ∃ f : PParabolic.FunctionSpaces.W10pFunction E p.q,
                        (fun x => F (x,τ)) =ᵐ[volume.restrict E] f.toFun ∧
                        (fun x => HF (x,τ)) =ᵐ[volume.restrict E]
                          (fun x => PParabolic.HilbertVec.ofVec (f.grad x))) ∧
                  PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 Aj = volume Aj ∧
                  (∫⁻ z, ENNReal.ofReal
                      (δ*W z^p.val*ζ z^(2-p.val)*
                          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                        W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal
                      ((δ*(64*(n:ℝ))^p.val +
                        2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) *
                        (2:ℝ)^(p.val*(j:ℝ))) * volume Aj) ∧
                  (∫⁻ z, ENNReal.ofReal
                      (W z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal ((64*(n:ℝ))^p.val*
                      (2:ℝ)^(p.val*(j:ℝ))) * volume Aj) ∧
                  essSup (fun t => ∫⁻ x in Dj, ENNReal.ofReal (F (x,t)^2))
                      (volume.restrict (Ioo aj 0)) +
                    ∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val)
                      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 ≤
                    ENNReal.ofReal D *
                      ENNReal.ofReal ((2:ℝ)^(p.val*(j:ℝ))) * volume Aj := by
  obtain ⟨C89,hC89,hparent⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_parent p hp2
  let Cg : ℝ := 64*(n:ℝ)
  let Ct : ℝ := 2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)
  let bp : ℝ := (2:ℝ)^(p.val-1)
  let M : ℝ := bp+bp/δ
  let B : ℝ := δ*Cg^p.val+Ct
  let D : ℝ := M*C89*B+bp*Cg^p.val
  have hCn : 0 < Cg := by
    dsimp [Cg]
    exact mul_pos (by norm_num) (by exact_mod_cast hn)
  have hpcp : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p := by
    dsimp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp]
    have hbase : 0 < (3/4:ℝ)^(p.val-1) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hmin : 0 < min 1 ((3/4:ℝ)^(p.val-1)) := lt_min (by norm_num) hbase
    exact mul_pos p.pos hmin
  have hCt : 0 < Ct := by
    dsimp [Ct]
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
      (add_pos (div_pos (by norm_num) hpcp) (by norm_num))
  have hbp : 0 < bp := by
    dsimp [bp]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hM : 0 < M := by
    dsimp [M]
    exact add_pos hbp (div_pos hbp hδ)
  have hB : 0 < B := by
    dsimp [B]
    exact add_pos (mul_pos hδ (Real.rpow_pos_of_pos hCn _)) hCt
  have hD : 0 < D := by
    dsimp [D]
    exact add_pos (mul_pos (mul_pos hM hC89) hB)
      (mul_pos hbp (Real.rpow_pos_of_pos hCn _))
  refine ⟨C89,D,hC89,hD,rfl,?_⟩
  intro θ hθlo hθhi j
  dsimp only
  let rj : ℝ := 4+4/(2:ℝ)^j
  let kj : ℝ := 1/2+1/(2:ℝ)^(j+1)
  let Dj : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < rj}
  let aj : ℝ := -θ*(rj/8)^p.val
  let Qj : Set (PParabolic.Space n × ℝ) := Dj ×ˢ Ioo aj 0
  have h2j : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have h2js : 1 ≤ (2:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
  have hrj : 0 < rj := by
    dsimp [rj]
    positivity
  have hinv : 1/(2:ℝ)^j ≤ 1 := (div_le_one (by positivity)).2 h2j
  have hrjle : rj ≤ 8 := by
    have hdiv : 4/(2:ℝ)^j ≤ 4 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [h2j]
    dsimp [rj]
    linarith
  have hkj : 0 < kj := by
    dsimp [kj]
    positivity
  have hkjle : kj ≤ 1 := by
    have h2jbase : 1 ≤ (2:ℝ)^j := h2j
    have h2js' : 2 ≤ (2:ℝ)^(j+1) := by
      rw [pow_succ]
      nlinarith [h2jbase]
    have hdiv : 1/(2:ℝ)^(j+1) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [h2js']
    dsimp [kj]
    linarith [hdiv]
  have htheta : 0 < θ := by linarith
  have hrj8 : 0 < rj/8 ∧ rj/8 ≤ 1 := by
    constructor
    · exact div_pos hrj (by norm_num)
    · exact (div_le_one (by norm_num)).2 hrjle
  have hwidth : 0 < (rj/8)^p.val ∧ (rj/8)^p.val ≤ 1 := by
    constructor
    · exact Real.rpow_pos_of_pos hrj8.1 _
    · exact Real.rpow_le_one (by positivity) hrj8.2 p.pos.le
  have haj : aj < 0 := by
    dsimp [aj]
    rw [neg_mul]
    exact neg_lt_zero.mpr (mul_pos htheta hwidth.1)
  have hajlo : -θ ≤ aj := by
    have hmul := mul_le_mul_of_nonneg_left hwidth.2 htheta.le
    have hneg := neg_le_neg hmul
    dsimp [aj]
    nlinarith
  have hDjopen : IsOpen Dj := by
    have hEq : Dj = ⋂ i : Fin n, {x : PParabolic.Space n | x i ∈ Ioo (-rj) rj} := by
      ext x
      simp [Dj, abs_lt]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (continuous_apply i)
  have hQopen : IsOpen Qj := by
    dsimp [Qj]
    exact hDjopen.prod isOpen_Ioo
  have hQmeas : MeasurableSet Qj := hQopen.measurableSet
  have hDjK8 : Dj ⊆ {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} := by
    intro x hx i
    exact lt_of_lt_of_le (hx i) hrjle
  intro U hU hUcl V G c hc hraw hsource hnonneg
  let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V z < kj}
  let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-V z) 0
  let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if V z < kj then -G z else 0
  have hQU : Qj ⊆ U := by
    intro z hz
    have ht : z.2 ∈ Icc (-θ) 0 :=
      ⟨hajlo.trans hz.2.1.le,hz.2.2.le⟩
    exact hUcl ⟨subset_closure (hDjK8 hz.1),ht.1,ht.2⟩
  have hrawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Qj V G :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_raw_energy_restrict_open hQU hraw
  have hsourceQ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_positive_reaction_restrict_open p δ c hQU hsource
  have hnonnegQ : ∀ᵐ z ∂volume.restrict Qj, 0 ≤ V z :=
    hnonneg.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hrawW : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U W GW := by
    simpa only [W, GW] using hraw.lower_positivePart kj
  have hrawWQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Qj W GW := by
    simpa only [W, GW] using hrawQ.lower_positivePart kj
  have hnonnegCyl : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0, 0 ≤ V z := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    change ∀ᵐ z ∂volume.restrict Qj, 0 ≤ V z
    exact hnonnegQ
  have hrawQball : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < rj} ×ˢ Ioo aj 0) V G := by
    simpa [Qj, Dj] using hrawQ
  have hnonnegQball : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < rj} ×ˢ Ioo aj 0), 0 ≤ V z := by
    simpa [Qj, Dj] using hnonnegQ
  have hsourceQball : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < rj} ×ˢ Ioo aj 0),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*V z*(φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < rj} ×ˢ Ioo aj 0) := by
    intro φ hφ
    let φQ : PParabolic.Analysis.smoothTestSubmodule Qj :=
      ⟨φ.val, φ.property.1, φ.property.2.1, by
        simpa [Qj, Dj] using φ.property.2.2⟩
    have hφQ : ∀ z, 0 ≤ (φQ : PParabolic.Space n × ℝ → ℝ) z := by
      intro z
      change 0 ≤ φ.val z
      exact hφ z
    have hval : (φQ : PParabolic.Space n × ℝ → ℝ) = (φ : PParabolic.Space n × ℝ → ℝ) := rfl
    simpa [Qj, Dj, hval] using hsourceQ φQ hφQ
  have hhomogeneous := Wiener.Resolutivity.Regularity.dr810_positive_reaction_to_homogeneous p hn rj 0 aj 0 δ c
    hrj haj hδ hc V G hrawQball hnonnegQball hsourceQball
  have hAeq : Aj = Qj ∩ {z | V z < kj} := rfl
  have hLevel : NullMeasurableSet {z | V z < kj} (volume.restrict Qj) :=
    nullMeasurableSet_lt hrawQ.1.aemeasurable aemeasurable_const
  have hAnull : NullMeasurableSet Aj (volume.restrict Qj) := by
    dsimp [Aj]
    exact hQmeas.nullMeasurableSet.inter hLevel
  have hAsubQ : Aj ⊆ Qj := by rw [hAeq]; exact Set.inter_subset_left
  have hMeasureId : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0 Aj = volume Aj :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_source_cylinder_measure_identity Dj aj 0 Aj
      (by simpa only [PParabolic.spaceTimeCylinder] using hAnull)
      (by simpa only [PParabolic.spaceTimeCylinder] using hAsubQ)
  have hWrange : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0, 0 ≤ W z ∧ W z ≤ 1 := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    filter_upwards [hnonnegQ] with z hVz
    constructor
    · exact le_max_right _ _
    · dsimp [W]
      apply max_le
      · exact (sub_le_self _ hVz).trans hkjle
      · norm_num
  intro ζ L hζLip hζrange hζsupport hζbottom hζgrad hζtime η hηC1 hηcompact hηrange
    E hEopen hEcompact hEclosure hηsupport hηgrad hNested
  let F : PParabolic.Space n × ℝ → ℝ := fun z => η z * W z
  let HF : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    η z • GW z + W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
  have hB1 := hparent n hn rj 0 aj 0 δ c hrj haj hδ hc
    V G hrawQball hnonnegQball hsourceQball
    kj hkj ζ L hζLip hζrange hζsupport hζbottom
  have hhomogeneous' :
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Qj, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z,
          (-V z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ*inner ℝ (PParabolic.Equation.pFlux p (G z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z))
          ∂volume.restrict Qj := by
    simpa [Qj, Dj] using hhomogeneous
  have hProduct : ∀ s t : ℝ, aj < s → s < t → t < 0 →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t F HF ∧
        ∀ᵐ τ ∂volume.restrict (Ioo s t),
          ∃ f : PParabolic.FunctionSpaces.W10pFunction E p.q,
            (fun x => F (x,τ)) =ᵐ[volume.restrict E] f.toFun ∧
            (fun x => HF (x,τ)) =ᵐ[volume.restrict E]
              (fun x => PParabolic.HilbertVec.ofVec (f.grad x)) := by
    intro s t has hst ht0
    have hclosed : closure E ×ˢ Icc s t ⊆ U := by
      intro z hz
      have hx8 : z.1 ∈ closure
          {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} :=
        subset_closure (hDjK8 (hEclosure hz.1))
      have ht : z.2 ∈ Icc (-θ) 0 := by
        constructor
        · exact (hajlo.trans (le_of_lt has)).trans hz.2.1
        · exact hz.2.2.trans (le_of_lt ht0)
      exact hUcl ⟨hx8,ht.1,ht.2⟩
    have hηlocal : ∀ τ ∈ Ioo s t,
        tsupport (fun x : PParabolic.Space n => η (x,τ)) ⊆ E := by
      intro τ hτ
      exact hηsupport τ ⟨(lt_trans has hτ.1).le,(lt_trans hτ.2 ht0).le⟩
    exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_lower_truncation_product_carrier p kj hrawW hEopen hEcompact
      hst hclosed η hηC1 hηcompact hηlocal
  have hQdef : Qj = PParabolic.spaceTimeCylinder Dj aj 0 := by
    rfl
  have hVae := hnonnegQ
  have hRhsRaw := Wiener.Resolutivity.Regularity.dr810_integrated_cutoff_error_bound p hp2 j kj (64*(n:ℝ))
    (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)) δ
    V ζ Aj Qj Dj aj 0 hDjopen hδ hkjle (by positivity) (by positivity)
    hQdef hAeq hAnull hVae hζrange hζgrad hζtime
  have hEtaRaw := Wiener.Resolutivity.Regularity.dr810_integrated_product_cutoff_gradient_bound p j kj
    (64*(n:ℝ)) V η Aj Qj Dj aj 0 hDjopen hQdef hkjle (by positivity)
    hAeq hAnull hVae hηgrad
  let X : ℝ := (2:ℝ)^(p.val*(j:ℝ))
  have hX : 0 < X := by dsimp [X]; positivity
  have h2jle : (2:ℝ)^j ≤ X := Wiener.Resolutivity.Regularity.dr810_two_pow_nat_le_rpow p j
  have hpow : ((64*(n:ℝ))*(2:ℝ)^j)^p.val = (64*(n:ℝ))^p.val*X := by
    simpa only [X] using Wiener.Resolutivity.Regularity.dr810_rpow_scaled_nat p j (64*(n:ℝ)) (by positivity)
  have hRhsReal :
      δ*((64*(n:ℝ))*(2:ℝ)^j)^p.val +
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j ≤ B*X := by
    rw [hpow]
    change δ*((64*(n:ℝ))^p.val*X) +
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j ≤
        (δ*(64*(n:ℝ))^p.val +
          2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*X
    have htime :
        (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j ≤
          (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*X :=
      mul_le_mul_of_nonneg_left h2jle (by positivity)
    calc
      δ*((64*(n:ℝ))^p.val*X) +
          (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j ≤
          δ*((64*(n:ℝ))^p.val*X) +
          (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*X :=
        add_le_add_right htime _
      _ = _ := by ring
  have hRhsBound :
      (∫⁻ z, ENNReal.ofReal
          (δ*W z^p.val*ζ z^(2-p.val)*
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
            W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0) ≤ ENNReal.ofReal (B*X)*volume Aj := by
    calc
      _ ≤ ENNReal.ofReal
          (δ*((64*(n:ℝ))*(2:ℝ)^j)^p.val +
            (2*(8:ℝ)^p.val*(64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8))*(2:ℝ)^j) *
            volume Aj := hRhsRaw
      _ ≤ ENNReal.ofReal (B*X)*volume Aj :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hRhsReal) bot_le
  have hEtaPow : ((64*(n:ℝ))*(2:ℝ)^j)^p.val = (64*(n:ℝ))^p.val*X := hpow
  have hEtaReal :
      ((64*(n:ℝ))*(2:ℝ)^j)^p.val = (64*(n:ℝ))^p.val*X := hEtaPow
  have hEtaBound :
      (∫⁻ z, ENNReal.ofReal (W z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0) ≤
        ENNReal.ofReal ((64*(n:ℝ))^p.val*X)*volume Aj := by
    simpa only [hEtaReal] using hEtaRaw
  let μ : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0
  let rawDensity : PParabolic.Space n × ℝ → ℝ := fun z => ζ z^2*‖GW z‖^p.val
  let etaDensity : PParabolic.Space n × ℝ → ℝ := fun z => W z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val
  let rawIntegral := (∫⁻ z, ENNReal.ofReal (rawDensity z) ∂μ)
  let etaIntegral := (∫⁻ z, ENNReal.ofReal (etaDensity z) ∂μ)
  have hRawNonneg : ∀ z, 0 ≤ rawDensity z := by
    intro z
    dsimp [rawDensity]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hEtaNonneg : ∀ z, 0 ≤ etaDensity z := by
    intro z
    dsimp [etaDensity]
    exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hGWmeas : AEStronglyMeasurable GW μ := by
    change AEStronglyMeasurable GW (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0)
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    change AEStronglyMeasurable GW (volume.restrict Qj)
    exact hrawWQ.2.1
  have hRawMeas : AEMeasurable (fun z => ENNReal.ofReal (rawDensity z)) μ := by
    have hpowmeas : AEStronglyMeasurable (fun z => ‖GW z‖^p.val) μ :=
      (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hGWmeas.norm
    have hzetameas : AEStronglyMeasurable (fun z => ζ z^2) μ :=
      (hζLip.continuous.pow 2).aestronglyMeasurable
    exact (hzetameas.mul hpowmeas).aemeasurable.ennreal_ofReal
  have hVmu : ∀ᵐ z ∂μ, 0 ≤ V z := by
    change ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0, 0 ≤ V z
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact hnonnegQ
  have hQmu : ∀ᵐ z ∂μ, z ∈ Qj := by
    change ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Dj aj 0, z ∈ Qj
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact ae_restrict_mem hQmeas
  have hGradAE : ∀ᵐ z ∂μ,
      ‖HF z‖^p.val ≤ bp*(rawDensity z+etaDensity z) := by
    filter_upwards [hVmu,hQmu] with z hVz hzQ
    have hWnonneg : 0 ≤ W z := le_max_right _ _
    have hWpowNonneg : 0 ≤ W z^p.val := Real.rpow_nonneg hWnonneg _
    have hFirst : ‖η z • GW z‖^p.val ≤ ζ z^2*‖GW z‖^p.val := by
      by_cases hηzero : η z = 0
      · rw [hηzero, zero_smul]
        simp only [norm_zero, Real.zero_rpow p.pos.ne']
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hζone : ζ z = 1 := hNested z hzQ hηzero
        have hηpow : η z^p.val ≤ 1 := Real.rpow_le_one (hηrange z).1 (hηrange z).2 p.pos.le
        rw [norm_smul, Real.norm_of_nonneg (hηrange z).1,
          Real.mul_rpow (hηrange z).1 (norm_nonneg _), hζone]
        exact mul_le_mul_of_nonneg_right (by simpa using hηpow)
          (Real.rpow_nonneg (norm_nonneg _) _)
    have hSecond : ‖W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖^p.val = etaDensity z := by
      rw [norm_smul, Real.norm_of_nonneg hWnonneg,
        Real.mul_rpow hWnonneg (norm_nonneg _)]
    have htriangle := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_norm_add_rpow_bound p
      (η z • GW z) (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z)
    rw [hSecond] at htriangle
    change ‖HF z‖^p.val ≤ bp*(rawDensity z+etaDensity z)
    dsimp [HF]
    exact htriangle.trans (mul_le_mul_of_nonneg_left
      (add_le_add hFirst le_rfl) (le_of_lt hbp))
  have hGradIntegral :
      (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂μ) ≤
        ENNReal.ofReal bp*(rawIntegral+etaIntegral) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (bp*(rawDensity z+etaDensity z)) ∂μ :=
        lintegral_mono_ae (hGradAE.mono fun _ hz => ENNReal.ofReal_le_ofReal hz)
      _ = ∫⁻ z, ENNReal.ofReal bp *
            (ENNReal.ofReal (rawDensity z)+ENNReal.ofReal (etaDensity z)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards with z
        rw [ENNReal.ofReal_mul (le_of_lt hbp),
          ENNReal.ofReal_add (hRawNonneg z) (hEtaNonneg z)]
      _ = ENNReal.ofReal bp*(rawIntegral+etaIntegral) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' hRawMeas]
  let SupZ : ENNReal := essSup
    (fun t => ∫⁻ x in Dj, ENNReal.ofReal (ζ (x,t)^2*W (x,t)^2))
    (volume.restrict (Ioo aj 0))
  let SupF : ENNReal := essSup
    (fun t => ∫⁻ x in Dj, ENNReal.ofReal (F (x,t)^2))
    (volume.restrict (Ioo aj 0))
  have hSection : ∀ᵐ t ∂volume.restrict (Ioo aj 0),
      (∫⁻ x in Dj, ENNReal.ofReal (F (x,t)^2)) ≤
        ∫⁻ x in Dj, ENNReal.ofReal (ζ (x,t)^2*W (x,t)^2) := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hDjopen.measurableSet] with x hx
    by_cases hηzero : η (x,t) = 0
    · simp [F, hηzero]
    · have hζone : ζ (x,t) = 1 := hNested (x,t) ⟨hx,ht⟩ hηzero
      have hηsq : η (x,t)^2 ≤ 1 := by
        calc
          η (x,t)^2 = η (x,t)*η (x,t) := by ring
          _ ≤ 1*η (x,t) := mul_le_mul_of_nonneg_right (hηrange (x,t)).2
            (hηrange (x,t)).1
          _ ≤ 1*1 := mul_le_mul_of_nonneg_left (hηrange (x,t)).2 (by norm_num)
          _ = 1 := by norm_num
      have hFle : F (x,t)^2 ≤ ζ (x,t)^2*W (x,t)^2 := by
        dsimp [F]
        calc
          _ = η (x,t)^2*W (x,t)^2 := by ring
          _ ≤ 1*W (x,t)^2 := mul_le_mul_of_nonneg_right hηsq (sq_nonneg _)
          _ = ζ (x,t)^2*W (x,t)^2 := by rw [hζone]; ring
      exact ENNReal.ofReal_le_ofReal hFle
  have hSup : SupF ≤ SupZ := essSup_mono_ae hSection
  have hB1typed : SupZ+
        ENNReal.ofReal δ *
          (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val) ∂μ) ≤
        ENNReal.ofReal C89 *
          (∫⁻ z, ENNReal.ofReal
            (δ*W z^p.val*ζ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val+
              W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ∂μ) := by
    simpa [SupZ, μ, Dj, W, GW] using hB1.2
  have hRhsForBase :
      SupZ+ENNReal.ofReal δ*rawIntegral ≤
        ENNReal.ofReal (C89*(B*X))*volume Aj := by
    calc
      _ ≤ ENNReal.ofReal C89 *
          (∫⁻ z, ENNReal.ofReal
            (δ*W z^p.val*ζ z^(2-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val+
              W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) ∂μ) := hB1typed
      _ ≤ ENNReal.ofReal C89*(ENNReal.ofReal (B*X)*volume Aj) :=
        mul_le_mul_right hRhsBound _
      _ = ENNReal.ofReal (C89*(B*X))*volume Aj := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC89.le]
  have hMge : 1 ≤ M := by
    dsimp [M]
    have hbpge : 1 ≤ bp := by
      dsimp [bp]
      exact Real.one_le_rpow (by norm_num) (by linarith [p.one_lt])
    have hdiv : 0 ≤ bp/δ := div_nonneg hbp.le hδ.le
    linarith
  have hMδ : bp ≤ M*δ := by
    dsimp [M]
    have hdiv : bp/δ*δ = bp := div_mul_cancel₀ bp hδ.ne'
    nlinarith [hδ, hbp]
  have hMENN : (1:ENNReal) ≤ ENNReal.ofReal M := by
    simpa using ENNReal.ofReal_le_ofReal hMge
  have hMδENN : ENNReal.ofReal bp ≤ ENNReal.ofReal M*ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_mul (le_of_lt hM)]
    exact ENNReal.ofReal_le_ofReal hMδ
  have hWeighted : SupZ+ENNReal.ofReal bp*rawIntegral ≤
      ENNReal.ofReal M*(SupZ+ENNReal.ofReal δ*rawIntegral) := by
    calc
      _ = 1*SupZ+1*(ENNReal.ofReal bp*rawIntegral) := by simp
      _ ≤ ENNReal.ofReal M*SupZ+
          (ENNReal.ofReal M*ENNReal.ofReal δ)*rawIntegral := by
        apply add_le_add (mul_le_mul_left hMENN SupZ)
        simpa [mul_assoc] using mul_le_mul_left hMδENN rawIntegral
      _ = ENNReal.ofReal M*(SupZ+ENNReal.ofReal δ*rawIntegral) := by
        simp [mul_add, mul_assoc]
  have hWeightedBase : SupZ+ENNReal.ofReal bp*rawIntegral ≤
      ENNReal.ofReal (M*C89*B*X)*volume Aj := by
    calc
      _ ≤ ENNReal.ofReal M*(SupZ+ENNReal.ofReal δ*rawIntegral) := hWeighted
      _ ≤ ENNReal.ofReal M*(ENNReal.ofReal (C89*(B*X))*volume Aj) :=
        mul_le_mul_right hRhsForBase _
      _ = ENNReal.ofReal (M*C89*B*X)*volume Aj := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le]
        congr 1
        congr 1
        ring
  have hEtaWeighted : ENNReal.ofReal bp*etaIntegral ≤
      ENNReal.ofReal (bp*(Cg^p.val)*X)*volume Aj := by
    calc
      _ ≤ ENNReal.ofReal bp *
          (ENNReal.ofReal (Cg^p.val*X)*volume Aj) :=
        mul_le_mul_right hEtaBound _
      _ = ENNReal.ofReal (bp*(Cg^p.val)*X)*volume Aj := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hbp.le]
        congr 1
        ring
  have hFinal : SupF+
        (∫⁻ z, ENNReal.ofReal (‖HF z‖^p.val) ∂μ) ≤
      ENNReal.ofReal D*ENNReal.ofReal X*volume Aj := by
    calc
      _ ≤ SupZ+ENNReal.ofReal bp*(rawIntegral+etaIntegral) := add_le_add hSup hGradIntegral
      _ = (SupZ+ENNReal.ofReal bp*rawIntegral)+ENNReal.ofReal bp*etaIntegral := by
        rw [mul_add]
        simp [add_assoc]
      _ ≤ ENNReal.ofReal (M*C89*B*X)*volume Aj+
          ENNReal.ofReal (bp*(Cg^p.val)*X)*volume Aj :=
        add_le_add hWeightedBase hEtaWeighted
      _ = ENNReal.ofReal D*ENNReal.ofReal X*volume Aj := by
        dsimp [D]
        rw [ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg hM.le hC89.le) hB.le)
          (mul_nonneg hbp.le (Real.rpow_nonneg hCn.le _))]
        rw [ENNReal.ofReal_mul
          (mul_nonneg (mul_nonneg hM.le hC89.le) hB.le)]
        rw [ENNReal.ofReal_mul
          (mul_nonneg hbp.le (Real.rpow_nonneg hCn.le _))]
        simpa [mul_assoc] using (add_mul (ENNReal.ofReal (M*C89*B))
          (ENNReal.ofReal (bp*Cg^p.val))
          (ENNReal.ofReal X*volume Aj)).symm
  exact ⟨hhomogeneous', hrawWQ, hWrange, hB1typed, hProduct, hMeasureId,
    hRhsBound, hEtaBound, by simpa only [μ] using hFinal⟩


end Wiener.Resolutivity.Regularity
end
