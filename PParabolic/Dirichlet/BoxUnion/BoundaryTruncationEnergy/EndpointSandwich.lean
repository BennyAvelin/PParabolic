/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.QuotientSpatialPairing
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PathSandwich
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

private theorem entropy_restrict_real {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

private theorem entropy_time_to_real {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

private theorem entropy_endpoint_quotient_rewrite {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (p : PParabolic.Exponent) (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hs : h < ρ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) (v : PParabolic.MixedGraph p hD)
    (ψ q : PParabolic.Space n → ℝ)
    (hv : ((v.val.snd : PParabolic.Space n → ℝ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => ψ x * q x) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z hρ hh hs t v =
      ∫ x, ψ x * (q x * (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) x -
        Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x)) / h ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_quotient_spatial_pairing]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]
  ring

private theorem entropy_endpoint_bounds_at {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a T : ℝ} (p : PParabolic.Exponent)
    (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφpos : ∀ z, 0 ≤ φ z)
    {ε δ ρ h : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hh : 0 < h) (hs : h < ρ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ))
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (R : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD)
    (hwtime : ((w (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
        (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x))
    (hrt : ((R t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
        (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) x)) :
      let Q := PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z hρ hh hs t
      let B := ∫ x in D, φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
        (((∫ r in (0 : ℝ)..Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) x,
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
          (∫ r in (0 : ℝ)..Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h)
      Q (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t) ≤ B ∧ B ≤ Q (R t) := by
  have hb := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_path_fixed_cutoff_sandwich (a := a) hDb Z φ hφ hcφ hφpos hε hδ hρ hh hs t
  have hlo := entropy_endpoint_quotient_rewrite hD p Z hρ hh hs t
    (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t) (fun x => φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val))
    (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x)) hwtime
  have hhi := entropy_endpoint_quotient_rewrite hD p Z hρ hh hs t (R t)
    (fun x => φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val))
    (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) x)) hrt
  dsimp only at hb ⊢
  rw [hlo,hhi]
  simp only [mul_div_assoc] at hb ⊢
  exact hb.2.2.2


/-- At almost every source time the actual quotient pairings enclose the
fixed-cutoff entropy primitive quotient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_ae_endpoint_sandwich {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a T : ℝ} (p : PParabolic.Exponent)
    (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφpos : ∀ z, 0 ≤ φ z)
    {ε δ ρ h : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hh : 0 < h) (hs : h < ρ)
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (hwv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x))
    (R : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD)
    (hRv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
      ((R t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
          (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) x)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
      let Q := PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z hρ hh hs t
      let B := ∫ x in D, φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
        (((∫ r in (0 : ℝ)..Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) x,
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
          (∫ r in (0 : ℝ)..Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h)
      Q (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t) ≤ B ∧ B ≤ Q (R t) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo 0 T,
    ((w ⟨x,hx⟩).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun y =>
      φ (y,a+x) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨x,hx⟩) y)
  have hp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
    filter_upwards [hwv] with t ht
    intro hx
    exact ht
  have hr : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [Wiener.Resolutivity.Dirichlet.entropy_time_to_real hp] with x hx
    intro hm
    exact hx hm hm
  filter_upwards [Wiener.Resolutivity.Dirichlet.entropy_restrict_real (b := 0+ρ) (T := T-ρ) hr, hRv] with t ht hrt
  have hwtime := ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).property
  change ((w (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    fun x => φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
      (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x) at hwtime
  exact Wiener.Resolutivity.Dirichlet.entropy_endpoint_bounds_at hD hDb p Z φ hφ hcφ hφpos hε hδ hρ hh hs t w R hwtime hrt

end Wiener.Resolutivity.Dirichlet
end
