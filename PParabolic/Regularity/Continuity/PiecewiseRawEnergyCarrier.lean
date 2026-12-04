/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.BackgroundAffineMeasure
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
open scoped ENNReal

namespace Wiener.Resolutivity.Regularity
open Classical

private theorem dr813_cylinder_measure_eq_restrict {n : ℕ}
    (D : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      volume.restrict (D ×ˢ Ioo a b) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.volume_eq_prod (PParabolic.Space n) ℝ]
  exact Measure.prod_restrict (μ := volume) (ν := volume) D (Ioo a b)

private theorem dr813_value_piecewise_ae {n : ℕ}
    (Ω : Set (PParabolic.Space n)) (I : Set ℝ) (hΩ : IsOpen Ω) (hI : IsOpen I)
    (y : PParabolic.Space n) (ρ : ℝ) (A t : ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hpiece : ∀ τ ∈ I, (I.piecewise t 0) τ = t τ) :
    (fun z : PParabolic.Space n × ℝ => A z.2 * u (y + ρ • z.1, (I.piecewise t 0) z.2)) =ᵐ[
      volume.restrict (Ω ×ˢ I)]
    (fun z => A z.2 * u (y + ρ • z.1, t z.2)) := by
  filter_upwards [ae_restrict_mem (hΩ.measurableSet.prod hI.measurableSet)] with z hz
  rw [hpiece z.2 hz.2]

private theorem dr813_gradient_piecewise_ae {n : ℕ}
    (Ω : Set (PParabolic.Space n)) (I : Set ℝ) (hΩ : IsOpen Ω) (hI : IsOpen I)
    (y : PParabolic.Space n) (ρ : ℝ) (A t : ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hpiece : ∀ τ ∈ I, (I.piecewise t 0) τ = t τ) :
    (fun z : PParabolic.Space n × ℝ => (ρ * A z.2) •
      G (y + ρ • z.1, (I.piecewise t 0) z.2)) =ᵐ[
        volume.restrict (Ω ×ˢ I)]
    (fun z => (ρ * A z.2) • G (y + ρ • z.1, t z.2)) := by
  filter_upwards [ae_restrict_mem (hΩ.measurableSet.prod hI.measurableSet)] with z hz
  rw [hpiece z.2 hz.2]

section DR813
open Classical

variable {n : ℕ} (p : PParabolic.Exponent)
  (Ω : Set (PParabolic.Space n)) (U : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
  (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
  (I J : Set ℝ) (hI : IsOpen I)
  (hJbetween : ∀ x z y : ℝ, x ∈ J → y ∈ J → x ≤ z → z ≤ y → z ∈ J)
  (t dt A g dg : ℝ → ℝ)
  (htC1 : ContDiffOn ℝ 1 t I) (hgC1 : ContDiffOn ℝ 1 g J)
  (hgt : ∀ τ ∈ I, g (t τ) = τ) (htg : ∀ τ ∈ J, t (g τ) = τ)
  (hgder : ∀ τ ∈ J, HasDerivAt g (dg τ) τ)
  (hdgcont : ContinuousOn dg J) (hJopen : IsOpen J)
  (hdtcont : ContinuousOn dt I) (hAcont : ContinuousOn A I)
  (htmono : StrictMonoOn t I) (htimage : t '' I = J)
  (htder : ∀ τ ∈ I, HasDerivAt t (dt τ) τ)
  (hdtpos : ∀ τ ∈ I, 0 < dt τ) (hApos : ∀ τ ∈ I, 0 < A τ)
  (hU : U = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, t z.2)) '' (Ω ×ˢ I))
  (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
  (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)

include p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1
  hgt htg hgder hdgcont hJopen hdtcont hAcont htmono htimage htder hdtpos
  hApos hU u G hu in
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_step1_claim1 (_hn : 1 ≤ n)
    (_hIbetween : ∀ x z y : ℝ, x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I) :
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, t z.2)
    let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (ρ⁻¹ • (z.1 - y), g z.2)
    let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (y + ρ • z.1, (I.piecewise t 0) z.2)
    let FInvExt : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (ρ⁻¹ • (z.1 - y), (J.piecewise g 0) z.2)
    let V : PParabolic.Space n × ℝ → ℝ :=
      fun z => A z.2 * u (y + ρ • z.1, t z.2)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => (ρ * A z.2) • G (y + ρ • z.1, t z.2)
    (Set.MapsTo F (Ω ×ˢ I) U ∧ Set.MapsTo FInv U (Ω ×ˢ I) ∧
      (∀ z ∈ Ω ×ˢ I, FInv (F z) = z) ∧ (∀ z ∈ U, F (FInv z) = z) ∧
      ContDiffOn ℝ 1 F (Ω ×ˢ I) ∧ ContDiffOn ℝ 1 FInv U ∧
      (∀ z ∈ Ω ×ˢ I, (fderiv ℝ F z).det = ρ ^ n * dt z.2) ∧
      (∀ z ∈ Ω ×ˢ I, 0 < (fderiv ℝ F z).det)) ∧
    (∀ z ∈ Ω ×ˢ I, Fext z = F z) ∧ (∀ z ∈ U, FInvExt z = FInv z) ∧
    Measure.QuasiMeasurePreserving Fext (volume.restrict (Ω ×ˢ I))
      (volume.restrict U) ∧
    Measure.QuasiMeasurePreserving FInvExt (volume.restrict U)
      (volume.restrict (Ω ×ˢ I)) ∧
    (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω ×ˢ I →
      ∃ m dstar Astar : ℝ, 0 < m ∧ 0 < dstar ∧ 0 < Astar ∧
        ∀ z ∈ K, m ≤ dt z.2 ∧ dt z.2 ≤ dstar ∧ A z.2 ≤ Astar ∧
          0 < ρ ^ n * dt z.2 ∧ ρ ^ n * dt z.2 ≤ ρ ^ n * dstar ∧
          (ρ ^ n * dt z.2)⁻¹ ≤ (ρ ^ n * m)⁻¹ ∧ ρ * A z.2 ≤ ρ * Astar) ∧
    (∀ τ ∈ I, (I.piecewise t 0) τ = t τ) ∧
    AEStronglyMeasurable V (volume.restrict (Ω ×ˢ I)) ∧
    AEStronglyMeasurable H (volume.restrict (Ω ×ˢ I)) := by
  have h := PParabolic.Regularity.Internal.affine_raw_hasEnergyOnOpen_interval_with_local_estimates
    p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1 hgt htg hgder
    hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hU u G hu
  rcases h with ⟨hgeom, hfext, hinvext, hqmp, hqmpInv, hcompact,
    hinvBounds, hraw, htimemap, hqmpProduct, hpiece, hjac, hwindow, hlocal⟩
  have hVae := Wiener.Resolutivity.Regularity.dr813_value_piecewise_ae Ω I hΩ hI y ρ A t u hpiece
  have hHae := Wiener.Resolutivity.Regularity.dr813_gradient_piecewise_ae Ω I hΩ hI y ρ A t G hpiece
  exact ⟨hgeom, hfext, hinvext, hqmp, hqmpInv, hcompact, hpiece,
    hraw.1.1.congr hVae, hraw.1.2.1.congr hHae⟩

include p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1
  hgt htg hgder hdgcont hJopen hdtcont hAcont htmono htimage htder hdtpos
  hApos hU u G hu in
private theorem dr813_step1 (_hn : 1 ≤ n)
    (_hIbetween : ∀ x z y : ℝ, x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I) :
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, t z.2)
    let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (ρ⁻¹ • (z.1 - y), g z.2)
    let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (y + ρ • z.1, (I.piecewise t 0) z.2)
    let FInvExt : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (ρ⁻¹ • (z.1 - y), (J.piecewise g 0) z.2)
    let V : PParabolic.Space n × ℝ → ℝ :=
      fun z => A z.2 * u (y + ρ • z.1, t z.2)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => (ρ * A z.2) • G (y + ρ • z.1, t z.2)
    (Set.MapsTo F (Ω ×ˢ I) U ∧ Set.MapsTo FInv U (Ω ×ˢ I) ∧
      (∀ z ∈ Ω ×ˢ I, FInv (F z) = z) ∧ (∀ z ∈ U, F (FInv z) = z) ∧
      ContDiffOn ℝ 1 F (Ω ×ˢ I) ∧ ContDiffOn ℝ 1 FInv U ∧
      (∀ z ∈ Ω ×ˢ I, (fderiv ℝ F z).det = ρ ^ n * dt z.2) ∧
      (∀ z ∈ Ω ×ˢ I, 0 < (fderiv ℝ F z).det)) ∧
    (∀ z ∈ Ω ×ˢ I, Fext z = F z) ∧ (∀ z ∈ U, FInvExt z = FInv z) ∧
    Measure.QuasiMeasurePreserving Fext (volume.restrict (Ω ×ˢ I))
      (volume.restrict U) ∧
    Measure.QuasiMeasurePreserving FInvExt (volume.restrict U)
      (volume.restrict (Ω ×ˢ I)) ∧
    (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω ×ˢ I →
      ∃ m dstar Astar : ℝ, 0 < m ∧ 0 < dstar ∧ 0 < Astar ∧
        ∀ z ∈ K, m ≤ dt z.2 ∧ dt z.2 ≤ dstar ∧ A z.2 ≤ Astar ∧
          0 < ρ ^ n * dt z.2 ∧ ρ ^ n * dt z.2 ≤ ρ ^ n * dstar ∧
          (ρ ^ n * dt z.2)⁻¹ ≤ (ρ ^ n * m)⁻¹ ∧ ρ * A z.2 ≤ ρ * Astar) ∧
    (∀ τ ∈ I, (I.piecewise t 0) τ = t τ) ∧
    AEStronglyMeasurable V (volume.restrict (Ω ×ˢ I)) ∧
    AEStronglyMeasurable H (volume.restrict (Ω ×ˢ I)) := by
  exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_step1_claim1 p Ω U hΩ y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hU u G hu _hn _hIbetween

include p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1
  hgt htg hgder hdgcont hJopen hdtcont hAcont htmono htimage htder hdtpos
  hApos hU u G hu in
private theorem dr813_step2_claim1 (_hn : 1 ≤ n)
    (_hIbetween : ∀ x z y : ℝ, x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I) :
    ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ a b : ℝ, a < b → Icc a b ⊆ I →
        closure D ×ˢ Icc a b ⊆ Ω ×ˢ I →
          ∃ m Astar : ℝ, 0 < m ∧ 0 < Astar ∧
            (∀ τ ∈ Icc a b, m ≤ dt τ ∧ A τ ≤ Astar) ∧
            (∃ τm τM, τm ∈ Icc a b ∧ τM ∈ Icc a b ∧
              m = dt τm ∧ Astar = A τM) ∧
            Integrable (fun z : PParabolic.Space n × ℝ => ‖u z‖ ^ p.val)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) ∧
            Integrable (fun z : PParabolic.Space n × ℝ => ‖G z‖ ^ p.val)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) ∧
            Integrable (fun z : PParabolic.Space n × ℝ =>
              ‖A z.2 * u (y + ρ • z.1, t z.2)‖ ^ p.val)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
            Integrable (fun z : PParabolic.Space n × ℝ =>
              ‖(ρ * A z.2) • G (y + ρ • z.1, t z.2)‖ ^ p.val)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
            (∫ z, ‖A z.2 * u (y + ρ • z.1, t z.2)‖ ^ p.val ∂
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
              Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
                (∫ z, ‖u z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                  ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) ∧
            (∫ z, ‖(ρ * A z.2) • G (y + ρ • z.1, t z.2)‖ ^ p.val ∂
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
              (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
                (∫ z, ‖G z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                  ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) := by
  have h := PParabolic.Regularity.Internal.affine_raw_hasEnergyOnOpen_interval_with_local_estimates
    p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1 hgt htg hgder
    hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hU u G hu
  rcases h with ⟨hgeom, hfext, hinvext, hqmp, hqmpInv, hcompact,
    hinvBounds, hraw, htimemap, hqmpProduct, hpiece, hjac, hwindow, hlocal⟩
  intro D hD hDc a b hab hwindow hbox
  rcases hlocal D hD hDc a b hab hwindow hbox with
    ⟨hDopen', hDcompact', hfab, hsource, hsourceEnergy, htargetEnergy, hest⟩
  rcases hest with
    ⟨m, Astar, hm, hAstar, hbounds, hattain, huInt, hGInt,
      hlinV, hlinH, hVInt, hHInt, hVbound, hHbound⟩
  have hVbaseAE : (fun z : PParabolic.Space n × ℝ =>
      A z.2 * u (y + ρ • z.1, (I.piecewise t 0) z.2)) =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => A z.2 * u (y + ρ • z.1, t z.2)) := by
    rw [dr813_cylinder_measure_eq_restrict]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    rw [hpiece z.2 (hwindow ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩)]
  have hHbaseAE : (fun z : PParabolic.Space n × ℝ =>
      (ρ * A z.2) • G (y + ρ • z.1, (I.piecewise t 0) z.2)) =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => (ρ * A z.2) • G (y + ρ • z.1, t z.2)) := by
    rw [dr813_cylinder_measure_eq_restrict]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    rw [hpiece z.2 (hwindow ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩)]
  have hVpowerAE : (fun z : PParabolic.Space n × ℝ =>
      ‖A z.2 * u (y + ρ • z.1, (I.piecewise t 0) z.2)‖ ^ p.val) =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => ‖A z.2 * u (y + ρ • z.1, t z.2)‖ ^ p.val) := by
    filter_upwards [hVbaseAE] with z hz
    rw [hz]
  have hHpowerAE : (fun z : PParabolic.Space n × ℝ =>
      ‖(ρ * A z.2) • G (y + ρ • z.1, (I.piecewise t 0) z.2)‖ ^ p.val) =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => ‖(ρ * A z.2) • G (y + ρ • z.1, t z.2)‖ ^ p.val) := by
    filter_upwards [hHbaseAE] with z hz
    rw [hz]
  have hVIntRaw : Integrable (fun z : PParabolic.Space n × ℝ =>
      ‖A z.2 * u (y + ρ • z.1, t z.2)‖ ^ p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hVInt.congr hVpowerAE
  have hHIntRaw : Integrable (fun z : PParabolic.Space n × ℝ =>
      ‖(ρ * A z.2) • G (y + ρ • z.1, t z.2)‖ ^ p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hHInt.congr hHpowerAE
  have hVboundRaw :
      (∫ z, ‖A z.2 * u (y + ρ • z.1, t z.2)‖ ^ p.val ∂
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
        Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
          (∫ z, ‖u z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) := by
    calc
      _ = ∫ z, ‖A z.2 * u (y + ρ • z.1, (I.piecewise t 0) z.2)‖ ^ p.val ∂
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := integral_congr_ae hVpowerAE.symm
      _ ≤ _ := hVbound
  have hHboundRaw :
      (∫ z, ‖(ρ * A z.2) • G (y + ρ • z.1, t z.2)‖ ^ p.val ∂
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
        (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
          (∫ z, ‖G z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) := by
    calc
      _ = ∫ z, ‖(ρ * A z.2) • G (y + ρ • z.1, (I.piecewise t 0) z.2)‖ ^ p.val ∂
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := integral_congr_ae hHpowerAE.symm
      _ ≤ _ := hHbound
  exact ⟨m, Astar, hm, hAstar, hbounds, hattain, huInt, hGInt,
    hVIntRaw, hHIntRaw, hVboundRaw, hHboundRaw⟩

include p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1
  hgt htg hgder hdgcont hJopen hdtcont hAcont htmono htimage htder hdtpos
  hApos hU u G hu in
private theorem dr813_step2_claim2 (_hn : 1 ≤ n)
    (_hIbetween : ∀ x z y : ℝ, x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I) :
    (∀ τ ∈ I, (I.piecewise t 0) τ = t τ) ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
      (fun z => A z.2 * u (y + ρ • z.1, t z.2))
      (fun z => (ρ * A z.2) • G (y + ρ • z.1, t z.2)) ∧
    ((∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      ∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
        0 ≤ A z.2 * u (y + ρ • z.1, t z.2)) := by
  have h := PParabolic.Regularity.Internal.affine_raw_hasEnergyOnOpen_interval_with_local_estimates
    p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1 hgt htg hgder
    hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hU u G hu
  rcases h with ⟨hgeom, hfext, hinvext, hqmp, hqmpInv, hcompact,
    hinvBounds, hraw, htimemap, hqmpProduct, hpiece, hjac, hwindow, hlocal⟩
  have hVae := dr813_value_piecewise_ae Ω I hΩ hI y ρ A t u hpiece
  have hHae := dr813_gradient_piecewise_ae Ω I hΩ hI y ρ A t G hpiece
  have hcarrier : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
      (fun z => A z.2 * u (y + ρ • z.1, t z.2))
      (fun z => (ρ * A z.2) • G (y + ρ • z.1, t z.2)) := by
    refine ⟨hraw.1.1.congr hVae, hraw.1.2.1.congr hHae, ?_⟩
    intro D hD hDc a b hab hbox
    have hμle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
        volume.restrict (Ω ×ˢ I) := by
      rw [dr813_cylinder_measure_eq_restrict]
      apply Measure.restrict_mono
      · rintro ⟨x, τ⟩ ⟨hxD, hτ⟩
        exact hbox ⟨subset_closure hxD,
          ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩⟩
      · exact le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hraw.1.2.2 D hD hDc a b hab hbox))
      (ae_mono hμle hVae) (ae_mono hμle hHae))
  refine ⟨hpiece, hcarrier, ?_⟩
  intro hu0
  filter_upwards [hraw.2 hu0, hVae] with z hz hzEq
  rw [← hzEq]
  exact hz

include p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1
  hgt htg hgder hdgcont hJopen hdtcont hAcont htmono htimage htder hdtpos
  hApos hU u G hu in
private theorem dr813_step2 (_hn : 1 ≤ n)
    (_hIbetween : ∀ x z y : ℝ, x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I) :
    (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ a b : ℝ, a < b → Icc a b ⊆ I →
        closure D ×ˢ Icc a b ⊆ Ω ×ˢ I →
          ∃ m Astar : ℝ, 0 < m ∧ 0 < Astar ∧
            (∀ τ ∈ Icc a b, m ≤ dt τ ∧ A τ ≤ Astar) ∧
            (∃ τm τM, τm ∈ Icc a b ∧ τM ∈ Icc a b ∧
              m = dt τm ∧ Astar = A τM) ∧
            Integrable (fun z : PParabolic.Space n × ℝ => ‖u z‖ ^ p.val)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) ∧
            Integrable (fun z : PParabolic.Space n × ℝ => ‖G z‖ ^ p.val)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) ∧
            Integrable (fun z : PParabolic.Space n × ℝ =>
              ‖A z.2 * u (y + ρ • z.1, t z.2)‖ ^ p.val)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
            Integrable (fun z : PParabolic.Space n × ℝ =>
              ‖(ρ * A z.2) • G (y + ρ • z.1, t z.2)‖ ^ p.val)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
            (∫ z, ‖A z.2 * u (y + ρ • z.1, t z.2)‖ ^ p.val ∂
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
              Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
                (∫ z, ‖u z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                  ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b)) ∧
            (∫ z, ‖(ρ * A z.2) • G (y + ρ • z.1, t z.2)‖ ^ p.val ∂
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
              (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
                (∫ z, ‖G z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                  ((fun x : PParabolic.Space n => y + ρ • x) '' D) (t a) (t b))) ∧
    ((∀ τ ∈ I, (I.piecewise t 0) τ = t τ) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
        (fun z => A z.2 * u (y + ρ • z.1, t z.2))
        (fun z => (ρ * A z.2) • G (y + ρ • z.1, t z.2)) ∧
      ((∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
        ∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
          0 ≤ A z.2 * u (y + ρ • z.1, t z.2))) := by
  exact ⟨dr813_step2_claim1 p Ω U hΩ y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hU u G hu _hn _hIbetween,
    dr813_step2_claim2 p Ω U hΩ y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hU u G hu _hn _hIbetween⟩

include p Ω U hΩ y hρ I J hI hJbetween t dt A g dg htC1 hgC1
  hgt htg hgder hdgcont hJopen hdtcont hAcont htmono htimage htder hdtpos
  hApos hU u G hu in
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_raw_carrier (_hn : 1 ≤ n)
    (_hIbetween : ∀ x z y : ℝ, x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I) :
    (∀ τ ∈ I, (I.piecewise t 0) τ = t τ) ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
      (fun z => A z.2 * u (y + ρ • z.1, t z.2))
      (fun z => (ρ * A z.2) • G (y + ρ • z.1, t z.2)) ∧
    ((∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      ∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
        0 ≤ A z.2 * u (y + ρ • z.1, t z.2)) := by
  exact (Wiener.Resolutivity.Regularity.dr813_step2 p Ω U hΩ y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hU u G hu _hn _hIbetween).2

end DR813
end Wiener.Resolutivity.Regularity
