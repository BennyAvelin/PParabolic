/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveConstruction
import PParabolic.Perron.Resolutivity.Argument.FPositiveEnergy
import PParabolic.Perron.Resolutivity.Argument.FPositiveLocalGradient
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Assuming `hD` gives boundary-source admissibility, `hc` gives the initial correction
choices, `h30` gives the physical family estimates, and `hW` identifies the obstacle family,
there are positive source data, a strictly increasing cutoff subsequence, and a reaction family
with the stated plateau, vanishing, and gradient-convergence properties. -/
private theorem positive_source_construction_full {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∃ (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d),
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c ∧ d.T * c.h < c.M ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
        ∃ N : ℕ, ∀ j, N ≤ j → ∀ᶠ z in 𝓝ˢ K,
          c.ρ j z = 1 ∧ (c.ψ j).val z = -c.M) ∧
      (∀ j, ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ K ⊆ Θ ∧
        ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ K →
          PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z = 0) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z))) := by
  obtain ⟨H, hH⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_limit_from_c30 hn d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW
  have hlocal := PParabolic.Perron.Internal.Resolutivity.Argument.positive_local_gradient_from_c30 hn d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW H hH
  have heq := PParabolic.Perron.Internal.Resolutivity.Argument.positive_limit_equation_from_c30 hn d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW H hH
  obtain ⟨ns, hns, hgradAE, hbackground, hmono, hcollar⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Argument.positive_background_diagonal_of_local_gradient d Θ hΘ hΘb hΘQ
      D hD c hc Cen Cst F R h30 W hW H hH hlocal
  obtain ⟨ν, hreaction, hfunctional⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_reaction_from_c30
    hn d Θ hΘ hΘb hΘQ D hD c hc Cen Cst F R h30 W hW
  have hplateau := (PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_plateau_from_c30 hn d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW).2.2
  have hidentified := PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_source_identification_from_c30
    hn d Θ hΘ hΘb hΘQ D hD c hc Cen Cst F R h30 W hW
  have hzero := PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_gradients_zero_off_theta d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW H hH
  have hvalueZero := PParabolic.Perron.Internal.Resolutivity.Argument.positive_limit_zero_off_theta d Θ D c hc W H hH
  refine ⟨H, ns, ν, ?_, hc,
    (PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_plateau_from_c30 hn d Θ hΘ hΘb hΘQ
      D hD c hc Cen Cst F R h30 W hW).1,
    (PParabolic.Perron.Internal.Resolutivity.Argument.positive_correction_plateau_from_c30 hn d Θ hΘ hΘb hΘQ
      D hD c hc Cen Cst F R h30 W hW).2.1, ?_, hgradAE⟩
  · refine ⟨hns, ?_, hH, hreaction, hfunctional, hplateau,
      heq, hlocal, ?_, ?_, hbackground, hmono, hcollar⟩
    · intro j
      exact ⟨(hidentified j).1, (hidentified j).2.1,
        PParabolic.Perron.Internal.Resolutivity.Argument.source_energy_neg_hasEnergyOnOpen d _ (hidentified j).1⟩
    · filter_upwards [hvalueZero, hzero.2] with z hv hg
      intro hz
      exact ⟨hv hz, hg hz⟩
    · intro j
      filter_upwards [hH.2.1, hzero.1 j] with z hz hg
      intro hzΘ
      have hsupport : tsupport (c.ρ j) ⊆ Θ :=
        ((hc.2.2.2.2.1).2.2.2.2.1 j).2.2.2.1
      have hzsupport : z ∉ tsupport (c.ρ j) := fun hzsup => hzΘ (hsupport hzsup)
      have hρ : c.ρ j z = 0 := image_eq_zero_of_notMem_tsupport hzsupport
      have hupper := (hz.1 j).2.1
      rw [hρ, mul_zero] at hupper
      exact ⟨le_antisymm hupper (hz.1 j).1, hg hzΘ⟩

  · intro j
    have hρ := (hc.2.2.2.2.1).2.2.2.2.1 j
    refine ⟨tsupport (c.ρ j), hρ.2.2.1.isCompact, hρ.2.2.2.1, ?_⟩
    filter_upwards [hH.2.1] with z hz
    intro hzK
    have hupper := (hz.1 j).2.1
    rw [image_eq_zero_of_notMem_tsupport hzK, mul_zero] at hupper
    exact le_antisymm hupper (hz.1 j).1

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_source_construction {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∃ (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d),
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν := by
  obtain ⟨H, ns, ν, hbody, _⟩ := Wiener.Resolutivity.Argument.positive_source_construction_full hn p
    d Θ hΘ hΘb hΘQ D hD c hc Cen Cst F R h30 W hW
  exact ⟨H, ns, ν, hbody⟩

private theorem positive_background_from_c30 {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H := by
  have hlocal := PParabolic.Perron.Internal.Resolutivity.Argument.positive_local_gradient_from_c30 hn d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW H hH
  exact PParabolic.Perron.Internal.Resolutivity.Argument.positive_background_convergence_from_local_gradient d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW H hH hlocal

private theorem positive_diagonal_from_c30 {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z))) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j))
        D.gradient H ∧
      Monotone (fun j => c.ρ (ns j)) ∧
      (∀ E, IsCompact E → E ⊆ Θ → ∃ j, ∀ᶠ z in 𝓝ˢ E,
        ∀ m, j ≤ m → c.ρ (ns m) z = 1) := by
  have hlocal := PParabolic.Perron.Internal.Resolutivity.Argument.positive_local_gradient_from_c30 hn d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW H hH
  exact PParabolic.Perron.Internal.Resolutivity.Argument.positive_background_diagonal_of_local_gradient d Θ hΘ hΘb hΘQ
    D hD c hc Cen Cst F R h30 W hW H hH hlocal

/-- Assuming `hD` gives boundary-source admissibility, `hc` gives the initial correction
choices, `h30` gives the physical family estimates, `hW` identifies the obstacle family, and
`hH` gives the positive-limit bounds, there is a strictly increasing subsequence with the
stated gradient convergence and monotonicity of the corrections and cutoffs. -/
private theorem positive_diagonal_monotone_from_c30 {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hH : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z))) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j))
        D.gradient H ∧
      Monotone (fun j => c.ρ (ns j)) ∧
      (∀ E, IsCompact E → E ⊆ Θ → ∃ j, ∀ᶠ z in 𝓝ˢ E,
        ∀ m, j ≤ m → c.ρ (ns m) z = 1) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Monotone (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z)) := by
  obtain ⟨ns, hns, hgrad, hbackground, hρ, hplateau⟩ :=
    positive_diagonal_from_c30 hn d Θ hΘ hΘb hΘQ D hD c hc
      Cen Cst F R h30 W hW H hH
  refine ⟨ns, hns, hgrad, hbackground, hρ, hplateau, ?_⟩
  filter_upwards [hH.2.1] with z hz
  exact hz.2.1.comp hns.monotone

/-- Assuming `hD` gives boundary-source admissibility, `h30` gives the physical family estimates,
and `hW` identifies the obstacle family, this theorem constructs initial correction choices,
positive source data, a cutoff subsequence, and a reaction family with the stated bounds and
convergence properties. -/
private theorem positive_source_construction_exists {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) :
    ∃ (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
      (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d),
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c ∧ d.T * c.h < c.M ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
        ∃ N : ℕ, ∀ j, N ≤ j → ∀ᶠ z in 𝓝ˢ K,
          c.ρ j z = 1 ∧ (c.ψ j).val z = -c.M) ∧
      (∀ j, ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ K ⊆ Θ ∧
        ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ K →
          PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient j z = 0) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveGradient W c.minusH c.ψ D.gradient (ns j) z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient H z))) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Monotone (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveValue W c.minusH c.ψ D.gradient (ns j) z)) := by
  obtain ⟨c, hc⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.initial_correction_choices hn p d Θ hΘ hΘb hΘQ D hD
  obtain ⟨H, ns, ν, hsource, hchoices, hmargin, hplateau, hcompact, hgrad⟩ :=
    positive_source_construction_full hn p d Θ hΘ hΘb hΘQ D hD c hc
      Cen Cst F R h30 W hW
  have hlimit : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H :=
    hsource.2.2.1
  refine ⟨c, H, ns, ν, hsource, hchoices, hmargin, hplateau, hcompact, hgrad, ?_⟩
  filter_upwards [hlimit.2.1] with z hz
  exact hz.2.1.comp hsource.1.monotone

end Wiener.Resolutivity.Argument
end
