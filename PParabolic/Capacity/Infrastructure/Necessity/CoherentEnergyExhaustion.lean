/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Limits.CompactPotentialEnergyPassage
public import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Capacity.IntrinsicScaling
import PParabolic.Regularity.Continuity.LocalSourceBounds
import Mathlib.Tactic
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- A uniform energy bound on every finite horizon controls the same coherent
gradient on the full continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.coherent_energy_all_horizons {n : ℕ} (p : PParabolic.Exponent)
    (R b C : ℝ) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioi b) u G)
    (hbound : ∀ T : ℝ, b < T → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall R ×ˢ Ioo b T) u H ∧
      Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ∧
      (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T, ‖H y‖ ^ p.val) ≤ C) :
    (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val)
      ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤ ENNReal.ofReal C ∧
    Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
    (∫ y in PParabolic.euclideanBall R ×ˢ Ioi b, ‖G y‖ ^ p.val) ≤ C := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioi b
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun j => PParabolic.euclideanBall R ×ˢ Ioo b (b + (j:ℝ) + 1)
  let f : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (‖G y‖ ^ p.val)
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQ (j : ℕ) : IsOpen (Q j) := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ (j : ℕ) : Q j ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hQm (j : ℕ) : MeasurableSet (Q j) := (hQ j).measurableSet
  have hQmono : Monotone Q := by
    intro i j hij z hz
    refine ⟨hz.1,hz.2.1,?step1⟩
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact lt_of_lt_of_le hz.2.2 (by linarith)
  have hcover : ∀ᵐ z ∂volume.restrict Ω, ∃ j, z ∈ Q j := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    obtain ⟨j,hj⟩ := exists_nat_gt (z.2-b)
    refine ⟨j,hz.1,hz.2,?step2⟩
    linarith
  have hfm : AEMeasurable f (volume.restrict Ω) := by
    exact ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hu.1.2.1.norm).aemeasurable.ennreal_ofReal
  have hfinite (j : ℕ) : (∫⁻ y, f y ∂volume.restrict (Q j)) ≤ ENNReal.ofReal C := by
    have hbt : b < b + (j:ℝ) + 1 := by
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    obtain ⟨H,hH,hi,hE⟩ := hbound _ hbt
    have huQ := PParabolic.IsWeakSupersolution.restrict_open p Ω (Q j) hΩ (hQ j) (hQΩ j) u (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hu))
    have hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q j) u G := by
      refine ⟨hu.1.hasCoherentSpatialGradient.1.mono_measure (Measure.restrict_mono (hQΩ j) le_rfl), ?step3⟩
      intro D hD a c hac hc hsub
      exact hu.1.hasCoherentSpatialGradient.2 D hD a c hac hc (hsub.trans (hQΩ j))
    obtain ⟨H0,_hH0m,_hH0e,_hH0i,huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hQ j) u huQ.1
    have hGH : G =ᵐ[volume.restrict (Q j)] H :=
      ((huniq G hG.1 hG.2).1).symm.trans (huniq H hH.1 hH.2).1
    have he : f =ᵐ[volume.restrict (Q j)] (fun y => ENNReal.ofReal (‖H y‖ ^ p.val)) :=
      hGH.mono fun _ h => by simp only [f,h]
    calc
      _ = ∫⁻ y, ENNReal.ofReal (‖H y‖ ^ p.val) ∂volume.restrict (Q j) := lintegral_congr_ae he
      _ = ENNReal.ofReal (∫ y in Q j, ‖H y‖ ^ p.val) :=
        (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hE
  let q : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun j => (Q j).indicator f
  have hqm (j : ℕ) : AEMeasurable (q j) (volume.restrict Ω) := hfm.indicator (hQm j)
  have hqmono : ∀ x, Monotone (fun j => q j x) := by
    intro x i j hij
    by_cases hx : x ∈ Q i
    · have hxj := hQmono hij hx
      simp [q,hx,hxj]
    · simp only [q,Set.indicator_of_notMem hx]
      exact bot_le
  have hqeq : (fun x => ⨆ j, q j x) =ᵐ[volume.restrict Ω] f := by
    filter_upwards [hcover] with x hx
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : x ∈ Q j <;> simp [q,hj]
    · obtain ⟨j,hj⟩ := hx
      exact le_iSup_of_le j (by simp [q,hj])
  have hglobal : (∫⁻ y, f y ∂volume.restrict Ω) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ y, ⨆ j, q j y ∂volume.restrict Ω := lintegral_congr_ae hqeq.symm
      _ = ⨆ j, ∫⁻ y, q j y ∂volume.restrict Ω := lintegral_iSup' hqm (Eventually.of_forall hqmono)
      _ = ⨆ j, ∫⁻ y, f y ∂volume.restrict (Q j) := by
        congr 1
        funext j
        rw [lintegral_indicator (hQm j), Measure.restrict_restrict_of_subset (hQΩ j)]
      _ ≤ _ := iSup_le hfinite
  have hC : 0 ≤ C := by
    obtain ⟨H,_hH,_hi,hE⟩ := hbound (b+1) (by linarith)
    exact (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans hE
  have hfin : (∫⁻ y, f y ∂volume.restrict Ω) ≠ ⊤ :=
    ne_of_lt (hglobal.trans_lt ENNReal.ofReal_lt_top)
  have hnonneg : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ ‖G y‖ ^ p.val :=
    Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hmeas : AEStronglyMeasurable (fun y => ‖G y‖ ^ p.val) (volume.restrict Ω) :=
    (hu.1.2.1.norm.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hint := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hmeas hnonneg hfin
  have hreal : (∫ y in Ω, ‖G y‖ ^ p.val) ≤ C := by
    have hl := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [← hl] at hglobal
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hglobal
  exact ⟨hglobal,hint,hreal⟩

end Wiener.Necessity
