/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.TransformedReactionEnergy
import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.SpatialCutoffEnergy
import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.LocalizedRawCarrier
import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.NormalizedMomentInputs
import PParabolic.Regularity.Continuity.LowSetTimeSegments
import PParabolic.Regularity.Continuity.LogarithmicClock
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Regularity.Moser.Cutoff.Measures
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Regularity

/-- Two energy gradients of the same transformed function agree on the cylinder. -/
private theorem dr8_energy_gradient_unique {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (g h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hg : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g)
    (hh : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v h) :
    g =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] h := by
  have he := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p hD hD v g h hg hh).1
  simpa only [Set.inter_self, max_self, min_self] using he

/-- The truncation gradients agree when the original energy gradients agree. -/
private theorem dr8_truncation_gradient_unique {n : ℕ}
    (μ : Measure (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → ℝ)
    (g h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (k : ℝ) (he : g =ᵐ[μ] h) :
    (fun z => if v z < k then -g z else 0) =ᵐ[μ]
      (fun z => if v z < k then -h z else 0) := by
  filter_upwards [he] with z hz
  rw [hz]

/-- A finite extended energy bound yields the corresponding real integral bound. -/
private theorem dr8_real_integral_of_lintegral_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hμ : μ Set.univ ≠ ⊤) (f : X → ℝ)
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C * μ Set.univ) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C * μ.real Set.univ := by
  have hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ) hb
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hf hf0 hfin
  refine ⟨hi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi hf0, ENNReal.ofReal_mul hC,
    ENNReal.ofReal_toReal hμ]
  exact hb

/-- Raw gradients of the same source function agree on its open domain. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_source_gradient_unique {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) {u : PParabolic.Space n × ℝ → ℝ}
    {g h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hg : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hh : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u h) :
    g =ᵐ[volume.restrict U] h := by
  obtain ⟨_,_,_,_,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
    p hU u hg.hasLocalBochnerSobolev
  have hgc := hg.hasCoherentSpatialGradient
  have hhc := hh.hasCoherentSpatialGradient
  exact (huniq g hgc.1 hgc.2).1.symm.trans (huniq h hhc.1 hhc.2).1

/-- Pull back an almost-everywhere gradient identification along the actual chart. -/
private theorem dr8_gradient_identification_pullback {n : ℕ}
    (μ ν : Measure (PParabolic.Space n × ℝ)) (F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ)
    (hF : Measure.QuasiMeasurePreserving F μ ν)
    (g h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : PParabolic.Space n × ℝ → ℝ)
    (he : g =ᵐ[ν] h) :
    (fun z => c z • g (F z)) =ᵐ[μ] (fun z => c z • h (F z)) := by
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae hF he] with z hz
  rw [hz]

/-- Transfer the extended truncation-energy bound to a second identified gradient. -/
private theorem dr8_transfer_truncated_energy {n : ℕ} (p : PParabolic.Exponent)
    (μ : Measure (PParabolic.Space n × ℝ)) (hμ : μ Set.univ ≠ ⊤)
    (v : PParabolic.Space n × ℝ → ℝ) (g h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (k C : ℝ) (hC : 0 ≤ C) (he : g =ᵐ[μ] h)
    (hmem : MemLp (fun z => if v z < k then -g z else 0) p.q μ)
    (hb : (∫⁻ z, ENNReal.ofReal
      (‖(if v z < k then -g z else 0)‖^p.val) ∂μ) ≤
        ENNReal.ofReal C * μ Set.univ) :
    Integrable (fun z => ‖(if v z < k then -h z else 0)‖^p.val) μ ∧
      (∫ z, ‖(if v z < k then -h z else 0)‖^p.val ∂μ) ≤ C * μ.real Set.univ := by
  let f : PParabolic.Space n × ℝ → ℝ := fun z => ‖(if v z < k then -g z else 0)‖^p.val
  let f' : PParabolic.Space n × ℝ → ℝ := fun z => ‖(if v z < k then -h z else 0)‖^p.val
  have heq : f =ᵐ[μ] f' := by
    filter_upwards [dr8_truncation_gradient_unique μ v g h k he] with z hz
    change ‖(if v z < k then -g z else 0)‖^p.val =
      ‖(if v z < k then -h z else 0)‖^p.val
    rw [hz]
  have hpow := hmem.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hint : Integrable f μ := memLp_one_iff_integrable.mp (by
    simpa only [p.q_toReal] using hpow)
  have hmeas : AEStronglyMeasurable f' μ := hint.1.congr heq
  have hb' : (∫⁻ z, ENNReal.ofReal (f' z) ∂μ) ≤
      ENNReal.ofReal C * μ Set.univ := by
    have heq' : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) =
        ∫⁻ z, ENNReal.ofReal (f' z) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [heq] with z hz
      rw [hz]
    rw [← heq']
    exact hb
  exact dr8_real_integral_of_lintegral_bound μ hμ f' hmeas
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _) C hC hb'

/-- The logarithmic chart preserves the identification of two source gradients. -/
private theorem dr8_actual_chart_gradient_unique {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (M ρ δ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hVU : {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U)
    (g h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hg : PParabolic.IsWeakSupersolutionWith p U u g)
    (hh : PParabolic.IsWeakSupersolutionWith p U u h) :
    (fun z : PParabolic.Space n × ℝ => (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
      g (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))) =ᵐ[
        volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ))]
    (fun z : PParabolic.Space n × ℝ => (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
      h (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))) := by
  let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let V : Set (PParabolic.Space n × ℝ) := {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+δ*M^(2-p.val)*ρ^p.val)
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
    (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
  let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
    (y+ρ•z.1, ((Ioi (0:ℝ)).piecewise
      (fun t => s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-t))) 0) z.2)
  have hsource : g =ᵐ[volume.restrict V] h :=
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_source_gradient_unique hU hg.1 hh.1).filter_mono
      (ae_mono (Measure.restrict_mono hVU le_rfl))
  have hchart := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2_claim2 hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hVU
  dsimp only at hchart
  have hF : ∀ z ∈ Ω ×ˢ Ioi (0:ℝ), Fext z = F z := by
    simpa only [Ω, Fext, F] using hchart.1.1
  have hq : Measure.QuasiMeasurePreserving Fext (volume.restrict (Ω ×ˢ Ioi (0:ℝ)))
      (volume.restrict V) := by
    simpa only [Ω,V,Fext] using hchart.1.2.2.1
  have hpull := MeasureTheory.QuasiMeasurePreserving.ae hq hsource
  have hΩopen : IsOpen Ω := by
    have hs : Ω = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < 16} := by
      ext x
      simp [Ω]
    rw [hs]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
  have hmem : ∀ᵐ z ∂volume.restrict (Ω ×ˢ Ioi (0:ℝ)), z ∈ Ω ×ˢ Ioi (0:ℝ) :=
    ae_restrict_mem (hΩopen.prod isOpen_Ioi).measurableSet
  filter_upwards [hpull,hmem] with z hz hzm
  change (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) • g (F z) =
    (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) • h (F z)
  rw [← hF z hzm, hz]

/-- Apply the energy identity in the fixed logarithmic coordinates. -/
private theorem dr8_actual_gradient_energy_transfer {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (M ρ δ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hVU : {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.IsWeakSupersolutionWith p U u G)
    (hH : PParabolic.IsWeakSupersolutionWith p U u H)
    (D : Set (PParabolic.Space n)) (a b k C : ℝ) (hC : 0 ≤ C)
    (hQ : PParabolic.spaceTimeCylinder D a b ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)))
    (hfinite : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ ≠ ⊤) :
    let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*u
      (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
      G (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
    let h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
      H (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    MemLp (fun z => if v z < k then -g z else 0) p.q μ →
    (∫⁻ z, ENNReal.ofReal (‖(if v z < k then -g z else 0)‖^p.val) ∂μ) ≤
      ENNReal.ofReal C * μ Set.univ →
    Integrable (fun z => ‖(if v z < k then -h z else 0)‖^p.val) μ ∧
      (∫ z, ‖(if v z < k then -h z else 0)‖^p.val ∂μ) ≤ C * μ.real Set.univ := by
  dsimp only
  intro hmem hb
  have he := dr8_actual_chart_gradient_unique hn p hp1 hp2 M ρ δ hM hρ hδ
    y s U hU u hu hVU G H hG hH
  have heQ := he.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))
  rw [← PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict] at heQ
  exact dr8_transfer_truncated_energy p _ hfinite _ _ _ k C hC heQ hmem hb

/-- Choose a dyadic iteration length for a prescribed positive threshold. -/
private theorem dr8_choose_index (p : PParabolic.Exponent) (H C ν : ℝ)
    (hH : 0 < H) (hC : 0 < C) (hν : 0 < ν) :
    ∃ J : ℕ, 0 < J ∧
      (((2*H)^(p.val/(p.val-1))*C^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν := by
  let A : ℝ := (2*H)^(p.val/(p.val-1))*C^(1/(p.val-1))
  let r : ℝ := p.val/(p.val-1)
  let q : ℝ := (p.val-1)/p.val
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : 0 < q := by dsimp [q]; have := p.one_lt; positivity
  have hνr : 0 < ν^r := Real.rpow_pos_of_pos hν r
  obtain ⟨J,hJ⟩ := exists_nat_gt (A/ν^r)
  have hJpos : 0 < (J:ℝ) := lt_trans (div_pos hA hνr) hJ
  have hsmall : A/(J:ℝ) ≤ ν^r := by
    apply (div_le_iff₀ hJpos).2
    exact le_of_lt (by simpa [mul_comm] using (div_lt_iff₀ hνr).1 hJ)
  have hrq : r*q = 1 := by
    dsimp [r,q]
    have hp : p.val ≠ 0 := ne_of_gt p.pos
    have hp1 : p.val-1 ≠ 0 := ne_of_gt (by linarith [p.one_lt])
    field_simp [hp,hp1]
  have hpow : (A/(J:ℝ))^q ≤ (ν^r)^q :=
    Real.rpow_le_rpow (le_of_lt (div_pos hA hJpos)) hsmall hq.le
  rw [← Real.rpow_mul hν.le, hrq, Real.rpow_one] at hpow
  exact ⟨J,by exact_mod_cast hJpos,by simpa only [A,r,q] using hpow⟩

/-- The energy and measure-to-point threshold constants are fixed before `α`
and the data. -/
private theorem dr8_G0nu_spec {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ G0 ν : ℝ, 0 < G0 ∧ 0 < ν ∧ ν < 1 ∧
    (∀ (ell : ℝ), 0 < ell →
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ →
    ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p U u →
      let a : ℝ := 2-p.val
      let T : ℝ := δ*M^a*ρ^p.val
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      ∃ Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U u Gsrc ∧
        let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
        let v : PParabolic.Space n × ℝ → ℝ := fun z =>
          M⁻¹*Real.exp (z.2/a)*u
            (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          (ρ*(M⁻¹*Real.exp (z.2/a))) •
            Gsrc (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Ioi (0:ℝ)) v g ∧
        ∀ (τ0 : ℝ), 0 < τ0 →
          let a : ℝ := 2-p.val
          let k0 : ℝ := ell*Real.exp (τ0/a)
          let H : ℝ := k0^a
          let t0 : ℝ := τ0+H
          let t1 : ℝ := τ0+2*H
          let D16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
          let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
          let χ : PParabolic.Space n → ℝ :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) 8 15
          let θ : ℝ → ℝ := fun t =>
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ0)/H)
          let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*θ z.2
          let Lx : NNReal := Real.toNNReal (1/((15:ℝ)-8))
          let Lt : NNReal := Real.toNNReal (1/H)
          (LipschitzWith Lx χ ∧
            (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
            (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n), χ x = 1) ∧
            HasCompactSupport χ ∧ Function.support χ ⊆ D16 ∧
            tsupport χ ⊆ D16 ∧ LipschitzWith Lt θ ∧
            (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
            θ τ0 = 0 ∧ θ (τ0+H) = 1 ∧
            (∀ t, |deriv θ t| ≤ 1/H) ∧
            LipschitzWith (Lx+Lt) ζ ∧
            (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
            (∀ x, ζ (x,τ0) = 0) ∧
            (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
              tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ D16) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)/7) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)/7 ∧
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H)) ∧
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D16 τ0 t1 Set.univ =
            ENNReal.ofReal ((2:ℝ)^(n+1)) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ ∧
          ∀ j : ℕ,
            let kj : ℝ := k0/(2:ℝ)^j
            let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-v z) 0
            let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              if v z < kj then -g z else 0
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D8 t0 t1 W GW ∧
            (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) ≤
              ENNReal.ofReal (G0*kj^p.val) *
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) := by
  obtain ⟨G0,hG0,henergy⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step3_claim1 hn p hp1 hp2 δ hδ
  obtain ⟨ν,hν,hν1,hthreshold⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_parent hn p hp1 hp2 δ hδ
  exact ⟨G0,ν,hG0,hν,hν1,henergy,hthreshold⟩

noncomputable def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) : ℝ :=
  Classical.choose (Wiener.Resolutivity.Regularity.dr8_G0nu_spec hn p hp1 hp2 δ hδ)

noncomputable def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) : ℝ :=
  Classical.choose (Classical.choose_spec (Wiener.Resolutivity.Regularity.dr8_G0nu_spec hn p hp1 hp2 δ hδ))

private theorem dr8_G0nu_named_spec {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ : ℝ) (hδ : 0 < δ) :
    let G0 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ
    let ν := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ
    0 < G0 ∧ 0 < ν ∧ ν < 1 ∧
    (∀ (ell : ℝ), 0 < ell →
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ →
    ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p U u →
      let a : ℝ := 2-p.val
      let T : ℝ := δ*M^a*ρ^p.val
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      ∃ Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U u Gsrc ∧
        let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
        let v : PParabolic.Space n × ℝ → ℝ := fun z =>
          M⁻¹*Real.exp (z.2/a)*u
            (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          (ρ*(M⁻¹*Real.exp (z.2/a))) •
            Gsrc (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Ioi (0:ℝ)) v g ∧
        ∀ (τ0 : ℝ), 0 < τ0 →
          let a : ℝ := 2-p.val
          let k0 : ℝ := ell*Real.exp (τ0/a)
          let H : ℝ := k0^a
          let t0 : ℝ := τ0+H
          let t1 : ℝ := τ0+2*H
          let D16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
          let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
          let χ : PParabolic.Space n → ℝ :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) 8 15
          let θ : ℝ → ℝ := fun t =>
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ0)/H)
          let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*θ z.2
          let Lx : NNReal := Real.toNNReal (1/((15:ℝ)-8))
          let Lt : NNReal := Real.toNNReal (1/H)
          (LipschitzWith Lx χ ∧
            (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
            (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n), χ x = 1) ∧
            HasCompactSupport χ ∧ Function.support χ ⊆ D16 ∧
            tsupport χ ⊆ D16 ∧ LipschitzWith Lt θ ∧
            (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
            θ τ0 = 0 ∧ θ (τ0+H) = 1 ∧
            (∀ t, |deriv θ t| ≤ 1/H) ∧
            LipschitzWith (Lx+Lt) ζ ∧
            (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
            (∀ x, ζ (x,τ0) = 0) ∧
            (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
              tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ D16) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)/7) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)/7 ∧
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H)) ∧
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D16 τ0 t1 Set.univ =
            ENNReal.ofReal ((2:ℝ)^(n+1)) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ ∧
          ∀ j : ℕ,
            let kj : ℝ := k0/(2:ℝ)^j
            let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-v z) 0
            let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              if v z < kj then -g z else 0
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D8 t0 t1 W GW ∧
            (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) ≤
              ENNReal.ofReal (G0*kj^p.val) *
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) := by
  exact Classical.choose_spec (Classical.choose_spec (dr8_G0nu_spec hn p hp1 hp2 δ hδ))

/-- The level-set estimate with fixed structural constants and an index
selected before the data. -/
private theorem dr8_step3_iteration_part {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (H1 G0 ν : ℝ) (hH1 : 0 < H1) (hG0 : 0 < G0) (hν : 0 < ν) :
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν ∧
    ∀ (y : PParabolic.Space n) (R a b k0 : ℝ), 0 < R → a < b → 0 < k0 →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
        (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g →
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b), 0 ≤ v z) →
      (∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
        (k0/(2:ℝ)^j/2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)).real
          {x | v (x,t) < k0/(2:ℝ)^(j+1)} ≤
          H1 * ∫ x in {x | k0/(2:ℝ)^(j+1) ≤ v (x,t) ∧ v (x,t) < k0/(2:ℝ)^j},
            ‖g (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)) →
      (∀ j < J,
        Integrable (fun z => ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val)
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
        (∫ z, ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val
          ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ≤
          G0*(k0/(2:ℝ)^j)^p.val *
            (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ) →
      let Q := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
      let μ := volume.restrict Q
      let A := Q ∩ {z | v z < k0/(2:ℝ)^J}
      μ.real A ≤ (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) * μ.real univ ∧
      μ.real A / μ.real univ ≤ (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ∧
      μ.real A ≤ ν * μ.real univ := by
  obtain ⟨J,hJ,hcoef⟩ := dr8_choose_index p H1 G0 ν hH1 hG0 hν
  refine ⟨J,hJ,hcoef,?_⟩
  intro y R a b k0 hR hab hk0 v g hraw hnonneg hslice henergy
  have hlow := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_complete hn p y R a b k0 H1 G0 hR hab hk0 hH1 hG0 J hJ
    v g hraw hnonneg hslice henergy
  let Q := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
  have ho : IsOpen Q := Metric.isOpen_ball.prod isOpen_Ioo
  have hpoint : (y,(a+b)/2) ∈ Q := ⟨Metric.mem_ball_self hR,by constructor <;> linarith⟩
  have hpos : 0 < volume Q := ho.measure_pos volume ⟨_,hpoint⟩
  have hbounded : Bornology.IsBounded Q := Metric.isBounded_ball.prod (Metric.isBounded_Ioo a b)
  have hQpos : 0 < (volume.restrict Q).real univ := by
    simp only [Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hbounded.measure_lt_top)
  have hquot := (div_le_iff₀ hQpos).2 hlow
  have hνbound := hlow.trans (mul_le_mul_of_nonneg_right hcoef measureReal_nonneg)
  exact ⟨hlow,hquot,hνbound⟩

/-- Select the persistence, energy, threshold and iteration witnesses in source order. -/
private theorem dr8_structural_witnesses {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ H1 : ℝ, 0 < H1 ∧
      (2:ℝ)^n * Metric.diam
          (PParabolic.HilbertVec.ofVecL n '' Metric.ball (0 : PParabolic.Space n) 8) *
          (volume (Metric.ball (0 : PParabolic.Space n) 8)).toReal ≤
        H1 * (α / 2 * (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal) ∧
    ∀ (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2),
    ∃ (δ ell G0 ν : ℝ) (hδ : 0 < δ), δ < 1 ∧ 0 < ell ∧ ell < 1 ∧
      0 < G0 ∧ 0 < ν ∧ ν < 1 ∧
    G0 = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ ∧ ν = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ ∧
    (    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
      (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U u →
        let T : ℝ := δ * M^(2-p.val) * ρ^p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        ∀ (f : PParabolic.Space n → ℝ),
          Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)))
            (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let a : ℝ := 2-p.val
            let v : PParabolic.Space n × ℝ → ℝ := fun z =>
              M⁻¹*Real.exp (z.2/a)*u
                (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              (ρ*(M⁻¹*Real.exp (z.2/a))) •
                G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            ∀ (τ0 : ℝ), 0 < τ0 →
              let k0 : ℝ := ell*Real.exp (τ0/a)
              let hwin : ℝ := k0^a
              let t0 : ℝ := τ0+hwin
              let t1 : ℝ := τ0+2*hwin
              closure (Metric.ball (0:PParabolic.Space n) 8) ×ˢ Icc t0 t1 ⊆
                ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
                (Metric.ball (0:PParabolic.Space n) 8) t0 t1 v g ∧
              (∀ᵐ t ∂volume.restrict (Ioo t0 t1),
                MeasureTheory.MemLp (fun x => v (x,t)) p.q
                  (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)) ∧
                MeasureTheory.MemLp (fun x => g (x,t)) p.q
                  (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)) ∧
                ∃ w : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball (0:PParabolic.Space n) 8),
                  w.toFun = (fun x => v (x,t)) ∧
                  w.grad = (fun x => (g (x,t)).toVec)) ∧
              (∀ᵐ t ∂volume.restrict (Ioo t0 t1), ∀ j : ℕ,
                α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
                  volume.real {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧
                    k0/(2:ℝ)^j ≤ v (x,t)}) ∧
              ∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
                (k0/(2:ℝ)^j/2) *
                  (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)).real
                    {x | v (x,t) < k0/(2:ℝ)^(j+1)} ≤
                H1 * ∫ x in {x | k0/(2:ℝ)^(j+1) ≤ v (x,t) ∧
                    v (x,t) < k0/(2:ℝ)^j}, ‖g (x,t)‖
                    ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)) ∧
    (∀ (ell : ℝ), 0 < ell →
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ →
    ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p U u →
      let a : ℝ := 2-p.val
      let T : ℝ := δ*M^a*ρ^p.val
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      ∃ Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U u Gsrc ∧
        let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
        let v : PParabolic.Space n × ℝ → ℝ := fun z =>
          M⁻¹*Real.exp (z.2/a)*u
            (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          (ρ*(M⁻¹*Real.exp (z.2/a))) •
            Gsrc (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Ioi (0:ℝ)) v g ∧
        ∀ (τ0 : ℝ), 0 < τ0 →
          let a : ℝ := 2-p.val
          let k0 : ℝ := ell*Real.exp (τ0/a)
          let H : ℝ := k0^a
          let t0 : ℝ := τ0+H
          let t1 : ℝ := τ0+2*H
          let D16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
          let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
          let χ : PParabolic.Space n → ℝ :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) 8 15
          let θ : ℝ → ℝ := fun t =>
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ0)/H)
          let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*θ z.2
          let Lx : NNReal := Real.toNNReal (1/((15:ℝ)-8))
          let Lt : NNReal := Real.toNNReal (1/H)
          (LipschitzWith Lx χ ∧
            (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
            (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n), χ x = 1) ∧
            HasCompactSupport χ ∧ Function.support χ ⊆ D16 ∧
            tsupport χ ⊆ D16 ∧ LipschitzWith Lt θ ∧
            (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
            θ τ0 = 0 ∧ θ (τ0+H) = 1 ∧
            (∀ t, |deriv θ t| ≤ 1/H) ∧
            LipschitzWith (Lx+Lt) ζ ∧
            (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
            (∀ x, ζ (x,τ0) = 0) ∧
            (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
              tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ D16) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)/7) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)/7 ∧
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H)) ∧
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D16 τ0 t1 Set.univ =
            ENNReal.ofReal ((2:ℝ)^(n+1)) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ ∧
          ∀ j : ℕ,
            let kj : ℝ := k0/(2:ℝ)^j
            let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-v z) 0
            let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              if v z < kj then -g z else 0
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D8 t0 t1 W GW ∧
            (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) ≤
              ENNReal.ofReal (G0*kj^p.val) *
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) ∧
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν := by
  obtain ⟨H1,hH1,hcoeff,hstep2⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step2_claim1_uniform hn α hα hα1
  refine ⟨H1,hH1,hcoeff,?_⟩
  intro p hp1 hp2
  obtain ⟨δ,ell,hδ,hδ1,hell,hell1,hdata⟩ := hstep2 p hp1 hp2
  let G0 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ
  let ν := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ
  obtain ⟨hG0,hν,hν1,henergy,hthreshold⟩ := dr8_G0nu_named_spec hn p hp1 hp2 δ hδ
  obtain ⟨J,hJ,hbound⟩ := dr8_choose_index p H1 G0 ν hH1 hG0 hν
  exact ⟨δ,ell,G0,ν,hδ,hδ1,hell,hell1,hG0,hν,hν1,rfl,rfl,hdata,henergy,hthreshold,J,hJ,hbound⟩

/-- Restrict an open energy carrier and its nonnegativity to the same cylinder. -/
private theorem dr8_raw_nonnegative_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U Q : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v g)
    (hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ v z) (hQU : Q ⊆ U) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v g ∧
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z) := by
  refine ⟨⟨hraw.1.mono_measure (Measure.restrict_mono hQU le_rfl),
    hraw.2.1.mono_measure (Measure.restrict_mono hQU le_rfl), ?_⟩,
    MeasureTheory.ae_mono (Measure.restrict_mono hQU le_rfl) hnonneg⟩
  intro D hD hDc a b hab hDQ
  exact hraw.2.2 D hD hDc a b hab (hDQ.trans hQU)

private theorem dr8_step3_iteration_fixed {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (H1 G0 ν : ℝ) (hH1 : 0 < H1) (hG0 : 0 < G0)
    (J : ℕ) (hJ : 0 < J)
    (hcoef : (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν) :
    ∀ (y : PParabolic.Space n) (R a b k0 : ℝ), 0 < R → a < b → 0 < k0 →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
        (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g →
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b), 0 ≤ v z) →
      (∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
        (k0/(2:ℝ)^j/2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)).real
          {x | v (x,t) < k0/(2:ℝ)^(j+1)} ≤
          H1 * ∫ x in {x | k0/(2:ℝ)^(j+1) ≤ v (x,t) ∧ v (x,t) < k0/(2:ℝ)^j},
            ‖g (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)) →
      (∀ j < J,
        Integrable (fun z => ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val)
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
        (∫ z, ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val
          ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ≤
          G0*(k0/(2:ℝ)^j)^p.val *
            (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ) →
      let Q := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
      let μ := volume.restrict Q
      let A := Q ∩ {z | v z < k0/(2:ℝ)^J}
      μ.real A ≤ (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) * μ.real univ ∧
      μ.real A / μ.real univ ≤ (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ∧
      μ.real A ≤ ν * μ.real univ := by
  intro y R a b k0 hR hab hk0 v g hraw hnonneg hslice henergy
  have hlow := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_complete hn p y R a b k0 H1 G0 hR hab hk0 hH1 hG0 J hJ
    v g hraw hnonneg hslice henergy
  let Q := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
  have ho : IsOpen Q := Metric.isOpen_ball.prod isOpen_Ioo
  have hpoint : (y,(a+b)/2) ∈ Q := ⟨Metric.mem_ball_self hR,by constructor <;> linarith⟩
  have hpos : 0 < volume Q := ho.measure_pos volume ⟨_,hpoint⟩
  have hbounded : Bornology.IsBounded Q := Metric.isBounded_ball.prod (Metric.isBounded_Ioo a b)
  have hQpos : 0 < (volume.restrict Q).real univ := by
    simp only [Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hbounded.measure_lt_top)
  have hquot := (div_le_iff₀ hQpos).2 hlow
  have hνbound := hlow.trans (mul_le_mul_of_nonneg_right hcoef measureReal_nonneg)
  exact ⟨hlow,hquot,hνbound⟩

/-- A full cylinder energy carrier supplies the open carrier on the same cylinder. -/
private theorem dr8_full_energy_to_raw_open {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.spaceTimeCylinder D a b) v g := by
  have heq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      volume.restrict (PParabolic.spaceTimeCylinder D a b) :=
    PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D a b
  refine ⟨heq ▸ h.value_memLp.aestronglyMeasurable,
    heq ▸ h.gradient_memLp.aestronglyMeasurable, ?_⟩
  intro E _hE _hEc c d hcd hsub
  by_cases hnon : E.Nonempty
  · obtain ⟨x,hx⟩ := hnon
    have hmid : (c+d)/2 ∈ Icc c d := by constructor <;> linarith
    have hED : E ⊆ D := by
      intro y hy
      exact (hsub (show (y,(c+d)/2) ∈ closure E ×ˢ Icc c d from ⟨subset_closure hy,hmid⟩)).1
    have hc : a < c := (hsub (show (x,c) ∈ closure E ×ˢ Icc c d from ⟨subset_closure hx, ⟨le_rfl,hcd.le⟩⟩)).2.1
    have hd : d < b := (hsub (show (x,d) ∈ closure E ×ˢ Icc c d from ⟨subset_closure hx, ⟨hcd.le,le_rfl⟩⟩)).2.2
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := h) hED (fun _ ht => ⟨lt_trans hc ht.1,lt_trans ht.2 hd⟩))
  · have hE : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hnon
    subst E
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) c d = 0 := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]
      exact memLp_measure_zero
    · rw [hμ]
      exact memLp_measure_zero
    · filter_upwards with t
      intro i φ _ _ _
      simp only [Measure.restrict_empty, integral_zero_measure, neg_zero]

/-- The source solution supplies nonnegativity and raw energy on the actual transformed Q. -/
private theorem dr8_actual_window_carrier {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (M ρ δ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hcover : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ
      Icc s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+δ*M^(2-p.val)*ρ^p.val)), 0 ≤ u z)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (D : Set (PParabolic.Space n)) (a b : ℝ)
    (hQ : PParabolic.spaceTimeCylinder D a b ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ))) :
    let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*u
      (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
        G (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g →
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder D a b) v g ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), 0 ≤ v z) := by
  dsimp only
  intro henergy
  obtain ⟨G',_,hrest⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_transformed_reaction_energy
    hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hcover hnonneg
  dsimp only at hrest
  rcases hrest with ⟨_,hpositive,_,_⟩
  exact ⟨dr8_full_energy_to_raw_open henergy,
    MeasureTheory.ae_mono (Measure.restrict_mono hQ le_rfl) hpositive⟩

/-- Transfer every level's energy to one fixed source gradient. -/
private theorem dr8_actual_gradient_energy_transfer_family {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (M ρ δ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hVU : {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.IsWeakSupersolutionWith p U u G)
    (hH : PParabolic.IsWeakSupersolutionWith p U u H)
    (D : Set (PParabolic.Space n)) (a b : ℝ) (k C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hQ : PParabolic.spaceTimeCylinder D a b ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)))
    (hfinite : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ ≠ ⊤) :
    let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*u
      (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
      G (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
    let h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
      H (y+ρ•z.1,s+δ*M^(2-p.val)*ρ^p.val*(1-Real.exp (-z.2)))
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    (∀ j, MemLp (fun z => if v z < k j then -g z else 0) p.q μ ∧
      (∫⁻ z, ENNReal.ofReal (‖(if v z < k j then -g z else 0)‖^p.val) ∂μ) ≤
        ENNReal.ofReal (C j) * μ Set.univ) →
    ∀ j, Integrable (fun z => ‖(if v z < k j then -h z else 0)‖^p.val) μ ∧
      (∫ z, ‖(if v z < k j then -h z else 0)‖^p.val ∂μ) ≤ C j * μ.real Set.univ := by
  dsimp only
  intro henergy j
  exact dr8_actual_gradient_energy_transfer hn p hp1 hp2 M ρ δ hM hρ hδ
    y s U hU u hu hVU G H hG hH D a b (k j) (C j) (hC j) hQ hfinite
    (henergy j).1 (henergy j).2

private theorem dr8_step3_claim2_uniform {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ H1 : ℝ, 0 < H1 ∧
    ∀ (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2),
    ∃ (δ ell G0 ν : ℝ) (hδ : 0 < δ), δ < 1 ∧ 0 < ell ∧ ell < 1 ∧
      0 < G0 ∧ 0 < ν ∧ ν < 1 ∧
    G0 = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ ∧ ν = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ ∧
    (∀ (ell : ℝ), 0 < ell →
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ →
    ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p U u →
      let a : ℝ := 2-p.val
      let T : ℝ := δ*M^a*ρ^p.val
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      ∃ Gsrc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U u Gsrc ∧
        let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
        let v : PParabolic.Space n × ℝ → ℝ := fun z =>
          M⁻¹*Real.exp (z.2/a)*u
            (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          (ρ*(M⁻¹*Real.exp (z.2/a))) •
            Gsrc (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Ioi (0:ℝ)) v g ∧
        ∀ (τ0 : ℝ), 0 < τ0 →
          let a : ℝ := 2-p.val
          let k0 : ℝ := ell*Real.exp (τ0/a)
          let H : ℝ := k0^a
          let t0 : ℝ := τ0+H
          let t1 : ℝ := τ0+2*H
          let D16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
          let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
          let χ : PParabolic.Space n → ℝ :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) 8 15
          let θ : ℝ → ℝ := fun t =>
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ0)/H)
          let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*θ z.2
          let Lx : NNReal := Real.toNNReal (1/((15:ℝ)-8))
          let Lt : NNReal := Real.toNNReal (1/H)
          (LipschitzWith Lx χ ∧
            (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
            (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n), χ x = 1) ∧
            HasCompactSupport χ ∧ Function.support χ ⊆ D16 ∧
            tsupport χ ⊆ D16 ∧ LipschitzWith Lt θ ∧
            (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
            θ τ0 = 0 ∧ θ (τ0+H) = 1 ∧
            (∀ t, |deriv θ t| ≤ 1/H) ∧
            LipschitzWith (Lx+Lt) ζ ∧
            (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
            (∀ x, ζ (x,τ0) = 0) ∧
            (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
              tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ D16) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)/7) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)/7 ∧
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H)) ∧
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D16 τ0 t1 Set.univ =
            ENNReal.ofReal ((2:ℝ)^(n+1)) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ ∧
          ∀ j : ℕ,
            let kj : ℝ := k0/(2:ℝ)^j
            let W : PParabolic.Space n × ℝ → ℝ := fun z => max (kj-v z) 0
            let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              if v z < kj then -g z else 0
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D8 t0 t1 W GW ∧
            (∫⁻ z, ENNReal.ofReal (‖GW z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1) ≤
              ENNReal.ofReal (G0*kj^p.val) *
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ) ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) ∧
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
      (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U u →
        let T : ℝ := δ*M^(2-p.val)*ρ^p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        ∀ (f : PParabolic.Space n → ℝ),
          Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)))
            (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let a : ℝ := 2-p.val
            let v : PParabolic.Space n × ℝ → ℝ := fun z =>
              M⁻¹*Real.exp (z.2/a)*u
                (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              (ρ*(M⁻¹*Real.exp (z.2/a))) •
                G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            ∀ (τ0 : ℝ), 0 < τ0 →
              let k0 : ℝ := ell*Real.exp (τ0/a)
              let hwin : ℝ := k0^a
              let t0 : ℝ := τ0+hwin
              let t1 : ℝ := τ0+2*hwin
              (∀ j : ℕ,
                (∫ z, ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val
                  ∂volume.restrict
                    (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)) ≤
                  G0*(k0/(2:ℝ)^j)^p.val *
                    (volume.restrict
                      (PParabolic.spaceTimeCylinder
                        (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real univ) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (Metric.ball (0:PParabolic.Space n) 8)
                t0 t1 v g ∧
              (∀ᵐ t ∂volume.restrict (Ioo t0 t1), ∀ j : ℕ,
                α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
                  volume.real {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧
                    k0/(2:ℝ)^j ≤ v (x,t)}) ∧
              (∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
                (k0/(2:ℝ)^j/2) *
                  (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)).real
                    {x | v (x,t) < k0/(2:ℝ)^(j+1)} ≤
                H1 * ∫ x in {x | k0/(2:ℝ)^(j+1) ≤ v (x,t) ∧
                    v (x,t) < k0/(2:ℝ)^j}, ‖g (x,t)‖
                    ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)) ∧
              PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)
                v g ∧
              (∀ᵐ z ∂volume.restrict
                (PParabolic.spaceTimeCylinder
                  (Metric.ball (0:PParabolic.Space n) 8) t0 t1), 0 ≤ v z) ∧
              (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1 ∩
                  {z | v z < k0/(2:ℝ)^J}) ≤
                (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
                  ((p.val-1)/p.val)) * (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                  univ ∧
              (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1 ∩
                  {z | v z < k0/(2:ℝ)^J}) /
                (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real univ ≤
                (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
                  ((p.val-1)/p.val)) ∧
              (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1 ∩
                  {z | v z < k0/(2:ℝ)^J}) ≤
                ν * (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                  univ ∧
              ∃ σ : ℝ, σ = ell*(2:ℝ)^(-(J:ℝ)-1) ∧ 0 < σ := by
  obtain ⟨H1,hH1,_hcoeff,hstruct⟩ := dr8_structural_witnesses hn α hα hα1
  refine ⟨H1,hH1,?_⟩
  intro p hp1 hp2
  obtain ⟨δ,ell,G0,ν,hδ,hδ1,hell,hell1,hG0,hν,hν1,hG0eq,hνeq,hBdata,hA,hDR810,J,hJ,hratio⟩ :=
    hstruct p hp1 hp2
  refine ⟨δ,ell,G0,ν,hδ,hδ1,hell,hell1,hG0,hν,hν1,hG0eq,hνeq,hA,hDR810,J,hJ,hratio,?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  obtain ⟨G,hG,hBτ⟩ := hBdata M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  obtain ⟨GA,hGA,_hrawA,hAτ⟩ := hA ell hell M ρ hM hρ s y U hU u hu hcover hnonneg
  refine ⟨G,hG,?_⟩
  dsimp only
  intro τ0 hτ0
  have hAout := hAτ τ0 hτ0
  dsimp only at hAout
  obtain ⟨_hcut,_hvol,henergy⟩ := hAout
  have hVU : {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨?_,⟨hz.2.1.le,hz.2.2.le⟩⟩
    exact subset_closure (by simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hz.1)
  let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
  let H : ℝ := k0^(2-p.val)
  let t0 : ℝ := τ0+H
  let t1 : ℝ := τ0+2*H
  let D : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
  have hk0 : 0 < k0 := by dsimp [k0]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  have hQ : PParabolic.spaceTimeCylinder D t0 t1 ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) := by
    intro z hz
    refine ⟨?_,lt_trans ht0 hz.2.1⟩
    have hcube : z.1 ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) (0:PParabolic.Space n)]
      exact hz.1
    intro i
    have hi : |z.1 i| < 8 := by simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hcube i
    linarith
  have hfinite : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 t1 Set.univ ≠ ⊤ := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    have hbounded : Bornology.IsBounded (PParabolic.spaceTimeCylinder D t0 t1) :=
      Metric.isBounded_ball.prod (Metric.isBounded_Ioo t0 t1)
    let _ : IsFiniteMeasure (volume.restrict (PParabolic.spaceTimeCylinder D t0 t1)) :=
      isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
    exact measure_ne_top _ _
  have hfull : ∀ j : ℕ,
      Integrable (fun z => ‖(if (M⁻¹*Real.exp (z.2/(2-p.val))*u
          (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))) < k0/(2:ℝ)^j then
          -((ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
            G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))) else 0)‖^p.val)
        (volume.restrict (PParabolic.spaceTimeCylinder D t0 t1)) ∧
      (∫ z, ‖(if (M⁻¹*Real.exp (z.2/(2-p.val))*u
          (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))) < k0/(2:ℝ)^j then
          -((ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
            G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))) else 0)‖^p.val
        ∂volume.restrict (PParabolic.spaceTimeCylinder D t0 t1)) ≤
      G0*(k0/(2:ℝ)^j)^p.val *
        (volume.restrict (PParabolic.spaceTimeCylinder D t0 t1)).real univ := by
    intro j
    have hEj := henergy j
    have hcoef : 0 ≤ G0*(k0/(2:ℝ)^j)^p.val := by positivity
    have htrans := dr8_actual_gradient_energy_transfer hn p hp1 hp2 M ρ δ hM hρ hδ
      y s U hU u hu hVU GA G hGA hG D t0 t1 (k0/(2:ℝ)^j)
      (G0*(k0/(2:ℝ)^j)^p.val) hcoef hQ hfinite
    dsimp only at htrans
    have hreal := htrans hEj.1.gradient_memLp hEj.2
    simpa only [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict, D, t0, t1, H, k0]
      using hreal
  have hbound := fun j => (hfull j).2
  have hBresult := hBτ τ0 hτ0
  dsimp only at hBresult
  rcases hBresult with ⟨_hclosure,hE,_hsections,hlarge,hslice⟩
  have hcov : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ
      Icc s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U := by
    intro z hz
    exact hcover ⟨subset_closure hz.1, hz.2⟩
  have hcarrier := dr8_actual_window_carrier hn p hp1 hp2 M ρ δ hM hρ hδ
    y s U hU u hu hcov hnonneg G D t0 t1 hQ hE
  obtain ⟨hraw,hpositive⟩ := hcarrier
  have hlow := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_complete hn p (0:PParabolic.Space n) 8 t0 t1 k0 H1 G0
    (by norm_num) (by dsimp [t0,t1]; linarith) hk0 hH1 hG0 J hJ _ _
    hraw hpositive (fun j _ => hslice j) (fun j _ => hfull j)
  have hlowν := hlow.trans (mul_le_mul_of_nonneg_right hratio measureReal_nonneg)
  have hQpos : 0 < (volume.restrict (PParabolic.spaceTimeCylinder D t0 t1)).real univ := by
    have ht : t0 < t1 := by dsimp [t0,t1]; linarith
    have ho : IsOpen (PParabolic.spaceTimeCylinder D t0 t1) := Metric.isOpen_ball.prod isOpen_Ioo
    have hpoint : ((0:PParabolic.Space n),(t0+t1)/2) ∈ PParabolic.spaceTimeCylinder D t0 t1 := by
      exact ⟨Metric.mem_ball_self (by norm_num),by constructor <;> linarith⟩
    have hv : 0 < volume (PParabolic.spaceTimeCylinder D t0 t1) := ho.measure_pos volume ⟨_,hpoint⟩
    have hb : Bornology.IsBounded (PParabolic.spaceTimeCylinder D t0 t1) :=
      Metric.isBounded_ball.prod (Metric.isBounded_Ioo t0 t1)
    simp only [Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (ne_of_gt hv) (ne_of_lt hb.measure_lt_top)
  have hquot := (div_le_iff₀ hQpos).2 hlow
  refine ⟨hbound,hE,hlarge,hslice,hraw,hpositive,?_,?_,?_,⟨ell*(2:ℝ)^(-(J:ℝ)-1),rfl,by positivity⟩⟩
  · simpa only [D,t0,t1,H,k0] using hlow
  · simpa only [D,t0,t1,H,k0] using hquot
  · simpa only [D,t0,t1,H,k0] using hlowν



/-- The dyadic levels obey the singular time-scaling estimate. -/
private theorem dr8_dyadic_time_scaling (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (k0 : ℝ) (hk0 : 0 < k0) (j : ℕ) :
    0 < k0/(2:ℝ)^j ∧ k0/(2:ℝ)^j ≤ k0 ∧
      (k0/(2:ℝ)^j)^2/k0^(2-p.val) ≤ (k0/(2:ℝ)^j)^p.val := by
  let k : ℝ := k0/(2:ℝ)^j
  have hpow : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkk : k ≤ k0 := by dsimp [k]; exact div_le_self hk0.le hpow
  have ha : 0 ≤ 2-p.val := by linarith
  have hcomp : k^(2-p.val) ≤ k0^(2-p.val) :=
    Real.rpow_le_rpow hk.le hkk ha
  have hden : 0 < k^(2-p.val) := Real.rpow_pos_of_pos hk _
  have hnum : k^2 = k^p.val*k^(2-p.val) := by
    calc
      k^2 = k^(2:ℝ) := by norm_num [Real.rpow_natCast]
      _ = k^(p.val+(2-p.val)) := by congr 1; ring
      _ = k^p.val*k^(2-p.val) := Real.rpow_add hk p.val (2-p.val)
  have htime : k^2/k0^(2-p.val) ≤ k^p.val := by
    calc
      _ ≤ k^2/k^(2-p.val) := div_le_div_of_nonneg_left (sq_nonneg k) hden hcomp
      _ = k^p.val := by rw [hnum]; exact mul_div_cancel_right₀ _ hden.ne'
  exact ⟨hk,hkk,htime⟩

private theorem dr8_cutoff_rhs_components {n : ℕ} (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (k k0 H δ Cgrad : ℝ) (hk : 0 < k) (hk0 : 0 < k0)
    (hH : H = k0^(2-p.val)) (hkk : k ≤ k0) (hδ : 0 < δ)
    (_hCgrad : 0 ≤ Cgrad) (V ζ : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (hV : 0 ≤ V z)
    (hζ : 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hgrad : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cgrad)
    (htime : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H) :
    δ * (max (k-V z) 0)^p.val * ζ z^(2-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤
          δ*Cgrad^p.val*k^p.val ∧
      (max (k-V z) 0)^2 * ζ z *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ k^p.val := by
  have ha : 0 < 2-p.val := by linarith
  have hW0 : 0 ≤ max (k-V z) 0 := le_max_right _ _
  have hWk : max (k-V z) 0 ≤ k := by
    exact max_le (sub_le_self _ hV) hk.le
  have hWp : (max (k-V z) 0)^p.val ≤ k^p.val :=
    Real.rpow_le_rpow hW0 hWk p.pos.le
  have hZp : ζ z^(2-p.val) ≤ 1 :=
    Real.rpow_le_one hζ.1 hζ.2 ha.le
  have hGradp :
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤ Cgrad^p.val :=
    Real.rpow_le_rpow (norm_nonneg _) hgrad p.pos.le
  have hGradp0 :
      0 ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hZp0 : 0 ≤ ζ z^(2-p.val) := Real.rpow_nonneg hζ.1 _
  have hWZ : (max (k-V z) 0)^p.val * ζ z^(2-p.val) ≤ k^p.val := by
    calc
      _ ≤ k^p.val * ζ z^(2-p.val) := mul_le_mul_of_nonneg_right hWp hZp0
      _ ≤ k^p.val * 1 := mul_le_mul_of_nonneg_left hZp (Real.rpow_nonneg (le_of_lt hk) _)
      _ = k^p.val := by ring
  have hspace :
      δ * (max (k-V z) 0)^p.val * ζ z^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤
        δ*Cgrad^p.val*k^p.val := by
    calc
      _ = δ * ((max (k-V z) 0)^p.val * ζ z^(2-p.val)) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val := by ring
      _ ≤ δ * (k^p.val * 1) * Cgrad^p.val := by
        calc
          _ ≤ δ * k^p.val *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hWZ hδ.le) hGradp0
          _ ≤ δ * k^p.val * Cgrad^p.val :=
            mul_le_mul_of_nonneg_left hGradp
              (mul_nonneg hδ.le (Real.rpow_nonneg (le_of_lt hk) _))
          _ = δ * (k^p.val * 1) * Cgrad^p.val := by ring
      _ = δ*Cgrad^p.val*k^p.val := by ring
  have hW2 : (max (k-V z) 0)^2 ≤ k^2 := by
    exact sq_le_sq' (by linarith [hW0]) hWk
  have hpow : k^(2-p.val) ≤ k0^(2-p.val) :=
    Real.rpow_le_rpow (le_of_lt hk) hkk ha.le
  have hHpos : 0 < H := by
    rw [hH]
    exact Real.rpow_pos_of_pos hk0 _
  have htimeScale : k^2/H ≤ k^p.val := by
    rw [hH]
    have hden : 0 < k^(2-p.val) := Real.rpow_pos_of_pos hk _
    have hnum : k^2 = k^p.val*k^(2-p.val) := by
      have hexp : p.val+(2-p.val)=2 := by ring
      calc
        k^2 = k^(2:ℝ) := by norm_num [Real.rpow_natCast]
        _ = k^(p.val+(2-p.val)) :=
          congrArg (fun q : ℝ => k^q) hexp.symm
        _ = k^p.val*k^(2-p.val) := Real.rpow_add hk p.val (2-p.val)
    calc
      k^2/k0^(2-p.val) ≤ k^2/k^(2-p.val) :=
        div_le_div_of_nonneg_left (sq_nonneg k) hden hpow
      _ = k^p.val := by
        rw [hnum]
        exact mul_div_cancel_right₀ _ (ne_of_gt hden)
  have htimepart :
      (max (k-V z) 0)^2 * ζ z *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ k^p.val := by
    have hWζ : (max (k-V z) 0)^2 * ζ z ≤ k^2 := by
      calc
        _ ≤ k^2 * ζ z := mul_le_mul_of_nonneg_right hW2 hζ.1
        _ ≤ k^2 * 1 := mul_le_mul_of_nonneg_left hζ.2 (sq_nonneg k)
        _ = k^2 := by ring
    calc
      _ = ((max (k-V z) 0)^2 * ζ z) *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := by ring
      _ ≤ ((max (k-V z) 0)^2 * ζ z) * (1/H) :=
        mul_le_mul_of_nonneg_left htime (mul_nonneg (sq_nonneg _) hζ.1)
      _ ≤ k^2 * (1/H) := by
        exact mul_le_mul_of_nonneg_right hWζ
          (div_nonneg (by norm_num : (0:ℝ) ≤ 1) hHpos.le)
      _ ≤ k^p.val := by simpa [div_eq_mul_inv] using htimeScale
  exact ⟨hspace,htimepart⟩

private theorem dr8_step3_complete {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ H1 : ℝ, 0 < H1 ∧
    ∀ (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2),
    ∃ (δ ell G0 ν : ℝ) (hδ : 0 < δ), δ < 1 ∧ 0 < ell ∧ ell < 1 ∧
      0 < G0 ∧ 0 < ν ∧ ν < 1 ∧
    G0 = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ ∧ ν = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) ∧
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
      (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U u →
        let T : ℝ := δ*M^(2-p.val)*ρ^p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        ∀ (f : PParabolic.Space n → ℝ),
          Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)))
            (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let a : ℝ := 2-p.val
            let v : PParabolic.Space n × ℝ → ℝ := fun z =>
              M⁻¹*Real.exp (z.2/a)*u
                (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              (ρ*(M⁻¹*Real.exp (z.2/a))) •
                G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            ∀ (τ0 : ℝ), 0 < τ0 →
              let k0 : ℝ := ell*Real.exp (τ0/a)
              let hwin : ℝ := k0^a
              let t0 : ℝ := τ0+hwin
              let t1 : ℝ := τ0+2*hwin
          let D16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
          let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
          let χ : PParabolic.Space n → ℝ :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) 8 15
          let θ : ℝ → ℝ := fun t =>
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ0)/hwin)
          let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*θ z.2
          let Lx : NNReal := Real.toNNReal (1/((15:ℝ)-8))
          let Lt : NNReal := Real.toNNReal (1/hwin)
          (LipschitzWith Lx χ ∧
            (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
            (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n), χ x = 1) ∧
            HasCompactSupport χ ∧ Function.support χ ⊆ D16 ∧
            tsupport χ ⊆ D16 ∧ LipschitzWith Lt θ ∧
            (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
            θ τ0 = 0 ∧ θ (τ0+hwin) = 1 ∧
            (∀ t, |deriv θ t| ≤ 1/hwin) ∧
            LipschitzWith (Lx+Lt) ζ ∧
            (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
            (∀ x, ζ (x,τ0) = 0) ∧
            (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) ∧
              tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ D16) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (fun z : PParabolic.Space n × ℝ => χ z.1) z‖ ≤ (n:ℝ)/7) ∧
            (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ (n:ℝ)/7 ∧
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/hwin)) ∧
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D16 τ0 t1 Set.univ =
            ENNReal.ofReal ((2:ℝ)^(n+1)) *
              PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 Set.univ ∧
          (∀ j : ℕ, 0 < k0/(2:ℝ)^j ∧ k0/(2:ℝ)^j ≤ k0 ∧
            (k0/(2:ℝ)^j)^2/hwin ≤ (k0/(2:ℝ)^j)^p.val) ∧
          (∀ j : ℕ, ∀ᵐ z ∂volume.restrict (D16 ×ˢ Ioo τ0 t1),
            0 ≤ max (k0/(2:ℝ)^j-v z) 0 ∧
              max (k0/(2:ℝ)^j-v z) 0 ≤ k0/(2:ℝ)^j) ∧
          (∀ j : ℕ, ∀ᵐ z ∂volume.restrict (D16 ×ˢ Ioo τ0 t1),
            δ*(max (k0/(2:ℝ)^j-v z) 0)^p.val * ζ z^(2-p.val) *
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤
              δ*((n:ℝ)/7)^p.val*(k0/(2:ℝ)^j)^p.val ∧
            (max (k0/(2:ℝ)^j-v z) 0)^2 * ζ z *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ (k0/(2:ℝ)^j)^p.val) ∧
          (∀ j : ℕ,
            (∫⁻ z, ENNReal.ofReal
              (δ*(max (k0/(2:ℝ)^j-v z) 0)^p.val * ζ z^(2-p.val) *
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val)
              ∂volume.restrict (D16 ×ˢ Ioo τ0 t1)) ≤
              ENNReal.ofReal (δ*((n:ℝ)/7)^p.val*(k0/(2:ℝ)^j)^p.val) *
                volume (D16 ×ˢ Ioo τ0 t1) ∧
            (∫⁻ z, ENNReal.ofReal
              ((max (k0/(2:ℝ)^j-v z) 0)^2 * ζ z *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
              ∂volume.restrict (D16 ×ˢ Ioo τ0 t1)) ≤
              ENNReal.ofReal ((k0/(2:ℝ)^j)^p.val) *
                volume (D16 ×ˢ Ioo τ0 t1)) ∧
              (∀ j : ℕ,
                (∫ z, ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val
                  ∂volume.restrict
                    (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)) ≤
                  G0*(k0/(2:ℝ)^j)^p.val *
                    (volume.restrict
                      (PParabolic.spaceTimeCylinder
                        (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real univ) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (Metric.ball (0:PParabolic.Space n) 8)
                t0 t1 v g ∧
              (∀ᵐ t ∂volume.restrict (Ioo t0 t1), ∀ j : ℕ,
                α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
                  volume.real {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧
                    k0/(2:ℝ)^j ≤ v (x,t)}) ∧
              (∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
                (k0/(2:ℝ)^j/2) *
                  (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)).real
                    {x | v (x,t) < k0/(2:ℝ)^(j+1)} ≤
                H1 * ∫ x in {x | k0/(2:ℝ)^(j+1) ≤ v (x,t) ∧
                    v (x,t) < k0/(2:ℝ)^j}, ‖g (x,t)‖
                    ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)) ∧
              PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)
                v g ∧
              (∀ᵐ z ∂volume.restrict
                (PParabolic.spaceTimeCylinder
                  (Metric.ball (0:PParabolic.Space n) 8) t0 t1), 0 ≤ v z) ∧
              (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1 ∩
                  {z | v z < k0/(2:ℝ)^J}) ≤
                (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
                  ((p.val-1)/p.val)) * (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                  univ ∧
              (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1 ∩
                  {z | v z < k0/(2:ℝ)^J}) /
                (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real univ ≤
                (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
                  ((p.val-1)/p.val)) ∧
              (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1 ∩
                  {z | v z < k0/(2:ℝ)^J}) ≤
                ν * (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                  univ ∧
              ∃ σ : ℝ, σ = ell*(2:ℝ)^(-(J:ℝ)-1) ∧ 0 < σ := by
  obtain ⟨H1,hH1,huniform⟩ := dr8_step3_claim2_uniform hn α hα hα1
  refine ⟨H1,hH1,?_⟩
  intro p hp1 hp2
  obtain ⟨δ,ell,G0,ν,hδ,hδ1,hell,hell1,hG0,hν,hν1,hG0eq,hνeq,hA,hDR810,J,hJ,hratio,hB⟩ :=
    huniform p hp1 hp2
  refine ⟨δ,ell,G0,ν,hδ,hδ1,hell,hell1,hG0,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  obtain ⟨G,hG,hBτ⟩ := hB M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  obtain ⟨GA,hGA,hraw,hAτ⟩ := hA ell hell M ρ hM hρ s y U hU u hu hcover hnonneg
  refine ⟨G,hG,?_⟩
  dsimp only
  intro τ0 hτ0
  have hAout := hAτ τ0 hτ0
  dsimp only at hAout
  obtain ⟨hcut,hvol,_⟩ := hAout
  have hk0 : 0 < ell*Real.exp (τ0/(2-p.val)) := by positivity
  have hscale := fun j => dr8_dyadic_time_scaling p hp2 _ hk0 j
  have hcover' : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Icc s (s+T) ⊆ U := by
    intro z hz
    exact hcover ⟨subset_closure hz.1,hz.2⟩
  obtain ⟨_,_,_,hpos,_,_⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_transformed_reaction_energy
    hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hcover' hnonneg
  have hsub : ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
      Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val))) ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) := by
    intro z hz
    exact ⟨hz.1,lt_trans hτ0 hz.2.1⟩
  have hpos' := hpos.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hW : ∀ j : ℕ, ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
        Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val))),
      0 ≤ max (ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j -
          M⁻¹*Real.exp (z.2/(2-p.val))*u
            (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))) 0 ∧
        max (ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j -
          M⁻¹*Real.exp (z.2/(2-p.val))*u
            (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))) 0 ≤
          ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j := by
    intro j
    have hk := (hscale j).1
    filter_upwards [hpos'] with z hz
    refine ⟨le_max_right _ _,max_le ?_ hk.le⟩
    exact sub_le_self _ hz
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    M⁻¹*Real.exp (z.2/(2-p.val))*u (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z =>
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0:PParabolic.Space n) 8 15 z.1 *
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
        ((z.2-τ0)/((ell*Real.exp (τ0/(2-p.val)))^(2-p.val)))
  have hcutcopy := hcut
  rcases hcutcopy with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hζrange,_,_,_,hζderiv⟩
  have hcomponents : ∀ j : ℕ, ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
        Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val))),
      δ*(max (ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j-v z) 0)^p.val * ζ z^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val ≤
        δ*((n:ℝ)/7)^p.val*(ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j)^p.val ∧
      (max (ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j-v z) 0)^2 * ζ z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
            (ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j)^p.val := by
    intro j
    filter_upwards [hpos'] with z hz
    exact dr8_cutoff_rhs_components p hp2 _ _ _ δ ((n:ℝ)/7)
      (hscale j).1 hk0 rfl (hscale j).2.1 hδ (by positivity) v ζ z hz
      (hζrange z) (hζderiv z).1 (hζderiv z).2
  have hcomponentIntegral : ∀ j : ℕ,
      (∫⁻ z, ENNReal.ofReal
        (δ*(max (ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j-v z) 0)^p.val * ζ z^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val)
        ∂volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
          Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val)))) ≤
        ENNReal.ofReal (δ*((n:ℝ)/7)^p.val*(ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j)^p.val) *
          volume ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
            Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val))) ∧
      (∫⁻ z, ENNReal.ofReal
        ((max (ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j-v z) 0)^2 * ζ z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
        ∂volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
          Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val)))) ≤
        ENNReal.ofReal ((ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j)^p.val) *
          volume ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
            Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val))) := by
    intro j
    constructor
    · calc
        _ ≤ ∫⁻ _z, ENNReal.ofReal
            (δ*((n:ℝ)/7)^p.val*(ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j)^p.val)
            ∂volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
              Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val))) := by
              apply lintegral_mono_ae
              filter_upwards [hcomponents j] with z hz
              exact ENNReal.ofReal_le_ofReal hz.1
        _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ]
    · calc
        _ ≤ ∫⁻ _z, ENNReal.ofReal ((ell*Real.exp (τ0/(2-p.val))/(2:ℝ)^j)^p.val)
            ∂volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ
              Ioo τ0 (τ0+2*(ell*Real.exp (τ0/(2-p.val)))^(2-p.val))) := by
              apply lintegral_mono_ae
              filter_upwards [hcomponents j] with z hz
              exact ENNReal.ofReal_le_ofReal hz.2
        _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ]
  exact ⟨hcut,hvol,hscale,hW,hcomponents,hcomponentIntegral,hBτ τ0 hτ0⟩

/-- Segment selection also applies to an arbitrary low set, by a measurable cover. -/
private theorem dr8_segment_arbitrary_low_set {n : ℕ}
    (E : Set (PParabolic.Space n)) (A : Set (PParabolic.Space n × ℝ)) (a H h ν : ℝ)
    (hE : MeasurableSet E) (hEf : volume E ≠ ⊤)
    (hsub : A ⊆ E ×ˢ Ioo a (a+H)) (hH : 0 < H) (hh : 0 < h)
    (hν : 0 < ν) (hle : h ≤ H)
    (hbound : volume.real A ≤ ν*H*volume.real E) :
    ∃ j : ℕ, j < Nat.ceil (H/h) ∧
      volume.real (A ∩ (E ×ˢ Ioo
        (a+j*(H/(Nat.ceil (H/h):ℝ)))
        (a+(j+1)*(H/(Nat.ceil (H/h):ℝ))))) ≤
        ν*(H/(Nat.ceil (H/h):ℝ))*volume.real E ∧
      h/2 < H/(Nat.ceil (H/h):ℝ) ∧
      H/(Nat.ceil (H/h):ℝ) ≤ h ∧ 0 < Nat.ceil (H/h) := by
  let Q : Set (PParabolic.Space n × ℝ) := E ×ˢ Ioo a (a+H)
  let B : Set (PParabolic.Space n × ℝ) := Q ∩ toMeasurable volume A
  have hQ : MeasurableSet Q := hE.prod measurableSet_Ioo
  have hB : MeasurableSet B := hQ.inter (measurableSet_toMeasurable _ _)
  have hAB : A ⊆ B := fun z hz => ⟨hsub hz, subset_toMeasurable _ _ hz⟩
  have hBeq : volume B = volume A := by
    apply le_antisymm
    · exact (measure_mono (Set.inter_subset_right : B ⊆ toMeasurable volume A)).trans_eq
        (by rw [measure_toMeasurable])
    · exact measure_mono hAB
  have hBbound : volume.real B ≤ ν*H*volume.real E := by
    simpa only [Measure.real, hBeq] using hbound
  obtain ⟨j,hj,hseg,hlo,hhi,hN,_⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.segment_low_measure E B a H h ν hE hEf
    hB Set.inter_subset_left hH hh hν hle hBbound
  refine ⟨j,hj,?_,hlo,hhi,hN⟩
  have hfinite : volume (B ∩ (E ×ˢ Ioo
      (a+j*(H/(Nat.ceil (H/h):ℝ)))
      (a+(j+1)*(H/(Nat.ceil (H/h):ℝ))))) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (Set.inter_subset_left))
    apply ne_top_of_le_ne_top _ (measure_mono (Set.inter_subset_left : B ⊆ Q))
    dsimp [Q]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top hEf ENNReal.ofReal_ne_top
  exact (measureReal_mono (Set.inter_subset_inter_left _ hAB) hfinite).trans hseg

/-- The selected segment lies in the source time window and has the stated length. -/
private theorem dr8_segment_endpoints (a H h : ℝ) (hH : 0 < H) (hh : 0 < h)
    (hle : h ≤ H) (j : ℕ) (hj : j < Nat.ceil (H/h)) :
    let N := Nat.ceil (H/h)
    let d : ℝ := H/(N:ℝ)
    let q : ℝ := a+(j:ℝ)*d
    let b : ℝ := a+((j:ℝ)+1)*d
    a ≤ q ∧ b ≤ a+H ∧ b-q = d ∧ h/2 ≤ d ∧ d ≤ h := by
  dsimp only
  have hN := PParabolic.Regularity.Internal.Resolutivity.Regularity.ceil_partition_length hH hh hle
  have hNr : 0 < (Nat.ceil (H/h):ℝ) := Nat.cast_pos.mpr hN.1
  have hd : 0 < H/(Nat.ceil (H/h):ℝ) := div_pos hH hNr
  have hjN : (j:ℝ)+1 ≤ (Nat.ceil (H/h):ℝ) := by exact_mod_cast hj
  have hNd : (Nat.ceil (H/h):ℝ)*(H/(Nat.ceil (H/h):ℝ)) = H :=
    mul_div_cancel₀ H hNr.ne'
  refine ⟨?_,?_,?_,hN.2.1.le,hN.2.2⟩
  · have : 0 ≤ (j:ℝ)*(H/(Nat.ceil (H/h):ℝ)) := mul_nonneg (Nat.cast_nonneg _) hd.le
    linarith
  · have hmul := mul_le_mul_of_nonneg_right hjN hd.le
    rw [hNd] at hmul
    linarith
  · ring

/-- The source's clock constants are positive and fixed before the data. -/
private theorem dr8_clock_constants {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (δ ell : ℝ) (hδ : 0 < δ) (hell : 0 < ell) (hell1 : ell < 1) (J : ℕ) :
    let σ : ℝ := ell*(1/2:ℝ)^(J+1)
    let νbase : ℝ := Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2)
    let ν0 : ℝ := min νbase (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
    let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
    let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
    let ε : ℝ := Real.exp (-τ0-2*k0^(2-p.val))
    let η : ℝ := (1/2:ℝ)*σ*Real.exp (-2*k0^(2-p.val)/(2-p.val))
    0 < σ ∧ σ < 1 ∧ 0 < νbase ∧ νbase < 1 ∧
      0 < ν0 ∧ ν0 ≤ νbase ∧ (4:ℝ)^p.val*ν0*σ^(2-p.val) < δ ∧
      0 < τ0 ∧ 0 < k0 ∧ 0 < ε ∧ ε < 1 ∧ 0 < η ∧ η < 1 := by
  dsimp only
  let σ : ℝ := ell*(1/2:ℝ)^(J+1)
  let νbase : ℝ := Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2)
  let ν0 : ℝ := min νbase (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
  let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
  let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
  let ε : ℝ := Real.exp (-τ0-2*k0^(2-p.val))
  let η : ℝ := (1/2:ℝ)*σ*Real.exp (-2*k0^(2-p.val)/(2-p.val))
  have hs0 : 0 < σ := by dsimp [σ]; positivity
  have hs1 : σ < 1 := by
    have hpow : (1/2:ℝ)^(J+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [σ]
    nlinarith
  have hspec := Classical.choose_spec (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2)
  have hb0 : 0 < νbase := hspec.1
  have hb1 : νbase < 1 := hspec.2.1
  let D : ℝ := (4:ℝ)^p.val*σ^(2-p.val)
  have hD : 0 < D := by dsimp [D]; positivity
  have hν0 : 0 < ν0 := by dsimp [ν0,D]; positivity
  have hνb : ν0 ≤ νbase := min_le_left _ _
  have hνcap : ν0 ≤ δ/(2*D) := min_le_right _ _
  have hsmall : (4:ℝ)^p.val*ν0*σ^(2-p.val) < δ := by
    have hmul := mul_le_mul_of_nonneg_right hνcap hD.le
    have hcalc : δ/(2*D)*D = δ/2 := by field_simp
    rw [hcalc] at hmul
    dsimp [D] at hmul
    nlinarith
  have ht0 : 0 < τ0 := by
    dsimp [τ0]
    apply Real.log_pos
    apply (one_lt_div (by positivity : 0 < (4:ℝ)^p.val*ν0*σ^(2-p.val))).2
    exact hsmall
  have hk0 : 0 < k0 := by dsimp [k0]; positivity
  have ha : 0 < 2-p.val := by linarith
  have hpw : 0 < k0^(2-p.val) := Real.rpow_pos_of_pos hk0 _
  have he0 : 0 < ε := Real.exp_pos _
  have he1 : ε < 1 := by dsimp [ε]; apply Real.exp_lt_one_iff.mpr; linarith
  have heta0 : 0 < η := by dsimp [η]; positivity
  have heta1 : η < 1 := by
    have he : Real.exp (-2*k0^(2-p.val)/(2-p.val)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    dsimp [η]
    nlinarith [mul_nonneg hs0.le (Real.exp_pos (-2*k0^(2-p.val)/(2-p.val))).le]
  exact ⟨hs0,hs1,hb0,hb1,hν0,hνb,hsmall,ht0,hk0,he0,he1,heta0,heta1⟩

/-- The two displayed forms of the fixed dyadic level agree. -/
private theorem dr8_sigma_identity (ell : ℝ) (J : ℕ) :
    ell*(2:ℝ)^(-(J:ℝ)-1) = ell*(1/2:ℝ)^(J+1) := by
  congr 1
  have h : -(J:ℝ)-1 = -((J+1:ℕ):ℝ) := by push_cast; ring
  rw [h, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  simp only [one_div, inv_pow]

/-- Convert a finite real low-set bound to the extended form used in the
backward measure-to-point estimate. -/
private theorem dr8_low_measure_to_ennreal {n : ℕ}
    (A : Set (PParabolic.Space n × ℝ)) (E : Set (PParabolic.Space n)) (ν d : ℝ)
    (hν : 0 ≤ ν) (hd : 0 ≤ d) (hA : volume A ≠ ⊤) (hE : volume E ≠ ⊤)
    (hbound : volume.real A ≤ ν*d*volume.real E) :
    volume A ≤ ENNReal.ofReal ν * volume E * ENNReal.ofReal d := by
  have h := ENNReal.ofReal_le_ofReal hbound
  simp only [Measure.real] at h
  rw [ENNReal.ofReal_toReal hA, ENNReal.ofReal_mul (mul_nonneg hν hd),
    ENNReal.ofReal_mul hν, ENNReal.ofReal_toReal hE] at h
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

/-- Select the low-set segment in the extended-measure form used by the
backward measure-to-point estimate. -/
private theorem dr8_select_low_segment {n : ℕ}
    (E : Set (PParabolic.Space n)) (A : Set (PParabolic.Space n × ℝ)) (a H h ν : ℝ)
    (hE : MeasurableSet E) (hEf : volume E ≠ ⊤)
    (hsub : A ⊆ E ×ˢ Ioo a (a+H)) (hH : 0 < H) (hh : 0 < h)
    (hν : 0 < ν) (hle : h ≤ H)
    (hbound : volume.real A ≤ ν*H*volume.real E) :
    ∃ q b d : ℝ, a ≤ q ∧ b ≤ a+H ∧ b-q = d ∧ h/2 ≤ d ∧ d ≤ h ∧
      volume (A ∩ (E ×ˢ Ioo q b)) ≤ ENNReal.ofReal ν * volume E * ENNReal.ofReal d := by
  obtain ⟨j,hj,hseg,hlo,hhi,hN⟩ := dr8_segment_arbitrary_low_set E A a H h ν
    hE hEf hsub hH hh hν hle hbound
  let d : ℝ := H/(Nat.ceil (H/h):ℝ)
  let q : ℝ := a+(j:ℝ)*d
  let b : ℝ := a+((j:ℝ)+1)*d
  have hends := dr8_segment_endpoints a H h hH hh hle j hj
  dsimp only at hends
  have hd : 0 < d := div_pos hH (Nat.cast_pos.mpr hN)
  have hfiniteA : volume A ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top hEf ENNReal.ofReal_ne_top
  have hfinite : volume (A ∩ (E ×ˢ Ioo q b)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfiniteA (measure_mono Set.inter_subset_left)
  have hseg' : volume.real (A ∩ (E ×ˢ Ioo q b)) ≤ ν*d*volume.real E := by
    simpa [q,b,d] using hseg
  have henn := dr8_low_measure_to_ennreal (A ∩ (E ×ˢ Ioo q b)) E ν d
    hν.le hd.le hfinite hEf hseg'
  exact ⟨q,b,d,hends.1,hends.2.1,hends.2.2.1,hends.2.2.2.1,hends.2.2.2.2,henn⟩

/-- The restricted-cylinder low-set estimate has the source's real-volume form. -/
private theorem dr8_restricted_low_bound {n : ℕ}
    (E : Set (PParabolic.Space n)) (a H ν : ℝ) (hE : MeasurableSet E) (hH : 0 ≤ H)
    (A : Set (PParabolic.Space n × ℝ))
    (hbound : (volume.restrict (E ×ˢ Ioo a (a+H))).real
        ((E ×ˢ Ioo a (a+H)) ∩ A) ≤
      ν*(volume.restrict (E ×ˢ Ioo a (a+H))).real univ) :
    volume.real ((E ×ˢ Ioo a (a+H)) ∩ A) ≤ ν*H*volume.real E := by
  have hQ : MeasurableSet (E ×ˢ Ioo a (a+H)) := hE.prod measurableSet_Ioo
  have hleft : (volume.restrict (E ×ˢ Ioo a (a+H)))
      ((E ×ˢ Ioo a (a+H)) ∩ A) = volume ((E ×ˢ Ioo a (a+H)) ∩ A) := by
    rw [Measure.restrict_apply' hQ]
    congr 1
    exact Set.inter_eq_left.mpr Set.inter_subset_left
  have hvol : volume (E ×ˢ Ioo a (a+H)) = volume E * ENNReal.ofReal H := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    congr 1
    ring
  simp only [Measure.real, hleft, Measure.restrict_apply_univ, hvol,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hH] at hbound
  simpa only [Measure.real, mul_assoc, mul_comm, mul_left_comm] using hbound

/-- Apply the segment and backward positivity estimates to the actual logarithmic transform. -/
private theorem dr8_actual_segment_part {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (δ ell ν τ0 : ℝ)
    (hδ : 0 < δ) (hell : 0 < ell) (hν : 0 < ν) (hτ0 : 0 < τ0)
    (J : ℕ) (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ)
    (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ
      Icc s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U)
    (hnonneg : ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ
      Ioo s (s+δ*M^(2-p.val)*ρ^p.val)), 0 ≤ u z)
    (hthreshold : ∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) :
    let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
    let H : ℝ := k0^(2-p.val)
    let kj : ℝ := k0/(2:ℝ)^J
    let T : ℝ := δ*M^(2-p.val)*ρ^p.val
    let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*
      u (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
    let Q := PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) (τ0+H) (τ0+2*H)
    (volume.restrict Q).real (Q ∩ {z | v z < kj}) ≤ ν*(volume.restrict Q).real univ →
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      ∃ q b d : ℝ,
        τ0+H ≤ q ∧ b ≤ τ0+2*H ∧ b-q = d ∧ kj^(2-p.val)/2 ≤ d ∧
        d ≤ kj^(2-p.val) ∧
        volume ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) ×ˢ Ioo q b) ∩ {z | v z < kj}) ≤
          ENNReal.ofReal ν * volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n)) * ENNReal.ofReal d ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n) ×ˢ Ioo (b-d/4) b),
          kj/2 ≤ v z) := by
  dsimp only
  intro hlow
  let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
  let H : ℝ := k0^(2-p.val)
  let kj : ℝ := k0/(2:ℝ)^J
  let T : ℝ := δ*M^(2-p.val)*ρ^p.val
  let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*
    u (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  let E : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
  let Q : Set (PParabolic.Space n × ℝ) := E ×ˢ Ioo (τ0+H) (τ0+2*H)
  let A : Set (PParabolic.Space n × ℝ) := Q ∩ {z | v z < kj}
  have hk0 : 0 < k0 := by dsimp [k0]; positivity
  have hscale := dr8_dyadic_time_scaling p hp2 k0 hk0 J
  have hH : 0 < H := by dsimp [H]; positivity
  have hkj : 0 < kj := hscale.1
  have hh : 0 < kj^(2-p.val) := Real.rpow_pos_of_pos hkj _
  have hle : kj^(2-p.val) ≤ H := Real.rpow_le_rpow hkj.le hscale.2.1 (by linarith)
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  have hEf : volume E ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hqeq : τ0+H+H = τ0+2*H := by ring
  have hlow' : volume.real A ≤ ν*H*volume.real E := by
    have hl := dr8_restricted_low_bound E (τ0+H) H ν hE hH.le {z | v z < kj} (by
      simpa only [Q, E, v, kj, H, k0, T, hqeq, PParabolic.spaceTimeCylinder] using hlow)
    simpa only [A,Q,hqeq] using hl
  obtain ⟨q,b,d,hq,hb,hd,hlo,hhi,hmeasure⟩ :=
    dr8_select_low_segment E A (τ0+H) H (kj^(2-p.val)) ν hE hEf
      (by simpa only [A,Q,hqeq] using Set.inter_subset_left) hH hh hν hle hlow'
  have hcover' : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Icc s (s+T) ⊆ U := by
    intro z hz
    exact hcover ⟨subset_closure hz.1,hz.2⟩
  obtain ⟨G,hG,hraw,hpos,hweak,_⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_transformed_reaction_energy
    hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hcover' hnonneg
  let Ω : Set (PParabolic.Space n × ℝ) := {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)
  have hΩopen : IsOpen Ω := by
    have hcube : IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0:PParabolic.Space n)) := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) (0:PParabolic.Space n)]
      exact Metric.isOpen_ball
    simpa [Ω,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hcube.prod isOpen_Ioi
  have hsubcube : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n)) ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) (0:PParabolic.Space n)]
    intro x hx i
    have hx' : x ∈ Metric.closedBall (0:PParabolic.Space n) 8 :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx
    have hnorm : ‖x‖ ≤ 8 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx'
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    linarith
  have hclosed : closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ
      Icc (b-d) b ⊆ Ω := by
    intro z hz
    refine ⟨hsubcube ?_,?_⟩
    · simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hz.1
    · have : τ0+H ≤ b-d := by linarith
      exact lt_of_lt_of_le hτ0 (le_trans (by linarith [hH] : τ0 ≤ τ0+H) (le_trans this hz.2.1))
  have hset : A ∩ (E ×ˢ Ioo q b) = (E ×ˢ Ioo q b) ∩ {z | v z < kj} := by
    ext z
    simp only [A,Q,mem_inter_iff,mem_prod,mem_Ioo,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨_,_,_⟩,hlt⟩,hseg⟩
      exact ⟨hseg,hlt⟩
    · rintro ⟨⟨hzE,hzq,hzb⟩,hlt⟩
      exact ⟨⟨⟨hzE,by linarith,by linarith⟩,hlt⟩,⟨hzE,hzq,hzb⟩⟩
  rw [hset] at hmeasure
  have hCube8 : {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} = E := by
    simpa only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, Pi.zero_apply, sub_zero, E] using
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (r := (8:ℝ)) (by norm_num) (0:PParabolic.Space n)
  have hmeasure' : volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ
      Ioo (b-d) b) ∩ {z | v z < kj}) ≤
        ENNReal.ofReal ν * volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal d := by
    have hstart : b-d=q := by linarith
    simpa only [hCube8, hstart] using hmeasure
  have hp := hthreshold kj d b hkj ⟨hlo,hhi⟩ Ω hΩopen hclosed v _ (2-p.val)⁻¹
    (by positivity) hraw hweak hpos hmeasure'
  refine ⟨G,hG,q,b,d,hq,by simpa [hqeq] using hb,hd,hlo,hhi,?_,?_⟩
  · simpa only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (r := (8:ℝ)) (by norm_num) (0:PParabolic.Space n), E, v, T, kj, k0] using hmeasure
  · simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube,Ω,v,T] using hp

private theorem dr8_step4_claim1_complete {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ (δ ell H1 : ℝ) (hδ : 0 < δ), δ < 1 ∧ 0 < ell ∧ ell < 1 ∧ 0 < H1 ∧
    ∃ G0 : ℝ, 0 < G0 ∧
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
    G0 = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ ∧ ν = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) ∧
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν ∧
    let σ : ℝ := ell*(1/2:ℝ)^(J+1)
    let νbase : ℝ := Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2)
    let ν0 : ℝ := min νbase (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
    let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
    let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
    let H : ℝ := k0^(2-p.val)
    let kj : ℝ := k0/(2:ℝ)^J
    let ε : ℝ := Real.exp (-τ0-2*H)
    let η : ℝ := (1/2:ℝ)*σ*Real.exp (-2*H/(2-p.val))
    0 < σ ∧ σ < 1 ∧ 0 < νbase ∧ νbase < 1 ∧
    0 < ν0 ∧ ν0 ≤ νbase ∧ (4:ℝ)^p.val*ν0*σ^(2-p.val) < δ ∧
    0 < τ0 ∧ 0 < k0 ∧ 0 < ε ∧ ε < 1 ∧ 0 < η ∧ η < 1 ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
      (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U u →
        let T : ℝ := δ*M^(2-p.val)*ρ^p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        ∀ (f : PParabolic.Space n → ℝ),
          Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)))
            (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*
              u (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            ∃ q b d : ℝ,
              τ0+H ≤ q ∧ b ≤ τ0+2*H ∧ b-q = d ∧ kj^(2-p.val)/2 ≤ d ∧
              d ≤ kj^(2-p.val) ∧
              volume ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) ×ˢ Ioo q b) ∩ {z | v z < kj}) ≤
                ENNReal.ofReal ν * volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n)) * ENNReal.ofReal d ∧
              (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n) ×ˢ Ioo (b-d/4) b),
                kj/2 ≤ v z) := by
  obtain ⟨H1,hH1,huniform⟩ := dr8_step3_claim2_uniform hn α hα hα1
  obtain ⟨δ,ell,G0,ν,hδ,hδ1,hell,hell1,hG0,hν,hν1,hG0eq,hνeq,_hA,hDR810,J,hJ,hratio,hB⟩ :=
    huniform p hp1 hp2
  have hc := dr8_clock_constants hn p hp2 δ ell hδ hell hell1 J
  dsimp only at hc
  refine ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,G0,hG0,ν,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,?_⟩
  dsimp only
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
  intro M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  obtain ⟨G,hG,hBτ⟩ := hB M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  let σ : ℝ := ell*(1/2:ℝ)^(J+1)
  let ν0 : ℝ := min (Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2))
    (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
  let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
  have hτ : 0 < τ0 := hc.2.2.2.2.2.2.2.1
  have hstep := hBτ τ0 hτ
  dsimp only at hstep
  rcases hstep with ⟨_,_,_,_,_,_,_,_,hlow,_⟩
  exact dr8_actual_segment_part hn p hp1 hp2 δ ell ν τ0 hδ hell hν hτ J
    M ρ hM hρ s y U hU u hu hcover hnonneg hDR810 hlow

private theorem dr8_selected_transformed_slice {n : ℕ} (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (M ρ ell σ τ0 τ1 k0 kj T t1 M0 s : ℝ) (J : ℕ)
    (hM : 0 < M) (hρ : 0 < ρ)
    (hsigma : σ = ell*(1/2:ℝ)^(J+1))
    (hk0 : k0 = ell*Real.exp (τ0/(2-p.val)))
    (hkj : kj = k0/(2:ℝ)^J)
    (ht1 : t1 = s+T*(1-Real.exp (-τ1)))
    (hM0 : M0 = σ*M*Real.exp (-(τ1-τ0)/(2-p.val)))
    (y : PParabolic.Space n) (u : PParabolic.Space n × ℝ → ℝ)
    (hslice : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y), M0 ≤ u (x,t1)) :
    ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n)),
      kj/2 ≤ M⁻¹*Real.exp (τ1/(2-p.val))*u
        (y+ρ•x,s+T*(1-Real.exp (-τ1))) := by
  have ha : 0 < 2-p.val := by linarith
  have hkj' : kj = (1/2:ℝ)^J*k0 := by
    rw [hkj]
    have htwo : (1/2:ℝ) = (2:ℝ)⁻¹ := by norm_num
    rw [htwo, inv_pow]
    simp only [div_eq_mul_inv, mul_comm]
  have hksigma : kj/2 = σ*Real.exp (τ0/(2-p.val)) := by
    rw [hkj',hk0,hsigma,pow_succ]
    ring
  have hexp : Real.exp (τ1/(2-p.val))*Real.exp (-(τ1-τ0)/(2-p.val)) =
      Real.exp (τ0/(2-p.val)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [ne_of_gt ha]
    ring
  have hlevel : (M⁻¹*Real.exp (τ1/(2-p.val)))*M0 = kj/2 := by
    rw [hM0,hksigma]
    calc
      _ = (M⁻¹*M)*σ*(Real.exp (τ1/(2-p.val))*
          Real.exp (-(τ1-τ0)/(2-p.val))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (ne_of_gt hM), one_mul, hexp]
  have hpull := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff y hρ
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) (fun x => M0 ≤ u (x,t1))).mpr hslice
  have hsub : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n) ⊆
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ ⁻¹' PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y := by
    intro x hx i
    have hi : |x i| < 4 := by simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hx i
    change |y i + ρ*x i-y i| < 4*ρ
    rw [show y i + ρ*x i-y i = ρ*x i by ring, abs_mul, abs_of_pos hρ]
    nlinarith
  have hpull' := hpull.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hpull'] with x hx
  have hm := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ M⁻¹*Real.exp (τ1/(2-p.val)))
  simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, hlevel, ht1] using hm


private theorem dr8_step4_claim2_and_use_complete {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ (δ ell H1 : ℝ) (hδ : 0 < δ), δ < 1 ∧ 0 < ell ∧ ell < 1 ∧ 0 < H1 ∧
    ∃ G0 : ℝ, 0 < G0 ∧
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
    G0 = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ ∧ ν = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) ∧
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν ∧
    let σ : ℝ := ell*(1/2:ℝ)^(J+1)
    let νbase : ℝ := Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2)
    let ν0 : ℝ := min νbase (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
    let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
    let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
    let H : ℝ := k0^(2-p.val)
    let kj : ℝ := k0/(2:ℝ)^J
    let ε : ℝ := Real.exp (-τ0-2*H)
    let η : ℝ := (1/2:ℝ)*σ*Real.exp (-2*H/(2-p.val))
    0 < σ ∧ σ < 1 ∧ 0 < νbase ∧ νbase < 1 ∧
    0 < ν0 ∧ ν0 ≤ νbase ∧ (4:ℝ)^p.val*ν0*σ^(2-p.val) < δ ∧
    0 < τ0 ∧ 0 < k0 ∧ 0 < ε ∧ ε < 1 ∧ 0 < η ∧ η < 1 ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
      (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U u →
        let T : ℝ := δ*M^(2-p.val)*ρ^p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        ∀ (f : PParabolic.Space n → ℝ),
          Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)))
            (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*
              u (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            ∃ q b d : ℝ,
              τ0+H ≤ q ∧ b ≤ τ0+2*H ∧ b-q = d ∧ kj^(2-p.val)/2 ≤ d ∧
              d ≤ kj^(2-p.val) ∧
              volume ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) ×ˢ Ioo q b) ∩ {z | v z < kj}) ≤
                ENNReal.ofReal ν * volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n)) * ENNReal.ofReal d ∧
              (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n) ×ˢ Ioo (b-d/4) b),
                kj/2 ≤ v z) ∧
            ∃ τ₁ t₁ M₀ : ℝ,
        τ₁ ∈ Ioo (b-d/4) b ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n)), kj/2 ≤ v (x,τ₁)) ∧
        τ0 + k0^(2-p.val) ≤ τ₁ ∧ τ₁ ≤ τ0 + 2*k0^(2-p.val) ∧
        t₁ = s + T * (1-Real.exp (-τ₁)) ∧
        M₀ = σ*M*Real.exp (-(τ₁-τ0)/(2-p.val)) ∧
        0 < M₀ ∧ t₁ ∈ Ioo s (s+T) ∧ 0 < 4*ρ ∧
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ×ˢ
          Icc t₁ (t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val) ⊆ U ∧
        (∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)).prod
          (volume.restrict (Ioo t₁ (t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val)))),
          0 ≤ u z) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y), M₀ ≤ u (x,t₁)) ∧
        MemLp (fun x => u (x,t₁)) 1 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ r in Ioo 0 h,
            eLpNorm (fun x => u (x,t₁+r)-u (x,t₁)) 1
              (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,G0,hG0,ν,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,hstage⟩ :=
    dr8_step4_claim1_complete hn p hp1 hp2 α hα hα1
  dsimp only at hstage
  rcases hstage with ⟨hs0,hs1,hb0,hb1,hν0,hνb,hsmall,hτ0,hk0,hε0,hε1,hη0,hη1,hdata⟩
  refine ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,G0,hG0,ν,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,?_⟩
  dsimp only
  refine ⟨hs0,hs1,hb0,hb1,hν0,hνb,hsmall,hτ0,hk0,hε0,hε1,hη0,hη1,?_⟩
  intro M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  let σ : ℝ := ell*(1/2:ℝ)^(J+1)
  let ν0 : ℝ := min (Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2))
    (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
  let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
  let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
  let kj : ℝ := k0/(2:ℝ)^J
  let T : ℝ := δ*M^(2-p.val)*ρ^p.val
  obtain ⟨G,hG,q,b,d,hq,hb,hd,hlo,hhi,hmeasure,hpos⟩ :=
    hdata M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  have hkj : kj = (1/2:ℝ)^J*k0 := by
    dsimp [kj]
    have htwo : (1/2:ℝ) = (2:ℝ)⁻¹ := by norm_num
    rw [htwo, inv_pow]
    simp only [div_eq_mul_inv, mul_comm]
  obtain ⟨G',τ₁,t₁,M₀,νbase,hraw,hνbase,hνbase1,hνbound,
    hτmem,hτlo,hτhi,htdef,hMdef,hM0,hR,hcylinder,hnonneg',hslice,hmem,htrace'⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_use_dr811_hypotheses hn p hp1 hp2 M ρ δ ell σ ν0 τ0 k0 kj T J
      hM hρ hδ hell rfl rfl rfl rfl hkj rfl y s U hU u hu hcover hnonneg
      q b d hq hb hd hlo hhi hpos
  have hτpos : 0 < τ₁ := by
    have hpow : 0 < k0^(2-p.val) := Real.rpow_pos_of_pos hk0 _
    linarith only [hτ0,hpow,hτlo]
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hexp0 : 0 < Real.exp (-τ₁) := Real.exp_pos _
  have hexp1 : Real.exp (-τ₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hτpos])
  have htmem : t₁ ∈ Ioo s (s+T) := by
    rw [htdef]
    constructor <;> nlinarith only [hTpos,hexp0,hexp1]
  have hselected := dr8_selected_transformed_slice p hp2 M ρ ell σ τ0 τ₁ k0 kj T t₁ M₀ s J
    hM hρ rfl rfl rfl htdef hMdef y u hslice
  exact ⟨G',hraw,q,b,d,hq,hb,hd,hlo,hhi,hmeasure,hpos,
    τ₁,t₁,M₀,hτmem,hselected,hτlo,hτhi,htdef,hMdef,hM0,htmem,hR,hcylinder,hnonneg',hslice,hmem,htrace'⟩

private theorem dr8_step4_claim3_complete {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ (δ ell H1 : ℝ) (hδ : 0 < δ), δ < 1 ∧ 0 < ell ∧ ell < 1 ∧ 0 < H1 ∧
    ∃ G0 : ℝ, 0 < G0 ∧
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
    G0 = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ ∧ ν = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) ∧
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν ∧
    let σ : ℝ := ell*(1/2:ℝ)^(J+1)
    let νbase : ℝ := Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2)
    let ν0 : ℝ := min νbase (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
    let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
    let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
    let H : ℝ := k0^(2-p.val)
    let kj : ℝ := k0/(2:ℝ)^J
    let ε : ℝ := Real.exp (-τ0-2*H)
    let η : ℝ := (1/2:ℝ)*σ*Real.exp (-2*H/(2-p.val))
    0 < σ ∧ σ < 1 ∧ 0 < νbase ∧ νbase < 1 ∧
    0 < ν0 ∧ ν0 ≤ νbase ∧ (4:ℝ)^p.val*ν0*σ^(2-p.val) < δ ∧
    0 < τ0 ∧ 0 < k0 ∧ 0 < ε ∧ ε < 1 ∧ 0 < η ∧ η < 1 ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
      (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U u →
        let T : ℝ := δ*M^(2-p.val)*ρ^p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        ∀ (f : PParabolic.Space n → ℝ),
          Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)))
            (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*
              u (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            ∃ q b d : ℝ,
              τ0+H ≤ q ∧ b ≤ τ0+2*H ∧ b-q = d ∧ kj^(2-p.val)/2 ≤ d ∧
              d ≤ kj^(2-p.val) ∧
              volume ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) ×ˢ Ioo q b) ∩ {z | v z < kj}) ≤
                ENNReal.ofReal ν * volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n)) * ENNReal.ofReal d ∧
              (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n) ×ˢ Ioo (b-d/4) b),
                kj/2 ≤ v z) ∧
            ∃ τ₁ t₁ M₀ : ℝ,
        τ₁ ∈ Ioo (b-d/4) b ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n)), kj/2 ≤ v (x,τ₁)) ∧
        τ0 + k0^(2-p.val) ≤ τ₁ ∧ τ₁ ≤ τ0 + 2*k0^(2-p.val) ∧
        t₁ = s + T * (1-Real.exp (-τ₁)) ∧
        M₀ = σ*M*Real.exp (-(τ₁-τ0)/(2-p.val)) ∧
        0 < M₀ ∧ t₁ ∈ Ioo s (s+T) ∧ 0 < 4*ρ ∧
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ×ˢ
          Icc t₁ (t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val) ⊆ U ∧
        (∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)).prod
          (volume.restrict (Ioo t₁ (t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val)))),
          0 ≤ u z) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y), M₀ ≤ u (x,t₁)) ∧
        MemLp (fun x => u (x,t₁)) 1 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ r in Ioo 0 h,
            eLpNorm (fun x => u (x,t₁+r)-u (x,t₁)) 1
              (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
        t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val = s+T ∧
        t₁ ≤ s+(1-ε)*T ∧ η*M ≤ M₀/2 ∧
        (∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*ρ) y)).prod
          (volume.restrict (Ioo t₁ (s+T)))), M₀/2 ≤ u z) ∧
        (∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*ρ) y)).prod
          (volume.restrict (Ioo (s+(1-ε)*T) (s+T)))), η*M ≤ u z) := by
  obtain ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,G0,hG0,ν,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,hstage⟩ :=
    dr8_step4_claim2_and_use_complete hn p hp1 hp2 α hα hα1
  dsimp only at hstage
  rcases hstage with ⟨hs0,hs1,hb0,hb1,hν0,hνb,hsmall,hτ0,hk0,hε0,hε1,hη0,hη1,hdata⟩
  refine ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,G0,hG0,ν,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,?_⟩
  dsimp only
  refine ⟨hs0,hs1,hb0,hb1,hν0,hνb,hsmall,hτ0,hk0,hε0,hε1,hη0,hη1,?_⟩
  intro M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  let σ : ℝ := ell*(1/2:ℝ)^(J+1)
  let ν0 : ℝ := min (Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2))
    (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
  let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
  let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
  let T : ℝ := δ*M^(2-p.val)*ρ^p.val
  let ε : ℝ := Real.exp (-τ0-2*k0^(2-p.val))
  let η : ℝ := (1/2:ℝ)*σ*Real.exp (-2*k0^(2-p.val)/(2-p.val))
  obtain ⟨G,hG,q,b,d,hq,hb,hd,hlo,hhi,hmeasure,hpos,
    τ₁,t₁,M₀,hτmem,hselected,hτlo,hτhi,htdef,hMdef,hM0,htmem,hR,hcylinder,hnonneg',hslice,hmem,htrace'⟩ :=
    hdata M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  have hclock := PParabolic.Regularity.Internal.Resolutivity.Regularity.logarithmic_clock (p:=p.val) (δ:=δ) (ℓ:=ell) (σ:=σ) (ν:=ν0)
    (M:=M) (ρ:=ρ) (s:=s) (τ₁:=τ₁) hp1 hp2 hδ hell hs0 hν0 hM hρ hsmall
    ⟨hτlo,hτhi⟩
  dsimp only at hclock
  rcases hclock with ⟨_,_,_,_,hwindow,hheight,_,_,hend⟩
  have htime : t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val = s+T := by
    simpa only [htdef,hMdef,τ0,k0,T,σ,ν0] using hend
  have hwindow' : t₁ ≤ s+(1-ε)*T := by
    simpa only [htdef,τ0,k0,T,ε,σ,ν0] using hwindow
  have hheight' : η*M ≤ M₀/2 := by
    simpa only [hMdef,τ0,k0,η,σ,ν0] using hheight
  have htimeorder : t₁+M₀^(2-p.val)*(4*ρ)^p.val*ν0 =
      t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val := by ring
  have hclosed' : closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 4*ρ} ×ˢ
      Icc t₁ (t₁+M₀^(2-p.val)*(4*ρ)^p.val*ν0) ⊆ U := by
    simpa only [htimeorder,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hcylinder
  have hnonneg'' : ∀ᵐ z ∂((volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < 4*ρ}).prod
      (volume.restrict (Ioo t₁ (t₁+M₀^(2-p.val)*(4*ρ)^p.val*ν0)))), 0 ≤ u z := by
    simpa only [htimeorder,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hnonneg'
  have hslice' : ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < 4*ρ}, M₀ ≤ u (x,t₁) := by
    simpa only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hslice
  have hmem' : MemLp (fun x => u (x,t₁)) 1
      (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < 4*ρ}) := by simpa only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hmem
  have htrace'' : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,t₁+a)-u (x,t₁)) 1
        (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < 4*ρ})) (𝓝[>] 0) (𝓝 0) := by
    simpa only [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using htrace'
  have hforward := (Classical.choose_spec (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2)).2.2
    ν0 hν0 hνb y t₁ (4*ρ) M₀ hR hM0 U hU u G hG hclosed' hnonneg'' hslice' hmem' htrace''
  have hreceiver : ∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*ρ) y)).prod
      (volume.restrict (Ioo t₁ (s+T)))), M₀/2 ≤ u z := by
    have hradius : (4*ρ)/2 = 2*ρ := by ring
    simpa only [htimeorder,htime,hradius,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hforward
  have hsub : Ioo (s+(1-ε)*T) (s+T) ⊆ Ioo t₁ (s+T) := by
    intro t ht
    exact ⟨lt_of_le_of_lt hwindow' ht.1,ht.2⟩
  have hreceiver' := hreceiver.filter_mono (ae_mono (Measure.prod_mono le_rfl
    (Measure.restrict_mono hsub le_rfl)))
  have hterminal : ∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*ρ) y)).prod
      (volume.restrict (Ioo (s+(1-ε)*T) (s+T)))), η*M ≤ u z := by
    filter_upwards [hreceiver'] with z hz
    exact hheight'.trans hz
  exact ⟨G,hG,q,b,d,hq,hb,hd,hlo,hhi,hmeasure,hpos,τ₁,t₁,M₀,hτmem,hselected,hτlo,hτhi,
    htdef,hMdef,hM0,htmem,hR,hcylinder,hnonneg',hslice,hmem,htrace',htime,hwindow',hheight',hreceiver,hterminal⟩

/-- The source-time selection and positivity estimate use the same witness. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step4_claim2_complete := dr8_step4_claim2_and_use_complete
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_use_dr811_complete := dr8_step4_claim2_and_use_complete

/-- The singular intrinsic positivity estimate and its conclusions for the
same source data. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step4_complete := dr8_step4_claim3_complete

/-- Singular intrinsic expansion of positivity for the original source data. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_complete {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ η δ ε b : ℝ, 0 < η ∧ η < 1 ∧ 0 < δ ∧ δ < 1 ∧
      0 < ε ∧ ε < 1 ∧ 1 < b ∧
      ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
        (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ,
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := δ*M^(2-p.val)*ρ^p.val
          closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
          ∀ f : PParabolic.Space n → ℝ, Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*ρ) y ×ˢ Ioo (s+(1-ε)*T) (s+T)),
            η*M ≤ u z := by
  obtain ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,G0,hG0,ν,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,hstage⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step4_complete hn p hp1 hp2 α hα hα1
  dsimp only at hstage
  rcases hstage with ⟨hs0,hs1,hb0,hb1,hν0,hνb,hsmall,hτ0,hk0,hε0,hε1,hη0,hη1,hdata⟩
  let σ : ℝ := ell*(1/2:ℝ)^(J+1)
  let ν0 : ℝ := min (Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2))
    (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
  let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
  let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
  let ε : ℝ := Real.exp (-τ0-2*k0^(2-p.val))
  let η : ℝ := (1/2:ℝ)*σ*Real.exp (-2*k0^(2-p.val)/(2-p.val))
  refine ⟨η,δ,ε,2,hη0,hη1,hδ,hδ1,hε0,hε1,by norm_num,?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  obtain ⟨G,hG,q,b,d,hq,hb,hd,hlo,hhi,hmeasure,hpos,τ₁,t₁,M₀,hτmem,_hselected,hτlo,hτhi,
    htdef,hMdef,hM0,htmem,hR,hcylinder,hnonneg',hslice,hmem,htrace',htime,hwindow,hheight,hreceiver,hterminal⟩ :=
    hdata M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  simpa only [η,ε,τ0,ν0,σ,k0,Measure.prod_restrict, ← Measure.volume_eq_prod] using hterminal

private theorem dr8_trace_qmp_transfers_time_ae {n : ℕ}
    (D Ω : Set (PParabolic.Space n)) (J I : Set ℝ)
    (F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ) (t : ℝ → ℝ)
    (hD : MeasurableSet D) (_hΩ : MeasurableSet Ω)
    (hJ : MeasurableSet J) (_hI : MeasurableSet I)
    (P : ℝ → Prop) (hP : ∀ᵐ r ∂volume.restrict J, P r)
    (hQMP : MeasureTheory.Measure.QuasiMeasurePreserving F
      (volume.restrict (Ω ×ˢ I)) (volume.restrict (D ×ˢ J)))
    (hFtime : ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), (F z).2 = t z.2)
    (hΩpos : (volume.restrict Ω) univ ≠ 0) :
    ∀ᵐ r ∂volume.restrict I, P (t r) := by
  let N : Set ℝ := {r | ¬ P r}
  let N' : Set ℝ := MeasureTheory.toMeasurable (volume.restrict J) N
  have hN : (volume.restrict J) N = 0 := (MeasureTheory.ae_iff.mp hP)
  have hNmeas : MeasurableSet N' := MeasureTheory.measurableSet_toMeasurable _ _
  have hNsup : N ⊆ N' := MeasureTheory.subset_toMeasurable _ _
  have hN' : (volume.restrict J) N' = 0 := by
    rw [MeasureTheory.measure_toMeasurable]
    exact hN
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  let μΩ : Measure (PParabolic.Space n) := volume.restrict Ω
  let νJ : Measure ℝ := volume.restrict J
  let νI : Measure ℝ := volume.restrict I
  have hsection0 (x : PParabolic.Space n) : νJ (Prod.mk x ⁻¹' (D ×ˢ N')) = 0 := by
    by_cases hx : x ∈ D
    · have heq : Prod.mk x ⁻¹' (D ×ˢ N') = N' := by
        ext r
        simp [hx]
      rw [heq]
      simpa [νJ] using hN'
    · have heq : Prod.mk x ⁻¹' (D ×ˢ N') = ∅ := by
        ext r
        simp [hx]
      rw [heq]
      simp
  have hprodnull : μD.prod νJ (D ×ˢ N') = 0 := by
    rw [Measure.prod_apply (hD.prod hNmeas)]
    simp only [hsection0, lintegral_zero]
  have hmeasureD : volume.restrict (D ×ˢ J) = μD.prod νJ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have htargetnull : (volume.restrict (D ×ˢ J)) (D ×ˢ N') = 0 := by
    rw [hmeasureD]
    exact hprodnull
  have hprenull : (volume.restrict (Ω ×ˢ I))
      (F ⁻¹' (D ×ˢ N')) = 0 := by
    have hmap := MeasureTheory.QuasiMeasurePreserving.absolutelyContinuous hQMP htargetnull
    rw [Measure.map_apply₀ (MeasureTheory.QuasiMeasurePreserving.aemeasurable hQMP)
      (hD.prod hNmeas).nullMeasurableSet] at hmap
    exact hmap
  have htargetmem : ∀ᵐ z ∂volume.restrict (D ×ˢ J), z ∈ D ×ˢ J :=
    ae_restrict_mem (hD.prod hJ)
  have hmapmem : ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), F z ∈ D ×ˢ J :=
    MeasureTheory.QuasiMeasurePreserving.ae hQMP htargetmem
  have hset : F ⁻¹' (D ×ˢ N') = {z | F z ∈ D ×ˢ N'} := by
    ext z
    rfl
  have hbad : (volume.restrict (Ω ×ˢ I)) {z | F z ∈ D ×ˢ N'} = 0 := by
    rw [← hset]
    exact hprenull
  have hnotbad : ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), F z ∉ D ×ˢ N' := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not] using hbad
  have hproduct : ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), P (t z.2) := by
    filter_upwards [hmapmem, hnotbad, hFtime] with z hmem hnot htime
    have htimeN' : t z.2 ∉ N' := by
      intro hr
      apply hnot
      exact ⟨hmem.1, by simpa [htime] using hr⟩
    by_contra hfalse
    exact htimeN' (hNsup (by simpa [N] using hfalse))
  have hmeasureΩ : volume.restrict (Ω ×ˢ I) = μΩ.prod νI := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hproduct' : ∀ᵐ z ∂(μΩ.prod νI), P (t z.2) := by
    rw [← hmeasureΩ]
    exact hproduct
  have hswapped : ∀ᵐ z ∂(νI.prod μΩ), P (t z.1) :=
    (Measure.measurePreserving_swap (μ := νI) (ν := μΩ)).quasiMeasurePreserving.ae hproduct'
  have hsections : ∀ᵐ r ∂νI, ∀ᵐ x ∂μΩ, P (t r) :=
    Measure.ae_ae_of_ae_prod hswapped
  filter_upwards [hsections] with r hr
  by_contra hnot
  have hfalse : ∀ᵐ x ∂μΩ, False := by
    filter_upwards [hr] with x hx
    exact hnot hx
  have hzero : μΩ univ = 0 := by
    simpa using (MeasureTheory.ae_iff.mp hfalse)
  exact hΩpos (by simpa [μΩ] using hzero)

/-- A compact neighborhood carries both source integrability claims. -/
private theorem dr8_compact_source_neighborhood {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (ρ : ℝ) (hρ : 0 < ρ) (s T : ℝ) (y : PParabolic.Space n)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.IsWeakSupersolutionWith p U u G)
    (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U) :
    ∃ N : Set (PParabolic.Space n × ℝ), IsCompact N ∧
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ×ˢ Icc s (s+T) ⊆ interior N ∧ N ⊆ U ∧
      MemLp u p.q (volume.restrict N) ∧ Integrable u (volume.restrict N) := by
  let K := closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ×ˢ Icc s (s+T)
  have hK : IsCompact K := by
    dsimp [K]
    apply IsCompact.prod _ isCompact_Icc
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y]
    exact Metric.isBounded_ball.isCompact_closure
  have hKU : K ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨closure_mono ?_ hz.1, hz.2⟩
    intro x hx i
    have hi := hx i
    have hrad : (4:ℝ)*ρ < 16*ρ := by nlinarith [hρ]
    exact hi.trans hrad
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V₀, hV₀, hKV₀, hV₀U⟩ :=
    hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  let V := V₀ ∩ W
  have hVopen : IsOpen V := hV₀.inter hWo
  have hKV : K ⊆ V := fun z hz => ⟨hKV₀ hz, hKW hz⟩
  have hVsubU : closure V ⊆ U := (closure_mono inter_subset_left).trans hV₀U
  have hVcompact : IsCompact (closure V) :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  have hmem : MemLp u p.q (volume.restrict (closure V)) :=
    (hG.1.memLp_compact hU hVcompact hVsubU).1
  let _ : IsFiniteMeasure (volume.restrict (closure V)) :=
    isFiniteMeasure_restrict.mpr hVcompact.measure_lt_top.ne
  refine ⟨closure V,hVcompact,?_,hVsubU,hmem,hmem.integrable p.q_one_lt.le⟩
  exact hKV.trans (interior_maximal subset_closure hVopen)

/-- Source energy, right Lebesgue times, and their pullback by the logarithmic
time change. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_source_trace_facts {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2) (M ρ δ : ℝ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hG : PParabolic.IsWeakSupersolutionWith p U u G)
    (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ
      Icc s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U) :
    let T : ℝ := δ*M^(2-p.val)*ρ^p.val
    let D4 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y
    let D16 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y
    closure D4 ⊆ D16 ∧
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D4 s (s+T) u G ∧
    MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D4 s (s+T)) ∧
    Integrable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D4 s (s+T)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ r in Ioo 0 h,
        eLpNorm (fun x => u (x,t+r)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D4))
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ r in Ioo 0 h,
        eLpNorm (fun x => u (x,s+T*(1-Real.exp (-τ))+r)-
          u (x,s+T*(1-Real.exp (-τ)))) 1 (PParabolic.FunctionSpaces.spatialMeasure D4))
        (𝓝[>] 0) (𝓝 0)) := by
  dsimp only
  let T : ℝ := δ*M^(2-p.val)*ρ^p.val
  let D4 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y
  let D16 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y
  let Ω := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0:PParabolic.Space n)
  let J := Ioo s (s+T)
  let I := Ioi (0:ℝ)
  let t : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y+ρ•z.1,(I.piecewise t 0) z.2)
  have hT : 0 < T := by dsimp [T]; positivity
  have hD4open : IsOpen D4 := by rw [show D4=PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y from rfl,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y]; exact Metric.isOpen_ball
  have hD16open : IsOpen D16 := by rw [show D16=PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y from rfl,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y]; exact Metric.isOpen_ball
  have hΩopen : IsOpen Ω := by rw [show Ω=PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0:PParabolic.Space n) from rfl,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) 0]; exact Metric.isOpen_ball
  have hDb : Bornology.IsBounded D4 := by rw [show D4=PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y from rfl,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y]; exact Metric.isBounded_ball
  have hcompact : IsCompact (closure D4) := hDb.isCompact_closure
  have hstrict : closure D4 ⊆ D16 := by
    rw [show D4=PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y from rfl,show D16=PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y from rfl,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y,PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y]
    intro x hx
    have hx' : x ∈ Metric.closedBall y (4*ρ) := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx
    apply Metric.mem_ball.mpr
    have hx'' := Metric.mem_closedBall.mp hx'
    nlinarith
  have hcover4 : closure D4 ×ˢ Icc s (s+T) ⊆ U := by
    intro z hz
    exact hcover ⟨subset_closure (hstrict hz.1),hz.2⟩
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D4 s (s+T) u G :=
    hG.1.2.2 D4 hD4open hcompact s (s+T) (by linarith) hcover4
  let _ : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D4 s (s+T)) := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact isFiniteMeasure_restrict.mpr (hDb.prod (Metric.isBounded_Ioo s (s+T))).measure_lt_top.ne
  have hint : Integrable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D4 s (s+T)) :=
    henergy.value_memLp.integrable (Fact.out : 1 ≤ p.q)
  obtain ⟨_,_,_,htrace,_,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace
    p D4 hDb s (s+T) u G henergy
  have hgood := htrace.mono fun _ ht => ht.2.1
  have hVU : {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U := by
    intro z hz
    exact hcover ⟨subset_closure (by simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hz.1),⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hm := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2_claim2 hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hVU
  dsimp only at hm
  have hqmp : Measure.QuasiMeasurePreserving F (volume.restrict (Ω ×ˢ I))
      (volume.restrict (D16 ×ˢ J)) := by
    simpa [F, Ω, I, J, D16, t, T, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hm.1.2.2.1
  have hFtime : ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), (F z).2 = t z.2 := by
    filter_upwards [ae_restrict_mem (hΩopen.measurableSet.prod measurableSet_Ioi)] with z hz
    simp [F, I, hz.2]
  have hΩpos : (volume.restrict Ω) univ ≠ 0 := by
    have hv : 0 < volume Ω := hΩopen.measure_pos volume ⟨0,by
      dsimp [Ω]; rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num)]; simp⟩
    rw [Measure.restrict_apply_univ]
    exact ne_of_gt hv
  have htime := Wiener.Resolutivity.Regularity.dr8_trace_qmp_transfers_time_ae D16 Ω J I F t
    hD16open.measurableSet hΩopen.measurableSet measurableSet_Ioo measurableSet_Ioi _
    hgood hqmp hFtime hΩpos
  exact ⟨hstrict,henergy,henergy.value_memLp,hint,hgood,htime⟩

private theorem dr8_step4_with_trace_complete {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ (δ ell H1 : ℝ) (hδ : 0 < δ), δ < 1 ∧ 0 < ell ∧ ell < 1 ∧ 0 < H1 ∧
    ∃ G0 : ℝ, 0 < G0 ∧
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
    G0 = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8G0 hn p hp1 hp2 δ hδ ∧ ν = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8Nu hn p hp1 hp2 δ hδ ∧
    (∀ (k h b : ℝ), 0 < k →
      h ∈ Icc (k^(2-p.val)/2) (k^(2-p.val)) →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Icc (b-h) b ⊆ U →
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ),
      0 ≤ c → PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z, (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c*v z*(φ : PParabolic.Space n × ℝ → ℝ) z) ∂volume.restrict U) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ v z) →
      volume (({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} ×ˢ Ioo (b-h) b) ∩
        {z | v z < k}) ≤ ENNReal.ofReal ν *
          volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 8} * ENNReal.ofReal h →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 4} ×ˢ Ioo (b-h/4) b), k/2 ≤ v z) ∧
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν ∧
    let σ : ℝ := ell*(1/2:ℝ)^(J+1)
    let νbase : ℝ := Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2)
    let ν0 : ℝ := min νbase (δ/(2*((4:ℝ)^p.val*σ^(2-p.val))))
    let τ0 : ℝ := Real.log (δ/((4:ℝ)^p.val*ν0*σ^(2-p.val)))
    let k0 : ℝ := ell*Real.exp (τ0/(2-p.val))
    let H : ℝ := k0^(2-p.val)
    let kj : ℝ := k0/(2:ℝ)^J
    let ε : ℝ := Real.exp (-τ0-2*H)
    let η : ℝ := (1/2:ℝ)*σ*Real.exp (-2*H/(2-p.val))
    0 < σ ∧ σ < 1 ∧ 0 < νbase ∧ νbase < 1 ∧
    0 < ν0 ∧ ν0 ≤ νbase ∧ (4:ℝ)^p.val*ν0*σ^(2-p.val) < δ ∧
    0 < τ0 ∧ 0 < k0 ∧ 0 < ε ∧ ε < 1 ∧ 0 < η ∧ η < 1 ∧
    (∃ b : ℝ, b = 2 ∧ 1 < b) ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
      (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U u →
        let T : ℝ := δ*M^(2-p.val)*ρ^p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        ∀ (f : PParabolic.Space n → ℝ),
          Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)))
            (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            (∃ N : Set (PParabolic.Space n × ℝ), IsCompact N ∧
              closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ×ˢ Icc s (s+T) ⊆ interior N ∧ N ⊆ U ∧
              MemLp u p.q (volume.restrict N) ∧ Integrable u (volume.restrict N)) ∧
            closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) s (s+T) u G ∧
            MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) s (s+T)) ∧
            Integrable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) s (s+T)) ∧
            (∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
              Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ r in Ioo 0 h,
                eLpNorm (fun x => u (x,t+r)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)))
                (𝓝[>] 0) (𝓝 0)) ∧
            (∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
              Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ r in Ioo 0 h,
                eLpNorm (fun x => u (x,s+T*(1-Real.exp (-τ))+r)-
                  u (x,s+T*(1-Real.exp (-τ)))) 1 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)))
                (𝓝[>] 0) (𝓝 0)) ∧
            let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹*Real.exp (z.2/(2-p.val))*
              u (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            ∃ q b d : ℝ,
              τ0+H ≤ q ∧ b ≤ τ0+2*H ∧ b-q = d ∧ kj^(2-p.val)/2 ≤ d ∧
              d ≤ kj^(2-p.val) ∧
              volume ((PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) ×ˢ Ioo q b) ∩ {z | v z < kj}) ≤
                ENNReal.ofReal ν * volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n)) * ENNReal.ofReal d ∧
              (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n) ×ˢ Ioo (b-d/4) b),
                kj/2 ≤ v z) ∧
            ∃ τ₁ t₁ M₀ : ℝ,
        τ₁ ∈ Ioo (b-d/4) b ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0:PParabolic.Space n)), kj/2 ≤ v (x,τ₁)) ∧
        τ0 + k0^(2-p.val) ≤ τ₁ ∧ τ₁ ≤ τ0 + 2*k0^(2-p.val) ∧
        t₁ = s + T * (1-Real.exp (-τ₁)) ∧
        M₀ = σ*M*Real.exp (-(τ₁-τ0)/(2-p.val)) ∧
        0 < M₀ ∧ t₁ ∈ Ioo s (s+T) ∧ 0 < 4*ρ ∧
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ×ˢ
          Icc t₁ (t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val) ⊆ U ∧
        (∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)).prod
          (volume.restrict (Ioo t₁ (t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val)))),
          0 ≤ u z) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y), M₀ ≤ u (x,t₁)) ∧
        MemLp (fun x => u (x,t₁)) 1 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ r in Ioo 0 h,
            eLpNorm (fun x => u (x,t₁+r)-u (x,t₁)) 1
              (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
        t₁+ν0*M₀^(2-p.val)*(4*ρ)^p.val = s+T ∧
        t₁ ≤ s+(1-ε)*T ∧ η*M ≤ M₀/2 ∧
        (∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*ρ) y)).prod
          (volume.restrict (Ioo t₁ (s+T)))), M₀/2 ≤ u z) ∧
        (∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*ρ) y)).prod
          (volume.restrict (Ioo (s+(1-ε)*T) (s+T)))), η*M ≤ u z) := by
  obtain ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,G0,hG0,ν,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,hstage⟩ :=
    dr8_step4_claim3_complete hn p hp1 hp2 α hα hα1
  dsimp only at hstage
  rcases hstage with ⟨hs0,hs1,hb0,hb1,hν0,hνb,hsmall,hτ0,hk0,hε0,hε1,hη0,hη1,hdata⟩
  refine ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,G0,hG0,ν,hν,hν1,hG0eq,hνeq,hDR810,J,hJ,hratio,?_⟩
  dsimp only
  refine ⟨hs0,hs1,hb0,hb1,hν0,hνb,hsmall,hτ0,hk0,hε0,hε1,hη0,hη1,⟨2,rfl,by norm_num⟩,?_⟩
  intro M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  obtain ⟨G,hG,hrest⟩ := hdata M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  have hfacts := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_source_trace_facts hn p hp1 hp2 M ρ δ hM hρ hδ s y U hU u hu G hG hcover
  have hneighborhood := dr8_compact_source_neighborhood hn p ρ hρ s _ y U hU u G hG hcover
  exact ⟨G,hG,hneighborhood,hfacts.1,hfacts.2.1,hfacts.2.2.1,hfacts.2.2.2.1,
    hfacts.2.2.2.2.1,hfacts.2.2.2.2.2,hrest⟩

alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step4_trace_complete := dr8_step4_with_trace_complete

end Wiener.Resolutivity.Regularity
