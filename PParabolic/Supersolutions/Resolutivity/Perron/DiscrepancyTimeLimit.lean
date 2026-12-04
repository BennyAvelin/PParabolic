/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Resolutivity.Perron.DiscrepancyDistribution
public import PParabolic.Regularity.Continuity.PerronLegacy.TimeWindowInput
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section
namespace Wiener.Resolutivity.Perron
open Set MeasureTheory Filter Wiener LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

private theorem smoothTransition_deriv_zero_at_zero :
    deriv Real.smoothTransition 0 = 0 := by
  have hzero : Real.smoothTransition 0 = 0 :=
    Real.smoothTransition.zero_of_nonpos le_rfl
  have hmin : IsLocalMin Real.smoothTransition 0 := by
    filter_upwards with x
    rw [hzero]
    exact Real.smoothTransition.nonneg x
  have hfderiv : fderiv ℝ Real.smoothTransition 0 = 0 := hmin.fderiv_eq_zero
  change fderiv ℝ Real.smoothTransition 0 (1:ℝ) = 0
  rw [hfderiv]
  simp

private theorem cappedEnergyTimeKernel_zero_neg {ε : ℝ} (hε : 0 < ε) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (-ε) = 0 := by
  have harg : 1+(-ε)/ε = 0 := by
    field_simp [ne_of_gt hε]
    ring
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel
  rw [harg, smoothTransition_deriv_zero_at_zero]
  ring

private theorem cappedEnergyTimeLowerKernel_support {a ε : ℝ} (hε : 0 < ε) :
    Function.support (fun t : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) ⊆
      Ioo a (a+2*ε) := by
  intro t ht
  change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) ≠ 0 at ht
  have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε ht
  have hleft : a+ε ≤ t := by linarith [hs.2]
  have hright : t ≤ a+2*ε := by linarith [hs.1]
  refine ⟨lt_of_lt_of_le (by linarith) hleft, ?_⟩
  by_contra hnot
  have heq : t = a+2*ε := le_antisymm hright (le_of_not_gt hnot)
  have harg : a+ε-t = -ε := by rw [heq]; ring
  have hzero : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) = 0 := by
    rw [harg]
    exact cappedEnergyTimeKernel_zero_neg hε
  exact ht hzero

/-- The time-window limit closes the lower-semicontinuous weak comparison on
its original cylinder, for every dimension and every exponent greater than one. -/
theorem _root_.PParabolic.Supersolutions.Internal.Resolutivity.Perron.perron_discrepancy_time_limit {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) (w : PParabolic.Space n × ℝ → EReal)
    (hw : LowerSemicontinuousOn w U)
    (hAE : ∀ᵐ y ∂volume.restrict U, w y = (u y:EReal))
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (hCU : closure D ×ˢ Icc a b ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ) (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v)
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (v y:EReal) ≤ w y) :
    (∀ (δ : ℝ), 0 < δ →
      ∃ χ : PParabolic.Space n → ℝ, ∃ s : ℝ,
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, v z ≤ u z + δ) ∧
        ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ y ∈ closure D ×ˢ Icc a b,
          (δ:EReal) ≤ (v y:EReal)-w y → χ =ᶠ[𝓝 y.1] (fun _ => 1)) ∧
        a < s ∧ s < b ∧
        let Kδ : Set (PParabolic.Space n × ℝ) :=
          (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (v z:EReal)-w z}
        let F : ℝ → ℝ := fun t =>
          ∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) ∂PParabolic.FunctionSpaces.spatialMeasure D
        Integrable F (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0) ∧
        (∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
          tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
          -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo a b),
          Tendsto (fun ε => ∫ t in Ioo a b,
            F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))
            (𝓝[>] (0:ℝ)) (𝓝 (F τ))) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo a b),
          ∀ᶠ ε in 𝓝[>] (0:ℝ),
            let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε
            0 < ε ∧ a+ε ≤ τ ∧ τ+ε < b ∧
            ContDiff ℝ 1 θ ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
            HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a b ∧
            (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
            (∀ t, deriv θ t =
              PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)-PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) ∧
            Function.support (fun t : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) ⊆
              Ioo a (a+2*ε)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), F t ≤ 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ F t) ∧
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
          χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ) = 0) ∧
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
          v z-u z > δ →
            w z = (u z:EReal) ∧ z ∈ Kδ ∧ χ z.1 = 1 ∧
              0 < PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)) ∧
        (∀ ε, 0 < ε → 2*ε < s-a →
          (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) = 0) ∧
        (∀ τ ε, 0 < ε →
          (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) ≤ 0)) ∧
    (∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), v y ≤ u y) := by
  let Q := PParabolic.spaceTimeCylinder D a b
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hC : IsCompact (closure D ×ˢ Icc a b) := hb.isCompact_closure.prod isCompact_Icc
  have hQC : Q ⊆ closure D ×ˢ Icc a b := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx,ht.1.le,ht.2.le⟩
  have hQU : Q ⊆ U := hQC.trans hCU
  have hQ : IsOpen Q := ho.prod isOpen_Ioo
  have hμ : μ = volume.restrict Q := by
    change PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hAEQ : ∀ᵐ y ∂volume.restrict Q, w y = (u y:EReal) :=
    hAE.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hAEμ : ∀ᵐ y ∂μ, w y = (u y:EReal) := by rw [hμ]; exact hAEQ
  have huQ := PParabolic.IsWeakSupersolution.restrict_open p U Q hU hQ hQU u hu
  obtain ⟨Gu,hGu,_hsign⟩ := hu.2
  have hRaw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hGu
  have huI : Integrable u μ :=
    (hRaw.2.2 D ho hb.isCompact_closure a b hab hCU).value_memLp.integrable p.q_one_lt.le
  have hvI : Integrable v μ := by
    rw [hμ]
    exact (ContinuousOn.integrableOn_compact hC hvC).mono_set hQC
  have hδcert : ∀ (δ : ℝ), 0 < δ →
      ∃ χ : PParabolic.Space n → ℝ, ∃ s : ℝ,
        (∀ᵐ z ∂μ, v z ≤ u z+δ) ∧
        ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ y ∈ closure D ×ˢ Icc a b,
          (δ:EReal) ≤ (v y:EReal)-w y → χ =ᶠ[𝓝 y.1] (fun _ => 1)) ∧
        a < s ∧ s < b ∧
        let Kδ : Set (PParabolic.Space n × ℝ) :=
          (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (v z:EReal)-w z}
        let F : ℝ → ℝ := fun t =>
          ∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) ∂PParabolic.FunctionSpaces.spatialMeasure D
        Integrable F (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0) ∧
        (∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
          tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
          -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo a b),
          Tendsto (fun ε => ∫ t in Ioo a b,
            F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))
            (𝓝[>] (0:ℝ)) (𝓝 (F τ))) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo a b),
          ∀ᶠ ε in 𝓝[>] (0:ℝ),
            let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε
            0 < ε ∧ a+ε ≤ τ ∧ τ+ε < b ∧
            ContDiff ℝ 1 θ ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
            HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a b ∧
            (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
            (∀ t, deriv θ t =
              PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)-PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) ∧
            Function.support (fun t : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) ⊆
              Ioo a (a+2*ε)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), F t ≤ 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ F t) ∧
        (∀ᵐ z ∂μ, χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ) = 0) ∧
        (∀ᵐ z ∂μ,
          v z-u z > δ →
            w z = (u z:EReal) ∧ z ∈ Kδ ∧ χ z.1 = 1 ∧
              0 < PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)) ∧
        (∀ ε, 0 < ε → 2*ε < s-a →
          (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) = 0) ∧
        (∀ τ ε, 0 < ε →
          (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) ≤ 0) := by
    intro δ hδ
    obtain ⟨_hK,_hKD,_hKsp,_hKspD,χ,hχ,hcχ,hsχ,hχ01,hone,s,has,hsb,hbottom⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_discrepancy_cutoff D ho hb a b hab v w hvC
        (hw.mono hCU) hbd δ hδ
    have hone' : ∀ y ∈ closure D ×ˢ Icc a b,
        (δ:EReal) ≤ (v y:EReal)-w y → χ =ᶠ[𝓝 y.1] (fun _ => 1) := by
      intro y hy hhigh
      exact hone y ⟨hy,hhigh⟩
    let F : ℝ → ℝ := fun t =>
      ∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) ∂PParabolic.FunctionSpaces.spatialMeasure D
    let Kδ : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (v z:EReal)-w z}
    have hprofile := PParabolic.Supersolutions.Internal.Resolutivity.Perron.perron_discrepancy_distribution p U hU u hu w hw hAE
      D ho hb a b hab hCU v hvC hv hbd δ hδ χ hχ hcχ hsχ hχ01 hone' s has hsb hbottom
    rcases hprofile with ⟨_huQ,_huI,_hvI,_henergy,hFint,hFzero,_hmargin,htest⟩
    have hdis : ∀ (ρ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
        tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
        -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0 := by
      intro ρ hρ hcρ hsρ hρ01
      rcases htest ρ hρ hcρ hsρ hρ01 with
        ⟨V,_hV,_hcV,_hVD,_hχV,N,centers,radii,_hVeq,_hradii,
          α,c,β,_haα,_hαc,_hcb,_hβb,_hρac,_hQloc,_hη,
          Gv,Gu,_hGv,_hGu,_hIntTime,_hIntSpace,_hcaseLow,_hcaseHigh,
          _hspaceAE,_hspaceInt,_hres,hdis⟩
      exact hdis
    have hFle := PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_ae_nonpos_of_time_distribution_bottom_zero
      has hFint hFzero hdis
    have hFge : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ F t := by
      apply Filter.Eventually.of_forall
      intro t
      apply integral_nonneg
      intro x
      exact mul_nonneg (hχ01 x).1 (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _)
    have hwindows : ∀ᵐ τ ∂volume.restrict (Ioo a b),
        ∀ᶠ ε in 𝓝[>] (0:ℝ),
          let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε
          0 < ε ∧ a+ε ≤ τ ∧ τ+ε < b ∧
          ContDiff ℝ 1 θ ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
          HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a b ∧
          (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
          (∀ t, deriv θ t =
            PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)-PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) ∧
          Function.support (fun t : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) ⊆
            Ioo a (a+2*ε) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hsmall : 0 < min (τ-a) (b-τ) :=
        lt_min (sub_pos.mpr hτ.1) (sub_pos.mpr hτ.2)
      have hsmall' : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < min (τ-a) (b-τ) :=
        (eventually_lt_nhds hsmall).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,hsmall'] with ε hε hεsmall
      have hεa : ε < τ-a := hεsmall.trans_le (min_le_left _ _)
      have hεb : ε < b-τ := hεsmall.trans_le (min_le_right _ _)
      have hgap : a+ε ≤ τ := by linarith
      have hupper : τ+ε < b := by linarith
      let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε
      obtain ⟨hC1,hcompact,htsupport,hrange⟩ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible hε hgap hupper
      have hsmooth : ContDiff ℝ (⊤ : ℕ∞) θ := by
        simpa [θ] using PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a τ ε
      have hderiv : ∀ t, deriv θ t =
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)-PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t) := by
        intro t
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_deriv a τ ε t
      have hlower := Wiener.Resolutivity.Perron.cappedEnergyTimeLowerKernel_support (a := a) hε
      exact ⟨hε,hgap,hupper,hC1,hsmooth,hcompact,htsupport,hrange,hderiv,hlower⟩
    have hF0 : ∀ᵐ t ∂volume.restrict (Ioo a b), F t = 0 := by
      filter_upwards [hFle,hFge] with t hle hge
      exact le_antisymm hle hge
    let f : PParabolic.Space n × ℝ → ℝ := fun z =>
      χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)
    have hEi : Integrable (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)) μ := by
      have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy_of_integrable (huI.sub hvI) (-δ) 1 zero_le_one
      convert hh using 1
      funext z
      congr 1
      change v z-u z-δ = -δ-(u z-v z)
      ring
    have hfi : Integrable f μ := hEi.bdd_mul
      ((hχ.continuous.comp continuous_fst).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hχ01 z.1).1]
        exact (hχ01 z.1).2)
    have hmass : (∫ z, f z ∂μ) ≤ 0 := by
      change (∫ z, f z ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) ≤ 0
      rw [integral_prod_symm _ hfi]
      exact integral_nonpos_of_ae hFle
    have hf0 (z : PParabolic.Space n × ℝ) : 0 ≤ f z :=
      mul_nonneg (hχ01 z.1).1 (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _)
    have hmass0 : (∫ z, f z ∂μ) = 0 := le_antisymm hmass (integral_nonneg hf0)
    have hae := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp hmass0
    have hχzero : ∀ᵐ z ∂μ,
        χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ) = 0 := by
      filter_upwards [hae] with z hz
      simpa [f] using hz
    have hmem : ∀ᵐ z ∂μ, z ∈ Q := by rw [hμ]; exact ae_restrict_mem hQ.measurableSet
    have hsourceImp : ∀ᵐ z ∂μ,
        v z-u z > δ →
          w z = (u z:EReal) ∧ z ∈ Kδ ∧ χ z.1 = 1 ∧
            0 < PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ) := by
      filter_upwards [hAEμ,hmem] with z hzEq hzQ
      intro hpos
      have hhigh : (δ:EReal) ≤ (v z:EReal)-w z := by
        rw [hzEq,← EReal.coe_sub]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      have hKdelta : z ∈ Kδ := by
        simp only [Kδ,Set.mem_inter_iff,Set.mem_ofPred_eq]
        exact ⟨hQC hzQ,hhigh⟩
      have hχz : χ z.1 = 1 := (hone' z (hQC hzQ) hhigh).self_of_nhds
      have hgap : 0 < v z-u z-δ := by linarith
      exact ⟨hzEq,hKdelta,hχz,
        PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one hgap⟩
    have hfinal : ∀ᵐ z ∂μ, v z ≤ u z+δ := by
      filter_upwards [hae,hAEμ,hmem] with z hz0 hzEq hzQ
      by_contra hn
      have hpos : 0 < v z-u z-δ := by linarith
      have hhigh : (δ:EReal) ≤ (v z:EReal)-w z := by
        rw [hzEq,← EReal.coe_sub]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      have hχz : χ z.1 = 1 := (hone' z (hQC hzQ) hhigh).self_of_nhds
      change χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ) = 0 at hz0
      rw [hχz,one_mul] at hz0
      exact (PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one hpos).ne' hz0
    have hFlimit := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hFint
    have hbottomKernel (ε : ℝ) (hε : 0 < ε) (h2ε : 2*ε < s-a) :
        (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo,hFzero] with t ht hz
      by_cases hk : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) = 0
      · simp [hk]
      · have hsupp := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε hk
        have hts : t < s := by linarith [hsupp.1]
        change (∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) = 0
        rw [hz hts, zero_mul]
    have hupperKernel (τ ε : ℝ) (hε : 0 < ε) :
        (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) ≤ 0 := by
      have htimeInt :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (τ := τ) hε hFint).2.1
      have haeupper : ∀ᵐ t ∂volume.restrict (Ioo a b),
          F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t) ≤ 0 := by
        filter_upwards [hFle] with t ht
        exact mul_nonpos_of_nonpos_of_nonneg ht (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε _)
      exact integral_nonpos_of_ae haeupper
    refine ⟨χ,s,hfinal,hχ,hcχ,hsχ,hχ01,hone',has,hsb,?_,?_,hdis,hFlimit,hwindows,
      hFle,hFge,hχzero,hsourceImp,hbottomKernel,hupperKernel⟩
    · exact hFint
    · exact hFzero
  have hδorder (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ y ∂μ, v y ≤ u y+δ := by
    rcases hδcert δ hδ with ⟨χ,s,hfinal,_⟩
    exact hfinal
  refine ⟨hδcert, ?_⟩
  let δ : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hδ (j : ℕ) : 0 < δ j := inv_pos.mpr (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hbound : ∀ᵐ z ∂μ, ∀ j, v z ≤ u z+δ j :=
    ae_all_iff.mpr fun j => hδorder (δ j) (hδ j)
  rw [← hμ]
  filter_upwards [hbound] with z hz
  have hlim : Tendsto (fun j => u z+δ j) atTop (𝓝 (u z)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδlim
  exact ge_of_tendsto hlim (Eventually.of_forall hz)

end Wiener.Resolutivity.Perron
end
