/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Resolutivity.Corrections
public import PParabolic.Perron.Coefficient.Vocabulary
import PParabolic.Coefficient.Resolutivity.Envelope
import PParabolic.Coefficient.Resolutivity.Compactness
import PParabolic.Coefficient.Resolutivity.Estimates
import PParabolic.Coefficient.Resolutivity.Solve
import PParabolic.Coefficient.Equation.ZeroExtension
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import all PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit

/-! The positive and negative correction limits in the proof of `thm:coefficient-resolutivity`
(forthcoming revision of arXiv:2610.26466). -/

public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)
open private Wiener.LocalEnergy.Weak.tendsto_eLpNorm_one_of_bounded_eLpNorm
  from PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit

private theorem bounded_correction_value_limit {n : ℕ}
    {μ : Measure (Space n × ℝ)} [IsFiniteMeasure μ]
    {v : ℕ → Space n × ℝ → ℝ} {w : Space n × ℝ → ℝ}
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun j => v j z) atTop (𝓝 (w z)))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ j, ∀ᵐ z ∂μ, ‖v j z‖ ≤ M)
    (r : ℝ≥0∞) (hr : r ≠ 0) (hrt : r ≠ ∞) :
    MemLp w r μ ∧ (∀ j, MemLp (v j) r μ) ∧
      Tendsto (fun j => eLpNorm (v j - w) r μ) atTop (𝓝 0) := by
  have hwmeas := aestronglyMeasurable_of_tendsto_ae atTop hv hlim
  have hwbound : ∀ᵐ z ∂μ, ‖w z‖ ≤ M := by
    filter_upwards [hlim, ae_all_iff.mpr hbound] with z hz hj
    exact le_of_tendsto hz.norm (Eventually.of_forall hj)
  have hwmem : MemLp w r μ := MemLp.of_bound hwmeas M hwbound
  refine ⟨hwmem, fun j => MemLp.of_bound (hv j) M (hbound j), ?_⟩
  exact FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    hr hrt hv hwmem (memLp_const M)
    (fun j => by simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using hbound j) hlim

/-- An almost-everywhere interior gradient limit extends by zero to the reference
cylinder and inherits the finite corrections' common gradient bound. -/
private theorem ambient_correction_gradient_limit {n : ℕ} (p : Exponent)
    {Q U : Set (Space n × ℝ)} [IsFiniteMeasure (volume.restrict Q)]
    (hQ : IsOpen Q) (hU : IsOpen U) (hUQ : U ⊆ Q)
    {v : ℕ → Space n × ℝ → ℝ} {Gj : ℕ → Space n × ℝ → HilbertVec n}
    {H : Space n × ℝ → ℝ}
    (henergy : ∀ j, HasEnergyOnOpen p Q (v j) (Gj j))
    (hvzero : ∀ j, v j =ᵐ[volume.restrict (Q \ U)] 0)
    (hp : MemLp H p.q (volume.restrict Q) ∧ (∀ i, MemLp (v i) p.q (volume.restrict Q)) ∧
      Tendsto (fun i => eLpNorm (v i - H) p.q (volume.restrict Q)) atTop (𝓝 0))
    (B₀ : ℝ)
    (hB₀ : ∀ i, MemLp (Gj i) p.q (volume.restrict Q) ∧
      lpNorm (Gj i) p.q (volume.restrict Q) ≤ B₀)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {J : Space n × ℝ → HilbertVec n}
    (hJae : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => (Gj ∘ σ) j z) atTop (𝓝 (J z))) :
    MemLp (U.indicator J) p.q (volume.restrict Q) ∧
      HasEnergyOnOpen p Q H (U.indicator J) ∧ lpNorm (U.indicator J) p.q (volume.restrict Q) ≤ B₀ := by
  classical
  let μ := volume.restrict Q
  let G := U.indicator J
  have hμout : volume.restrict (Q \ U) ≤ μ :=
    Measure.restrict_mono sdiff_subset le_rfl
  have hGjzero (j : ℕ) : Gj j =ᵐ[volume.restrict (Q \ U)] 0 := by
    have hlevel := Equation.LocalEnergy.Weak.ae_coherent_gradient_eq_zero_on_level hQ
      (henergy j).coherent 0
    filter_upwards [ae_mono hμout hlevel, hvzero j] with z hz hval
    exact hz hval
  have hGambient : ∀ᵐ z ∂μ, Tendsto (fun j => (Gj ∘ σ) j z) atTop (𝓝 (G z)) := by
    have hsplit : Q = U ∪ (Q \ U) :=
      (sdiff_union_of_subset hUQ).symm.trans (union_comm _ _)
    change ∀ᵐ z ∂volume.restrict Q, _
    rw [hsplit, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hJae, ae_restrict_mem hU.measurableSet] with z hz hzU
      simpa only [G, indicator_of_mem hzU] using hz
    · filter_upwards [ae_all_iff.mpr (fun j => hGjzero (σ j)),
        ae_restrict_mem (hQ.measurableSet.diff hU.measurableSet)] with z hz hout
      rw [show G z = 0 from indicator_of_notMem hout.2 J]
      exact tendsto_const_nhds.congr (fun j => (hz j).symm)
  have hB (j : ℕ) : eLpNorm (Gj j) p.q μ ≤ ENNReal.ofReal B₀ := by
    rw [← ENNReal.ofReal_toReal (hB₀ j).1.eLpNorm_ne_top, toReal_eLpNorm (hB₀ j).1.1]
    exact ENNReal.ofReal_le_ofReal (hB₀ j).2
  have hgmeas (j : ℕ) := (hB₀ (σ j)).1.1
  have hmeasure : TendstoInMeasure μ (Gj ∘ σ) atTop G :=
    tendstoInMeasure_of_tendsto_ae hgmeas hGambient
  obtain ⟨hGmem, hGstrong⟩ := Wiener.LocalEnergy.Weak.tendsto_eLpNorm_one_of_bounded_eLpNorm
    μ p (Gj ∘ σ) G
    (fun j => (hB₀ (σ j)).1) B₀ (lpNorm_nonneg.trans (hB₀ 0).2) (fun j => hB (σ j)) hmeasure
  have hE : HasEnergyOnOpen p Q H G := by
    refine ⟨hp.1.1, hGmem.1, ?_⟩
    intro D hD hDc l r hlr hDQ
    let m := Equation.LocalEnergy.Weak.cylinderMeasure D l r
    have hm : m ≤ μ := by
      rw [show m = volume.restrict (spaceTimeCylinder D l r) from Measure.prod_restrict _ _]
      exact Measure.restrict_mono ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hDQ) le_rfl
    refine Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit p D
      (hDc.isBounded.subset subset_closure) l r (v ∘ σ) (Gj ∘ σ) H G
      (fun j => (henergy (σ j)).2.2 D hD hDc l r hlr hDQ)
      (hp.1.mono_measure hm) (hGmem.mono_measure hm) ?_ ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hp.2.2.comp hσ.tendsto_atTop) (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hm)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGstrong
        (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hm)
  have hGnorm := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun j => hB (σ j))
    hmeasure hgmeas
  have hGle : lpNorm G p.q μ ≤ B₀ := by
    rw [← toReal_eLpNorm hGmem.1, ← ENNReal.toReal_ofReal (lpNorm_nonneg.trans (hB₀ 0).2)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hGnorm
  exact ⟨hGmem, hE, hGle⟩

/-- Bounded increasing corrections converge strongly and solve the fixed shifted equation on the
exhausted domain in `thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466). -/
theorem positive_interior_correction_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (Θ : PerronDomain n)
    (hΘ : closure Θ.carrier ⊆ spaceTimeCylinder D₀ b (b + T))
    (aF : Space n × ℝ → HilbertVec n)
    (haF : MemLp aF p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (h : ℝ) (hh : 0 < h) (O : ℕ → CorrectionPartition b (b + T) n)
    (hO : ∀ j, closure (O j).carrier ⊆ Θ.carrier)
    (hmono : Monotone (fun j => (O j).carrier))
    (hex : (⋃ j, (O j).carrier) = Θ.carrier)
    (Hj : ℕ → Space n × ℝ → ℝ) (Gj : ℕ → Space n × ℝ → HilbertVec n)
    (hc : ∀ j, PParabolic.Coefficient.IsWeakSubsolutionWith p (shiftedField A aF)
      (spaceTimeCylinder D₀ b (b + T)) (Hj j) (Gj j) (fun _ => h) ∧
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF) (O j).carrier
        (Hj j) (Gj j) (fun _ => h) ∧
      ((Hj j) =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ (O j).carrier)] 0) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        0 ≤ Hj j z ∧ Hj j z ≤ h * (z.2 - b)) ∧
      Hj j ≤ᵐ[(volume.restrict (spaceTimeCylinder D₀ b (b + T)))] Hj (j + 1))
    (B₀ : ℝ) (hB₀ : ∀ i, MemLp (Gj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      lpNorm (Gj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ B₀) :
    ∃ (H : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        Tendsto (fun j => Hj j z) atTop (𝓝 (H z))) ∧
      (MemLp H p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
        (∀ i, MemLp (Hj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) ∧
        Tendsto (fun i => eLpNorm (Hj i - H) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
          atTop (𝓝 0)) ∧
      (MemLp H 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
        (∀ i, MemLp (Hj i) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) ∧
        Tendsto (fun i => eLpNorm (Hj i - H) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
          atTop (𝓝 0)) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        0 ≤ H z ∧ H z ≤ h * (z.2 - b) ∧ Monotone (fun j => Hj j z)) ∧
      (H =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ Θ.carrier)] 0) ∧
      MemLp G p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      HasEnergyOnOpen p (spaceTimeCylinder D₀ b (b + T)) H G ∧
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF) Θ.carrier H G (fun _ => h) ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
        TendstoInMeasure (volume.restrict K) Gj atTop G) ∧
      let aj := fun j => aF + Gj j
      let a := aF + G
      MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
        ∃ C : ℝ, lpNorm a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ C ∧
          ∀ j, MemLp (aj j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
            lpNorm (aj j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ C := by
  classical
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  have hD₀open : IsOpen D₀ := by
    obtain ⟨r, _, rfl⟩ := hD₀
    exact Analysis.isOpen_euclideanBall r
  have hD₀bounded : Bornology.IsBounded D₀ := by
    obtain ⟨r, _, rfl⟩ := hD₀
    exact Analysis.isBounded_euclideanBall r
  have hQ : IsOpen Q := hD₀open.prod isOpen_Ioo
  have hQbounded : Bornology.IsBounded Q :=
    hD₀bounded.prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hUQ : Θ.carrier ⊆ Q := subset_closure.trans hΘ
  have hμout : volume.restrict (Q \ Θ.carrier) ≤ μ :=
    Measure.restrict_mono sdiff_subset le_rfl
  have henergy (j : ℕ) : HasEnergyOnOpen p Q (Hj j) (Gj j) := (hc j).1.1.rawEnergy
  let H : Space n × ℝ → ℝ := fun z => ⨆ j, Hj j z
  have hpointwise : ∀ᵐ z ∂μ, Tendsto (fun j => Hj j z) atTop (𝓝 (H z)) ∧
      0 ≤ H z ∧ H z ≤ h * (z.2 - b) ∧ Monotone (fun j => Hj j z) := by
    filter_upwards [ae_all_iff.mpr (fun j => (hc j).2.2.2.1),
      ae_all_iff.mpr (fun j => (hc j).2.2.2.2)] with z hz hstep
    have hm := monotone_nat_of_le_succ hstep
    have hbdd : BddAbove (range fun j => Hj j z) :=
      ⟨h * (z.2 - b), forall_mem_range.mpr fun j => (hz j).2⟩
    exact ⟨tendsto_atTop_ciSup hm hbdd, (hz 0).1.trans (le_ciSup hbdd 0),
      ciSup_le (fun j => (hz j).2), hm⟩
  have hlim := hpointwise.mono fun _ hz => hz.1
  have hHjbound (j : ℕ) : ∀ᵐ z ∂μ, ‖Hj j z‖ ≤ h * T := by
    filter_upwards [(hc j).2.2.2.1, ae_restrict_mem hQ.measurableSet] with z hz hzQ
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2.trans (mul_le_mul_of_nonneg_left (by
      have ht : z.2 < b + T := hzQ.2.2
      linarith only [ht]) hh.le)
  have hstrong := bounded_correction_value_limit (fun j => (henergy j).1) hlim
    (mul_pos hh hT).le hHjbound
  have hp := hstrong p.q p.q_ne_zero p.q_lt_top.ne
  have h₂ := hstrong 2 (by norm_num) (by norm_num)
  have hHzero (j : ℕ) : Hj j =ᵐ[volume.restrict (Q \ Θ.carrier)] 0 :=
    (hc j).2.2.1.filter_mono
      (ae_mono (Measure.restrict_mono (sdiff_subset_sdiff_right (subset_closure.trans (hO j))) le_rfl))
  have hzero : H =ᵐ[volume.restrict (Q \ Θ.carrier)] 0 := by
    filter_upwards [ae_mono hμout hlim, ae_all_iff.mpr hHzero] with z hz hj
    exact tendsto_nhds_unique (hz.congr hj) tendsto_const_nhds
  have heq (D : Set (Space n)) (l r : ℝ) (hD : IsOpen D)
      (hK : IsCompact (closure (spaceTimeCylinder D l r)))
      (hKU : closure (spaceTimeCylinder D l r) ⊆ Θ.carrier) :
      ∃ N : ℕ, ∀ k ≥ N, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF)
        (spaceTimeCylinder D l r) (Hj k) (Gj k) (fun _ => h) := by
    obtain ⟨N, hN⟩ := hK.elim_directed_cover (fun j => (O j).carrier)
      (fun j => (hc j).2.1.1.isOpen) (hex.symm ▸ hKU)
      (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩)
    exact ⟨N, fun k hk => (hc k).2.1.restrict (hD.prod isOpen_Ioo)
      (subset_closure.trans (hN.trans (hmono hk)))⟩
  obtain ⟨J, hJeq, hJlocal, ⟨σ, hσ, hJae⟩, _⟩ :=
    shifted_local_gradient_compactness hn p ν Λ A Q Θ.carrier hQ Θ.isOpen hUQ
      aF haF (fun _ => h) (memLp_top_const h) Hj Gj H henergy hp h₂ B₀ hB₀
      (fun D l r hD _ hK hKU => heq D l r hD hK hKU)
  let G := Θ.carrier.indicator J
  have hGae {S : Set (Space n × ℝ)} (hS : S ⊆ Θ.carrier) :
      J =ᵐ[volume.restrict S] G := by
    apply ae_mono (Measure.restrict_mono hS le_rfl)
    filter_upwards [ae_restrict_mem Θ.isOpen.measurableSet] with z hz
    exact (indicator_of_mem hz J).symm
  have ⟨hGmem, hE, hGle⟩ :=
    ambient_correction_gradient_limit p hQ Θ.isOpen hUQ henergy hHzero hp B₀ hB₀ hσ hJae
  have hGEq : PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF)
      Θ.carrier H G (fun _ => h) := by
    have hdata := hJeq.1
    have htest (φ : Analysis.smoothTestSubmodule Θ.carrier) :
        weakIntegrand (shiftedField A aF) H J φ =ᵐ[volume.restrict Θ.carrier]
          weakIntegrand (shiftedField A aF) H G φ := by
      filter_upwards [hGae (Subset.rfl : Θ.carrier ⊆ Θ.carrier)] with z hz
      simp only [weakIntegrand, hz]
    have hraw : HasEnergyOnOpen p Θ.carrier H G :=
      ⟨hE.1.mono_measure (Measure.restrict_mono hUQ le_rfl),
        hE.2.1.mono_measure (Measure.restrict_mono hUQ le_rfl),
        fun D hD hDc l r hlr hsub => hE.2.2 D hD hDc l r hlr (hsub.trans hUQ)⟩
    refine ⟨⟨Θ.isOpen, hdata.localBochnerSobolev, hraw.coherent,
      fun φ => (hdata.integrableTests φ).congr (htest φ), hdata.source_memLp⟩, ?_⟩
    intro φ
    rw [← integral_congr_ae (htest φ)]
    exact hJeq.2 φ
  refine ⟨H, G, hlim, hp, h₂, hpointwise.mono (fun _ hz => hz.2), hzero, hGmem, hE, hGEq,
    fun K hK hKU => (hJlocal K hK hKU).congr_right (hGae hKU), ?_⟩
  change MemLp (aF + G) p.q μ ∧ ∃ C : ℝ, lpNorm (aF + G) p.q μ ≤ C ∧
    ∀ j, MemLp (aF + Gj j) p.q μ ∧ lpNorm (aF + Gj j) p.q μ ≤ C
  refine ⟨haF.add hGmem, lpNorm aF p.q μ + B₀,
    (lpNorm_add_le haF p.q_one_lt.le).trans (add_le_add le_rfl hGle), fun j => ?_⟩
  exact ⟨haF.add (hB₀ j).1,
    (lpNorm_add_le haF p.q_one_lt.le).trans (add_le_add le_rfl (hB₀ j).2)⟩

private theorem correction_equations_eventually {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {b c : ℝ} {U : Set (Space n × ℝ)} {O : ℕ → CorrectionPartition b c n}
    (hmono : Monotone (fun j => (O j).carrier)) (hex : (⋃ j, (O j).carrier) = U)
    {W : ∀ j, CorrectionSlabs p (O j)} {a : Space n × ℝ → HilbertVec n}
    {q : Space n × ℝ → ℝ}
    (hsolve : ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a)
      (O j).carrier (W j).value (W j).gradient q)
    (D : Set (Space n)) (l r : ℝ) (hD : IsOpen D)
    (hK : IsCompact (closure (spaceTimeCylinder D l r)))
    (hKU : closure (spaceTimeCylinder D l r) ⊆ U) :
    ∃ N : ℕ, ∀ k ≥ N, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a)
      (spaceTimeCylinder D l r) (W k).value (W k).gradient q := by
  obtain ⟨N, hN⟩ := hK.elim_directed_cover (fun j => (O j).carrier)
    (fun j => (hsolve j).1.isOpen) (hex.symm ▸ hKU)
    (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩)
  exact ⟨N, fun k hk => (hsolve k).restrict (hD.prod isOpen_Ioo)
    (subset_closure.trans (hN.trans (hmono hk)))⟩

private theorem negative_correction_family_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (Θ : PerronDomain n)
    (hΘ : closure Θ.carrier ⊆ spaceTimeCylinder D₀ b (b + T))
    (O : ℕ → CorrectionPartition b (b + T) n)
    (hO : ∀ j, closure (O j).carrier ⊆ Θ.carrier)
    (hmono : Monotone (fun j => (O j).carrier)) (hex : (⋃ j, (O j).carrier) = Θ.carrier)
    (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (q : Space n × ℝ → ℝ)
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hq0 : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0)
    (W : ∀ j, CorrectionSlabs p (O j)) (hW : ∀ j, IsInteriorCorrection p A (O j) a q (W j))
    (hzero : ∀ j, (W j).value =ᵐ[volume.restrict
      ((spaceTimeCylinder D₀ b (b + T)) \ (O j).carrier)] 0)
    (C : ℝ) (hG : ∀ j, MemLp (W j).gradient p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      lpNorm (W j).gradient p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ C) :
    let Q := spaceTimeCylinder D₀ b (b + T)
    let μ := volume.restrict Q
    let M := lpNorm q ∞ μ
    let v := fun j => (W j).value
    ∃ (w : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
      ((∀ᵐ z ∂μ, Tendsto (fun j => v j z) atTop (𝓝 (w z))) ∧
        (MemLp w p.q μ ∧ (∀ i, MemLp (v i) p.q μ) ∧
          Tendsto (fun i => eLpNorm (v i - w) p.q μ) atTop (𝓝 0)) ∧
        (MemLp w 2 μ ∧ (∀ i, MemLp (v i) 2 μ) ∧
          Tendsto (fun i => eLpNorm (v i - w) 2 μ) atTop (𝓝 0)) ∧
        (∀ᵐ z ∂μ, -T * M ≤ w z ∧ w z ≤ 0 ∧ Antitone (fun j => v j z) ∧
          ∀ j, -T * M ≤ v j z ∧ v j z ≤ 0) ∧
        (w =ᵐ[volume.restrict (Q \ Θ.carrier)] 0) ∧
        MemLp J p.q μ ∧ HasEnergyOnOpen p Q w J) ∧ lpNorm J p.q μ ≤ C := by
  classical
  dsimp only
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  let M := lpNorm q ∞ μ
  let v (j : ℕ) := (W j).value
  let G (j : ℕ) := (W j).gradient
  have hball := hD₀
  obtain ⟨r, _, hr⟩ := hball
  have hQ : IsOpen Q := (hr.symm ▸ Analysis.isOpen_euclideanBall r).prod isOpen_Ioo
  have hQbounded : Bornology.IsBounded Q :=
    (hr.symm ▸ Analysis.isBounded_euclideanBall r).prod
      (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hUQ : Θ.carrier ⊆ Q := subset_closure.trans hΘ
  have hOQ (j : ℕ) : closure (O j).carrier ⊆ Q := (hO j).trans hUQ
  have hA := (inferInstance : IsResolutivityStructure p ν Λ A)
  have hlocal : IsLocalResolutivityStructure p ν Λ Q A := by
    refine ⟨hA.ν_pos, hA.Λ_pos, fun ξ => (hA.measurable ξ).aemeasurable,
      ae_restrict_of_ae hA.continuous, ae_restrict_of_ae hA.coercive,
      ae_restrict_of_ae hA.growth, ae_restrict_of_ae hA.strictMono, ae_restrict_of_ae hA.odd, ?_⟩
    intro ε hε
    obtain ⟨K, hK⟩ := hA.uniformContinuous ε hε
    exact ⟨K, ae_restrict_of_ae hK⟩
  obtain ⟨w, hw⟩ := exists_finite_monotone_correction_limit hn p ν Λ D₀ b T hD₀ hT
    A hlocal O hOQ hmono a ha q hq hq0 W hW
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun j => v j z) atTop (𝓝 (w z)) :=
    hw.mono fun _ hz => hz.2.1
  have hsolve (j : ℕ) :=
    (interior_correction_zero_extension hn p ν Λ A D₀ b T hD₀ hT a ha q hq hq0).1
      (O j) (hOQ j) (W j) (hW j)
  have henergy (j : ℕ) : HasEnergyOnOpen p Q (v j) (G j) := (hsolve j).1.1.rawEnergy
  have hTM : 0 ≤ T * M := mul_nonneg hT.le lpNorm_nonneg
  have hvbound (j : ℕ) : ∀ᵐ z ∂μ, ‖v j z‖ ≤ T * M := by
    filter_upwards [hw] with z hz
    obtain ⟨hl, hu⟩ := hz.2.2.2.2 j
    rw [Real.norm_eq_abs, abs_of_nonpos hu]
    exact neg_le_of_neg_le (by simpa only [neg_mul] using hl)
  have hstrong := bounded_correction_value_limit (fun j => (henergy j).1) hlim hTM hvbound
  have hp := hstrong p.q p.q_ne_zero p.q_lt_top.ne
  have h₂ := hstrong 2 (by norm_num) (by norm_num)
  have hvzero (j : ℕ) : v j =ᵐ[volume.restrict (Q \ Θ.carrier)] 0 :=
    (hzero j).filter_mono
      (ae_mono (Measure.restrict_mono (sdiff_subset_sdiff_right (subset_closure.trans (hO j))) le_rfl))
  have hwzero : w =ᵐ[volume.restrict (Q \ Θ.carrier)] 0 := by
    have hμout : volume.restrict (Q \ Θ.carrier) ≤ μ :=
      Measure.restrict_mono sdiff_subset le_rfl
    filter_upwards [ae_mono hμout hlim, ae_all_iff.mpr hvzero] with z hz hj
    exact tendsto_nhds_unique (hz.congr hj) tendsto_const_nhds
  obtain ⟨J, _, _, ⟨σ, hσ, hJae⟩, _⟩ :=
    shifted_local_gradient_compactness hn p ν Λ A Q Θ.carrier hQ Θ.isOpen hUQ a ha q hq
      v G w henergy hp h₂ C hG (fun D l s hD _ hK hKU =>
        correction_equations_eventually hmono hex (fun j => (hsolve j).2) D l s hD hK hKU)
  obtain ⟨hJmem, hE, hJle⟩ :=
    ambient_correction_gradient_limit p hQ Θ.isOpen hUQ henergy hvzero hp C hG hσ hJae
  refine ⟨w, Θ.carrier.indicator J, ⟨hlim, hp, h₂, ?_, hwzero, hJmem, hE⟩, hJle⟩
  exact hw.mono fun _ hz => ⟨hz.2.2.1, hz.2.2.2.1, hz.1, hz.2.2.2.2⟩

private theorem interior_correction_uniform_gradient_bound {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (q : Space n × ℝ → ℝ)
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hqneg : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0) (B₀ : ℝ) :
    let Q := spaceTimeCylinder D₀ b (b + T)
    let μ := volume.restrict Q
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Space n × ℝ → HilbertVec n), MemLp a p.q μ →
      lpNorm a p.q μ ≤ B₀ → ∀ (O : CorrectionPartition b (b + T) n), closure O.carrier ⊆ Q →
        ∀ (W : CorrectionSlabs p O), IsInteriorCorrection p A O a q W →
          MemLp W.gradient p.q μ ∧ lpNorm W.gradient p.q μ ≤ C := by
  intro Q μ
  have hA := (inferInstance : IsResolutivityStructure p ν Λ A)
  obtain ⟨C₀, hC₀, henergy⟩ := interior_correction_energy hn p ν Λ hA.ν_pos hA.Λ_pos D₀ b T hD₀ hT
  let Bq := T * lpNorm q ∞ μ ^ (2 : ℕ) * (volume Q).toReal
  let B := C₀ * ((max B₀ 0) ^ p.val + Bq)
  have hB : 0 ≤ B := mul_nonneg hC₀.le (add_nonneg (Real.rpow_nonneg (le_max_right B₀ 0) _)
    (mul_nonneg (mul_nonneg hT.le (sq_nonneg _)) ENNReal.toReal_nonneg))
  refine ⟨B ^ p.val⁻¹, Real.rpow_nonneg hB _, ?_⟩
  intro a ha haB O hO W hW
  have haenergy : C₀ * (lpNorm a p.q μ ^ p.val + Bq) ≤ B :=
    mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow lpNorm_nonneg (haB.trans (le_max_left B₀ 0)) p.pos.le)
        le_rfl) hC₀.le
  have hE := (henergy A a ha q hq hqneg O hO W hW).2.1
  have hg : MemLp W.gradient p.q μ :=
    (Internal.correction_extended_gradient_memLp W).mono_measure Measure.restrict_le_self
  refine ⟨hg, Internal.correction_gradient_norm_bound p hg hB ?_⟩
  exact (le_add_self (a := eLpNorm W.gradient p.q μ ^ p.val)).trans
    (hE.trans (ENNReal.ofReal_le_ofReal haenergy))

-- These hypotheses are used in the proof of the quantified conclusion.
set_option linter.unusedVariables false in
/-- For every fixed background, the negative corrections on the same exhaustion
decrease to a strongly convergent value limit with uniformly bounded gradient. -/
theorem exists_negative_interior_correction_limits {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (q : Space n × ℝ → ℝ)
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hq0 : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ -1) (B₀ : ℝ) :
    let Q := spaceTimeCylinder D₀ b (b + T)
    let μ := volume.restrict Q
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : PerronDomain n) (hΘ : closure Θ.carrier ⊆ Q)
      (O : ℕ → CorrectionPartition b (b + T) n)
      (hO : ∀ j, closure (O j).carrier ⊆ Θ.carrier)
      (hmono : Monotone (fun j => (O j).carrier)) (hex : (⋃ j, (O j).carrier) = Θ.carrier)
      (aj : ℕ → Space n × ℝ → HilbertVec n) (a : Space n × ℝ → HilbertVec n)
      (ha : MemLp a p.q μ) (hB₀ : ∀ i, MemLp (aj i) p.q μ ∧ lpNorm (aj i) p.q μ ≤ B₀)
      (haB : lpNorm a p.q μ ≤ B₀),
      ∃ (Wj : ℕ → (j : ℕ) → CorrectionSlabs p (O j)) (W : (j : ℕ) → CorrectionSlabs p (O j))
        (wt : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ)
        (Jt : ℕ → Space n × ℝ → HilbertVec n) (J : Space n × ℝ → HilbertVec n),
        (∀ j m, IsInteriorCorrection p A (O m) (aj j) q (Wj j m)) ∧
        (∀ m, IsInteriorCorrection p A (O m) a q (W m)) ∧
        ((∀ᵐ z ∂μ, Tendsto (fun j => (W j).value z) atTop (𝓝 (w z))) ∧
          (MemLp w p.q μ ∧ (∀ i, MemLp (W i).value p.q μ) ∧
            Tendsto (fun i => eLpNorm ((W i).value - w) p.q μ) atTop (𝓝 0)) ∧
          (MemLp w 2 μ ∧ (∀ i, MemLp (W i).value 2 μ) ∧
            Tendsto (fun i => eLpNorm ((W i).value - w) 2 μ) atTop (𝓝 0)) ∧
          (∀ᵐ z ∂μ, -T * lpNorm q ∞ μ ≤ w z ∧ w z ≤ 0 ∧
            Antitone (fun m => (W m).value z) ∧
            ∀ m, -T * lpNorm q ∞ μ ≤ (W m).value z ∧ (W m).value z ≤ 0) ∧
          (w =ᵐ[volume.restrict (Q \ Θ.carrier)] 0) ∧ MemLp J p.q μ ∧ HasEnergyOnOpen p Q w J) ∧
        (∀ j, (∀ᵐ z ∂μ, Tendsto (fun m => (Wj j m).value z) atTop (𝓝 (wt j z))) ∧
          (MemLp (wt j) p.q μ ∧ (∀ i, MemLp (Wj j i).value p.q μ) ∧
            Tendsto (fun i => eLpNorm ((Wj j i).value - wt j) p.q μ) atTop (𝓝 0)) ∧
          (MemLp (wt j) 2 μ ∧ (∀ i, MemLp (Wj j i).value 2 μ) ∧
            Tendsto (fun i => eLpNorm ((Wj j i).value - wt j) 2 μ) atTop (𝓝 0)) ∧
          (∀ᵐ z ∂μ, -T * lpNorm q ∞ μ ≤ wt j z ∧ wt j z ≤ 0 ∧
            Antitone (fun m => (Wj j m).value z) ∧
            ∀ m, -T * lpNorm q ∞ μ ≤ (Wj j m).value z ∧ (Wj j m).value z ≤ 0) ∧
          (wt j =ᵐ[volume.restrict (Q \ Θ.carrier)] 0) ∧
          MemLp (Jt j) p.q μ ∧ HasEnergyOnOpen p Q (wt j) (Jt j)) ∧
        (∀ i, MemLp (W i).gradient p.q μ ∧ lpNorm (W i).gradient p.q μ ≤ C) ∧
        (∀ j i, MemLp (Wj j i).gradient p.q μ ∧ lpNorm (Wj j i).gradient p.q μ ≤ C) ∧
        (∀ i, MemLp (Jt i) p.q μ ∧ lpNorm (Jt i) p.q μ ≤ C) ∧ lpNorm J p.q μ ≤ C := by
  classical
  intro Q μ
  have hqneg : ∀ᵐ z ∂μ, q z ≤ 0 := hq0.mono fun _ hz => hz.trans (by norm_num)
  obtain ⟨C, hC, hgrad⟩ :=
    interior_correction_uniform_gradient_bound hn p ν Λ A D₀ b T hD₀ hT q hq hqneg B₀
  refine ⟨C, hC, ?_⟩
  intro Θ hΘ O hO hmono hex aj a ha haj haB
  have hOQ (j : ℕ) : closure (O j).carrier ⊆ Q := (hO j).trans (subset_closure.trans hΘ)
  have hfinite (f : Space n × ℝ → HilbertVec n) (hf : MemLp f p.q μ)
      (hfB : lpNorm f p.q μ ≤ B₀) :
      ∃ W : ∀ j, CorrectionSlabs p (O j),
        (∀ j, IsInteriorCorrection p A (O j) f q (W j)) ∧
        (∀ j, (W j).value =ᵐ[volume.restrict (Q \ (O j).carrier)] 0) ∧
        (∀ j, MemLp (W j).gradient p.q μ ∧ lpNorm (W j).gradient p.q μ ≤ C) := by
    choose W hW hwzero using fun j =>
      exists_interior_correction hn p ν Λ A D₀ b T hD₀ hT (O j) (hOQ j) f hf q hq hqneg
    exact ⟨W, hW, hwzero, fun j => hgrad f hf hfB (O j) (hOQ j) (W j) (hW j)⟩
  obtain ⟨W, hW, hWzero, hWG⟩ := hfinite a ha haB
  choose Wj hWj hWjzero hWjG using fun j => hfinite (aj j) (haj j).1 (haj j).2
  obtain ⟨w, J, hw, hJle⟩ := negative_correction_family_limit hn p ν Λ A D₀ b T hD₀ hT
    Θ hΘ O hO hmono hex a ha q hq hqneg W hW hWzero C hWG
  choose wt Jt hwt hJtle using fun j => negative_correction_family_limit hn p ν Λ A D₀ b T hD₀ hT
    Θ hΘ O hO hmono hex (aj j) (haj j).1 q hq hqneg (Wj j) (hWj j) (hWjzero j) C (hWjG j)
  refine ⟨Wj, W, wt, w, Jt, J, hWj, hW, hw, hwt, hWG, hWjG, ?_, hJle⟩
  intro j
  obtain ⟨_, _, _, _, _, hmem, _⟩ := hwt j
  exact ⟨hmem, hJtle j⟩

/-- The two negative correction families converge locally in measure in their
gradients and solve the shifted equations for their respective fixed backgrounds. -/
theorem negative_interior_limit_equations {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (Θ : PerronDomain n) (hΘ : closure Θ.carrier ⊆ spaceTimeCylinder D₀ b (b + T))
    (O : ℕ → CorrectionPartition b (b + T) n)
    (hO : ∀ j, closure (O j).carrier ⊆ Θ.carrier)
    (hmono : Monotone (fun j => (O j).carrier)) (hex : (⋃ j, (O j).carrier) = Θ.carrier)
    (aj : ℕ → Space n × ℝ → HilbertVec n) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) (B₀ : ℝ)
    (hB₀ : ∀ i, MemLp (aj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      lpNorm (aj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ B₀)
    (haB : lpNorm a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ B₀)
    (q : Space n × ℝ → ℝ)
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hq0 : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ -1)
    (Wj : ℕ → (j : ℕ) → CorrectionSlabs p (O j)) (W : (j : ℕ) → CorrectionSlabs p (O j))
    (hWj : ∀ j m, IsInteriorCorrection p A (O m) (aj j) q (Wj j m))
    (hW : ∀ m, IsInteriorCorrection p A (O m) a q (W m))
    (wt : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ)
    (hw : MemLp w 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      (∀ i, MemLp (W i).value 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) ∧
      Tendsto (fun i => eLpNorm ((W i).value - w) 2
        (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) atTop (𝓝 0))
    (hwt : ∀ j, MemLp (wt j) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      (∀ i, MemLp (Wj j i).value 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) ∧
      Tendsto (fun i => eLpNorm ((Wj j i).value - wt j) 2
        (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) atTop (𝓝 0))
    (hwₚ : MemLp w p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      (∀ i, MemLp (W i).value p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) ∧
      Tendsto (fun i => eLpNorm ((W i).value - w) p.q
        (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) atTop (𝓝 0))
    (hwtₚ : ∀ j, MemLp (wt j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      (∀ i, MemLp (Wj j i).value p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) ∧
      Tendsto (fun i => eLpNorm ((Wj j i).value - wt j) p.q
        (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) atTop (𝓝 0))
    (Jt : ℕ → Space n × ℝ → HilbertVec n) (J : Space n × ℝ → HilbertVec n)
    (hJt : ∀ j, HasEnergyOnOpen p (spaceTimeCylinder D₀ b (b + T)) (wt j) (Jt j))
    (hJ : HasEnergyOnOpen p (spaceTimeCylinder D₀ b (b + T)) w J) :
    PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a) Θ.carrier w J q ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
        TendstoInMeasure (volume.restrict K) (fun m => (W m).gradient) atTop J) ∧
      ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (aj j))
        Θ.carrier (wt j) (Jt j) q ∧
        (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
          TendstoInMeasure (volume.restrict K) (fun m => (Wj j m).gradient) atTop (Jt j)) := by
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  have hQ : IsOpen Q := by
    obtain ⟨r, _, hr⟩ := hD₀
    exact (hr.symm ▸ Analysis.isOpen_euclideanBall r).prod isOpen_Ioo
  have hUQ : Θ.carrier ⊆ Q := subset_closure.trans hΘ
  have hOQ (m : ℕ) : closure (O m).carrier ⊆ Q := (hO m).trans hUQ
  have hqneg : ∀ᵐ z ∂μ, q z ≤ 0 := hq0.mono fun _ hz => hz.trans (by norm_num)
  obtain ⟨C, _, hgrad⟩ :=
    interior_correction_uniform_gradient_bound hn p ν Λ A D₀ b T hD₀ hT q hq hqneg B₀
  have hfixed (f : Space n × ℝ → HilbertVec n) (hf : MemLp f p.q μ) (hfB : lpNorm f p.q μ ≤ B₀)
      (V : ∀ m, CorrectionSlabs p (O m))
      (hV : ∀ m, IsInteriorCorrection p A (O m) f q (V m))
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (hp : MemLp u p.q μ ∧ (∀ m, MemLp (V m).value p.q μ) ∧
        Tendsto (fun m => eLpNorm ((V m).value - u) p.q μ) atTop (𝓝 0))
      (h₂ : MemLp u 2 μ ∧ (∀ m, MemLp (V m).value 2 μ) ∧
        Tendsto (fun m => eLpNorm ((V m).value - u) 2 μ) atTop (𝓝 0))
      (hG : HasEnergyOnOpen p Q u G) :
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A f) Θ.carrier u G q ∧
        ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
          TendstoInMeasure (volume.restrict K) (fun m => (V m).gradient) atTop G := by
    have hsolve (m : ℕ) :=
      (interior_correction_zero_extension hn p ν Λ A D₀ b T hD₀ hT f hf q hq hqneg).1
        (O m) (hOQ m) (V m) (hV m)
    obtain ⟨H, hH, hlocal, _⟩ :=
      shifted_local_gradient_compactness hn p ν Λ A Q Θ.carrier hQ Θ.isOpen hUQ f hf q hq
        (fun m => (V m).value) (fun m => (V m).gradient) u
        (fun m => (hsolve m).1.1.rawEnergy) hp h₂ C
        (fun m => hgrad f hf hfB (O m) (hOQ m) (V m) (hV m))
        (fun D l r hD _ hK hKU =>
          correction_equations_eventually hmono hex (fun m => (hsolve m).2) D l r hD hK hKU)
    have hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Θ.carrier u G :=
      ⟨hG.coherent.1.mono_measure (Measure.restrict_mono hUQ le_rfl),
        fun D hD l r hlr hc hsub => hG.coherent.2 D hD l r hlr hc (hsub.trans hUQ)⟩
    have hae := hH.1.gradient_ae_eq hcoh
    have htest (φ : Analysis.smoothTestSubmodule Θ.carrier) :
        weakIntegrand (shiftedField A f) u H φ =ᵐ[volume.restrict Θ.carrier]
          weakIntegrand (shiftedField A f) u G φ := by
      filter_upwards [hae] with z hz
      simp only [weakIntegrand, hz]
    refine ⟨⟨⟨Θ.isOpen, hH.1.localBochnerSobolev, hcoh,
      fun φ => (hH.1.integrableTests φ).congr (htest φ), hH.1.source_memLp⟩, ?_⟩, ?_⟩
    · intro φ
      rw [← integral_congr_ae (htest φ)]
      exact hH.2 φ
    · exact fun K hK hKU => (hlocal K hK hKU).congr_right
        (ae_mono (Measure.restrict_mono hKU le_rfl) hae)
  obtain ⟨heq, hlocal⟩ := hfixed a ha haB W hW w J hwₚ hw hJ
  exact ⟨heq, hlocal, fun j =>
    hfixed (aj j) (hB₀ j).1 (hB₀ j).2 (Wj j) (hWj j) (wt j) (Jt j) (hwtₚ j) (hwt j) (hJt j)⟩

set_option linter.unusedVariables false in
/-- The two correction families give independent gradient subsequences on the
physical cylinder. The positive backgrounds include the same fixed field. -/
theorem exists_global_gradient_subsequences {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (Θ : PerronDomain n)
    (hΘ : closure Θ.carrier ⊆ spaceTimeCylinder D₀ b (b + T))
    (Hj wm : ℕ → Space n × ℝ → ℝ) (H w : Space n × ℝ → ℝ)
    (Gj Jm : ℕ → Space n × ℝ → HilbertVec n) (G J aF : Space n × ℝ → HilbertVec n)
    (hHj : ∀ j, HasEnergyOnOpen p (spaceTimeCylinder D₀ b (b + T)) (Hj j) (Gj j))
    (hwm : ∀ m, HasEnergyOnOpen p (spaceTimeCylinder D₀ b (b + T)) (wm m) (Jm m))
    (hH : HasEnergyOnOpen p (spaceTimeCylinder D₀ b (b + T)) H G)
    (hw : HasEnergyOnOpen p (spaceTimeCylinder D₀ b (b + T)) w J)
    (haF : MemLp aF p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hzeroHj : ∀ j, (Hj j) =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ Θ.carrier)] 0)
    (hzerowm : ∀ m, (wm m) =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ Θ.carrier)] 0)
    (hzeroH : H =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ Θ.carrier)] 0)
    (hzerow : w =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ Θ.carrier)] 0)
    (hGj : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
      TendstoInMeasure (volume.restrict K) Gj atTop G)
    (hJm : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
      TendstoInMeasure (volume.restrict K) Jm atTop J)
    (CH CJ : ℝ)
    (hBG : ∀ i, MemLp (Gj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      lpNorm (Gj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ CH)
    (hBJ : ∀ i, MemLp (Jm i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      lpNorm (Jm i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ CJ) :
    let aj := fun j => aF + Gj j
    let a := aF + G
    ∃ σ τ : ℕ → ℕ, StrictMono σ ∧ StrictMono τ ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        Tendsto (fun j => aj (σ j) z) atTop (𝓝 (a z))) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        Tendsto (fun m => Jm (τ m) z) atTop (𝓝 (J z))) ∧
      ∃ C : ℝ, (∀ j, MemLp (aj (σ j)) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
        lpNorm (aj (σ j)) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ C) ∧
        (∀ m, MemLp (Jm (τ m)) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
          lpNorm (Jm (τ m)) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ C) := by
  dsimp only
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  have hQ : IsOpen Q := by
    obtain ⟨r, _, hr⟩ := hD₀
    exact (hr.symm ▸ Analysis.isOpen_euclideanBall r).prod isOpen_Ioo
  have hsub : Θ.carrier ⊆ Q := subset_closure.trans hΘ
  have extract (u : ℕ → Space n × ℝ → ℝ) (F : ℕ → Space n × ℝ → HilbertVec n)
      (v : Space n × ℝ → ℝ) (L : Space n × ℝ → HilbertVec n)
      (hu : ∀ i, HasEnergyOnOpen p Q (u i) (F i)) (hv : HasEnergyOnOpen p Q v L)
      (hu0 : ∀ i, u i =ᵐ[volume.restrict (Q \ Θ.carrier)] 0)
      (hv0 : v =ᵐ[volume.restrict (Q \ Θ.carrier)] 0)
      (hlocal : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
        TendstoInMeasure (volume.restrict K) F atTop L)
      (B : ℝ) (hB : ∀ i, MemLp (F i) p.q μ ∧ lpNorm (F i) p.q μ ≤ B) :
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ z ∂μ, Tendsto (fun i => F (σ i) z) atTop (𝓝 (L z)) := by
    have hb : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, eLpNorm (F i) p.q μ ≤ C := by
      refine ⟨ENNReal.ofReal B, ENNReal.ofReal_lt_top, fun i => ?_⟩
      rw [← ENNReal.ofReal_toReal (hB i).1.eLpNorm_ne_top, toReal_eLpNorm (hB i).1.1]
      exact ENNReal.ofReal_le_ofReal (hB i).2
    exact (Internal.global_gradient_upgrade p Q Θ hsub hQ u F v L
      (fun i => (hu i).coherent) hv.coherent hu0 hv0 hb hlocal).2.2
  obtain ⟨σ, hσ, hσae⟩ := extract Hj Gj H G hHj hH hzeroHj hzeroH hGj CH hBG
  obtain ⟨τ, hτ, hτae⟩ := extract wm Jm w J hwm hw hzerowm hzerow hJm CJ hBJ
  refine ⟨σ, τ, hσ, hτ, ?_, hτae, max (lpNorm aF p.q μ + CH) CJ, ?_, ?_⟩
  · filter_upwards [hσae] with z hz
    exact tendsto_const_nhds.add hz
  · intro j
    refine ⟨haF.add (hBG (σ j)).1, ?_⟩
    exact ((lpNorm_add_le haF p.q_one_lt.le).trans (add_le_add le_rfl (hBG (σ j)).2)).trans
      (le_max_left _ _)
  · exact fun m => ⟨(hBJ (τ m)).1, (hBJ (τ m)).2.trans (le_max_right _ _)⟩

open FunctionSpaces (spatialMeasure)

private theorem correction_eLpNorm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  have htwo : ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [ENNReal.coe_ofNat, htwo, ENNReal.rpow_natCast] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num))

/-- Integrating a uniform spatial L² bound costs the length of the physical time interval. -/
private theorem correction_lp_norm_sq_le_of_time_slices {n : ℕ} (D : Set (Space n))
    (b T : ℝ) (hT : 0 < T) {v : Space n × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : MemLp v 2 (volume.restrict (spaceTimeCylinder D b (b + T))))
    (hs : essSup (fun t : ℝ => eLpNorm (fun x : Space n => v (x, t)) 2 (spatialMeasure D) ^
      (2 : ℕ)) (volume.restrict (Ioo b (b + T))) ≤ ENNReal.ofReal M) :
    lpNorm v 2 (volume.restrict (spaceTimeCylinder D b (b + T))) ^ (2 : ℕ) ≤ T * M := by
  let ν := (volume : Measure ℝ).restrict (Ioo b (b + T))
  have hprod : (spatialMeasure D).prod ν = volume.restrict (spaceTimeCylinder D b (b + T)) := by
    dsimp [spatialMeasure, ν]
    rw [Measure.prod_restrict]
    rfl
  have hslice : ∀ᵐ t ∂ν, eLpNorm (fun x : Space n => v (x, t)) 2 (spatialMeasure D) ^
      (2 : ℕ) ≤ ENNReal.ofReal M :=
    (ENNReal.ae_le_essSup (μ := ν) _).mono fun _ ht => ht.trans hs
  have hmass : ν univ = ENNReal.ofReal T := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.le hM)).mp
  rw [ENNReal.ofReal_pow lpNorm_nonneg, ofReal_lpNorm hv, ← hprod, correction_eLpNorm_sq,
    lintegral_prod_symm _ (hprod.symm ▸ hv.aestronglyMeasurable.enorm.pow_const _)]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal M ∂ν :=
      lintegral_mono_ae (hslice.mono fun t ht => by rwa [correction_eLpNorm_sq] at ht)
    _ = _ := by rw [lintegral_const, hmass, ← ENNReal.ofReal_mul hM, mul_comm M T]

private theorem correction_norm_toLp {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {r : ℝ≥0∞} {f : X → Y} (hf : MemLp f r μ) :
    ‖hf.toLp f‖ = lpNorm f r μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]

set_option linter.unusedVariables false in
/-- The matched-support comparison passes to the negative limits at each fixed background. -/
theorem negative_correction_fixed_background_bound {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (q : Space n × ℝ → ℝ)
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hq0 : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ -1) (B₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
        (hΘ : closure Θ.carrier ⊆ spaceTimeCylinder D₀ b (b + T))
        (O : ℕ → CorrectionPartition b (b + T) n) (hO : ∀ j, closure (O j).carrier ⊆ Θ.carrier)
        (hmono : Monotone (fun j => (O j).carrier)) (hex : (⋃ j, (O j).carrier) = Θ.carrier)
        (aj : ℕ → Space n × ℝ → HilbertVec n) (a : Space n × ℝ → HilbertVec n)
        (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
        (hB₀ : ∀ i, MemLp (aj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
          lpNorm (aj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ B₀)
        (haB : lpNorm a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ B₀)
        (Wj : ℕ → (j : ℕ) → CorrectionSlabs p (O j)) (W : (j : ℕ) → CorrectionSlabs p (O j))
        (hWj : ∀ j m, IsInteriorCorrection p A (O m) (aj j) q (Wj j m))
        (hW : ∀ m, IsInteriorCorrection p A (O m) a q (W m))
        (wt : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ)
        (hw : MemLp w 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
          (∀ i, MemLp (W i).value 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) ∧
          Tendsto (fun i => eLpNorm ((W i).value - w) 2
            (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) atTop (𝓝 0))
        (hwt : ∀ j, MemLp (wt j) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
          (∀ i, MemLp (Wj j i).value 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) ∧
          Tendsto (fun i => eLpNorm ((Wj j i).value - wt j) 2
            (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) atTop (𝓝 0))
        (J : Space n × ℝ → HilbertVec n)
        (hJ : MemLp J p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
        (τ : ℕ → ℕ) (hτ : StrictMono τ)
        (hG : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
          Tendsto (fun j => (W (τ j)).gradient z) atTop (𝓝 (J z))),
        ∀ j, lpNorm (wt j - w) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ (2 : ℕ) ≤
          C * T * lpNorm (fun z => shiftedFluxError A (aj j) a z (J z)) p.dual.q
            (volume.restrict (spaceTimeCylinder D₀ b (b + T))) := by
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  have hqneg : ∀ᵐ z ∂μ, q z ≤ 0 := hq0.mono fun _ hz => hz.trans (by norm_num)
  obtain ⟨C, hC, hstable⟩ :=
    interior_correction_matched_support_stability hn p ν Λ hν hΛ D₀ b T hD₀ hT q hq hqneg (B₀ + B₀)
  refine ⟨C, hC, ?_⟩
  intro A _ Θ hΘ O hO _ _ aj a ha haj haB Wj W hWj hW wt w hw hwt J hJ τ hτ hG j
  have hOQ (m : ℕ) : closure (O m).carrier ⊆ Q := (hO m).trans (subset_closure.trans hΘ)
  obtain ⟨Cgrad, _, hgrad⟩ :=
    interior_correction_uniform_gradient_bound hn p ν Λ A D₀ b T hD₀ hT q hq hqneg B₀
  let Xi := fun m => (W (τ m)).gradient
  have hXi (m : ℕ) : MemLp (Xi m) p.q μ ∧ lpNorm (Xi m) p.q μ ≤ Cgrad :=
    hgrad a ha haB (O (τ m)) (hOQ (τ m)) (W (τ m)) (hW (τ m))
  -- Embed this one background at index zero to invoke the first successive limit.
  let bg := fun i : ℕ => if i = 0 then aj j else a
  let B := max B₀ (max Cgrad (lpNorm J p.q μ))
  have power_bound {f : Space n × ℝ → HilbertVec n} (hf : lpNorm f p.q μ ≤ B) :
      lpNorm f p.q μ ^ p.val ≤ B ^ p.val := Real.rpow_le_rpow lpNorm_nonneg hf p.pos.le
  have hbg (i : ℕ) : MemLp (bg i) p.q μ ∧ lpNorm (bg i) p.q μ ^ p.val ≤ B ^ p.val := by
    by_cases hi : i = 0
    · simpa only [bg, if_pos hi] using
        And.intro (haj j).1 (power_bound ((haj j).2.trans (le_max_left _ _)))
    · simpa only [bg, if_neg hi] using
        And.intro ha (power_bound (haB.trans (le_max_left _ _)))
  have hbg_ae : ∀ᵐ z ∂μ, Tendsto (fun i => bg i z) atTop (𝓝 (a z)) := by
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
    simp [bg, hi.ne']
  let E := fun (G : Space n × ℝ → HilbertVec n) z => shiftedFluxError A (aj j) a z (G z)
  have hflux : (∀ m, MemLp (E (Xi m)) p.dual.q μ) ∧ MemLp (E J) p.dual.q μ ∧
      Tendsto (fun m => eLpNorm (E (Xi m) - E J) p.dual.q μ) atTop (𝓝 0) := by
    have h := (shifted_flux_error_successive_limits hn p ν Λ A D₀ b T hD₀ hT bg a Xi J (B ^ p.val)
      ha hJ hbg (fun m => ⟨(hXi m).1, power_bound ((hXi m).2.trans
        ((le_max_left _ _).trans (le_max_right _ _)))⟩)
      (power_bound (haB.trans (le_max_left _ _)))
      (power_bound ((le_max_right _ _).trans (le_max_right _ _))) hbg_ae hG).1 0
    simpa only [E, bg, if_pos rfl] using h
  have hfinite (m : ℕ) :
      lpNorm ((Wj j (τ m)).value - (W (τ m)).value) 2 μ ^ (2 : ℕ) ≤
        C * T * lpNorm (E (Xi m)) p.dual.q μ := by
    rw [mul_comm C T, mul_assoc]
    exact correction_lp_norm_sq_le_of_time_slices D₀ b T hT
      (mul_nonneg hC.le lpNorm_nonneg) (((hwt j).2.1 (τ m)).sub (hw.2.1 (τ m)))
      (hstable A (O (τ m)) (hOQ (τ m)) (aj j) a (haj j).1 ha
        (add_le_add (haj j).2 haB) (Wj j (τ m)) (W (τ m)) (hWj j (τ m)) (hW (τ m)))
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have hu := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (hwt j).2.1 _ (hwt j).1).2 (hwt j).2.2
  have hv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hw.2.1 _ hw.1).2 hw.2.2
  have hl := (((hu.sub hv).comp hτ.tendsto_atTop).norm).pow 2
  simp only [Function.comp_apply, ← MemLp.toLp_sub, correction_norm_toLp] at hl
  have he := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hflux.1 _ hflux.2.1).2 hflux.2.2).norm
  simp only [correction_norm_toLp] at he
  exact le_of_tendsto_of_tendsto' hl (he.const_mul (C * T)) hfinite

set_option linter.unusedVariables false in
/-- The negative corrections converge in squared L² norm along the selected backgrounds
in Step 4 of `thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466). -/
theorem negative_correction_background_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (aj : ℕ → Space n × ℝ → HilbertVec n) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) (B₀ : ℝ)
    (haj : ∀ i, MemLp (aj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      lpNorm (aj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ B₀)
    (J : Space n × ℝ → HilbertVec n)
    (hJ : MemLp J p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hae : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
      Tendsto (fun j => (aj ∘ σ) j z) atTop (𝓝 (a z)))
    (wt : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ)
    (hw : MemLp w 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hwt : ∀ j, MemLp (wt j) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (C : ℝ)
    (hbound : ∀ j, lpNorm (wt j - w) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^
      (2 : ℕ) ≤ C * T * lpNorm (fun z => shiftedFluxError A (aj j) a z (J z)) p.dual.q
        (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) :
    Tendsto (fun j => lpNorm (wt (σ j) - w) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^
      (2 : ℕ)) atTop (𝓝 0) := by
  let μ := volume.restrict (spaceTimeCylinder D₀ b (b + T))
  let E := fun j z => shiftedFluxError A (aj (σ j)) a z (J z)
  let B := max (B₀ ^ p.val) (max (lpNorm a p.q μ ^ p.val) (lpNorm J p.q μ ^ p.val))
  have hajB (j : ℕ) : lpNorm (aj (σ j)) p.q μ ^ p.val ≤ B :=
    (Real.rpow_le_rpow lpNorm_nonneg (haj (σ j)).2 p.pos.le).trans (le_max_left _ _)
  have haB : lpNorm a p.q μ ^ p.val ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hJB : lpNorm J p.q μ ^ p.val ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  -- The second successive limit uses only the fixed increment J.
  have hflux := shifted_flux_error_successive_limits hn p ν Λ A D₀ b T hD₀ hT
    (aj ∘ σ) a (fun _ => J) J B ha hJ (fun j => ⟨(haj (σ j)).1, hajB j⟩)
    (fun _ => ⟨hJ, hJB⟩) haB hJB hae (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hnorm (j : ℕ) : (eLpNorm (E j) p.dual.q μ).toReal = lpNorm (E j) p.dual.q μ :=
    toReal_eLpNorm (hflux.1 j).2.1.aestronglyMeasurable
  have he : Tendsto (fun j => eLpNorm (E j) p.dual.q μ) atTop (𝓝 0) := hflux.2
  have hlim : Tendsto (fun j => lpNorm (E j) p.dual.q μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, hnorm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  have hupper : Tendsto (fun j => C * T * lpNorm (E j) p.dual.q μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (C * T)
  exact tendsto_const_nhds.squeeze hupper (fun _ => sq_nonneg _) (fun j => hbound (σ j))

end PParabolic.Coefficient.Internal
