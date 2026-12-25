/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.LogarithmicChangeOfVariables
public import PParabolic.Regularity.Continuity.ReciprocalSquareEstimate
public import PParabolic.Regularity.Continuity.RawTruncationEnergy
public import PParabolic.Regularity.Continuity.CubeLevelSetInequality
public import PParabolic.Regularity.Continuity.CutoffTransportEstimate
public import PParabolic.Regularity.Continuity.NormalizedReactionRecurrence
public import PParabolic.Regularity.Continuity.NormalizedMomentAndLevelRecurrence
import Mathlib.Tactic
import PParabolic.Regularity.Continuity.NormalizedReactionRecurrence.Energy
import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
import PParabolic.Regularity.Power.LipschitzCaccioppoliSource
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

/-- Almost every time section of a local energy carrier has an actual W¹,¹ witness. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_w11_sections_of_energy {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hDbounded : Bornology.IsBounded D) (a b : ℝ) (_hab : a < b)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      MeasureTheory.MemLp (fun x => v (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      MeasureTheory.MemLp (fun x => g (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∃ w : PParabolic.FunctionSpaces.Internal.W11Function D,
        w.toFun = (fun x => v (x,t)) ∧
        w.grad = (fun x => (g (x,t)).toVec) := by
  let μx : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  let μt : Measure ℝ := volume.restrict (Ioo a b)
  let _ : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  let _ : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hvm : MeasureTheory.MemLp v p.q (μx.prod μt) := by
    simpa [μx, μt, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hE.value_memLp
  have hgm : MeasureTheory.MemLp g p.q (μx.prod μt) := by
    simpa [μx, μt, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hE.gradient_memLp
  have hv : ∀ᵐ t ∂μt, MeasureTheory.MemLp (fun x => v (x,t)) p.q μx := by
    simpa [μx] using PParabolic.Analysis.Internal.ae_memLp_sections p hvm
  have hg : ∀ᵐ t ∂μt, MeasureTheory.MemLp (fun x => g (x,t)) p.q μx := by
    simpa [μx] using PParabolic.Analysis.Internal.ae_memLp_sections p hgm
  have hw : ∀ᵐ t ∂μt,
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => v (x,t)) (fun x i => g (x,t) i) := by
    simpa [μt] using hE.weakGradient
  filter_upwards [hv, hg, hw] with t hv hg hw
  have hv1 : MeasureTheory.MemLp (fun x => v (x,t)) 1 μx :=
    hv.mono_exponent p.q_one_lt.le
  refine ⟨hv, hg, ⟨⟨fun x => v (x,t), fun x => (g (x,t)).toVec, hv1, ?_, ?_⟩, rfl, rfl⟩⟩
  · intro i
    exact (hg.eval_piLp i).mono_exponent p.q_one_lt.le
  · simpa only [PParabolic.HilbertVec.toVec] using hw




private theorem dr8_select_actual_right_trace_time {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hDbounded : Bornology.IsBounded D)
    (a b c d M0 : ℝ) (hac : a ≤ c) (hdb : d ≤ b) (hcd : c < d)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (hhigh : ∀ᵐ t ∂volume.restrict (Ioo c d),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, M0 ≤ u (x,t)) :
    ∃ t, t ∈ Ioo c d ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, M0 ≤ u (x,t)) ∧
      MeasureTheory.MemLp (fun x => u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Filter.Tendsto
        (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ r in Ioo 0 h,
          eLpNorm (fun x => u (x,t+r)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hsub : Ioo c d ⊆ Ioo a b := by
    intro t ht
    exact ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hdb⟩
  obtain ⟨F, hFint, hFslice, htrace, _, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace
      p D hDbounded a b u G hE
  let μ : Measure ℝ := volume.restrict (Ioo c d)
  have htraceSmall : ∀ᵐ t ∂μ,
      Filter.Tendsto
        (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ r in Ioo 0 h,
          eLpNorm (fun x => u (x,t+r)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hlarge := htrace.mono fun t ht => ht.2.1
    exact hlarge.filter_mono (MeasureTheory.ae_mono
      (Measure.restrict_mono hsub le_rfl))
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hsections := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_w11_sections_of_energy p D hDbounded a b
    (lt_of_le_of_lt hac (lt_of_lt_of_le hcd hdb)) u G hE
  have hmemSmall : ∀ᵐ t ∂μ,
      MeasureTheory.MemLp (fun x => u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hsectionsSmall := hsections.filter_mono (MeasureTheory.ae_mono
      (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hsectionsSmall] with t ht
    exact ht.1.mono_exponent p.q_one_lt.le
  have hgood : ∀ᵐ t ∂μ,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, M0 ≤ u (x,t)) ∧
      MeasureTheory.MemLp (fun x => u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Filter.Tendsto
        (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ r in Ioo 0 h,
          eLpNorm (fun x => u (x,t+r)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    filter_upwards [hhigh, htraceSmall, hmemSmall] with t hlow hlim hmem
    exact ⟨hlow,hmem,hlim⟩
  have hintervalPos : 0 < volume (Ioo c d) := by
    apply isOpen_Ioo.measure_pos volume
    exact ⟨(c+d)/2, ⟨by linarith, by linarith⟩⟩
  have hμne : μ ≠ 0 := by
    intro hzero
    have hval : μ (Ioo c d) = 0 := by simp [hzero]
    have hvolume : volume (Ioo c d) = 0 := by
      simpa [μ, Measure.restrict_apply, measurableSet_Ioo] using hval
    exact (ne_of_gt hintervalPos) hvolume
  let : NeBot (MeasureTheory.ae μ) := MeasureTheory.ae_neBot.mpr hμne
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioo c d := ae_restrict_mem measurableSet_Ioo
  obtain ⟨t, ht⟩ := (hgood.and hmem).exists
  rcases ht with ⟨⟨hlow,hmem,hlim⟩,htI⟩
  exact ⟨t, htI, hlow, hmem, hlim⟩



private theorem dr8_rescaled_superlevel_fraction {n : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) (M ρ α ell s T τ : ℝ) (y : PParabolic.Space n)
    (hM : 0 < M) (hρ : 0 < ρ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hsource : α / 2 * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
      volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩
        {x | ell*M < u (x, s+T*(1-Real.exp (-τ)))})) :
    α / 2 * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n))).toReal ≤
      volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n) ∩
        {z | ell*Real.exp (τ/(2-p.val)) <
          M⁻¹*Real.exp (τ/(2-p.val)) *
            u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ z,
              s+T*(1-Real.exp (-τ)))}) := by
  let A : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ
  let Dρ : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y
  let D1 : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n)
  let Eρ : Set (PParabolic.Space n) := Dρ ∩
    {x | ell*M < u (x, s+T*(1-Real.exp (-τ)))}
  let E1 : Set (PParabolic.Space n) := D1 ∩
    {z | ell*Real.exp (τ/(2-p.val)) <
      M⁻¹*Real.exp (τ/(2-p.val))*u (A z, s+T*(1-Real.exp (-τ)))}
  have hpreD : A ⁻¹' Dρ = D1 := by
    ext z
    simp only [Set.mem_preimage, A, Dρ, D1, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, Set.mem_ofPred_eq,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro hz i
      have hi : |ρ * z i| < ρ := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hz i
      have hzi : |z i| < 1 := by
        have hmul : ρ * |z i| < ρ * 1 := by
          simpa only [abs_mul, abs_of_pos hρ, mul_one] using hi
        exact (mul_lt_mul_iff_of_pos_left hρ).mp hmul
      simpa using hzi
    · intro hz i
      have hzi : |z i| < 1 := by simpa using hz i
      have hi : ρ * |z i| < ρ * 1 :=
        (mul_lt_mul_iff_of_pos_left hρ).mpr hzi
      have hi' : |ρ * z i| < ρ := by
        simpa only [abs_mul, abs_of_pos hρ, mul_one] using hi
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hi'
  have hfactor : 0 < M⁻¹ * Real.exp (τ/(2-p.val)) :=
    mul_pos (inv_pos.mpr hM) (Real.exp_pos _)
  have hlevel : ∀ z, ell*M < u (A z, s+T*(1-Real.exp (-τ))) ↔
      ell*Real.exp (τ/(2-p.val)) <
        M⁻¹*Real.exp (τ/(2-p.val))*u (A z, s+T*(1-Real.exp (-τ))) := by
    intro z
    have hscale : (M⁻¹ * Real.exp (τ/(2-p.val))) * (ell*M) =
        ell*Real.exp (τ/(2-p.val)) := by
      field_simp [ne_of_gt hM]
    constructor
    · intro h
      rw [← hscale]
      exact (mul_lt_mul_iff_of_pos_left hfactor).mpr h
    · intro h
      apply (mul_lt_mul_iff_of_pos_left hfactor).mp
      rw [hscale]
      exact h
  have hpreE : A ⁻¹' Eρ = E1 := by
    ext z
    change (A z ∈ Dρ ∧ ell*M < u (A z, s+T*(1-Real.exp (-τ)))) ↔
      (z ∈ D1 ∧ ell*Real.exp (τ/(2-p.val)) <
        M⁻¹*Real.exp (τ/(2-p.val))*u (A z, s+T*(1-Real.exp (-τ))))
    constructor
    · rintro ⟨hzD,hzval⟩
      have hpre : z ∈ A ⁻¹' Dρ := by change A z ∈ Dρ; exact hzD
      rw [hpreD] at hpre
      exact ⟨hpre,(hlevel z).mp hzval⟩
    · rintro ⟨hzD,hzval⟩
      have hpre : z ∈ A ⁻¹' Dρ := by rw [hpreD]; exact hzD
      change A z ∈ Dρ at hpre
      exact ⟨hpre,(hlevel z).mpr hzval⟩
  have hscaleD : volume D1 = ENNReal.ofReal (ρ^n)⁻¹ * volume Dρ := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace
      y hρ Dρ
    rw [hpreD] at h
    simpa only [Dρ] using h
  have hscaleE : volume E1 = ENNReal.ofReal (ρ^n)⁻¹ * volume Eρ := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace
      y hρ Eρ
    rw [hpreE] at h
    simpa only [Eρ] using h
  have hrpow : 0 < ρ^n := pow_pos hρ n
  have hscaleDreal : (volume D1).toReal = (ρ^n)⁻¹ * (volume Dρ).toReal := by
    rw [hscaleD, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hrpow.le)]
  have hscaleEreal : (volume E1).toReal = (ρ^n)⁻¹ * (volume Eρ).toReal := by
    rw [hscaleE, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hrpow.le)]
  have hsource' : α / 2 * (volume Dρ).toReal ≤ (volume Eρ).toReal := by
    simpa [Dρ, Eρ, Measure.real] using hsource
  have hmul := mul_le_mul_of_nonneg_left hsource' (inv_nonneg.mpr hrpow.le)
  have htarget : α / 2 * (volume D1).toReal ≤ (volume E1).toReal := by
    rw [hscaleDreal, hscaleEreal]
    calc
      α / 2 * ((ρ^n)⁻¹ * (volume Dρ).toReal) =
          (ρ^n)⁻¹ * (α / 2 * (volume Dρ).toReal) := by ring
      _ ≤ (ρ^n)⁻¹ * (volume Eρ).toReal := hmul
      _ = (ρ^n)⁻¹ * (volume Eρ).toReal := rfl
  simpa [A, D1, E1, Measure.real] using htarget


private theorem dr8_qmp_preserves_time_property {n : ℕ}
    (D Ω : Set (PParabolic.Space n)) (J I : Set ℝ)
    (F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ) (t : ℝ → ℝ)
    (P : ℝ → Prop) (hPmeas : MeasurableSet {r | P r})
    (hP : ∀ᵐ r ∂volume.restrict J, P r)
    (hF : MeasureTheory.Measure.QuasiMeasurePreserving F
      ((volume.restrict Ω).prod (volume.restrict I))
      ((volume.restrict D).prod (volume.restrict J)))
    (hFtime : ∀ᵐ z ∂((volume.restrict Ω).prod (volume.restrict I)),
      (F z).2 = t z.2)
    (hΩpos : (volume.restrict Ω) univ ≠ 0) :
    ∀ᵐ r ∂volume.restrict I, P (t r) := by
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  let μΩ : Measure (PParabolic.Space n) := volume.restrict Ω
  let νJ : Measure ℝ := volume.restrict J
  let νI : Measure ℝ := volume.restrict I
  have hpred : MeasurableSet {z : PParabolic.Space n × ℝ | P z.2} :=
    hPmeas.preimage measurable_snd
  have htimeouter : ∀ᵐ r ∂νJ, ∀ᵐ x ∂μD, P r := by
    filter_upwards [hP] with r hr
    filter_upwards [] with x
    exact hr
  have hspaceouter : ∀ᵐ x ∂μD, ∀ᵐ r ∂νJ, P r :=
    (Measure.ae_ae_comm hpred).2 htimeouter
  have hprodSource : ∀ᵐ z ∂(μD.prod νJ), P z.2 :=
    (Measure.ae_prod_iff_ae_ae hpred).2 hspaceouter
  have hprodTarget : ∀ᵐ z ∂(μΩ.prod νI), P (t z.2) := by
    filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae hF hprodSource, hFtime] with z hz htime
    rw [← htime]
    exact hz
  have hswapped : ∀ᵐ z ∂(νI.prod μΩ), P (t z.1) :=
    (Measure.measurePreserving_swap (μ := νI) (ν := μΩ)).quasiMeasurePreserving.ae hprodTarget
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


private theorem dr8_normalized_positive_fraction_ae {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (M ρ α ell s T : ℝ) (hM : 0 < M) (hρ : 0 < ρ)
    (u : PParabolic.Space n × ℝ → ℝ) (J : Set ℝ)
    (F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ)
    (hPmeas : MeasurableSet {r : ℝ |
      α / 2 * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ (0 : PParabolic.Space n))).toReal ≤
        volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ (0 : PParabolic.Space n) ∩ {x | ell*M < u (x,r)})})
    (hP : ∀ᵐ r ∂volume.restrict J,
      α / 2 * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ (0 : PParabolic.Space n))).toReal ≤
        volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ (0 : PParabolic.Space n) ∩ {x | ell*M < u (x,r)}))
    (hF : MeasureTheory.Measure.QuasiMeasurePreserving F
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n))).prod
        (volume.restrict (Ioi (0:ℝ))))
      ((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ (0 : PParabolic.Space n))).prod (volume.restrict J)))
    (hFtime : ∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n))).prod
        (volume.restrict (Ioi (0:ℝ)))),
      (F z).2 = s+T*(1-Real.exp (-z.2))) :
    ∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
      α / 2 * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n))).toReal ≤
        volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n) ∩
          {z | ell*Real.exp (τ/(2-p.val)) <
            M⁻¹*Real.exp (τ/(2-p.val))*
              u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) ρ z,
                s+T*(1-Real.exp (-τ)))}) := by
  have hΩpos : (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n))) univ ≠ 0 := by
    have hvol : 0 < volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n)) := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) 0]
      apply Metric.isOpen_ball.measure_pos volume
      exact ⟨0, by simp⟩
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp only [Set.univ_inter]
    exact (ne_of_gt hvol)
  have htime := dr8_qmp_preserves_time_property
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ (0 : PParabolic.Space n)) (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0 : PParabolic.Space n)) J
    (Ioi (0:ℝ)) F
    (fun τ => s+T*(1-Real.exp (-τ)))
    (fun r => α / 2 * (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ (0 : PParabolic.Space n))).toReal ≤
      volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ (0 : PParabolic.Space n) ∩ {x | ell*M < u (x,r)}))
    hPmeas hP hF hFtime hΩpos
  filter_upwards [htime] with τ hτ
  exact dr8_rescaled_superlevel_fraction hn p M ρ α ell s T τ (0 : PParabolic.Space n) hM hρ u hτ


private theorem dr8_qmp_transfers_time_ae {n : ℕ}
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

private theorem dr8_slice_constant_exists {n : ℕ} (_hn : 1 ≤ n)
    (α : ℝ) (hα : 0 < α) (_hα1 : α < 1) :
    ∃ H1 : ℝ, 0 < H1 ∧
      (2:ℝ)^n * Metric.diam
          (PParabolic.HilbertVec.ofVecL n '' Metric.ball (0 : PParabolic.Space n) 8) *
          (volume (Metric.ball (0 : PParabolic.Space n) 8)).toReal ≤
        H1 * (α / 2 * (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal) := by
  have hvol : 0 < volume (Metric.ball (0 : PParabolic.Space n) 1) := by
    apply Metric.isOpen_ball.measure_pos volume
    exact ⟨0, by simp⟩
  have hfinite : volume (Metric.ball (0 : PParabolic.Space n) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hvolr : 0 < (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal :=
    ENNReal.toReal_pos hvol.ne.symm hfinite.ne
  have hq : 0 < α / 2 * (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal := by
    positivity
  let N : ℝ := (2:ℝ)^n * Metric.diam
      (PParabolic.HilbertVec.ofVecL n '' Metric.ball (0 : PParabolic.Space n) 8) *
      (volume (Metric.ball (0 : PParabolic.Space n) 8)).toReal
  let q : ℝ := α / 2 * (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal
  let H1 : ℝ := max (N / q) 1
  have hH1 : 0 < H1 := by
    dsimp [H1]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hNq : N / q ≤ H1 := by
    dsimp [H1]
    exact le_max_left _ _
  have hcoeff : N ≤ H1 * q := (div_le_iff₀ hq).mp hNq
  refine ⟨H1, hH1, ?_⟩
  simpa only [N, q] using hcoeff

private theorem dr8_fixed_level_slice_bound {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (a b α k0 H1 : ℝ) (hab : a < b)
    (hα : 0 < α) (_hα1 : α < 1) (hk0 : 0 < k0) (hH1 : 0 < H1)
    (hcoeff : (2:ℝ)^n *
        Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball (0 : PParabolic.Space n) 8) *
        (volume (Metric.ball (0 : PParabolic.Space n) 8)).toReal ≤
      H1 * (α / 2 * (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal))
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (Metric.ball (0 : PParabolic.Space n) 8) a b v g)
    (hhigh : ∀ᵐ t ∂volume.restrict (Ioo a b),
      α / 2 * (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : PParabolic.Space n) 1 ∧ k0 ≤ v (x,t)}).toReal)
    {J : ℕ} :
    ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k0 / (2:ℝ)^j / 2) *
          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 8)).real
            {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H1 * ∫ x in {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < k0 / (2:ℝ)^j}, ‖g (x,t)‖
            ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 8) := by
  let D : Set (PParabolic.Space n) := Metric.ball 0 8
  let D1 : Set (PParabolic.Space n) := Metric.ball 0 1
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  have hDbounded : Bornology.IsBounded D := Metric.isBounded_ball
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hSections := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_w11_sections_of_energy p D hDbounded a b hab v g hE
  have hD1sub : D1 ⊆ D := Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 8)
  have hDfinite : volume D < ⊤ := hDbounded.measure_lt_top
  have hqpos : 0 < α / 2 * (volume D1).toReal := by
    have hvol : 0 < volume D1 := by
      apply Metric.isOpen_ball.measure_pos volume
      exact ⟨0, by simp⟩
    have hD1finite : volume D1 < ⊤ := Metric.isBounded_ball.measure_lt_top
    have hvolr : 0 < (volume D1).toReal := ENNReal.toReal_pos hvol.ne.symm hD1finite.ne
    positivity
  intro j hj
  filter_upwards [hSections, hhigh] with t htSections htHigh
  rcases htSections with ⟨hvLp, hgLp, w, hwfun, hwgrad⟩
  have hpj : 0 < (2:ℝ)^j := by positivity
  have hpj1 : 0 < (2:ℝ)^(j+1) := by positivity
  have hpowlt : (2:ℝ)^j < (2:ℝ)^(j+1) := by
    rw [pow_succ]
    nlinarith
  have hlevels : k0 / (2:ℝ)^(j+1) < k0 / (2:ℝ)^j := by
    have hx : k0 / (2:ℝ)^j = k0 / ((2:ℝ)^j * 2) * 2 := by field_simp
    rw [pow_succ]
    have hx' : 0 < k0 / ((2:ℝ)^j * 2) := div_pos hk0 (by positivity)
    rw [show k0 / ((2:ℝ)^j * 2) = (k0 / ((2:ℝ)^j * 2) * 2) / 2 by field_simp]
    nlinarith
  have hpowge : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hupperle : k0 / (2:ℝ)^j ≤ k0 := div_le_self hk0.le hpowge
  have hLevel := PParabolic.Regularity.Internal.w11_cube_level_set_inequality hn 0
    (by norm_num : (0:ℝ) < 8) w hlevels
  let Low : Set (PParabolic.Space n) := {x | x ∈ D ∧ w x ≤ k0 / (2:ℝ)^(j+1)}
  let High : Set (PParabolic.Space n) := {x | x ∈ D ∧ k0 / (2:ℝ)^j ≤ w x}
  let High1 : Set (PParabolic.Space n) := {x | x ∈ D1 ∧ k0 ≤ v (x,t)}
  have hLowSub : {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤ᵐ[μ]
      {x | w x ≤ k0 / (2:ℝ)^(j+1)} := by
    apply Filter.Eventually.of_forall
    intro x hx
    have heq : w x = v (x,t) := congrFun hwfun x
    change w x ≤ k0 / (2:ℝ)^(j+1)
    rw [heq]
    exact le_of_lt hx
  have hLowMeasure :
      μ.real {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤ (volume Low).toReal := by
    have hNMS : NullMeasurableSet {x | v (x,t) < k0 / (2:ℝ)^(j+1)} μ :=
      hvLp.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
    have hmeasure : μ {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤ volume Low := by
      change (volume.restrict D) {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤ volume Low
      rw [Measure.restrict_apply₀ hNMS]
      apply measure_mono
      intro x hx
      change v (x,t) < k0 / (2:ℝ)^(j+1) ∧ x ∈ D at hx
      have heq : w x = v (x,t) := congrFun hwfun x
      exact ⟨hx.2, by rw [heq]; exact le_of_lt hx.1⟩
    have hLowFinite : volume Low < ⊤ := lt_of_le_of_lt
      (measure_mono (by intro x hx; exact hx.1)) hDfinite
    exact ENNReal.toReal_mono hLowFinite.ne hmeasure
  have hHighSub : High1 ⊆ High := by
    intro x hx
    refine ⟨hD1sub hx.1, ?_⟩
    have heq : w x = v (x,t) := congrFun hwfun x
    rw [heq]
    exact le_trans (div_le_self hk0.le hpowge) hx.2
  have hHighMeasure :
      α / 2 * (volume D1).toReal ≤ (volume High).toReal := by
    have hvolume : volume High1 ≤ volume High := measure_mono hHighSub
    have hHighFinite : volume High < ⊤ := lt_of_le_of_lt
      (measure_mono (by intro x hx; exact hx.1)) hDfinite
    calc
      α / 2 * (volume D1).toReal ≤ (volume High1).toReal := by
        simpa [D1, High1] using htHigh
      _ ≤ (volume High).toReal := ENNReal.toReal_mono hHighFinite.ne hvolume
  have hgradIntegrable : Integrable (fun x => ‖g (x,t)‖) μ := by
    exact Integrable.norm (memLp_one_iff_integrable.mp (hgLp.mono_exponent p.q_one_lt.le))
  let Strip : Set (PParabolic.Space n) :=
    {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧ v (x,t) < k0 / (2:ℝ)^j}
  have hStripIntegrable : IntegrableOn (fun x => ‖g (x,t)‖) Strip μ :=
    hgradIntegrable.restrict
  have hStripNonneg : 0 ≤ᵐ[μ.restrict Strip] (fun x => ‖g (x,t)‖) :=
    Filter.Eventually.of_forall fun _ => norm_nonneg _
  let Strict : Set (PParabolic.Space n) :=
    {x | x ∈ D ∧ k0 / (2:ℝ)^(j+1) < w x ∧ w x < k0 / (2:ℝ)^j}
  have hStrictSub : Strict ⊆ Strip := by
    intro x hx
    have heq : w x = v (x,t) := congrFun hwfun x
    change k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧ v (x,t) < k0 / (2:ℝ)^j
    rw [← heq]
    exact ⟨le_of_lt hx.2.1, hx.2.2⟩
  have hStrictIntegral :
      (∫ x in Strict, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖) ≤
        ∫ x in Strip, ‖g (x,t)‖ ∂μ := by
    have heq (x : PParabolic.Space n) : ‖PParabolic.HilbertVec.ofVec (w.grad x)‖ = ‖g (x,t)‖ := by
      rw [hwgrad]
    have hEqInt :
        (∫ x in Strict, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖) =
          ∫ x in Strict, ‖g (x,t)‖ ∂μ := by
      rw [show μ.restrict Strict = volume.restrict Strict from
        Measure.restrict_restrict_of_subset (fun _ hx => hx.1)]
      exact integral_congr_ae (ae_of_all _ heq)
    rw [hEqInt]
    exact MeasureTheory.setIntegral_mono_set hStripIntegrable hStripNonneg
      (Filter.Eventually.of_forall hStrictSub)
  have hLevel' :
      (k0 / (2:ℝ)^j - k0 / (2:ℝ)^(j+1)) * (volume Low).toReal *
          (volume High).toReal ≤
        (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' D) * (volume D).toReal *
          ∫ x in Strict, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖ := by
    simpa only [D, Low, High, Strict] using hLevel
  have hdiff : k0 / (2:ℝ)^j - k0 / (2:ℝ)^(j+1) = k0 / (2:ℝ)^j / 2 := by
    rw [pow_succ]
    field_simp
    norm_num
  have hlowNonneg : 0 ≤ (volume Low).toReal := ENNReal.toReal_nonneg
  have hlowNonneg' : 0 ≤ μ.real {x | v (x,t) < k0 / (2:ℝ)^(j+1)} :=
    ENNReal.toReal_nonneg
  have hhighNonneg : 0 ≤ (volume High).toReal := ENNReal.toReal_nonneg
  have hfactorNonneg : 0 ≤ k0 / (2:ℝ)^j / 2 := by positivity
  have hstrictNonneg :
      0 ≤ ∫ x in Strict, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hclosedNonneg : 0 ≤ ∫ x in Strip, ‖g (x,t)‖ ∂μ :=
    integral_nonneg fun _ => norm_nonneg _
  have hmain :
      (k0 / (2:ℝ)^j / 2) * μ.real
          {x | v (x,t) < k0 / (2:ℝ)^(j+1)} *
          (α / 2 * (volume D1).toReal) ≤
        ((2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' D) * (volume D).toReal) *
          ∫ x in Strict, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖ := by
    have hsource := hLevel'
    rw [hdiff] at hsource
    have hfirst :
        (k0 / (2:ℝ)^j / 2) *
            μ.real {x | v (x,t) < k0 / (2:ℝ)^(j+1)} *
            (α / 2 * (volume D1).toReal) ≤
          (k0 / (2:ℝ)^j / 2) * (volume Low).toReal *
            (α / 2 * (volume D1).toReal) := by
      have h := mul_le_mul_of_nonneg_right hLowMeasure hqpos.le
      calc
        _ = (k0 / (2:ℝ)^j / 2) *
              (μ.real {x | v (x,t) < k0 / (2:ℝ)^(j+1)} *
                (α / 2 * (volume D1).toReal)) := by ring
        _ ≤ (k0 / (2:ℝ)^j / 2) *
              ((volume Low).toReal * (α / 2 * (volume D1).toReal)) :=
          mul_le_mul_of_nonneg_left h hfactorNonneg
        _ = _ := by ring
    have hsecond :
        (k0 / (2:ℝ)^j / 2) * (volume Low).toReal *
            (α / 2 * (volume D1).toReal) ≤
          (k0 / (2:ℝ)^j / 2) * (volume Low).toReal *
            (volume High).toReal := by
      have hfactor : 0 ≤ (k0 / (2:ℝ)^j / 2) * (volume Low).toReal :=
        mul_nonneg hfactorNonneg hlowNonneg
      calc
        _ = ((k0 / (2:ℝ)^j / 2) * (volume Low).toReal) *
              (α / 2 * (volume D1).toReal) := by ring
        _ ≤ ((k0 / (2:ℝ)^j / 2) * (volume Low).toReal) *
              (volume High).toReal := mul_le_mul_of_nonneg_left hHighMeasure hfactor
        _ = _ := by ring
    calc
      _ ≤ (k0 / (2:ℝ)^j / 2) * (volume Low).toReal *
            (α / 2 * (volume D1).toReal) := hfirst
      _ ≤ (k0 / (2:ℝ)^j / 2) * (volume Low).toReal *
            (volume High).toReal := hsecond
      _ ≤ ((2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' D) *
            (volume D).toReal) *
              ∫ x in Strict, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖ := by
        exact hsource
  have hcoeff' :
      (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' D) * (volume D).toReal ≤
        H1 * (α / 2 * (volume D1).toReal) := by
    simpa [D, D1] using hcoeff
  have hboundq :
      (k0 / (2:ℝ)^j / 2) * μ.real
          {x | v (x,t) < k0 / (2:ℝ)^(j+1)} *
          (α / 2 * (volume D1).toReal) ≤
        (H1 * (∫ x in Strip, ‖g (x,t)‖ ∂μ)) *
          (α / 2 * (volume D1).toReal) := by
    calc
      _ ≤ ((2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' D) * (volume D).toReal) *
            ∫ x in Strict, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖ := hmain
      _ ≤ (H1 * (α / 2 * (volume D1).toReal)) *
            ∫ x in Strict, ‖PParabolic.HilbertVec.ofVec (w.grad x)‖ :=
        mul_le_mul_of_nonneg_right hcoeff' hstrictNonneg
      _ ≤ (H1 * (α / 2 * (volume D1).toReal)) *
            ∫ x in Strip, ‖g (x,t)‖ ∂μ :=
        mul_le_mul_of_nonneg_left hStrictIntegral (mul_nonneg hH1.le hqpos.le)
      _ = _ := by ring
  have hfinal :
      (k0 / (2:ℝ)^j / 2) * μ.real
          {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H1 * ∫ x in Strip, ‖g (x,t)‖ ∂μ := by
    exact le_of_mul_le_mul_right hboundq hqpos
  simpa [D, D1, Strip] using hfinal

private theorem dr8_fixed_level_slice_bound_exists {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (a b α k0 : ℝ) (hab : a < b)
    (hα : 0 < α) (hα1 : α < 1) (hk0 : 0 < k0)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      (Metric.ball (0 : PParabolic.Space n) 8) a b v g)
    (hhigh : ∀ᵐ t ∂volume.restrict (Ioo a b),
      α / 2 * (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : PParabolic.Space n) 1 ∧ k0 ≤ v (x,t)}).toReal)
    {J : ℕ} :
    ∃ H1 : ℝ, 0 < H1 ∧ ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k0 / (2:ℝ)^j / 2) *
          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 8)).real
            {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H1 * ∫ x in {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < k0 / (2:ℝ)^j}, ‖g (x,t)‖
            ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0 : PParabolic.Space n) 8) := by
  obtain ⟨H1,hH1,hcoeff⟩ := dr8_slice_constant_exists hn α hα hα1
  exact ⟨H1,hH1,
    dr8_fixed_level_slice_bound hn p a b α k0 H1 hab hα hα1 hk0 hH1 hcoeff
      v g hE hhigh⟩


/-- The persistence bound passes through the fixed logarithmic map on the
source solution and trace. -/
private theorem dr8_transformed_persistence_fraction {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ ell : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ell ∧ ell < 1 ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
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
          (∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
            α/2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
              volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | ell*M < u (x,t)})) ∧
          ∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
            α/2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0:PParabolic.Space n))).toReal ≤
              volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0:PParabolic.Space n) ∩
                {z | ell*Real.exp (τ/(2-p.val)) <
                  M⁻¹*Real.exp (τ/(2-p.val)) *
                    u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ z,
                      s+T*(1-Real.exp (-τ)))}) := by
  obtain ⟨δ, ell, hδ, hδ1, hell, hell1, hDR86⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86 n hn p α hα hα1
  refine ⟨δ, ell, hδ, hδ1, hell, hell1, ?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  let D2 : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*ρ) y
  let D16 : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y
  let J : Set ℝ := Ioo s (s+T)
  have hD2sub : D2 ⊆ D16 := by
    intro x hx
    change ∀ i, |x i-y i| < 2*ρ at hx
    change ∀ i, |x i-y i| < 16*ρ
    intro i
    have h := hx i
    nlinarith [abs_nonneg (x i-y i), hρ]
  have hcover2 : closure D2 ×ˢ Icc s (s+T) ⊆ U := by
    intro z hz
    apply hcover
    exact ⟨closure_mono hD2sub hz.1, hz.2⟩
  have hle : volume.restrict (D2 ×ˢ J) ≤ volume.restrict (D16 ×ˢ J) :=
    Measure.restrict_mono (Set.prod_mono hD2sub (subset_rfl : J ⊆ J)) le_rfl
  have hnonneg2 : ∀ᵐ z ∂volume.restrict (D2 ×ˢ J), 0 ≤ u z :=
    MeasureTheory.ae_mono hle hnonneg
  have hSourceHigh := hDR86 M ρ hM hρ s y U u hU hu hcover2 hnonneg2
    f hf htrace hfrac
  have hVU : D16 ×ˢ J ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨?_, ?_⟩
    · exact subset_closure hz.1
    · exact ⟨hz.2.1.le, hz.2.2.le⟩
  let Ω : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0:PParabolic.Space n)
  let I : Set ℝ := Ioi (0:ℝ)
  let t : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
  let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
    (y+ρ•z.1, (I.piecewise t 0) z.2)
  have hstep := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2
    hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hVU
  dsimp [T, Ω, I, t] at hstep
  rcases hstep with ⟨G, hraw, hrest⟩
  rcases hrest with ⟨henergy, htest, hmaps, hpos⟩
  have hQMP : MeasureTheory.Measure.QuasiMeasurePreserving Fext
      (volume.restrict (Ω ×ˢ I)) (volume.restrict (D16 ×ˢ J)) := by
    simpa [Fext, t, T, Ω, I, J, D16, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hmaps.2.2.1
  have hΩopen : IsOpen Ω := by
    change IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0:PParabolic.Space n))
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) 0]
    exact Metric.isOpen_ball
  have hDopen : IsOpen D16 := by
    change IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y)
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y]
    exact Metric.isOpen_ball
  have htime : ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), (Fext z).2 = t z.2 := by
    filter_upwards [ae_restrict_mem (hΩopen.measurableSet.prod
      isOpen_Ioi.measurableSet)] with z hz
    have hz' : z ∈ ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) := by
      simpa [Ω, I, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hz
    have heq := hmaps.1 z hz'
    have hzt : 0 < z.2 := hz'.2
    exact congrArg Prod.snd heq
  have hJopen : IsOpen J := isOpen_Ioo
  have hΩpos : (volume.restrict Ω) Set.univ ≠ 0 := by
    have hvol : 0 < volume Ω := by
      change 0 < volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0:PParabolic.Space n))
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) 0]
      apply Metric.isOpen_ball.measure_pos volume
      exact ⟨0, by simp⟩
    rw [Measure.restrict_apply MeasurableSet.univ]
    simpa using (ne_of_gt hvol)
  have htimeHigh := dr8_qmp_transfers_time_ae D16 Ω J I Fext t
    hDopen.measurableSet hΩopen.measurableSet hJopen.measurableSet
    isOpen_Ioi.measurableSet (fun r => α/2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
      volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | ell*M < u (x,r)}))
    hSourceHigh hQMP htime hΩpos
  refine ⟨hSourceHigh, ?_⟩
  filter_upwards [htimeHigh] with τ hτ
  exact dr8_rescaled_superlevel_fraction hn p M ρ α ell s T τ y hM hρ u
    (by simpa [t] using hτ)


private theorem dr8_raw_energy_open_restrict {n : ℕ} (p : PParabolic.Exponent)
    {V W : Set (PParabolic.Space n × ℝ)} (hWV : W ⊆ V)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p W u G := by
  refine ⟨hE.1.mono_measure (Measure.restrict_mono hWV le_rfl),
    hE.2.1.mono_measure (Measure.restrict_mono hWV le_rfl), ?_⟩
  intro D hD hcD a b hab hclosed
  exact hE.2.2 D hD hcD a b hab (hclosed.trans hWV)

private theorem dr8_reaction_integrand_zero_off_test {n : ℕ} (p : PParabolic.Exponent)
    (δ c : ℝ) (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Space n × ℝ → ℝ) {z : PParabolic.Space n × ℝ}
    (hz : z ∉ tsupport φ) :
    -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
      δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) - c*v z*φ z = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hz
  have hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z = 0 := by
    rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply]
  have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
    apply PiLp.ext
    intro i
    simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hd, zero_apply,
      PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
  have hφ : φ z = 0 := by
    have hnot : z ∉ Function.support φ := fun hz' => hz (subset_closure hz')
    simpa only [Function.mem_support, not_not] using hnot
  simp [hdt, hgrad, hφ]

private theorem dr8_restrict_positive_reaction_test {n : ℕ} (p : PParabolic.Exponent)
    (δ c : ℝ) (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {V W : Set (PParabolic.Space n × ℝ)} (hWV : W ⊆ V)
    (hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z in V,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
          c*v z*φ.val z)) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule W,
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z in W,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
          c*v z*φ.val z) := by
  intro φ hφ
  let φV : PParabolic.Analysis.smoothTestSubmodule V :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hWV⟩
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
    -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
      c*v z*φ.val z
  have hfzero (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport (φ : PParabolic.Space n × ℝ → ℝ)) :
      f z = 0 := dr8_reaction_integrand_zero_off_test p δ c v G φ.val hz
  have hW : (∫ z in W, f z) = ∫ z, f z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact hfzero z (fun hm => hz (φ.property.2.2 hm))
  have hV : (∫ z in V, f z) = ∫ z, f z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact hfzero z (fun hm => hz (hWV (φ.property.2.2 hm)))
  calc
    0 ≤ ∫ z in V,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φV.val z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φV.val z) -
          c*v z*φV.val z) := hweak φV (by simpa [φV] using hφ)
    _ = ∫ z in V, f z := by rfl
    _ = ∫ z, f z := hV
    _ = ∫ z in W, f z := hW.symm
    _ = ∫ z in W,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
          c*v z*φ.val z) := by rfl

/-- The transformed solution satisfies the positive-reaction inequality and
truncation estimate on every finite positive-time window. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_transformed_reaction_energy {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (M ρ δ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hcover : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ
      Icc s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+δ*M^(2-p.val)*ρ^p.val)), 0 ≤ u z) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
      let I : Set ℝ := Ioi (0:ℝ)
      let T : ℝ := δ*M^(2-p.val)*ρ^p.val
      let t : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
      let v : PParabolic.Space n × ℝ → ℝ := fun z =>
        M⁻¹*Real.exp (z.2/(2-p.val))*u (y+ρ•z.1,t z.2)
      let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
          G (y+ρ•z.1,t z.2)
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω×ˢI) v H ∧
      (∀ᵐ z ∂volume.restrict (Ω×ˢI), 0 ≤ v z) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω×ˢI),
        (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z in Ω×ˢI,
          (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            δ*inner ℝ (PParabolic.Equation.pFlux p (H z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
            (2-p.val)⁻¹*v z*φ.val z)) ∧
      ∃ Cp : ℝ, 0 < Cp ∧
      ∀ r0 r1 : ℝ, 0 ≤ r0 → r0 < r1 →
      ∀ (k : ℝ), 0 < k → ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : NNReal),
        LipschitzWith L ζ →
        (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
        (∀ τ ∈ Icc r0 r1,
          tsupport (fun x : PParabolic.Space n => ζ (x,τ)) ⊆ closure Ω) →
        (∀ x, ζ (x,r0)=0) →
        let D : Set (PParabolic.Space n) := Ω
        let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
        let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
          fun z => if v z < k then -H z else 0
        essSup (fun τ => ∫⁻ x in D,
          ENNReal.ofReal (ζ (x,τ)^2*W (x,τ)^2))
            (volume.restrict (Ioo r0 r1)) +
          ENNReal.ofReal δ *
            (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r0 r1) ≤
          ENNReal.ofReal Cp *
            (∫⁻ z, ENNReal.ofReal
              (δ*W z^p.val*ζ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r0 r1) := by
  let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let I : Set ℝ := Ioi (0:ℝ)
  let T : ℝ := δ*M^(2-p.val)*ρ^p.val
  let J : Set ℝ := Ioo s (s+T)
  let t : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
  let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
    (y+ρ•z.1,(I.piecewise t 0) z.2)
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    M⁻¹*Real.exp (z.2/(2-p.val))*u (y+ρ•z.1,t z.2)
  have hcover' : ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+T)) ⊆ U := by
    intro z hz
    apply hcover
    exact ⟨hz.1, ⟨hz.2.1.le,hz.2.2.le⟩⟩
  obtain ⟨G,hrawSource,hrest⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2
    hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu
    hcover' 
  dsimp [Ω,I,T,t] at hrest
  rcases hrest with ⟨hraw,hweak,hmaps,hpos⟩
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) • G (y+ρ•z.1,t z.2)
  have hnonnegV := hpos hnonneg
  have hweak' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω×ˢI),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z in Ω×ˢI,
        (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
          (2-p.val)⁻¹*v z*φ.val z) := by
    intro φ hφ
    rcases hweak φ hφ with
      ⟨ψ,hψ0,hψsupport,hψval,hψtime,hψspatial,huEq,hGEq,hcoef,hresult⟩
    simpa [v, H, T, t] using hresult
  have hCpResult := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_step3 p hp2
  rcases hCpResult with ⟨Cp,hCp,hDR89⟩
  refine ⟨G,hrawSource,?_⟩
  dsimp only
  refine ⟨hraw, hnonnegV, hweak', ?_⟩
  refine ⟨Cp,hCp,?_⟩
  intro r0 r1 hr0 hr01 k hk ζ L hζ hζ01 hζsupport hζbottom
  let W : Set (PParabolic.Space n × ℝ) := Ω×ˢIoo r0 r1
  have hWV : W ⊆ Ω×ˢI := by
    intro z hz
    exact ⟨hz.1, lt_of_le_of_lt hr0 hz.2.1⟩
  have hrawW := Wiener.Resolutivity.Regularity.dr8_raw_energy_open_restrict p hWV v H hraw
  have hnonnegW : ∀ᵐ z ∂volume.restrict W, 0 ≤ v z :=
    MeasureTheory.ae_mono (Measure.restrict_mono hWV le_rfl) hnonnegV
  have hweakW := Wiener.Resolutivity.Regularity.dr8_restrict_positive_reaction_test p δ (2-p.val)⁻¹ v H hWV hweak'
  have hrawW' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo r0 r1) v H := by
    simpa [W, Ω, Pi.zero_apply, sub_zero] using hrawW
  have hnonnegW' : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo r0 r1), 0 ≤ v z := by
    simpa [W, Ω, Pi.zero_apply, sub_zero] using hnonnegW
  have hζsupport' : ∀ τ ∈ Icc r0 r1,
      tsupport (fun x : PParabolic.Space n => ζ (x,τ)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} := by
    intro τ hτ
    have h := hζsupport τ hτ
    simpa [Ω, Pi.zero_apply, sub_zero] using h
  have hweakW' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo r0 r1),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z in ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo r0 r1),
        (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
          (2-p.val)⁻¹*v z*φ.val z) := by
    simpa [W, Ω, Pi.zero_apply, sub_zero] using hweakW
  have hbound := hDR89 n hn 16 (0:PParabolic.Space n) r0 r1 δ (2-p.val)⁻¹
    (by norm_num) hr01 hδ (by positivity) v
    H hrawW' hnonnegW' hweakW' k hk ζ L hζ hζ01 hζsupport' hζbottom
  rcases hbound with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfinal⟩
  simpa [W, Ω, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hfinal


/-- The initial positivity estimate and transformed positive-reaction
truncation bound use the same constants. -/
private theorem dr8_step1_claim1 {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ ell : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ell ∧ ell < 1 ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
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
          (∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
            α/2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
              volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | ell*M < u (x,t)})) ∧
          (∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
            α/2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0:PParabolic.Space n))).toReal ≤
              volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0:PParabolic.Space n) ∩
                {z | ell*Real.exp (τ/(2-p.val)) <
                  M⁻¹*Real.exp (τ/(2-p.val)) *
                    u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ z,
                      s+T*(1-Real.exp (-τ)))})) ∧
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
            let I : Set ℝ := Ioi (0:ℝ)
            let T : ℝ := δ*M^(2-p.val)*ρ^p.val
            let t : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
            let v : PParabolic.Space n × ℝ → ℝ := fun z =>
              M⁻¹*Real.exp (z.2/(2-p.val))*u (y+ρ•z.1,t z.2)
            let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
                G (y+ρ•z.1,t z.2)
            PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω×ˢI) v H ∧
            (∀ᵐ z ∂volume.restrict (Ω×ˢI), 0 ≤ v z) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω×ˢI),
              (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
              0 ≤ ∫ z in Ω×ˢI,
                (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
                  δ*inner ℝ (PParabolic.Equation.pFlux p (H z))
                    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
                  (2-p.val)⁻¹*v z*φ.val z)) ∧
            ∃ Cp : ℝ, 0 < Cp ∧
            ∀ r0 r1 : ℝ, 0 ≤ r0 → r0 < r1 →
            ∀ (k : ℝ), 0 < k → ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : NNReal),
              LipschitzWith L ζ →
              (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
              (∀ τ ∈ Icc r0 r1,
                tsupport (fun x : PParabolic.Space n => ζ (x,τ)) ⊆ closure Ω) →
              (∀ x, ζ (x,r0)=0) →
              let D : Set (PParabolic.Space n) := Ω
              let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
              let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
                fun z => if v z < k then -H z else 0
              essSup (fun τ => ∫⁻ x in D,
                ENNReal.ofReal (ζ (x,τ)^2*W (x,τ)^2))
                  (volume.restrict (Ioo r0 r1)) +
                ENNReal.ofReal δ *
                  (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r0 r1) ≤
              ENNReal.ofReal Cp *
                (∫⁻ z, ENNReal.ofReal
                  (δ*W z^p.val*ζ z^(2-p.val)*
                      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                    W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r0 r1) := by
  obtain ⟨δ,ell,hδ,hδ1,hell,hell1,hpersist⟩ :=
    dr8_transformed_persistence_fraction hn p hp1 hp2 α hα hα1
  refine ⟨δ,ell,hδ,hδ1,hell,hell1,?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  have hcoverOpen : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Icc s (s+T) ⊆ U := by
    intro z hz
    apply hcover
    exact ⟨subset_closure hz.1,hz.2⟩
  have hpersistence := hpersist M ρ hM hρ s y U hU u hu hcover hnonneg
    f hf htrace hfrac
  have henergy := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_transformed_reaction_energy hn p hp1 hp2 M ρ δ
    hM hρ hδ y s U hU u hu hcoverOpen hnonneg
  exact ⟨hpersistence.1,hpersistence.2,henergy⟩


/-- The initial positivity and transformed truncation estimates. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step1 := dr8_step1_claim1

/-- The transformed solution satisfies the slice inequality on each finite
time interval used in the level iteration. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step2_claim1 {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ ell H1 : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ell ∧ ell < 1 ∧ 0 < H1 ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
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
                    ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8) := by
  obtain ⟨δ,ell,hδ,hδ1,hell,hell1,hstep1⟩ :=
    Wiener.Resolutivity.Regularity.dr8_step1_claim1 hn p hp1 hp2 α hα hα1
  obtain ⟨H1,hH1,hcoeff⟩ := Wiener.Resolutivity.Regularity.dr8_slice_constant_exists hn α hα hα1
  refine ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  have hstep := hstep1 M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  rcases hstep with ⟨_hsourcePositive,hpositive,⟨G,hrawSource,hrest⟩⟩
  dsimp only at hrest
  rcases hrest with ⟨hraw,hnonnegV,hweakV,⟨Cp,hCp,hDR89⟩⟩
  refine ⟨G,hrawSource,?_⟩
  dsimp only
  intro τ0 hτ0
  let a0 : ℝ := 2-p.val
  let k0 : ℝ := ell*Real.exp (τ0/a0)
  let hwin : ℝ := k0^a0
  let t0 : ℝ := τ0+hwin
  let t1 : ℝ := τ0+2*hwin
  let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    M⁻¹*Real.exp (z.2/a0)*u
      (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (ρ*(M⁻¹*Real.exp (z.2/a0))) •
      G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  have ha0 : 0 < a0 := by dsimp [a0]; linarith
  have hk0 : 0 < k0 := by positivity
  have hwin : 0 < hwin := Real.rpow_pos_of_pos hk0 a0
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  have ht01 : t0 < t1 := by dsimp [t0,t1]; linarith
  have hball8open : IsOpen D8 := by dsimp [D8]; exact Metric.isOpen_ball
  have hball8compact : IsCompact (closure D8) := by
    have hsub : closure D8 ⊆ Metric.closedBall (0:PParabolic.Space n) 8 := by
      intro x hx
      exact (closure_minimal Metric.ball_subset_closedBall
        Metric.isClosed_closedBall) hx
    exact (isCompact_closedBall (0:PParabolic.Space n) 8).of_isClosed_subset
      isClosed_closure hsub
  have hclosureΩ : closure D8 ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
    intro x hx
    have hclosed : x ∈ Metric.closedBall (0:PParabolic.Space n) 8 :=
      (closure_minimal Metric.ball_subset_closedBall
        Metric.isClosed_closedBall) hx
    have hball16 : x ∈ Metric.ball (0:PParabolic.Space n) 16 := by
      apply Metric.mem_ball.mpr
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hclosed) (by norm_num)
    have hcube : x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0:PParabolic.Space n) := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) (0:PParabolic.Space n)]
      exact hball16
    simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, Pi.zero_apply, sub_zero] using hcube
  have hbox : closure D8 ×ˢ Icc t0 t1 ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) := by
    intro z hz
    refine ⟨hclosureΩ hz.1, ?_⟩
    exact lt_of_lt_of_le ht0 hz.2.1
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D8 t0 t1 v g := by
    exact hraw.2.2 D8 hball8open hball8compact t0 t1 ht01 hbox
  have hsections := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_w11_sections_of_energy p D8 Metric.isBounded_ball
    t0 t1 ht01 v g hE
  have hpositiveBall : ∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
      α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
        volume.real (Metric.ball (0:PParabolic.Space n) 1 ∩
          {x | ell*Real.exp (τ/a0) < v (x,τ)}) := by
    have hball1 : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0:PParabolic.Space n) = Metric.ball (0:PParabolic.Space n) 1 :=
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) (0:PParabolic.Space n)
    filter_upwards [hpositive] with τ hτ
    rw [hball1] at hτ
    simpa [a0,v,PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hτ
  have hwindowSub : Ioo t0 t1 ⊆ Ioi (0:ℝ) := by
    intro t ht
    exact lt_trans ht0 ht.1
  have hpositiveWindow := MeasureTheory.ae_mono
    (Measure.restrict_mono hwindowSub le_rfl) hpositiveBall
  have hhigh0 : ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
      α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
        volume.real (Metric.ball (0:PParabolic.Space n) 1 ∩ {x | k0 ≤ v (x,t)}) := by
    have hwindowMem : ∀ᵐ t ∂volume.restrict (Ioo t0 t1), t ∈ Ioo t0 t1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hpositiveWindow, hwindowMem] with t ht htI
    have htau0 : τ0 < t0 := by
      dsimp [t0]
      linarith
    have httau : τ0 < t := lt_trans htau0 htI.1
    have hexp : Real.exp (τ0/a0) < Real.exp (t/a0) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right httau ha0)
    have hthreshold : k0 < ell*Real.exp (t/a0) := by
      dsimp [k0]
      exact mul_lt_mul_of_pos_left hexp hell
    have hsubset : Metric.ball (0:PParabolic.Space n) 1 ∩
          {x | ell*Real.exp (t/a0) < v (x,t)} ⊆
        Metric.ball (0:PParabolic.Space n) 1 ∩ {x | k0 ≤ v (x,t)} := by
      intro x hx
      exact ⟨hx.1, le_of_lt (lt_trans hthreshold hx.2)⟩
    have htargetFinite : volume (Metric.ball (0:PParabolic.Space n) 1 ∩
        {x | k0 ≤ v (x,t)}) < ⊤ := lt_of_le_of_lt
      (measure_mono (by intro x hx; exact hx.1))
      Metric.isBounded_ball.measure_lt_top
    exact ht.trans (ENNReal.toReal_mono htargetFinite.ne (measure_mono hsubset))
  have hhigh : ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
      α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
        (volume {x | x ∈ Metric.ball (0:PParabolic.Space n) 1 ∧ k0 ≤ v (x,t)}).toReal := by
    filter_upwards [hhigh0] with t ht
    change α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
      volume.real (Metric.ball (0:PParabolic.Space n) 1 ∩ {x | k0 ≤ v (x,t)})
    exact ht
  have hlarge : ∀ᵐ t ∂volume.restrict (Ioo t0 t1), ∀ j : ℕ,
      α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
        volume.real {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧
          k0/(2:ℝ)^j ≤ v (x,t)} := by
    filter_upwards [hhigh0] with t ht
    intro j
    have hpow : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hlevel : k0/(2:ℝ)^j ≤ k0 := div_le_self hk0.le hpow
    have hsubset : Metric.ball (0:PParabolic.Space n) 1 ∩ {x | k0 ≤ v (x,t)} ⊆
        {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧ k0/(2:ℝ)^j ≤ v (x,t)} := by
      intro x hx
      exact ⟨Metric.ball_subset_ball (by norm_num) hx.1, le_trans hlevel hx.2⟩
    have htargetFinite : volume {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧
        k0/(2:ℝ)^j ≤ v (x,t)} < ⊤ := lt_of_le_of_lt
      (measure_mono (by intro x hx; exact hx.1)) Metric.isBounded_ball.measure_lt_top
    exact ht.trans (ENNReal.toReal_mono htargetFinite.ne (measure_mono hsubset))
  have hslice : ∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
      (k0/(2:ℝ)^j/2) *
        (PParabolic.FunctionSpaces.spatialMeasure D8).real
          {x | v (x,t) < k0/(2:ℝ)^(j+1)} ≤
      H1 * ∫ x in {x | k0/(2:ℝ)^(j+1) ≤ v (x,t) ∧
          v (x,t) < k0/(2:ℝ)^j}, ‖g (x,t)‖
          ∂PParabolic.FunctionSpaces.spatialMeasure D8 := by
    intro j
    exact Wiener.Resolutivity.Regularity.dr8_fixed_level_slice_bound hn p t0 t1 α k0 H1 ht01 hα hα1 hk0 hH1
      hcoeff v g hE hhigh (J := j+1) j (Nat.lt_succ_self j)
  exact ⟨hbox,hE,hsections,hlarge,hslice⟩

/-- The slice inequality and level-iteration estimates. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step2 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step2_claim1

/-- Spatial and temporal partial derivatives of a joint Lipschitz function are
bounded by the corresponding one-variable slice constants. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_slice_derivative_bounds {n : ℕ}
    (f : PParabolic.Space n × ℝ → ℝ) (Lx Lt : NNReal)
    (hspace : ∀ t, LipschitzWith Lx (fun x : PParabolic.Space n => f (x,t)))
    (htime : ∀ x, LipschitzWith Lt (fun t : ℝ => f (x,t))) :
    ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ≤ (n:ℝ)*Lx ∧
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z| ≤ Lt := by
  intro z
  by_cases hd : DifferentiableAt ℝ f z
  · have hspaceComp :
        fderiv ℝ (fun x : PParabolic.Space n => f (x,z.2)) z.1 =
          (fderiv ℝ f z).comp
            (fderiv ℝ (fun x : PParabolic.Space n => (x,z.2)) z.1) := by
      have h := fderiv_comp (f := fun x : PParabolic.Space n => (x,z.2)) z.1 (g := f) hd
        (differentiableAt_id.prodMk
          (differentiableAt_const z.2 : DifferentiableAt ℝ
            (fun _ : PParabolic.Space n => z.2) z.1))
      simpa only [Function.comp_def] using h
    have htimeComp :
        fderiv ℝ (fun t : ℝ => f (z.1,t)) z.2 =
          (fderiv ℝ f z).comp
            (fderiv ℝ (fun t : ℝ => (z.1,t)) z.2) := by
      have h := fderiv_comp (f := fun t : ℝ => (z.1,t)) z.2 (g := f) hd
        ((differentiableAt_const z.1 : DifferentiableAt ℝ
          (fun _ : ℝ => z.1) z.2).prodMk differentiableAt_id)
      simpa only [Function.comp_def] using h
    have hspaceId : DifferentiableAt ℝ (fun x : PParabolic.Space n => x) z.1 := by fun_prop
    have hspaceConst : DifferentiableAt ℝ (fun _ : PParabolic.Space n => z.2) z.1 := by fun_prop
    have hspaceProd :
        fderiv ℝ (fun x : PParabolic.Space n => (x,z.2)) z.1 =
          ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (PParabolic.Space n)) 0 := by
      simpa using (DifferentiableAt.fderiv_prodMk hspaceId hspaceConst)
    have htimeConst : DifferentiableAt ℝ (fun _ : ℝ => z.1) z.2 := by fun_prop
    have htimeId : DifferentiableAt ℝ (fun t : ℝ => t) z.2 := differentiableAt_id
    have htimeProd :
        fderiv ℝ (fun t : ℝ => (z.1,t)) z.2 =
          ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ) := by
      simpa using (DifferentiableAt.fderiv_prodMk htimeConst htimeId)
    have hDx := norm_fderiv_le_of_lipschitz ℝ (x₀ := z.1) (hspace z.2)
    have hDt := norm_fderiv_le_of_lipschitz ℝ (x₀ := z.2) (htime z.1)
    have hdir (i : Fin n) : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by
      simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
    have hcoord (i : Fin n) :
        |fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0)| ≤ (Lx:ℝ) := by
      have heval :
          fderiv ℝ (fun x : PParabolic.Space n => f (x,z.2)) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) =
            fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
        rw [hspaceComp, hspaceProd]
        simp [ContinuousLinearMap.comp_apply]
      rw [← heval]
      calc
        |fderiv ℝ (fun x : PParabolic.Space n => f (x,z.2)) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)| =
            ‖fderiv ℝ (fun x : PParabolic.Space n => f (x,z.2)) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
              rw [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ (fun x : PParabolic.Space n => f (x,z.2)) z.1‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ :=
          (fderiv ℝ (fun x : PParabolic.Space n => f (x,z.2)) z.1).le_opNorm _
        _ ≤ (Lx:ℝ)*1 := mul_le_mul hDx (hdir i) (norm_nonneg _) (by positivity)
        _ = (Lx:ℝ) := by ring
    have hspatial :
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ≤ (n:ℝ)*Lx := by
      change ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0))‖ ≤ _
      calc
        _ ≤ ∑ i : Fin n, |fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0)| :=
          PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
        _ ≤ ∑ _i : Fin n, (Lx:ℝ) := Finset.sum_le_sum fun i _ => hcoord i
        _ = (n:ℝ)*Lx := by simp
    have htime :
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z| ≤ Lt := by
      change |fderiv ℝ f z (0,1)| ≤ Lt
      have heval :
          fderiv ℝ (fun t : ℝ => f (z.1,t)) z.2 1 =
            fderiv ℝ f z (0,1) := by
        rw [htimeComp, htimeProd]
        simp [ContinuousLinearMap.comp_apply]
      rw [← heval]
      calc
        |fderiv ℝ (fun t : ℝ => f (z.1,t)) z.2 1| =
            ‖fderiv ℝ (fun t : ℝ => f (z.1,t)) z.2 1‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ (fun t : ℝ => f (z.1,t)) z.2‖ * ‖(1:ℝ)‖ :=
          (fderiv ℝ (fun t : ℝ => f (z.1,t)) z.2).le_opNorm _
        _ ≤ (Lt:ℝ)*1 := mul_le_mul hDt (by norm_num) (norm_nonneg _) (by positivity)
        _ = Lt := by ring
    exact ⟨hspatial,htime⟩
  · have hfd : fderiv ℝ f z = 0 := fderiv_zero_of_not_differentiableAt hd
    constructor
    · have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
        rw [hfd]
        simp
      rw [hg]
      simp only [norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
    · have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z = 0 := by
        change fderiv ℝ f z (0,1) = 0
        rw [hfd]
        simp
      rw [ht]
      simp only [abs_zero]
      exact NNReal.coe_nonneg _

/-- Pointwise bound for the cutoff error at the natural level scale. -/
private theorem dr8_cutoff_rhs_pointwise {n : ℕ} (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (k k0 H δ Cgrad : ℝ) (hk : 0 < k) (hk0 : 0 < k0)
    (hH : H = k0^(2-p.val)) (hkk : k ≤ k0) (hδ : 0 < δ)
    (_hCgrad : 0 ≤ Cgrad) (V ζ : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (hV : 0 ≤ V z)
    (hζ : 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hgrad : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cgrad)
    (htime : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H) :
    δ * (max (k-V z) 0)^p.val * ζ z^(2-p.val) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
      (max (k-V z) 0)^2 * ζ z *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
      (δ*Cgrad^p.val+1)*k^p.val := by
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
  calc
    _ ≤ δ*Cgrad^p.val*k^p.val + k^p.val := add_le_add hspace htimepart
    _ = (δ*Cgrad^p.val+1)*k^p.val := by ring

/-- The spatial cutoff and time ramp, with their Lipschitz, range, support,
plateau, endpoint, and derivative bounds. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_ramp_cutoff_facts {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (τ₀ H : ℝ) (hH : 0 < H) :
    let χ : PParabolic.Space n → ℝ :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0 : PParabolic.Space n) 8 15
    let θ : ℝ → ℝ := fun t =>
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ₀)/H)
    let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1 * θ z.2
    let Lx : NNReal := Real.toNNReal (1/((15:ℝ)-8))
    let Lt : NNReal := Real.toNNReal (1/H)
    let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
    LipschitzWith Lx χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0 : PParabolic.Space n), χ x = 1) ∧
      HasCompactSupport χ ∧
      (∀ t, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ closure Ω) ∧
      (∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t))) ∧
      LipschitzWith Lt θ ∧
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      θ τ₀ = 0 ∧ θ (τ₀+H) = 1 ∧
      (∀ t, |deriv θ t| ≤ 1/H) ∧
      LipschitzWith (Lx+Lt) ζ ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ x, ζ (x,τ₀) = 0) := by
  dsimp only
  let χ : PParabolic.Space n → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp (0 : PParabolic.Space n) 8 15
  let θ : ℝ → ℝ := fun t =>
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ₀)/H)
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1 * θ z.2
  let Lx : NNReal := Real.toNNReal (1/((15:ℝ)-8))
  let Lt : NNReal := Real.toNNReal (1/H)
  let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  have hLtCoe : (Lt:ℝ) = 1/H := by
    dsimp [Lt]
    exact Real.coe_toNNReal _ (by positivity)
  have hcut := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts
    p (0 : PParabolic.Space n) 0 8 15 0 1 (by norm_num) (by norm_num) (by norm_num)
  rcases hcut with ⟨hrange,hplateau,hzero,hlipX,hgradX,hcompactX,
    _,_,_,_,_,_⟩
  have hθclamp : LipschitzWith 1
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp : ℝ → ℝ) := by
    unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
    exact (LipschitzWith.id.min_const (1:ℝ)).const_max 0
  have hθaff : LipschitzWith Lt (fun t : ℝ => (t-τ₀)/H) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : (s-τ₀)-(t-τ₀) = s-t := by ring
    calc
      |(s-τ₀)/H-(t-τ₀)/H| = |((s-τ₀)-(t-τ₀))/H| := by congr 1; ring
      _ = |(s-t)/H| := by rw [hdiff]
      _ = (1/H)*|s-t| := by rw [abs_div, abs_of_pos hH]; ring
      _ = (Lt:ℝ)*|s-t| := by rw [hLtCoe]
      _ ≤ (Lt:ℝ)*dist s t := by rw [Real.dist_eq]
  have hθlip : LipschitzWith Lt θ := by
    change LipschitzWith Lt (fun t : ℝ =>
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-τ₀)/H))
    have h := hθclamp.comp hθaff
    simpa only [Function.comp_def, one_mul] using h
  have hχrange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    exact hrange x
  have hχplateau : ∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0 : PParabolic.Space n), χ x = 1 := by
    intro x hx
    have hballEq := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (r := 8) (by norm_num) (0 : PParabolic.Space n)
    rw [hballEq] at hx
    exact hplateau x (Metric.mem_ball.mp hx).le
  have hθrange : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1 := by
    intro t
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hθbottom : θ τ₀ = 0 := by
    simp [θ, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp]
  have hθtop : θ (τ₀+H) = 1 := by
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp (((τ₀+H)-τ₀)/H) = 1
    have hh : ((τ₀+H)-τ₀)/H = (1:ℝ) := by field_simp [ne_of_gt hH]; ring
    rw [hh]
    unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
    norm_num
  have hderiv : ∀ t, |deriv θ t| ≤ 1/H := by
    intro t
    have h := norm_deriv_le_of_lipschitz (f := θ) (x₀ := t) hθlip
    rw [Real.norm_eq_abs, hLtCoe] at h
    exact h
  have hχlift : LipschitzWith Lx (fun z : PParabolic.Space n × ℝ => χ z.1) := by
    have h := hlipX.comp (LipschitzWith.prod_fst :
      LipschitzWith 1 (Prod.fst : PParabolic.Space n × ℝ → PParabolic.Space n))
    simpa only [Lx, χ, Function.comp_def, mul_one] using h
  have hθlift : LipschitzWith Lt (fun z : PParabolic.Space n × ℝ => θ z.2) := by
    have h := hθlip.comp (LipschitzWith.prod_snd :
      LipschitzWith 1 (Prod.snd : PParabolic.Space n × ℝ → ℝ))
    simpa only [Function.comp_def, mul_one] using h
  have hζlip : LipschitzWith (Lx+Lt) ζ := by
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.lipschitz_mul_unit_interval_source
      hχlift hθlift (fun z => hχrange z.1) (fun z => hθrange z.2)
  have hζrange : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1 := by
    intro z
    change 0 ≤ χ z.1*θ z.2 ∧ χ z.1*θ z.2 ≤ 1
    have hx := hχrange z.1
    have ht := hθrange z.2
    refine ⟨mul_nonneg hx.1 ht.1, ?_⟩
    calc
      χ z.1*θ z.2 ≤ χ z.1*1 := mul_le_mul_of_nonneg_left ht.2 hx.1
      _ = χ z.1 := by ring
      _ ≤ 1 := hx.2
  have hsupportX : Function.support χ ⊆ Metric.ball (0:PParabolic.Space n) 15 := by
    intro x hx
    by_contra hnot
    exact hx (hzero x (le_of_not_gt hnot))
  have hclosedX : tsupport χ ⊆ Metric.closedBall (0:PParabolic.Space n) 15 := by
    change closure (Function.support χ) ⊆ Metric.closedBall (0:PParabolic.Space n) 15
    apply closure_minimal (hsupportX.trans Metric.ball_subset_closedBall)
    exact Metric.isClosed_closedBall
  have hball : Metric.closedBall (0:PParabolic.Space n) 15 ⊆ Metric.ball (0:PParabolic.Space n) 16 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hballΩ : Metric.ball (0:PParabolic.Space n) 16 = Ω := by
    simpa [Ω, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, Pi.zero_apply, sub_zero] using
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (r := 16) (by norm_num) (0 : PParabolic.Space n)).symm
  have hclosedIn : Metric.closedBall (0:PParabolic.Space n) 15 ⊆ closure Ω := by
    calc
      Metric.closedBall (0:PParabolic.Space n) 15 ⊆ Metric.ball (0:PParabolic.Space n) 16 := hball
      _ = Ω := hballΩ
      _ ⊆ closure Ω := subset_closure
  have hζsupport : ∀ t, tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ closure Ω := by
    intro t
    change closure (Function.support (fun x : PParabolic.Space n => χ x*θ t)) ⊆ closure Ω
    apply closure_minimal ?_ isClosed_closure
    intro x hx
    apply hclosedIn
    apply hclosedX
    have hχne : χ x ≠ 0 := (mul_ne_zero_iff.mp hx).1
    exact subset_tsupport χ (by simpa [Function.support] using hχne)
  have hζcompact : ∀ t, HasCompactSupport (fun x : PParabolic.Space n => ζ (x,t)) := by
    intro t
    have hsub : tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ tsupport χ := by
      change closure (Function.support (fun x : PParabolic.Space n => χ x*θ t)) ⊆ tsupport χ
      apply closure_minimal ?_ (isClosed_tsupport χ)
      intro x hx
      exact subset_tsupport χ ((mul_ne_zero_iff.mp hx).1)
    exact hcompactX.of_isClosed_subset (isClosed_tsupport _) hsub
  have hbottom : ∀ x, ζ (x,τ₀) = 0 := by
    intro x
    simp [ζ, hθbottom]
  exact ⟨hlipX,hχrange,hχplateau,hcompactX,hζsupport,hζcompact,hθlip,hθrange,
    hθbottom,hθtop,hderiv,hζlip,hζrange,hbottom⟩

/-- Integrating the cutoff error bound over the actual cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_integrated_cutoff_error {n : ℕ} (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (k k0 H δ Cgrad : ℝ) (hk : 0 < k) (hk0 : 0 < k0)
    (hH : H = k0^(2-p.val)) (hkk : k ≤ k0) (hδ : 0 < δ)
    (hCgrad : 0 ≤ Cgrad) (V ζ : PParabolic.Space n × ℝ → ℝ)
    (D : Set (PParabolic.Space n)) (a b : ℝ)
    (hV : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ V z)
    (hζ : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hgrad : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cgrad)
    (htime : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ 1/H) :
    ∫⁻ z, ENNReal.ofReal
        (δ * (max (k-V z) 0)^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          (max (k-V z) 0)^2 * ζ z *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
      ENNReal.ofReal ((δ*Cgrad^p.val+1)*k^p.val) *
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ := by
  calc
    _ ≤ ∫⁻ _z, ENNReal.ofReal ((δ*Cgrad^p.val+1)*k^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
      apply lintegral_mono_ae
      filter_upwards [hV] with z hz
      exact ENNReal.ofReal_le_ofReal (Wiener.Resolutivity.Regularity.dr8_cutoff_rhs_pointwise p hp2 k k0 H δ Cgrad
        hk hk0 hH hkk hδ hCgrad V ζ z hz (hζ z) (hgrad z) (htime z))
    _ = _ := by simp only [lintegral_const]

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step2_claim1_uniform {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ H1 : ℝ, 0 < H1 ∧
      (2:ℝ)^n * Metric.diam
          (PParabolic.HilbertVec.ofVecL n '' Metric.ball (0 : PParabolic.Space n) 8) *
          (volume (Metric.ball (0 : PParabolic.Space n) 8)).toReal ≤
        H1 * (α / 2 * (volume (Metric.ball (0 : PParabolic.Space n) 1)).toReal) ∧
      ∀ (p : PParabolic.Exponent), 1 < p.val → p.val < 2 →
    ∃ δ ell : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ell ∧ ell < 1 ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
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
                    ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8) := by
  obtain ⟨H1,hH1,hcoeff⟩ := Wiener.Resolutivity.Regularity.dr8_slice_constant_exists hn α hα hα1
  refine ⟨H1,hH1,hcoeff,?_⟩
  intro p hp1 hp2
  obtain ⟨δ,ell,hδ,hδ1,hell,hell1,hstep1⟩ :=
    Wiener.Resolutivity.Regularity.dr8_step1_claim1 hn p hp1 hp2 α hα hα1
  refine ⟨δ,ell,hδ,hδ1,hell,hell1,?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  have hstep := hstep1 M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  rcases hstep with ⟨_hsourcePositive,hpositive,⟨G,hrawSource,hrest⟩⟩
  dsimp only at hrest
  rcases hrest with ⟨hraw,hnonnegV,hweakV,⟨Cp,hCp,hDR89⟩⟩
  refine ⟨G,hrawSource,?_⟩
  dsimp only
  intro τ0 hτ0
  let a0 : ℝ := 2-p.val
  let k0 : ℝ := ell*Real.exp (τ0/a0)
  let hwin : ℝ := k0^a0
  let t0 : ℝ := τ0+hwin
  let t1 : ℝ := τ0+2*hwin
  let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    M⁻¹*Real.exp (z.2/a0)*u
      (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (ρ*(M⁻¹*Real.exp (z.2/a0))) •
      G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  have ha0 : 0 < a0 := by dsimp [a0]; linarith
  have hk0 : 0 < k0 := by positivity
  have hwin : 0 < hwin := Real.rpow_pos_of_pos hk0 a0
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  have ht01 : t0 < t1 := by dsimp [t0,t1]; linarith
  have hball8open : IsOpen D8 := by dsimp [D8]; exact Metric.isOpen_ball
  have hball8compact : IsCompact (closure D8) := by
    have hsub : closure D8 ⊆ Metric.closedBall (0:PParabolic.Space n) 8 := by
      intro x hx
      exact (closure_minimal Metric.ball_subset_closedBall
        Metric.isClosed_closedBall) hx
    exact (isCompact_closedBall (0:PParabolic.Space n) 8).of_isClosed_subset
      isClosed_closure hsub
  have hclosureΩ : closure D8 ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
    intro x hx
    have hclosed : x ∈ Metric.closedBall (0:PParabolic.Space n) 8 :=
      (closure_minimal Metric.ball_subset_closedBall
        Metric.isClosed_closedBall) hx
    have hball16 : x ∈ Metric.ball (0:PParabolic.Space n) 16 := by
      apply Metric.mem_ball.mpr
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hclosed) (by norm_num)
    have hcube : x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0:PParabolic.Space n) := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) (0:PParabolic.Space n)]
      exact hball16
    simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, Pi.zero_apply, sub_zero] using hcube
  have hbox : closure D8 ×ˢ Icc t0 t1 ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) := by
    intro z hz
    refine ⟨hclosureΩ hz.1, ?_⟩
    exact lt_of_lt_of_le ht0 hz.2.1
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D8 t0 t1 v g := by
    exact hraw.2.2 D8 hball8open hball8compact t0 t1 ht01 hbox
  have hsections := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_w11_sections_of_energy p D8 Metric.isBounded_ball
    t0 t1 ht01 v g hE
  have hpositiveBall : ∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
      α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
        volume.real (Metric.ball (0:PParabolic.Space n) 1 ∩
          {x | ell*Real.exp (τ/a0) < v (x,τ)}) := by
    have hball1 : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0:PParabolic.Space n) = Metric.ball (0:PParabolic.Space n) 1 :=
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) (0:PParabolic.Space n)
    filter_upwards [hpositive] with τ hτ
    rw [hball1] at hτ
    simpa [a0,v,PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hτ
  have hwindowSub : Ioo t0 t1 ⊆ Ioi (0:ℝ) := by
    intro t ht
    exact lt_trans ht0 ht.1
  have hpositiveWindow := MeasureTheory.ae_mono
    (Measure.restrict_mono hwindowSub le_rfl) hpositiveBall
  have hhigh0 : ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
      α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
        volume.real (Metric.ball (0:PParabolic.Space n) 1 ∩ {x | k0 ≤ v (x,t)}) := by
    have hwindowMem : ∀ᵐ t ∂volume.restrict (Ioo t0 t1), t ∈ Ioo t0 t1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hpositiveWindow, hwindowMem] with t ht htI
    have htau0 : τ0 < t0 := by
      dsimp [t0]
      linarith
    have httau : τ0 < t := lt_trans htau0 htI.1
    have hexp : Real.exp (τ0/a0) < Real.exp (t/a0) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right httau ha0)
    have hthreshold : k0 < ell*Real.exp (t/a0) := by
      dsimp [k0]
      exact mul_lt_mul_of_pos_left hexp hell
    have hsubset : Metric.ball (0:PParabolic.Space n) 1 ∩
          {x | ell*Real.exp (t/a0) < v (x,t)} ⊆
        Metric.ball (0:PParabolic.Space n) 1 ∩ {x | k0 ≤ v (x,t)} := by
      intro x hx
      exact ⟨hx.1, le_of_lt (lt_trans hthreshold hx.2)⟩
    have htargetFinite : volume (Metric.ball (0:PParabolic.Space n) 1 ∩
        {x | k0 ≤ v (x,t)}) < ⊤ := lt_of_le_of_lt
      (measure_mono (by intro x hx; exact hx.1))
      Metric.isBounded_ball.measure_lt_top
    exact ht.trans (ENNReal.toReal_mono htargetFinite.ne (measure_mono hsubset))
  have hhigh : ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
      α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
        (volume {x | x ∈ Metric.ball (0:PParabolic.Space n) 1 ∧ k0 ≤ v (x,t)}).toReal := by
    filter_upwards [hhigh0] with t ht
    change α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
      volume.real (Metric.ball (0:PParabolic.Space n) 1 ∩ {x | k0 ≤ v (x,t)})
    exact ht
  have hlarge : ∀ᵐ t ∂volume.restrict (Ioo t0 t1), ∀ j : ℕ,
      α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
        volume.real {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧
          k0/(2:ℝ)^j ≤ v (x,t)} := by
    filter_upwards [hhigh0] with t ht
    intro j
    have hpow : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hlevel : k0/(2:ℝ)^j ≤ k0 := div_le_self hk0.le hpow
    have hsubset : Metric.ball (0:PParabolic.Space n) 1 ∩ {x | k0 ≤ v (x,t)} ⊆
        {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧ k0/(2:ℝ)^j ≤ v (x,t)} := by
      intro x hx
      exact ⟨Metric.ball_subset_ball (by norm_num) hx.1, le_trans hlevel hx.2⟩
    have htargetFinite : volume {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧
        k0/(2:ℝ)^j ≤ v (x,t)} < ⊤ := lt_of_le_of_lt
      (measure_mono (by intro x hx; exact hx.1)) Metric.isBounded_ball.measure_lt_top
    exact ht.trans (ENNReal.toReal_mono htargetFinite.ne (measure_mono hsubset))
  have hslice : ∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
      (k0/(2:ℝ)^j/2) *
        (PParabolic.FunctionSpaces.spatialMeasure D8).real
          {x | v (x,t) < k0/(2:ℝ)^(j+1)} ≤
      H1 * ∫ x in {x | k0/(2:ℝ)^(j+1) ≤ v (x,t) ∧
          v (x,t) < k0/(2:ℝ)^j}, ‖g (x,t)‖
          ∂PParabolic.FunctionSpaces.spatialMeasure D8 := by
    intro j
    exact Wiener.Resolutivity.Regularity.dr8_fixed_level_slice_bound hn p t0 t1 α k0 H1 ht01 hα hα1 hk0 hH1
      hcoeff v g hE hhigh (J := j+1) j (Nat.lt_succ_self j)
  exact ⟨hbox,hE,hsections,hlarge,hslice⟩

/-- The slice inequality and its level-iteration consequence. -/

alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step2_uniform := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step2_claim1_uniform

private theorem dr8_transformed_reaction_energy_uniform (p : PParabolic.Exponent) (hp2 : p.val < 2) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ {n : ℕ} (_hn : 1 ≤ n) (_hp1 : 1 < p.val)
      (M ρ δ : ℝ) (_hM : 0 < M) (_hρ : 0 < ρ) (_hδ : 0 < δ)
      (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ)
      (_hu : PParabolic.IsWeakSupersolution p U u)
      (_hcover : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ
        Icc s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U)
      (_hnonneg : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+δ*M^(2-p.val)*ρ^p.val)), 0 ≤ u z),
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
      let I : Set ℝ := Ioi (0:ℝ)
      let T : ℝ := δ*M^(2-p.val)*ρ^p.val
      let t : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
      let v : PParabolic.Space n × ℝ → ℝ := fun z =>
        M⁻¹*Real.exp (z.2/(2-p.val))*u (y+ρ•z.1,t z.2)
      let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
          G (y+ρ•z.1,t z.2)
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω×ˢI) v H ∧
      (∀ᵐ z ∂volume.restrict (Ω×ˢI), 0 ≤ v z) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω×ˢI),
        (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z in Ω×ˢI,
          (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            δ*inner ℝ (PParabolic.Equation.pFlux p (H z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
            (2-p.val)⁻¹*v z*φ.val z)) ∧
      ∀ r0 r1 : ℝ, 0 ≤ r0 → r0 < r1 →
      ∀ (k : ℝ), 0 < k → ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : NNReal),
        LipschitzWith L ζ →
        (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
        (∀ τ ∈ Icc r0 r1,
          tsupport (fun x : PParabolic.Space n => ζ (x,τ)) ⊆ closure Ω) →
        (∀ x, ζ (x,r0)=0) →
        let D : Set (PParabolic.Space n) := Ω
        let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
        let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
          fun z => if v z < k then -H z else 0
        essSup (fun τ => ∫⁻ x in D,
          ENNReal.ofReal (ζ (x,τ)^2*W (x,τ)^2))
            (volume.restrict (Ioo r0 r1)) +
          ENNReal.ofReal δ *
            (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r0 r1) ≤
          ENNReal.ofReal Cp *
            (∫⁻ z, ENNReal.ofReal
              (δ*W z^p.val*ζ z^(2-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r0 r1) := by
  obtain ⟨Cp,hCp,hDR89⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_step3 p hp2
  refine ⟨Cp,hCp,?_⟩
  intro n hn hp1 M ρ δ hM hρ hδ y s U hU u hu hcover hnonneg
  let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let I : Set ℝ := Ioi (0:ℝ)
  let T : ℝ := δ*M^(2-p.val)*ρ^p.val
  let J : Set ℝ := Ioo s (s+T)
  let t : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
  let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
    (y+ρ•z.1,(I.piecewise t 0) z.2)
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    M⁻¹*Real.exp (z.2/(2-p.val))*u (y+ρ•z.1,t z.2)
  have hcover' : ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+T)) ⊆ U := by
    intro z hz
    apply hcover
    exact ⟨hz.1, ⟨hz.2.1.le,hz.2.2.le⟩⟩
  obtain ⟨G,hrawSource,hrest⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2
    hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu
    hcover' 
  dsimp [Ω,I,T,t] at hrest
  rcases hrest with ⟨hraw,hweak,hmaps,hpos⟩
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) • G (y+ρ•z.1,t z.2)
  have hnonnegV := hpos hnonneg
  have hweak' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω×ˢI),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z in Ω×ˢI,
        (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
          (2-p.val)⁻¹*v z*φ.val z) := by
    intro φ hφ
    rcases hweak φ hφ with
      ⟨ψ,hψ0,hψsupport,hψval,hψtime,hψspatial,huEq,hGEq,hcoef,hresult⟩
    simpa [v, H, T, t] using hresult
  refine ⟨G,hrawSource,?_⟩
  dsimp only
  refine ⟨hraw, hnonnegV, hweak', ?_⟩
  intro r0 r1 hr0 hr01 k hk ζ L hζ hζ01 hζsupport hζbottom
  let W : Set (PParabolic.Space n × ℝ) := Ω×ˢIoo r0 r1
  have hWV : W ⊆ Ω×ˢI := by
    intro z hz
    exact ⟨hz.1, lt_of_le_of_lt hr0 hz.2.1⟩
  have hrawW := dr8_raw_energy_open_restrict p hWV v H hraw
  have hnonnegW : ∀ᵐ z ∂volume.restrict W, 0 ≤ v z :=
    MeasureTheory.ae_mono (Measure.restrict_mono hWV le_rfl) hnonnegV
  have hweakW := dr8_restrict_positive_reaction_test p δ (2-p.val)⁻¹ v H hWV hweak'
  have hrawW' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo r0 r1) v H := by
    simpa [W, Ω, Pi.zero_apply, sub_zero] using hrawW
  have hnonnegW' : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo r0 r1), 0 ≤ v z := by
    simpa [W, Ω, Pi.zero_apply, sub_zero] using hnonnegW
  have hζsupport' : ∀ τ ∈ Icc r0 r1,
      tsupport (fun x : PParabolic.Space n => ζ (x,τ)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} := by
    intro τ hτ
    have h := hζsupport τ hτ
    simpa [Ω, Pi.zero_apply, sub_zero] using h
  have hweakW' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo r0 r1),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z in ({x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 16} ×ˢ Ioo r0 r1),
        (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ*inner ℝ (PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
          (2-p.val)⁻¹*v z*φ.val z) := by
    simpa [W, Ω, Pi.zero_apply, sub_zero] using hweakW
  have hbound := hDR89 n hn 16 (0:PParabolic.Space n) r0 r1 δ (2-p.val)⁻¹
    (by norm_num) hr01 hδ (by positivity) v
    H hrawW' hnonnegW' hweakW' k hk ζ L hζ hζ01 hζsupport' hζbottom
  rcases hbound with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfinal⟩
  simpa [W, Ω, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hfinal


private theorem dr8_step1_claim1_uniform (p : PParabolic.Exponent) (hp2 : p.val < 2) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ {n : ℕ} (_hn : 1 ≤ n) (_hp1 : 1 < p.val)
      (α : ℝ) (_hα : 0 < α) (_hα1 : α < 1),
    ∃ δ ell : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ell ∧ ell < 1 ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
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
          (∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
            α/2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
              volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | ell*M < u (x,t)})) ∧
          (∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
            α/2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0:PParabolic.Space n))).toReal ≤
              volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 1 (0:PParabolic.Space n) ∩
                {z | ell*Real.exp (τ/(2-p.val)) <
                  M⁻¹*Real.exp (τ/(2-p.val)) *
                    u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ z,
                      s+T*(1-Real.exp (-τ)))})) ∧
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
            let I : Set ℝ := Ioi (0:ℝ)
            let T : ℝ := δ*M^(2-p.val)*ρ^p.val
            let t : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
            let v : PParabolic.Space n × ℝ → ℝ := fun z =>
              M⁻¹*Real.exp (z.2/(2-p.val))*u (y+ρ•z.1,t z.2)
            let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              (ρ*(M⁻¹*Real.exp (z.2/(2-p.val)))) •
                G (y+ρ•z.1,t z.2)
            PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω×ˢI) v H ∧
            (∀ᵐ z ∂volume.restrict (Ω×ˢI), 0 ≤ v z) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω×ˢI),
              (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
              0 ≤ ∫ z in Ω×ˢI,
                (-v z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
                  δ*inner ℝ (PParabolic.Equation.pFlux p (H z))
                    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
                  (2-p.val)⁻¹*v z*φ.val z)) ∧
            ∀ r0 r1 : ℝ, 0 ≤ r0 → r0 < r1 →
            ∀ (k : ℝ), 0 < k → ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : NNReal),
              LipschitzWith L ζ →
              (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
              (∀ τ ∈ Icc r0 r1,
                tsupport (fun x : PParabolic.Space n => ζ (x,τ)) ⊆ closure Ω) →
              (∀ x, ζ (x,r0)=0) →
              let D : Set (PParabolic.Space n) := Ω
              let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
              let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
                fun z => if v z < k then -H z else 0
              essSup (fun τ => ∫⁻ x in D,
                ENNReal.ofReal (ζ (x,τ)^2*W (x,τ)^2))
                  (volume.restrict (Ioo r0 r1)) +
                ENNReal.ofReal δ *
                  (∫⁻ z, ENNReal.ofReal (ζ z^2*‖GW z‖^p.val)
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r0 r1) ≤
              ENNReal.ofReal Cp *
                (∫⁻ z, ENNReal.ofReal
                  (δ*W z^p.val*ζ z^(2-p.val)*
                      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                    W z^2*ζ z*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D r0 r1) := by
  obtain ⟨Cp,hCp,henergyAll⟩ := dr8_transformed_reaction_energy_uniform p hp2
  refine ⟨Cp,hCp,?_⟩
  intro n hn hp1 α hα hα1
  obtain ⟨δ,ell,hδ,hδ1,hell,hell1,hpersist⟩ :=
    dr8_transformed_persistence_fraction hn p hp1 hp2 α hα hα1
  refine ⟨δ,ell,hδ,hδ1,hell,hell1,?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  have hcoverOpen : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Icc s (s+T) ⊆ U := by
    intro z hz
    apply hcover
    exact ⟨subset_closure hz.1,hz.2⟩
  have hpersistence := hpersist M ρ hM hρ s y U hU u hu hcover hnonneg
    f hf htrace hfrac
  have henergy := henergyAll hn hp1 M ρ δ
    hM hρ hδ y s U hU u hu hcoverOpen hnonneg
  exact ⟨hpersistence.1,hpersistence.2,henergy⟩



alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step1_uniform := dr8_step1_claim1_uniform

end Wiener.Resolutivity.Regularity
