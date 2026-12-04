/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.CanonicalRepresentativeIdentification
public import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
private theorem exists_compact_parabolic_box {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (z : U) :
    ∃ r : ℝ, 0 < r ∧
      IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) ∧
      closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ⊆ U := by
  obtain ⟨D, a, b, hD, hDc, hab, hDU, hzV⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU z
  let V := PParabolic.spaceTimeCylinder D a b
  have hVopen : IsOpen V := hD.prod isOpen_Ioo
  have hcl : closure V = closure D ×ˢ Icc a b := by
    simp only [V, PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hK : IsCompact (closure V) := by
    rw [hcl]
    exact hDc.prod isCompact_Icc
  have hVU : closure V ⊆ U := by
    rw [hcl]
    exact hDU
  have hzVmem : V ∈ 𝓝 z.val := hVopen.mem_nhds hzV
  have hQevent := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset p z.val V hzVmem
  obtain ⟨r, hrpair⟩ := (hQevent.and self_mem_nhdsWithin).exists
  have hr : 0 < r := by simpa using hrpair.2
  have hQV : PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r ⊆ V := hrpair.1
  have hQclV : closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ⊆ closure V :=
    closure_mono hQV
  have hQcompact : IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) :=
    hK.of_isClosed_subset isClosed_closure hQclV
  exact ⟨r, hr, hQcompact, hQclV.trans hVU⟩

private theorem symmetricParabolicBox_mem_nhds {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) {r : ℝ} (hr : 0 < r) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r ∈ 𝓝 z := by
  have hopen : IsOpen (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z r hr]
    exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
  have hz : z ∈ PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r := by
    change (∀ i, |z.1 i-z.1 i| < r) ∧ |z.2-z.2| < r^p.val
    constructor
    · intro i
      simpa using hr
    · simpa using (Real.rpow_pos_of_pos hr p.val)
  exact hopen.mem_nhds hz

/-- Differentiation and the actual low-set radius at every strict-drop point. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_parabolic_differentiation_low_set {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hLower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y) :
    LocallyIntegrableOn u U volume ∧
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.IsWeakSupersolutionWith p U u G ∧
    ∀ᵐ y ∂volume.restrict U, ∀ hy : y ∈ U,
      PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u y ∧
      (PParabolic.essLiminf U u ⟨y,hy⟩ < (u y : EReal) →
      ∃ R μ M a : ℝ, 0 < R ∧
        IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p y R)) ∧
        closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p y R) ⊆ U ∧
        (∀ᵐ v ∂volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p y R), μ ≤ u v) ∧
        (μ : EReal) ≤ PParabolic.essLiminf U u ⟨y,hy⟩ ∧
        PParabolic.essLiminf U u ⟨y,hy⟩ < ((μ+M : ℝ) : EReal) ∧
        ((μ+M : ℝ) : EReal) < (u y : EReal) ∧ 0 < M ∧ 0 < a ∧ a < 1 ∧
        PParabolic.essLiminf U u ⟨y,hy⟩ < ((μ+a*M : ℝ) : EReal) ∧
        ∀ ν : ℝ, 0 < ν → ∃ r : ℝ, 0 < r ∧ r < R ∧
          volume {v | v ∈ PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p y r ∧ u v ≤ μ+M} <
            ENNReal.ofReal ν * volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p y r)) := by
  obtain ⟨G,hRaw⟩ := (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  have huL1 : LocallyIntegrableOn u U volume := by
    intro y hy
    obtain ⟨D, a, b, hD, hDc, hab, hDU, hyD⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU ⟨y, hy⟩
    let V := PParabolic.spaceTimeCylinder D a b
    have hcl : closure V = closure D ×ˢ Icc a b := by
      simp only [V, PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hK : IsCompact (closure V) := by
      rw [hcl]
      exact hDc.prod isCompact_Icc
    have hKU : closure V ⊆ U := by
      rw [hcl]
      exact hDU
    have hI := (hRaw.1.integrableOn_compact hU hK hKU).1
    refine ⟨V, nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hyD), ?_⟩
    exact hI.mono_set subset_closure
  refine ⟨huL1,G,hRaw,?_⟩
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Degenerate.ae_parabolic_lebesgue_point p U hU u huL1] with y hLeb hy
  refine ⟨hLeb,?_⟩
  intro hstrict
  let z : U := ⟨y,hy⟩
  obtain ⟨V, hV, m, hmV⟩ := hLower z.val z.property
  obtain ⟨O, hOV, hOopen, hzO⟩ := mem_nhds_iff.mp hV
  let W := O ∩ U
  have hWopen : IsOpen W := hOopen.inter hU
  have hzW : z.val ∈ W := ⟨hzO, z.property⟩
  let zW : W := ⟨z.val, hzW⟩
  obtain ⟨R, hR, hK, hRW⟩ := Wiener.LocalEnergy.Weak.exists_compact_parabolic_box p W hWopen zW
  have hRU : closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U :=
    hRW.trans Set.inter_subset_right
  have hRO : closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ O :=
    hRW.trans Set.inter_subset_left
  have hQsubsetInter : PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R ⊆ O ∩ U := by
    intro y hy
    exact ⟨hRO (subset_closure hy), hRU (subset_closure hy)⟩
  have hOmeasure : (volume.restrict U).restrict O ≤ (volume.restrict U).restrict V :=
    Measure.restrict_mono hOV le_rfl
  have hmO : ∀ᵐ y ∂(volume.restrict U).restrict O, m ≤ u y :=
    (Measure.absolutelyContinuous_of_le hOmeasure).ae_le hmV
  have hQac : volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ≪
      (volume.restrict U).restrict O := by
    rw [Measure.restrict_restrict]
    · exact (Measure.restrict_mono hQsubsetInter le_rfl).absolutelyContinuous
    · exact hOopen.measurableSet
  have hmQ : ∀ᵐ y ∂volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R),
      m ≤ u y := hQac.ae_le hmO
  let μE := essInf (fun y => (u y : EReal))
    (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R))
  have hmLEμ : (m : EReal) ≤ μE :=
    le_essInf_of_ae_le (m : EReal) (hmQ.mono fun _ hy => EReal.coe_le_coe_iff.mpr hy)
  have hQopen : IsOpen (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z.val R hR]
    exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
  have hrestrict : (volume.restrict U).restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) =
      volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) := by
    rw [Measure.restrict_restrict hQopen.measurableSet]
    congr 1
    exact Set.inter_eq_left.mpr (fun y hy => hRU (subset_closure hy))
  have hμLEstar : μE ≤ PParabolic.essLiminf U u z := by
    unfold PParabolic.essLiminf
    apply le_iSup_of_le (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)
    apply le_iSup_of_le (Wiener.LocalEnergy.Weak.symmetricParabolicBox_mem_nhds p z.val hR)
    simpa only [μE, hrestrict] using (le_rfl : μE ≤ μE)
  have hμLtU : μE < (u z.val : EReal) := lt_of_le_of_lt hμLEstar hstrict
  have huLtTop : (u z.val : EReal) < ⊤ := by simp
  have hμtop : μE ≠ ⊤ := ne_of_lt (hμLtU.trans huLtTop)
  have hbotm : (⊥ : EReal) < (m : EReal) := by simp
  have hμbot : μE ≠ ⊥ := by
    intro h
    rw [h] at hmLEμ
    have hmBot : (m : EReal) ≤ (⊥ : EReal) := hmLEμ
    exact (not_le_of_gt hbotm) hmBot
  let μ := μE.toReal
  have hμcast : (μ : EReal) = μE := EReal.coe_toReal hμtop hμbot
  have hfloor : ∀ᵐ y ∂volume.restrict
      (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R), μ ≤ u y := by
    have hae : ∀ᵐ y ∂volume.restrict
        (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R), μE ≤ (u y : EReal) := ae_essInf_le
    filter_upwards [hae] with y hy
    rw [← hμcast] at hy
    exact EReal.coe_le_coe_iff.mp hy
  let uStar := PParabolic.essLiminf U u z
  have huStarTop : uStar ≠ ⊤ := ne_of_lt (hstrict.trans huLtTop)
  have hbotμ : (⊥ : EReal) < (μ : EReal) := by
    rw [hμcast]
    exact lt_of_lt_of_le hbotm hmLEμ
  have huStarBot : uStar ≠ ⊥ := by
    intro h
    have hμBot' : μE ≤ (⊥ : EReal) := hμLEstar.trans (le_of_eq h)
    have hμBot : (μ : EReal) ≤ (⊥ : EReal) := by
      rw [hμcast]
      exact hμBot'
    exact (not_le_of_gt hbotμ) hμBot
  have huStarCast : (uStar.toReal : EReal) = uStar :=
    EReal.coe_toReal huStarTop huStarBot
  have hμLEstarReal : μ ≤ uStar.toReal := by
    have hle : (μ : EReal) ≤ (uStar.toReal : EReal) := by
      rw [hμcast, huStarCast]
      exact hμLEstar
    exact EReal.coe_le_coe_iff.mp hle
  have huStarLt : uStar.toReal < u z.val := by
    have hlt : (uStar.toReal : EReal) < (u z.val : EReal) := by
      rw [huStarCast]
      exact hstrict
    exact EReal.coe_lt_coe_iff.mp hlt
  let M := (uStar.toReal + u z.val) / 2 - μ
  have hM : 0 < M := by dsimp [M]; linarith
  have hμMlower : uStar.toReal < μ+M := by dsimp [M]; linarith
  have hμMupper : μ+M < u z.val := by dsimp [M]; linarith
  have hratio0 : 0 ≤ (uStar.toReal-μ)/M :=
    div_nonneg (sub_nonneg.mpr hμLEstarReal) hM.le
  have hratio1 : (uStar.toReal-μ)/M < 1 := by
    apply (div_lt_one hM).2
    linarith
  let a := ((uStar.toReal-μ)/M+1)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hratioA : (uStar.toReal-μ)/M < a := by dsimp [a]; linarith
  have hdiff : uStar.toReal-μ < a*M := (div_lt_iff₀ hM).mp hratioA
  have hmuA : uStar.toReal < μ+a*M := by linarith
  refine ⟨R,μ,M,a,hR,hK,hRU,hfloor,?_,?_,?_,hM,ha,ha1,?_,?_⟩
  · rw [hμcast]
    exact hμLEstar
  · change uStar < ((μ+M : ℝ) : EReal)
    rw [← huStarCast]
    exact EReal.coe_lt_coe_iff.mpr hμMlower
  · exact EReal.coe_lt_coe_iff.mpr hμMupper
  · change uStar < ((μ+a*M : ℝ) : EReal)
    rw [← huStarCast]
    exact EReal.coe_lt_coe_iff.mpr hmuA
  · intro ν hν
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.canonical_representative_small_low_set_radius p U hU u G hRaw z R μ M ν
      hR hK hRU hν hμMupper hLeb
end Wiener.LocalEnergy.Weak
